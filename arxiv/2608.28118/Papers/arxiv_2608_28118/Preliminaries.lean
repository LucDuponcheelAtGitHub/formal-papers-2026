module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, Hridesh
   Kumar, "Enumeration of certain permutation group polynomials", arXiv:2608.28118v1,
   https://arxiv.org/abs/2608.28118v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Orthogonality
public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer

import Mathlib.Data.Finite.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Coset.Card
import TauCeti.GroupTheory.Perm.Centralizer

/-!
# Preliminaries on Local Permutation Polynomials and Permutation Group Polynomials

This module formalizes the foundational definitions and structural lemmas from Sections 1–2 of
Sartaj Ul Hasan, Ramandeep Kaur, and Hridesh Kumar, "Enumeration of certain permutation group
polynomials" (`arXiv:2608.28118`):

1. **Reduced multivariate polynomials (`TauCeti.reducedMvPolySubmodule`,
   `TauCeti.reducedMvPolyEvalEquiv`)**: imports the canonical submodule of multivariate polynomials
   in `n` variables over a finite field `F` of partial degree strictly below `|F|` in each
   variable and its linear equivalence to `(Fin n → F) → F`.
2. **Local permutation polynomials, orthogonal systems, and Latin squares (`evalExcept`,
   `IsLocalPermutation`, `IsOrthogonalSystem`, `IsOrthogonalPair`, `ReducedBivariateLPP`,
   `reducedBivariateLPPEquivLatinSquare`)**: coordinate specializations to univariate polynomials,
   local permutation polynomials, orthogonal systems and orthogonal pairs, and the bijection between
   reduced bivariate LPPs and `LatinSquare F` preserving `IsOrthogonalPair` ↔
   `LatinSquare.Orthogonal`.
3. **Permutation polynomial tuples (`IsPPTuple`, `bivariateLPPEquivPPTuple`)**: `|F|`-tuples
   `β : Fin (Fintype.card F) → Equiv.Perm F` whose distinct quotients act fixed-point-freely on
   `F` (equivalently yielding a sharply transitive subset `Set.range β`), and the bijection
   between `ReducedBivariateLPP F` and permutation polynomial tuples characterized by
   `f.1.eval ![x, β i x] = c i`.
4. **Equivalence, permutation group polynomials, companions, and equivalence-class size
   (`LPPEquiv`, `IsPermutationGroupPoly`, `associatedSubgroup`, `SameForm`, `SimpleIntersectUni`,
   `SimpleIntersectLPP`, `companionPoly`, `companion_of_simpleIntersectLPP`,
   `exists_conj_associatedSubgroup_of_lppEquiv`, `card_equivPGP`)**: equivalence of LPPs via left
   and right multiplication by permutations, permutation group polynomials and their associated
   regular subgroups, simple intersection, the companion-polynomial criterion, conjugacy of
   associated subgroups of equivalent permutation group polynomials, and the exact enumeration of
   permutation group polynomials equivalent to a given one.

## Source correspondence

- Section 1 (`\label{S2}` introduction): `TauCeti.reducedMvPolySubmodule`,
  `TauCeti.reducedMvPolyEvalEquiv`, `evalExcept`, `IsLocalPermutation`, `IsOrthogonalSystem`,
  `IsOrthogonalPair`, `ReducedBivariateLPP`, `reducedBivariateLPP_degreeOf_lt`,
  `reducedBivariateLPPEquivLatinSquare`.
- Section 2 (`\label{S2}`):
  - `\label{tpl}`: `IsPPTuple`, `bivariateLPPEquivPPTuple`, `bivariateLPPEquivPPTuple_spec`,
    `bivariateLPPEquivPPTuple_eq_iff`.
  - Equivalence and permutation group polynomials: `LPPEquiv`, `equivalence_lppEquiv`,
    `IsPermutationGroupPoly`, `associatedSubgroup`, `SameForm`, `equivalence_sameForm`.
  - `\label{D21}`, `\label{D22}`, `\label{L21}`: `SimpleIntersectUni`, `SimpleIntersectLPP`,
    `companionPoly`, `companion_of_simpleIntersectLPP`.
  - Conjugacy and `\label{Equivalent_PGP}`: `exists_conj_associatedSubgroup_of_lppEquiv`,
    `natCard_equivPGP`, `card_equivPGP`.
-/

@[expose] public section

namespace Papers.arxiv_2608_28118

namespace MulAction

/-- A set `S : Set (Equiv.Perm α)` acts sharply transitively on `α` if for every `x, y : α`
there is a unique `σ ∈ S` mapping `x` to `y`. -/
def IsSharplyTransitive (α : Type*) (S : Set (Equiv.Perm α)) : Prop :=
  ∀ x y : α, ∃! σ : Equiv.Perm α, σ ∈ S ∧ σ x = y

/-- A type `G` with scalar action on `α` acts simply transitively on `α` if for every `x, y : α`
there is a unique `g : G` with `g • x = y`. -/
structure IsSimplyTransitive (G α : Type*) [SMul G α] : Prop where
  existsUnique : ∀ x y : α, ∃! g : G, g • x = y

instance (G α : Type*) [SMul G α] :
    CoeFun (IsSimplyTransitive G α) (fun _ ↦ ∀ x y : α, ∃! g : G, g • x = y) where
  coe h := h.existsUnique

theorem IsSimplyTransitive.toIsPretransitive {G α : Type*} [SMul G α]
    (h : IsSimplyTransitive G α) : _root_.MulAction.IsPretransitive G α :=
  ⟨fun x y ↦ (h.existsUnique x y).exists⟩

theorem isSharplyTransitive_coe_subgroup_iff {α : Type*} {H : Subgroup (Equiv.Perm α)} :
    IsSharplyTransitive α (H : Set (Equiv.Perm α)) ↔ IsSimplyTransitive H α := by
  constructor
  · intro h
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨σ, ⟨hσ, hxy⟩, huniq⟩ := h x y
    exact ⟨⟨σ, hσ⟩, hxy, fun ⟨τ, hτ⟩ hτxy ↦ Subtype.ext (huniq τ ⟨hτ, hτxy⟩)⟩
  · intro h x y
    obtain ⟨⟨σ, hσ⟩, hxy, huniq⟩ := h.existsUnique x y
    refine ⟨σ, ⟨hσ, hxy⟩, fun τ ⟨hτ, hτxy⟩ ↦ congrArg Subtype.val (huniq ⟨τ, hτ⟩ hτxy)⟩

theorem IsSharplyTransitive.natCard_eq {α : Type*} {S : Set (Equiv.Perm α)}
    (h : IsSharplyTransitive α S) [Nonempty α] :
    Nat.card S = Nat.card α := by
  obtain ⟨x₀⟩ := ‹Nonempty α›
  have hbij : Function.Bijective (fun σ : S ↦ (σ : Equiv.Perm α) x₀) := by
    constructor
    · intro σ₁ σ₂ h12
      obtain ⟨τ, _, huniq⟩ := h x₀ ((σ₁ : Equiv.Perm α) x₀)
      exact Subtype.ext ((huniq σ₁.1 ⟨σ₁.2, rfl⟩).trans (huniq σ₂.1 ⟨σ₂.2, h12.symm⟩).symm)
    · intro y
      obtain ⟨σ, ⟨hσ, hxy⟩, _⟩ := h x₀ y
      exact ⟨⟨σ, hσ⟩, hxy⟩
  exact Nat.card_congr (Equiv.ofBijective _ hbij)

theorem IsSharplyTransitive.smul_ne_self_of_one_mem {α : Type*} {S : Set (Equiv.Perm α)}
    (h : IsSharplyTransitive α S) (h1 : (1 : Equiv.Perm α) ∈ S)
    {g : Equiv.Perm α} (hg : g ∈ S) (hg1 : g ≠ 1) (x : α) :
    g x ≠ x := by
  intro hfix
  obtain ⟨_, _, huniq⟩ := h x x
  exact hg1 ((huniq g ⟨hg, hfix⟩).trans (huniq 1 ⟨h1, rfl⟩).symm)

end MulAction

open Polynomial
open scoped Nat

section LocalPermutationAndOrthogonality

/-- Specialization of `f : MvPolynomial (Fin n) F` to a univariate polynomial in `X i` by fixing
all other variables `j ≠ i` to `a j`. -/
noncomputable def evalExcept {n : ℕ} {F : Type*} [Field F]
    (f : MvPolynomial (Fin n) F) (i : Fin n) (a : Fin n → F) : F[X] :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun j ↦ if j = i then Polynomial.X else Polynomial.C (a j)) f

/-- Definitional unfolding of `evalExcept`. -/
lemma evalExcept_def {n : ℕ} {F : Type*} [Field F]
    (f : MvPolynomial (Fin n) F) (i : Fin n) (a : Fin n → F) :
    evalExcept f i a =
      MvPolynomial.eval₂Hom Polynomial.C
        (fun j ↦ if j = i then Polynomial.X else Polynomial.C (a j)) f :=
  rfl

/-- Evaluating `evalExcept f i a` at `x` equals evaluating `f` at `Function.update a i x`. -/
@[simp, grind =]
theorem eval_evalExcept {n : ℕ} {F : Type*} [Field F]
    (f : MvPolynomial (Fin n) F) (i : Fin n) (a : Fin n → F) (x : F) :
    (evalExcept f i a).eval x = f.eval (Function.update a i x) := by
  have hhom :
      (Polynomial.evalRingHom x).comp
          (MvPolynomial.eval₂Hom Polynomial.C
            (fun j ↦ if j = i then Polynomial.X else Polynomial.C (a j))) =
        MvPolynomial.eval (Function.update a i x) := by
    ext j
    · simp
    · simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.eval₂Hom_X',
        Polynomial.coe_evalRingHom, MvPolynomial.eval_X]
      split_ifs with h
      · subst h
        simp
      · simp [Function.update_of_ne h]
  exact DFunLike.congr_fun hhom f

/-- `evalExcept f i a` depends only on the coordinates `a j` with `j ≠ i`. -/
theorem evalExcept_eq_of_eq_on_ne {n : ℕ} {F : Type*} [Field F]
    (f : MvPolynomial (Fin n) F) (i : Fin n) {a b : Fin n → F}
    (h : ∀ j, j ≠ i → a j = b j) :
    evalExcept f i a = evalExcept f i b := by
  have hfun :
      (fun j ↦ if j = i then Polynomial.X else Polynomial.C (a j)) =
        fun j ↦ if j = i then Polynomial.X else Polynomial.C (b j) := by
    ext j
    split_ifs with hj
    · rfl
    · rw [h j hj]
  rw [evalExcept_def, evalExcept_def, hfun]

/-- A multivariate polynomial `f : MvPolynomial (Fin n) F` is a local permutation polynomial (LPP)
if every univariate specialization `evalExcept f i a` is a permutation polynomial over `F`. -/
def IsLocalPermutation {n : ℕ} {F : Type*} [Field F] (f : MvPolynomial (Fin n) F) : Prop :=
  ∀ (i : Fin n) (a : Fin n → F), (evalExcept f i a).IsPermutation

/-- Definitional unfolding of `IsLocalPermutation`. -/
lemma isLocalPermutation_def {n : ℕ} {F : Type*} [Field F] (f : MvPolynomial (Fin n) F) :
    IsLocalPermutation f = ∀ (i : Fin n) (a : Fin n → F), (evalExcept f i a).IsPermutation :=
  rfl

/-- Characterization of `IsLocalPermutation f` in terms of `Polynomial.IsPermutation`. -/
@[grind =]
lemma isLocalPermutation_iff {n : ℕ} {F : Type*} [Field F] {f : MvPolynomial (Fin n) F} :
    IsLocalPermutation f ↔ ∀ (i : Fin n) (a : Fin n → F), (evalExcept f i a).IsPermutation :=
  Iff.rfl

/-- Bijectivity characterization of `IsLocalPermutation f`. -/
theorem isLocalPermutation_iff_bijective {n : ℕ} {F : Type*} [Field F]
    {f : MvPolynomial (Fin n) F} :
    IsLocalPermutation f ↔
      ∀ (i : Fin n) (a : Fin n → F),
        Function.Bijective (fun x ↦ f.eval (Function.update a i x)) := by
  simp [IsLocalPermutation, Polynomial.isPermutation_iff]

/-- Bivariate specialization of `IsLocalPermutation`: both slice maps `x ↦ f(x, y)` and
`y ↦ f(x, y)` are bijective. -/
theorem isLocalPermutation_finTwo_iff {F : Type*} [Field F] {f : MvPolynomial (Fin 2) F} :
    IsLocalPermutation f ↔
      (∀ y : F, Function.Bijective (fun x ↦ f.eval ![x, y])) ∧
        (∀ x : F, Function.Bijective (fun y ↦ f.eval ![x, y])) := by
  rw [isLocalPermutation_iff_bijective]
  refine ⟨fun h ↦ ⟨fun y ↦ ?_, fun x ↦ ?_⟩, fun ⟨h0, h1⟩ i a ↦ ?_⟩
  · have hupd : (fun x ↦ f.eval (Function.update ![0, y] 0 x)) = fun x ↦ f.eval ![x, y] := by
      ext x
      refine congrArg (fun v ↦ MvPolynomial.eval v f) (funext fun j ↦ ?_)
      fin_cases j <;> simp
    exact hupd ▸ h 0 ![0, y]
  · have hupd : (fun y ↦ f.eval (Function.update ![x, 0] 1 y)) = fun y ↦ f.eval ![x, y] := by
      ext y
      refine congrArg (fun v ↦ MvPolynomial.eval v f) (funext fun j ↦ ?_)
      fin_cases j <;> simp
    exact hupd ▸ h 1 ![x, 0]
  · fin_cases i
    · have hupd : (fun x ↦ f.eval (Function.update a 0 x)) = fun x ↦ f.eval ![x, a 1] := by
        ext x
        refine congrArg (fun v ↦ MvPolynomial.eval v f) (funext fun j ↦ ?_)
        fin_cases j <;> simp
      exact hupd ▸ h0 (a 1)
    · have hupd : (fun y ↦ f.eval (Function.update a 1 y)) = fun y ↦ f.eval ![a 0, y] := by
        ext y
        refine congrArg (fun v ↦ MvPolynomial.eval v f) (funext fun j ↦ ?_)
        fin_cases j <;> simp
      exact hupd ▸ h1 (a 0)

/-- An `m`-tuple of `n`-variate polynomials `fs` over a finite field `F` forms an orthogonal system
if every fiber `∀ k, (fs k).eval x = y k` has cardinality `|F| ^ (n - m)`. -/
def IsOrthogonalSystem {m n : ℕ} {F : Type*} [Field F] [Fintype F]
    (fs : Fin m → MvPolynomial (Fin n) F) : Prop :=
  ∀ y : Fin m → F, Nat.card {x : Fin n → F // ∀ k, (fs k).eval x = y k} = Fintype.card F ^ (n - m)

/-- Definitional unfolding of `IsOrthogonalSystem`. -/
lemma isOrthogonalSystem_def {m n : ℕ} {F : Type*} [Field F] [Fintype F]
    (fs : Fin m → MvPolynomial (Fin n) F) :
    IsOrthogonalSystem fs =
      ∀ y : Fin m → F,
        Nat.card {x : Fin n → F // ∀ k, (fs k).eval x = y k} = Fintype.card F ^ (n - m) :=
  rfl

/-- Characterization of `IsOrthogonalSystem fs` by constant fiber cardinality `|F| ^ (n - m)`. -/
@[simp, grind =]
lemma isOrthogonalSystem_iff {m n : ℕ} {F : Type*} [Field F] [Fintype F]
    {fs : Fin m → MvPolynomial (Fin n) F} :
    IsOrthogonalSystem fs ↔
      ∀ y : Fin m → F,
        Nat.card {x : Fin n → F // ∀ k, (fs k).eval x = y k} = Fintype.card F ^ (n - m) :=
  Iff.rfl

/-- Two bivariate polynomials `f₁, f₂ : MvPolynomial (Fin 2) F` form an orthogonal pair (or are
companions of each other) if for all `(a, b) ∈ F × F`, the system `f₁(x, y) = a, f₂(x, y) = b`
has a unique solution in `F × F`. -/
def IsOrthogonalPair {F : Type*} [Field F] (f₁ f₂ : MvPolynomial (Fin 2) F) : Prop :=
  ∀ a b : F, ∃! p : F × F, f₁.eval ![p.1, p.2] = a ∧ f₂.eval ![p.1, p.2] = b

/-- Definitional unfolding of `IsOrthogonalPair`. -/
lemma isOrthogonalPair_def {F : Type*} [Field F] (f₁ f₂ : MvPolynomial (Fin 2) F) :
    IsOrthogonalPair f₁ f₂ =
      ∀ a b : F, ∃! p : F × F, f₁.eval ![p.1, p.2] = a ∧ f₂.eval ![p.1, p.2] = b :=
  rfl

/-- Characterization of `IsOrthogonalPair f₁ f₂` by unique solvability for every `(a, b)`. -/
@[simp, grind =]
lemma isOrthogonalPair_iff {F : Type*} [Field F] {f₁ f₂ : MvPolynomial (Fin 2) F} :
    IsOrthogonalPair f₁ f₂ ↔
      ∀ a b : F, ∃! p : F × F, f₁.eval ![p.1, p.2] = a ∧ f₂.eval ![p.1, p.2] = b :=
  Iff.rfl

/-- `IsOrthogonalPair f₁ f₂` is equivalent to bijectivity of the joint evaluation map
`p ↦ (f₁.eval ![p.1, p.2], f₂.eval ![p.1, p.2])`. -/
theorem isOrthogonalPair_iff_bijective {F : Type*} [Field F] {f₁ f₂ : MvPolynomial (Fin 2) F} :
    IsOrthogonalPair f₁ f₂ ↔
      Function.Bijective (fun p : F × F ↦ (f₁.eval ![p.1, p.2], f₂.eval ![p.1, p.2])) := by
  rw [Function.bijective_iff_existsUnique, isOrthogonalPair_iff]
  refine ⟨fun h q ↦ ?_, fun h a b ↦ ?_⟩
  · simpa [Prod.ext_iff] using h q.1 q.2
  · simpa [Prod.ext_iff] using h (a, b)

/-- Over a finite field `F`, `IsOrthogonalPair f₁ f₂` is equivalent to injectivity of the joint
evaluation map. -/
theorem isOrthogonalPair_iff_injective {F : Type*} [Field F] [Finite F]
    {f₁ f₂ : MvPolynomial (Fin 2) F} :
    IsOrthogonalPair f₁ f₂ ↔
      Function.Injective (fun p : F × F ↦ (f₁.eval ![p.1, p.2], f₂.eval ![p.1, p.2])) :=
  isOrthogonalPair_iff_bijective.trans Finite.injective_iff_bijective.symm

/-- Over a finite field `F`, `IsOrthogonalPair f₁ f₂` is equivalent to surjectivity of the joint
evaluation map. -/
theorem isOrthogonalPair_iff_surjective {F : Type*} [Field F] [Finite F]
    {f₁ f₂ : MvPolynomial (Fin 2) F} :
    IsOrthogonalPair f₁ f₂ ↔
      Function.Surjective (fun p : F × F ↦ (f₁.eval ![p.1, p.2], f₂.eval ![p.1, p.2])) :=
  isOrthogonalPair_iff_bijective.trans Finite.surjective_iff_bijective.symm

/-- `IsOrthogonalPair` is symmetric in `f₁` and `f₂`. -/
theorem IsOrthogonalPair.symm {F : Type*} [Field F] {f₁ f₂ : MvPolynomial (Fin 2) F}
    (h : IsOrthogonalPair f₁ f₂) : IsOrthogonalPair f₂ f₁ := by
  rw [isOrthogonalPair_iff]
  intro b a
  obtain ⟨p, ⟨h1, h2⟩, huniq⟩ := h a b
  exact ⟨p, ⟨h2, h1⟩, fun q ⟨hq2, hq1⟩ ↦ huniq q ⟨hq1, hq2⟩⟩

/-- Symmetry equivalence for `IsOrthogonalPair`. -/
theorem isOrthogonalPair_comm {F : Type*} [Field F] {f₁ f₂ : MvPolynomial (Fin 2) F} :
    IsOrthogonalPair f₁ f₂ ↔ IsOrthogonalPair f₂ f₁ :=
  ⟨IsOrthogonalPair.symm, IsOrthogonalPair.symm⟩

/-- A pair `(f₁, f₂)` of bivariate polynomials over a finite field `F` is an orthogonal pair if and
only if `![f₁, f₂]` is an orthogonal system. -/
theorem isOrthogonalPair_iff_isOrthogonalSystem {F : Type*} [Field F] [Fintype F]
    {f₁ f₂ : MvPolynomial (Fin 2) F} :
    IsOrthogonalPair f₁ f₂ ↔ IsOrthogonalSystem ![f₁, f₂] := by
  classical
  have fiberEquiv (y : Fin 2 → F) :
      {x : Fin 2 → F // ∀ k, (![f₁, f₂] k).eval x = y k} ≃
        {p : F × F // f₁.eval ![p.1, p.2] = y 0 ∧ f₂.eval ![p.1, p.2] = y 1} :=
    { toFun := fun x ↦ ⟨(x.1 0, x.1 1), by
        have hv : ![x.1 0, x.1 1] = x.1 := by ext j; fin_cases j <;> rfl
        rw [hv]
        exact ⟨x.2 0, x.2 1⟩⟩
      invFun := fun p ↦ ⟨![p.1.1, p.1.2], fun k ↦ by
        fin_cases k
        · exact p.2.1
        · exact p.2.2⟩
      left_inv := fun x ↦ Subtype.ext (by ext j; fin_cases j <;> rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  refine ⟨fun h y ↦ ?_, fun h a b ↦ ?_⟩
  · obtain ⟨p₀, hp₀, huniq⟩ := h (y 0) (y 1)
    have huniq_type :
        Unique {p : F × F // f₁.eval ![p.1, p.2] = y 0 ∧ f₂.eval ![p.1, p.2] = y 1} :=
      { default := ⟨p₀, hp₀⟩
        uniq := fun p ↦ Subtype.ext (huniq p.1 p.2) }
    rw [Nat.card_congr (fiberEquiv y), Nat.card_unique]
    simp
  · have hcard : Nat.card {p : F × F // f₁.eval ![p.1, p.2] = a ∧ f₂.eval ![p.1, p.2] = b} = 1 := by
      have hy := h ![a, b]
      rw [Nat.card_congr (fiberEquiv ![a, b])] at hy
      simpa using hy
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff] at hcard
    obtain ⟨p₀, hp₀⟩ := hcard
    exact ⟨p₀.1, p₀.2, fun p hp ↦ congrArg Subtype.val (hp₀ ⟨p, hp⟩)⟩

/-- Reduced bivariate local permutation polynomials over a finite field `F`: polynomials in
`MvPolynomial (Fin 2) F` in `TauCeti.reducedMvPolySubmodule F 2` (partial degree strictly below
`Fintype.card F` in each variable) that satisfy `IsLocalPermutation`. -/
def ReducedBivariateLPP (F : Type*) [Field F] [Fintype F] : Type _ :=
  {f : MvPolynomial (Fin 2) F //
    f ∈ TauCeti.reducedMvPolySubmodule F 2 ∧ IsLocalPermutation f}

/-- Extensionality for `ReducedBivariateLPP`. -/
@[ext]
theorem ReducedBivariateLPP.ext {F : Type*} [Field F] [Fintype F]
    {f g : ReducedBivariateLPP F} (h : f.1 = g.1) : f = g :=
  Subtype.ext h

/-- Every reduced bivariate LPP has partial degree strictly below `Fintype.card F` in each
variable. -/
theorem reducedBivariateLPP_degreeOf_lt {F : Type*} [Field F] [Fintype F]
    (f : ReducedBivariateLPP F) (i : Fin 2) :
    f.1.degreeOf i < Fintype.card F :=
  (TauCeti.mem_reducedMvPolySubmodule_iff_degreeOf_lt.mp f.2.1) i

/-- `Fintype` instance on `ReducedBivariateLPP F` via injection into `(Fin 2 → F) → F` using
`TauCeti.reducedMvPolyEvalEquiv F 2`. -/
noncomputable instance instFintypeReducedBivariateLPP (F : Type*) [Field F] [Fintype F] :
    Fintype (ReducedBivariateLPP F) := by
  classical
  let g : ReducedBivariateLPP F → ((Fin 2 → F) → F) :=
    fun f ↦ TauCeti.reducedMvPolyEvalEquiv F 2 ⟨f.1, f.2.1⟩
  refine Fintype.ofInjective g fun f₁ f₂ h ↦ ?_
  have hsub : (⟨f₁.1, f₁.2.1⟩ : TauCeti.reducedMvPolySubmodule F 2) = ⟨f₂.1, f₂.2.1⟩ :=
    (TauCeti.reducedMvPolyEvalEquiv F 2).injective h
  exact ReducedBivariateLPP.ext
    (congrArg (fun x : TauCeti.reducedMvPolySubmodule F 2 ↦ (x : MvPolynomial (Fin 2) F)) hsub)

/-- Canonical bijection between reduced bivariate local permutation polynomials over `F` and
bundled Latin squares on `F`, sending `f` to `(x, y) ↦ f.1.eval ![x, y]`. -/
noncomputable def reducedBivariateLPPEquivLatinSquare (F : Type*) [Field F] [Fintype F] :
    ReducedBivariateLPP F ≃ LatinSquare F where
  toFun f :=
    { toFun := fun x y ↦ f.1.eval ![x, y]
      row_bijective := (isLocalPermutation_finTwo_iff.mp f.2.2).2
      col_bijective := (isLocalPermutation_finTwo_iff.mp f.2.2).1 }
  invFun L :=
    let gFun : (Fin 2 → F) → F := fun v ↦ L (v 0) (v 1)
    let f := (TauCeti.reducedMvPolyEvalEquiv F 2).symm gFun
    ⟨f.1, f.2, isLocalPermutation_finTwo_iff.mpr
      ⟨fun y ↦ by
          have heq : (fun x ↦ f.1.eval ![x, y]) = fun x ↦ L x y := by
            ext x; exact TauCeti.eval_reducedMvPolyEvalEquiv_symm F 2 gFun ![x, y]
          exact heq ▸ L.col_bijective y,
        fun x ↦ by
          have heq : (fun y ↦ f.1.eval ![x, y]) = fun y ↦ L x y := by
            ext y; exact TauCeti.eval_reducedMvPolyEvalEquiv_symm F 2 gFun ![x, y]
          exact heq ▸ L.row_bijective x⟩⟩
  left_inv f := by
    refine ReducedBivariateLPP.ext ?_
    have hfun : (fun v : Fin 2 → F ↦ f.1.eval ![v 0, v 1]) =
        TauCeti.reducedMvPolyEvalEquiv F 2 ⟨f.1, f.2.1⟩ := by
      ext v
      have hv : ![v 0, v 1] = v := by ext j; fin_cases j <;> rfl
      rw [TauCeti.reducedMvPolyEvalEquiv_apply, hv]
    exact congrArg (fun x : TauCeti.reducedMvPolySubmodule F 2 ↦ (x : MvPolynomial (Fin 2) F))
      ((congrArg (TauCeti.reducedMvPolyEvalEquiv F 2).symm hfun).trans
        ((TauCeti.reducedMvPolyEvalEquiv F 2).symm_apply_apply ⟨f.1, f.2.1⟩))
  right_inv L := by
    ext x y
    exact TauCeti.eval_reducedMvPolyEvalEquiv_symm F 2 (fun v ↦ L (v 0) (v 1)) ![x, y]

/-- Evaluating `reducedBivariateLPPEquivLatinSquare F f` at `(x, y)` returns `f.1.eval ![x, y]`. -/
@[simp, grind =]
lemma reducedBivariateLPPEquivLatinSquare_apply {F : Type*} [Field F] [Fintype F]
    (f : ReducedBivariateLPP F) (x y : F) :
    reducedBivariateLPPEquivLatinSquare F f x y = f.1.eval ![x, y] :=
  rfl

/-- Evaluating the inverse `(reducedBivariateLPPEquivLatinSquare F).symm L` at `![x, y]` returns
`L x y`. -/
@[simp]
lemma eval_reducedBivariateLPPEquivLatinSquare_symm {F : Type*} [Field F] [Fintype F]
    (L : LatinSquare F) (x y : F) :
    ((reducedBivariateLPPEquivLatinSquare F).symm L).1.eval ![x, y] = L x y :=
  TauCeti.eval_reducedMvPolyEvalEquiv_symm F 2 (fun v ↦ L (v 0) (v 1)) ![x, y]

/-- Orthogonality of reduced bivariate LPPs coincides with orthogonality of their associated
Latin squares. -/
theorem isOrthogonalPair_iff_latinSquare_orthogonal {F : Type*} [Field F] [Fintype F]
    (f₁ f₂ : ReducedBivariateLPP F) :
    IsOrthogonalPair f₁.1 f₂.1 ↔
      (reducedBivariateLPPEquivLatinSquare F f₁).Orthogonal
        (reducedBivariateLPPEquivLatinSquare F f₂) := by
  rw [isOrthogonalPair_iff_bijective, LatinSquare.orthogonal_iff]
  rfl

end LocalPermutationAndOrthogonality

/-! ### Section 3: Permutation polynomial tuples -/

section PPTuples

/-- A `|F|`-tuple `β : Fin (Fintype.card F) → Equiv.Perm F` is a permutation polynomial tuple if
for all `i ≠ j`, the permutation `β i * (β j)⁻¹` has no fixed points in `F`. -/
def IsPPTuple {F : Type*} [Fintype F] (β : Fin (Fintype.card F) → Equiv.Perm F) : Prop :=
  ∀ i j, i ≠ j → ∀ x : F, (β i * (β j)⁻¹) x ≠ x

/-- Definitional unfolding of `IsPPTuple`. -/
lemma isPPTuple_def {F : Type*} [Fintype F] (β : Fin (Fintype.card F) → Equiv.Perm F) :
    IsPPTuple β = ∀ i j, i ≠ j → ∀ x : F, (β i * (β j)⁻¹) x ≠ x :=
  rfl

/-- Characterization of `IsPPTuple β` by fixed-point-freeness of `β i * (β j)⁻¹` (`i ≠ j`). -/
@[grind =]
lemma isPPTuple_iff {F : Type*} [Fintype F] {β : Fin (Fintype.card F) → Equiv.Perm F} :
    IsPPTuple β ↔ ∀ i j, i ≠ j → ∀ x : F, (β i * (β j)⁻¹) x ≠ x :=
  Iff.rfl

/-- A `|F|`-tuple `β` is a permutation polynomial tuple if and only if for all `i ≠ j` and
`x : F`, `β i x ≠ β j x`. -/
theorem isPPTuple_iff_ne {F : Type*} [Fintype F] {β : Fin (Fintype.card F) → Equiv.Perm F} :
    IsPPTuple β ↔ ∀ i j, i ≠ j → ∀ x : F, β i x ≠ β j x := by
  refine ⟨fun h i j hij x heq ↦ ?_, fun h i j hij x heq ↦ ?_⟩
  · refine h i j hij (β j x) ?_
    simpa [Equiv.Perm.mul_apply] using heq
  · refine h i j hij ((β j)⁻¹ x) ?_
    simpa [Equiv.Perm.mul_apply] using heq

/-- Equivalent formulation of `IsPPTuple β` using left-quotient permutations `(β i)⁻¹ * β j`. -/
theorem isPPTuple_iff_inv_mul_no_fp {F : Type*} [Fintype F]
    {β : Fin (Fintype.card F) → Equiv.Perm F} :
    IsPPTuple β ↔ ∀ i j, i ≠ j → ∀ x : F, ((β i)⁻¹ * β j) x ≠ x := by
  rw [isPPTuple_iff_ne]
  refine ⟨fun h i j hij x heq ↦ ?_, fun h i j hij x heq ↦ ?_⟩
  · have h1 := congrArg (β i) heq
    rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, (β i).apply_symm_apply] at h1
    exact h i j hij x h1.symm
  · have h1 := congrArg (β i).symm heq.symm
    rw [(β i).symm_apply_apply] at h1
    exact h i j hij x h1

/-- Any permutation polynomial tuple is injective as a map `Fin (Fintype.card F) → Equiv.Perm F`.
-/
theorem IsPPTuple.injective {F : Type*} [Fintype F] {β : Fin (Fintype.card F) → Equiv.Perm F}
    (hβ : IsPPTuple β) : Function.Injective β := by
  intro i j hij
  by_contra hne
  rcases isEmpty_or_nonempty F with hEmpty | ⟨⟨x₀⟩⟩
  · have h0 : Fintype.card F = 0 := Fintype.card_eq_zero
    exact Fin.elim0 (h0 ▸ i)
  · exact (isPPTuple_iff_ne.mp hβ) i j hne x₀ (congrArg (fun σ : Equiv.Perm F ↦ σ x₀) hij)

/-- The range of a permutation polynomial tuple `β` is sharply transitive on `F`. -/
theorem IsPPTuple.isSharplyTransitive {F : Type*} [Fintype F]
    {β : Fin (Fintype.card F) → Equiv.Perm F} (hβ : IsPPTuple β) :
    MulAction.IsSharplyTransitive F (Set.range β) := by
  intro x y
  have hinj : Function.Injective (fun i ↦ β i x) := fun i j hij ↦ by
    by_contra hne
    exact (isPPTuple_iff_ne.mp hβ) i j hne x hij
  have hbij : Function.Bijective (fun i ↦ β i x) :=
    (Fintype.bijective_iff_injective_and_card (fun i ↦ β i x)).mpr ⟨hinj, Fintype.card_fin _⟩
  obtain ⟨i, hi⟩ := hbij.surjective y
  refine ⟨β i, ⟨⟨i, rfl⟩, hi⟩, ?_⟩
  rintro σ ⟨⟨j, rfl⟩, hσ⟩
  exact congrArg β (hinj (hσ.trans hi.symm))

/-- Left multiplication by a fixed permutation preserves `IsPPTuple`. -/
theorem IsPPTuple.mul_left {F : Type*} [Fintype F] {β : Fin (Fintype.card F) → Equiv.Perm F}
    (hβ : IsPPTuple β) (σ : Equiv.Perm F) : IsPPTuple (fun i ↦ σ * β i) := by
  rw [isPPTuple_iff_ne] at hβ ⊢
  intro i j hij x heq
  exact hβ i j hij x (σ.injective heq)

/-- Right multiplication by a fixed permutation preserves `IsPPTuple`. -/
theorem IsPPTuple.mul_right {F : Type*} [Fintype F] {β : Fin (Fintype.card F) → Equiv.Perm F}
    (hβ : IsPPTuple β) (σ : Equiv.Perm F) : IsPPTuple (fun i ↦ β i * σ) := by
  rw [isPPTuple_iff_ne] at hβ ⊢
  intro i j hij x heq
  exact hβ i j hij (σ x) heq

/-- Column evaluation bijection `i ↦ β i x` from `Fin (Fintype.card F)` to `F` for a permutation
polynomial tuple `β` and element `x : F`. -/
noncomputable def ppTupleColEquiv {F : Type*} [Fintype F]
    (β : {β : Fin (Fintype.card F) → Equiv.Perm F // IsPPTuple β}) (x : F) :
    Fin (Fintype.card F) ≃ F :=
  have hinj : Function.Injective (fun i ↦ β.1 i x) := fun i j hij ↦ by
    by_contra hne
    exact (isPPTuple_iff_ne.mp β.2) i j hne x hij
  Equiv.ofBijective (fun i ↦ β.1 i x)
    ((Fintype.bijective_iff_injective_and_card (fun i ↦ β.1 i x)).mpr ⟨hinj, Fintype.card_fin _⟩)

/-- Inverse characterization for `ppTupleColEquiv`. -/
lemma ppTupleColEquiv_symm_eq_iff {F : Type*} [Fintype F]
    (β : {β : Fin (Fintype.card F) → Equiv.Perm F // IsPPTuple β}) (x y : F)
    (i : Fin (Fintype.card F)) :
    (ppTupleColEquiv β x).symm y = i ↔ β.1 i x = y := by
  rw [(ppTupleColEquiv β x).symm_apply_eq]
  exact eq_comm

/-- The permutation polynomial tuple `i ↦ (x ↦ L.ldiv x (c i))` associated to a Latin square `L`
and indexing bijection `c : Fin (Fintype.card F) ≃ F`. -/
noncomputable def latinSquareToPPTuple {F : Type*} [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (L : LatinSquare F) :
    {β : Fin (Fintype.card F) → Equiv.Perm F // IsPPTuple β} :=
  ⟨fun i ↦
    { toFun := fun x ↦ L.ldiv x (c i)
      invFun := fun y ↦ L.rdiv (c i) y
      left_inv := fun x ↦ L.rdiv_eq_iff.mpr (L.apply_ldiv x (c i))
      right_inv := fun y ↦ L.ldiv_eq_iff.mpr (L.apply_rdiv (c i) y) },
    isPPTuple_iff_ne.mpr fun i j hij x heq ↦ by
      have hi : L x (L.ldiv x (c i)) = c i := L.apply_ldiv x (c i)
      have hj : L x (L.ldiv x (c j)) = c j := L.apply_ldiv x (c j)
      have hval : L.ldiv x (c i) = L.ldiv x (c j) := heq
      rw [← hval] at hj
      exact hij (c.injective (hi.symm.trans hj))⟩

/-- Pointwise evaluation of `latinSquareToPPTuple c L`. -/
lemma latinSquareToPPTuple_apply {F : Type*} [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (L : LatinSquare F)
    (i : Fin (Fintype.card F)) (x : F) :
    (latinSquareToPPTuple c L).1 i x = L.ldiv x (c i) :=
  rfl

/-- Bijection between reduced bivariate local permutation polynomials over `F` and permutation
polynomial tuples `β : Fin (Fintype.card F) → Equiv.Perm F` satisfying `IsPPTuple β`, relative to
an enumeration `c : Fin (Fintype.card F) ≃ F`. -/
noncomputable def bivariateLPPEquivPPTuple {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) :
    ReducedBivariateLPP F ≃ {β : Fin (Fintype.card F) → Equiv.Perm F // IsPPTuple β} where
  toFun f := latinSquareToPPTuple c (reducedBivariateLPPEquivLatinSquare F f)
  invFun β :=
    let L : LatinSquare F :=
      { toFun := fun x y ↦ c ((ppTupleColEquiv β x).symm y)
        row_bijective := fun x ↦ c.bijective.comp (ppTupleColEquiv β x).symm.bijective
        col_bijective := fun y ↦
          Function.bijective_iff_has_inverse.mpr
            ⟨fun z ↦ (β.1 (c.symm z)).symm y,
              fun x ↦ by
                dsimp only
                rw [c.symm_apply_apply]
                have hcol : β.1 ((ppTupleColEquiv β x).symm y) x = y :=
                  (ppTupleColEquiv_symm_eq_iff β x y _).mp rfl
                exact (β.1 _).symm_apply_eq.mpr hcol.symm,
              fun z ↦ by
                dsimp only
                have hcol : (ppTupleColEquiv β ((β.1 (c.symm z)).symm y)).symm y = c.symm z :=
                  (ppTupleColEquiv_symm_eq_iff β _ y (c.symm z)).mpr
                    ((β.1 (c.symm z)).apply_symm_apply y)
                rw [hcol, c.apply_symm_apply]⟩ }
    (reducedBivariateLPPEquivLatinSquare F).symm L
  left_inv f := by
    apply (reducedBivariateLPPEquivLatinSquare F).injective
    rw [Equiv.apply_symm_apply]
    ext x y
    dsimp only
    let L := reducedBivariateLPPEquivLatinSquare F f
    let β := latinSquareToPPTuple c L
    have hcol : β.1 ((ppTupleColEquiv β x).symm y) x = y :=
      (ppTupleColEquiv_symm_eq_iff β x y _).mp rfl
    change L.ldiv x (c ((ppTupleColEquiv β x).symm y)) = y at hcol
    exact (L.ldiv_eq_iff.mp hcol).symm
  right_inv β := by
    ext i x
    dsimp only
    rw [latinSquareToPPTuple_apply, Equiv.apply_symm_apply, LatinSquare.ldiv_eq_iff]
    dsimp only
    have hsymm : (ppTupleColEquiv β x).symm (β.1 i x) = i :=
      (ppTupleColEquiv_symm_eq_iff β x (β.1 i x) i).mpr rfl
    rw [hsymm]

/-- Evaluation formula for `bivariateLPPEquivPPTuple c f` via `latinSquareToPPTuple`. -/
lemma bivariateLPPEquivPPTuple_apply {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (f : ReducedBivariateLPP F) :
    bivariateLPPEquivPPTuple c f =
      latinSquareToPPTuple c (reducedBivariateLPPEquivLatinSquare F f) :=
  rfl

/-- Defining evaluation identity for `bivariateLPPEquivPPTuple`: `f(x, β_i(x)) = c_i` for all
`i` and `x`. -/
@[simp]
theorem bivariateLPPEquivPPTuple_spec {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (f : ReducedBivariateLPP F)
    (i : Fin (Fintype.card F)) (x : F) :
    f.1.eval ![x, (bivariateLPPEquivPPTuple c f).1 i x] = c i := by
  rw [bivariateLPPEquivPPTuple_apply, latinSquareToPPTuple_apply]
  exact (reducedBivariateLPPEquivLatinSquare F f).apply_ldiv x (c i)

/-- Pointwise characterization of `(bivariateLPPEquivPPTuple c f).1 i x = y` as
`f.1.eval ![x, y] = c i`. -/
theorem bivariateLPPEquivPPTuple_apply_eq_iff {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (f : ReducedBivariateLPP F)
    (i : Fin (Fintype.card F)) (x y : F) :
    (bivariateLPPEquivPPTuple c f).1 i x = y ↔ f.1.eval ![x, y] = c i := by
  refine ⟨fun h ↦ h ▸ bivariateLPPEquivPPTuple_spec c f i x, fun h ↦ ?_⟩
  have hbij := (isLocalPermutation_finTwo_iff.mp f.2.2).2 x
  exact hbij.injective ((bivariateLPPEquivPPTuple_spec c f i x).trans h.symm)

/-- Equivalence characterization of `bivariateLPPEquivPPTuple c f = β`. -/
theorem bivariateLPPEquivPPTuple_eq_iff {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (f : ReducedBivariateLPP F)
    (β : {β : Fin (Fintype.card F) → Equiv.Perm F // IsPPTuple β}) :
    bivariateLPPEquivPPTuple c f = β ↔ ∀ i x, f.1.eval ![x, β.1 i x] = c i := by
  refine ⟨fun h i x ↦ h ▸ bivariateLPPEquivPPTuple_spec c f i x, fun h ↦ ?_⟩
  ext i x
  exact (bivariateLPPEquivPPTuple_apply_eq_iff c f i x (β.1 i x)).mpr (h i x)

/-- Evaluation identity for the inverse `(bivariateLPPEquivPPTuple c).symm β`. -/
@[simp]
theorem bivariateLPPEquivPPTuple_symm_eval {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F)
    (β : {β : Fin (Fintype.card F) → Equiv.Perm F // IsPPTuple β})
    (i : Fin (Fintype.card F)) (x : F) :
    ((bivariateLPPEquivPPTuple c).symm β).1.eval ![x, β.1 i x] = c i := by
  have hspec := bivariateLPPEquivPPTuple_spec c ((bivariateLPPEquivPPTuple c).symm β) i x
  simpa using hspec

end PPTuples

/-! ### Section 4: Equivalence, permutation group polynomials, companions, and counting -/

section EquivalenceAndPGP

/-- Two reduced bivariate LPPs `f` and `g` are equivalent if there exist permutations
`lam, sigma : Equiv.Perm F` such that `lam * β_i * sigma = γ_i` for every index `i`, where `β`
and `γ` are the permutation polynomial tuples of `f` and `g`. -/
def LPPEquiv {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (f g : ReducedBivariateLPP F) : Prop :=
  ∃ lam sigma : Equiv.Perm F,
    ∀ i, lam * (bivariateLPPEquivPPTuple c f).1 i * sigma = (bivariateLPPEquivPPTuple c g).1 i

/-- Definitional unfolding of `LPPEquiv`. -/
lemma lppEquiv_def {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (f g : ReducedBivariateLPP F) :
    LPPEquiv c f g =
      ∃ lam sigma : Equiv.Perm F,
        ∀ i, lam * (bivariateLPPEquivPPTuple c f).1 i * sigma =
          (bivariateLPPEquivPPTuple c g).1 i :=
  rfl

/-- Characterization of `LPPEquiv c f g` by two-sided permutation multiplication. -/
@[grind =]
lemma lppEquiv_iff {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) {f g : ReducedBivariateLPP F} :
    LPPEquiv c f g ↔
      ∃ lam sigma : Equiv.Perm F,
        ∀ i, lam * (bivariateLPPEquivPPTuple c f).1 i * sigma =
          (bivariateLPPEquivPPTuple c g).1 i :=
  Iff.rfl

/-- Reflexivity of `LPPEquiv c`. -/
theorem LPPEquiv.refl {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (f : ReducedBivariateLPP F) : LPPEquiv c f f :=
  ⟨1, 1, fun i ↦ by simp⟩

/-- Symmetry of `LPPEquiv c`. -/
theorem LPPEquiv.symm {F : Type*} [Field F] [Fintype F]
    {c : Fin (Fintype.card F) ≃ F} {f g : ReducedBivariateLPP F} (h : LPPEquiv c f g) :
    LPPEquiv c g f := by
  obtain ⟨lam, sigma, hls⟩ := h
  refine ⟨lam⁻¹, sigma⁻¹, fun i ↦ ?_⟩
  rw [← hls i]
  simp [mul_assoc]

/-- Transitivity of `LPPEquiv c`. -/
theorem LPPEquiv.trans {F : Type*} [Field F] [Fintype F]
    {c : Fin (Fintype.card F) ≃ F} {f g h : ReducedBivariateLPP F}
    (hfg : LPPEquiv c f g) (hgh : LPPEquiv c g h) : LPPEquiv c f h := by
  obtain ⟨lam₁, sigma₁, h₁⟩ := hfg
  obtain ⟨lam₂, sigma₂, h₂⟩ := hgh
  refine ⟨lam₂ * lam₁, sigma₁ * sigma₂, fun i ↦ ?_⟩
  rw [← h₂ i, ← h₁ i]
  simp [mul_assoc]

/-- `LPPEquiv c` is an equivalence relation on `ReducedBivariateLPP F`. -/
theorem equivalence_lppEquiv {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) : Equivalence (LPPEquiv c) :=
  ⟨LPPEquiv.refl c, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- A reduced bivariate LPP `f` is a permutation group polynomial (PGP) if the entries of its
associated permutation polynomial tuple form the underlying set of a subgroup of `Equiv.Perm F`. -/
def IsPermutationGroupPoly {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (f : ReducedBivariateLPP F) : Prop :=
  ∃ H : Subgroup (Equiv.Perm F),
    Set.range (bivariateLPPEquivPPTuple c f).1 = (H : Set (Equiv.Perm F))

/-- Definitional unfolding of `IsPermutationGroupPoly`. -/
lemma isPermutationGroupPoly_def {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (f : ReducedBivariateLPP F) :
    IsPermutationGroupPoly c f =
      ∃ H : Subgroup (Equiv.Perm F),
        Set.range (bivariateLPPEquivPPTuple c f).1 = (H : Set (Equiv.Perm F)) :=
  rfl

/-- Characterization of `IsPermutationGroupPoly c f` as existence of a subgroup `H` equal to the
range of the permutation polynomial tuple of `f`. -/
@[grind =]
lemma isPermutationGroupPoly_iff {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) {f : ReducedBivariateLPP F} :
    IsPermutationGroupPoly c f ↔
      ∃ H : Subgroup (Equiv.Perm F),
        Set.range (bivariateLPPEquivPPTuple c f).1 = (H : Set (Equiv.Perm F)) :=
  Iff.rfl

/-- The subgroup of `Equiv.Perm F` generated by the permutation polynomial tuple of `f`. When
`IsPermutationGroupPoly c f` holds, its underlying set equals the range of the tuple. -/
noncomputable def associatedSubgroup {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (f : ReducedBivariateLPP F) : Subgroup (Equiv.Perm F) :=
  Subgroup.closure (Set.range (bivariateLPPEquivPPTuple c f).1)

/-- Definitional unfolding of `associatedSubgroup`. -/
lemma associatedSubgroup_def {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (f : ReducedBivariateLPP F) :
    associatedSubgroup c f = Subgroup.closure (Set.range (bivariateLPPEquivPPTuple c f).1) :=
  rfl

/-- For a permutation group polynomial `f`, the carrier set of `associatedSubgroup c f` equals the
range of the permutation polynomial tuple of `f`. -/
theorem coe_associatedSubgroup_eq_range {F : Type*} [Field F] [Fintype F]
    {c : Fin (Fintype.card F) ≃ F} {f : ReducedBivariateLPP F}
    (hf : IsPermutationGroupPoly c f) :
    (associatedSubgroup c f : Set (Equiv.Perm F)) =
      Set.range (bivariateLPPEquivPPTuple c f).1 := by
  obtain ⟨H, hH⟩ := hf
  rw [associatedSubgroup_def, hH, Subgroup.closure_eq]

/-- Membership characterization for `associatedSubgroup c f` when `f` is a permutation group
polynomial. -/
@[simp]
theorem mem_associatedSubgroup_iff {F : Type*} [Field F] [Fintype F]
    {c : Fin (Fintype.card F) ≃ F} {f : ReducedBivariateLPP F}
    (hf : IsPermutationGroupPoly c f) {g : Equiv.Perm F} :
    g ∈ associatedSubgroup c f ↔ g ∈ Set.range (bivariateLPPEquivPPTuple c f).1 := by
  rw [← SetLike.mem_coe, coe_associatedSubgroup_eq_range hf]

/-- For a permutation group polynomial `f`, the subgroup `associatedSubgroup c f` is sharply
transitive on `F`. -/
theorem associatedSubgroup_isSharplyTransitive {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) {f : ReducedBivariateLPP F}
    (hf : IsPermutationGroupPoly c f) :
    MulAction.IsSharplyTransitive F (associatedSubgroup c f : Set (Equiv.Perm F)) := by
  rw [coe_associatedSubgroup_eq_range hf]
  exact (bivariateLPPEquivPPTuple c f).2.isSharplyTransitive

/-- For a permutation group polynomial `f`, the action of `associatedSubgroup c f` on `F` is
simply transitive. -/
theorem associatedSubgroup_isSimplyTransitive {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) {f : ReducedBivariateLPP F}
    (hf : IsPermutationGroupPoly c f) :
    MulAction.IsSimplyTransitive (associatedSubgroup c f) F :=
  MulAction.isSharplyTransitive_coe_subgroup_iff.mp (associatedSubgroup_isSharplyTransitive c hf)

/-- The associated subgroup of a permutation group polynomial has `Nat.card` equal to
`Fintype.card F`. -/
theorem natCard_associatedSubgroup {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) {f : ReducedBivariateLPP F}
    (hf : IsPermutationGroupPoly c f) :
    Nat.card (associatedSubgroup c f) = Fintype.card F := by
  have hsharp := associatedSubgroup_isSharplyTransitive c hf
  have hnonempty : Nonempty F := ⟨0⟩
  simpa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using hsharp.natCard_eq

/-- The associated subgroup of a permutation group polynomial has `Fintype.card` equal to
`Fintype.card F`. -/
theorem card_associatedSubgroup {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) {f : ReducedBivariateLPP F}
    (hf : IsPermutationGroupPoly c f) [Fintype (associatedSubgroup c f)] :
    Fintype.card (associatedSubgroup c f) = Fintype.card F := by
  simpa only [← Nat.card_eq_fintype_card] using natCard_associatedSubgroup c hf

/-- Every non-identity element of `associatedSubgroup c f` for a permutation group polynomial `f`
acts fixed-point-freely on `F`. -/
theorem associatedSubgroup_fixedPointFree {F : Type*} [Field F] [Fintype F]
    {c : Fin (Fintype.card F) ≃ F} {f : ReducedBivariateLPP F}
    (hf : IsPermutationGroupPoly c f) :
    ∀ g ∈ associatedSubgroup c f, g ≠ 1 → ∀ x : F, g x ≠ x := by
  intro g hg hg1 x
  have hsharp := associatedSubgroup_isSharplyTransitive c hf
  exact hsharp.smul_ne_self_of_one_mem (associatedSubgroup c f).one_mem hg hg1 x

/-- Two permutation group polynomials have the same form if their associated subgroups in
`Equiv.Perm F` are isomorphic. -/
def SameForm {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (f g : ReducedBivariateLPP F) : Prop :=
  Nonempty (associatedSubgroup c f ≃* associatedSubgroup c g)

/-- Definitional unfolding of `SameForm`. -/
lemma sameForm_def {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (f g : ReducedBivariateLPP F) :
    SameForm c f g = Nonempty (associatedSubgroup c f ≃* associatedSubgroup c g) :=
  rfl

/-- Characterization of `SameForm c f g` as nonemptiness of a group isomorphism between the
associated subgroups. -/
@[simp, grind =]
lemma sameForm_iff {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) {f g : ReducedBivariateLPP F} :
    SameForm c f g ↔ Nonempty (associatedSubgroup c f ≃* associatedSubgroup c g) :=
  Iff.rfl

/-- Reflexivity of `SameForm c`. -/
theorem SameForm.refl {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (f : ReducedBivariateLPP F) : SameForm c f f :=
  ⟨MulEquiv.refl _⟩

/-- Symmetry of `SameForm c`. -/
theorem SameForm.symm {F : Type*} [Field F] [Fintype F]
    {c : Fin (Fintype.card F) ≃ F} {f g : ReducedBivariateLPP F} (h : SameForm c f g) :
    SameForm c g f :=
  h.map MulEquiv.symm

/-- Transitivity of `SameForm c`. -/
theorem SameForm.trans {F : Type*} [Field F] [Fintype F]
    {c : Fin (Fintype.card F) ≃ F} {f g h : ReducedBivariateLPP F}
    (hfg : SameForm c f g) (hgh : SameForm c g h) : SameForm c f h :=
  Nonempty.map2 MulEquiv.trans hfg hgh

/-- `SameForm c` is an equivalence relation on `ReducedBivariateLPP F`. -/
theorem equivalence_sameForm {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) : Equivalence (SameForm c) :=
  ⟨SameForm.refl c, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Two univariate polynomials `h₁, h₂ : F[X]` intersect simply if both are permutation polynomials
and their graphs intersect in a unique point, i.e., `∃! x : F, h₁.eval x = h₂.eval x`. -/
def SimpleIntersectUni {F : Type*} [Field F] (h₁ h₂ : F[X]) : Prop :=
  h₁.IsPermutation ∧ h₂.IsPermutation ∧ ∃! x : F, h₁.eval x = h₂.eval x

/-- Definitional unfolding of `SimpleIntersectUni`. -/
lemma simpleIntersectUni_def {F : Type*} [Field F] (h₁ h₂ : F[X]) :
    SimpleIntersectUni h₁ h₂ =
      (h₁.IsPermutation ∧ h₂.IsPermutation ∧ ∃! x : F, h₁.eval x = h₂.eval x) :=
  rfl

/-- Characterization of `SimpleIntersectUni h₁ h₂`. -/
@[grind =]
lemma simpleIntersectUni_iff {F : Type*} [Field F] {h₁ h₂ : F[X]} :
    SimpleIntersectUni h₁ h₂ ↔
      h₁.IsPermutation ∧ h₂.IsPermutation ∧ ∃! x : F, h₁.eval x = h₂.eval x :=
  Iff.rfl

/-- A univariate polynomial `h : F[X]` intersects a bivariate LPP `f` simply if `h` is a
permutation polynomial and `h` coincides at a unique point of `F` with every permutation
`β_i` in the permutation polynomial tuple of `f`. -/
def SimpleIntersectLPP {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (h : F[X]) (f : ReducedBivariateLPP F) : Prop :=
  h.IsPermutation ∧ ∀ i, ∃! x : F, h.eval x = (bivariateLPPEquivPPTuple c f).1 i x

/-- Definitional unfolding of `SimpleIntersectLPP`. -/
lemma simpleIntersectLPP_def {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (h : F[X]) (f : ReducedBivariateLPP F) :
    SimpleIntersectLPP c h f =
      (h.IsPermutation ∧ ∀ i, ∃! x : F, h.eval x = (bivariateLPPEquivPPTuple c f).1 i x) :=
  rfl

/-- Characterization of `SimpleIntersectLPP c h f`. -/
@[grind =]
lemma simpleIntersectLPP_iff {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) {h : F[X]} {f : ReducedBivariateLPP F} :
    SimpleIntersectLPP c h f ↔
      h.IsPermutation ∧ ∀ i, ∃! x : F, h.eval x = (bivariateLPPEquivPPTuple c f).1 i x :=
  Iff.rfl

/-- The reduced bivariate LPP associated to the tuple `(h ∘ β_0, ..., h ∘ β_{q-1})` for a
univariate permutation polynomial `h`. -/
noncomputable def companionPoly {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (h : F[X]) (f : ReducedBivariateLPP F)
    (hh : h.IsPermutation) : ReducedBivariateLPP F :=
  (bivariateLPPEquivPPTuple c).symm
    ⟨fun i ↦ hh.toEquiv * (bivariateLPPEquivPPTuple c f).1 i,
      (bivariateLPPEquivPPTuple c f).2.mul_left hh.toEquiv⟩

/-- Definitional unfolding of `companionPoly`. -/
lemma companionPoly_def {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (h : F[X]) (f : ReducedBivariateLPP F)
    (hh : h.IsPermutation) :
    companionPoly c h f hh =
      (bivariateLPPEquivPPTuple c).symm
        ⟨fun i ↦ hh.toEquiv * (bivariateLPPEquivPPTuple c f).1 i,
          (bivariateLPPEquivPPTuple c f).2.mul_left hh.toEquiv⟩ :=
  rfl

/-- The permutation polynomial tuple of `companionPoly c h f hh` is `fun i ↦ hh.toEquiv * β_i`. -/
@[simp]
lemma bivariateLPPEquivPPTuple_companionPoly {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (h : F[X]) (f : ReducedBivariateLPP F)
    (hh : h.IsPermutation) :
    (bivariateLPPEquivPPTuple c (companionPoly c h f hh)).1 =
      fun i ↦ hh.toEquiv * (bivariateLPPEquivPPTuple c f).1 i := by
  rw [companionPoly_def]
  simp

/-- Companion criterion for permutation group polynomials: if `f` is a permutation group
polynomial and a univariate permutation polynomial `h` intersects `f` simply, then
`companionPoly c h f hh.1` is an orthogonal companion of `f`. -/
theorem companion_of_simpleIntersectLPP {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) {f : ReducedBivariateLPP F} {h : F[X]}
    (hf : IsPermutationGroupPoly c f) (hh : SimpleIntersectLPP c h f) :
    IsOrthogonalPair f.1 (companionPoly c h f hh.1).1 := by
  rw [isOrthogonalPair_iff]
  intro a b
  let j : Fin (Fintype.card F) := c.symm a
  let i : Fin (Fintype.card F) := c.symm b
  let β := (bivariateLPPEquivPPTuple c f).1
  have hmem_j : β j ∈ associatedSubgroup c f := (mem_associatedSubgroup_iff hf).mpr ⟨j, rfl⟩
  have hmem_i : β i ∈ associatedSubgroup c f := (mem_associatedSubgroup_iff hf).mpr ⟨i, rfl⟩
  have hmem_prod : β j * (β i)⁻¹ ∈ associatedSubgroup c f :=
    (associatedSubgroup c f).mul_mem hmem_j ((associatedSubgroup c f).inv_mem hmem_i)
  obtain ⟨k, hk⟩ := (mem_associatedSubgroup_iff hf).mp hmem_prod
  obtain ⟨u, hu, huniq⟩ := hh.2 k
  refine ⟨((β i).symm u, β j ((β i).symm u)), ⟨?_, ?_⟩, ?_⟩
  · rw [← c.apply_symm_apply a]
    exact bivariateLPPEquivPPTuple_spec c f j ((β i).symm u)
  · have hy : β j ((β i).symm u) = (bivariateLPPEquivPPTuple c (companionPoly c h f hh.1)).1 i
        ((β i).symm u) := by
      have hk_u : β k u = (β j * (β i)⁻¹) u := congrArg (fun σ : Equiv.Perm F ↦ σ u) hk
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] at hk_u
      calc
        β j ((β i).symm u) = β k u := hk_u.symm
        _ = h.eval u := hu.symm
        _ = hh.1.toEquiv u := rfl
        _ = hh.1.toEquiv (β i ((β i).symm u)) := by rw [(β i).apply_symm_apply u]
        _ = (bivariateLPPEquivPPTuple c (companionPoly c h f hh.1)).1 i ((β i).symm u) := by
          simp [Equiv.Perm.mul_apply, β]
    rw [hy, ← c.apply_symm_apply b]
    exact bivariateLPPEquivPPTuple_spec c (companionPoly c h f hh.1) i ((β i).symm u)
  · rintro ⟨x', y'⟩ ⟨hx'1, hx'2⟩
    have hy'1 : β j x' = y' :=
      (bivariateLPPEquivPPTuple_apply_eq_iff c f j x' y').mpr
        (hx'1.trans (c.apply_symm_apply a).symm)
    have hy'2 : (bivariateLPPEquivPPTuple c (companionPoly c h f hh.1)).1 i x' = y' :=
      (bivariateLPPEquivPPTuple_apply_eq_iff c (companionPoly c h f hh.1) i x' y').mpr
        (hx'2.trans (c.apply_symm_apply b).symm)
    have hu' : h.eval (β i x') = β k (β i x') := by
      have hcomp : hh.1.toEquiv (β i x') = β j x' := by
        calc
          hh.1.toEquiv (β i x')
              = (bivariateLPPEquivPPTuple c (companionPoly c h f hh.1)).1 i x' := by
                simp [Equiv.Perm.mul_apply, β]
          _ = y' := hy'2
          _ = β j x' := hy'1.symm
      have hk_u' : β k (β i x') = (β j * (β i)⁻¹) (β i x') :=
        congrArg (fun σ : Equiv.Perm F ↦ σ (β i x')) hk
      rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, (β i).symm_apply_apply] at hk_u'
      exact hcomp.trans hk_u'.symm
    have hbi : β i x' = u := huniq (β i x') hu'
    have hx' : x' = (β i).symm u := (β i).eq_symm_apply.mpr hbi
    exact Prod.ext hx' (hx' ▸ hy'1.symm)

/-- Equivalent permutation group polynomials have conjugate associated subgroups in `Equiv.Perm F`.
-/
theorem exists_conj_associatedSubgroup_of_lppEquiv {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) {f g : ReducedBivariateLPP F}
    (hf : IsPermutationGroupPoly c f) (hg : IsPermutationGroupPoly c g)
    (heq : LPPEquiv c f g) :
    ∃ lam : Equiv.Perm F,
      associatedSubgroup c g =
        Subgroup.map (MulAut.conj lam).toMonoidHom (associatedSubgroup c f) := by
  obtain ⟨lam, sigma, hls⟩ := heq
  obtain ⟨i₀, hi₀⟩ := (mem_associatedSubgroup_iff hg).mp (associatedSubgroup c g).one_mem
  have hsigma : sigma = ((bivariateLPPEquivPPTuple c f).1 i₀)⁻¹ * lam⁻¹ :=
    (eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using (hls i₀).trans hi₀)).trans
      (mul_inv_rev lam ((bivariateLPPEquivPPTuple c f).1 i₀))
  refine ⟨lam, SetLike.ext fun x ↦ ?_⟩
  rw [mem_associatedSubgroup_iff hg, Subgroup.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    refine ⟨(bivariateLPPEquivPPTuple c f).1 i * ((bivariateLPPEquivPPTuple c f).1 i₀)⁻¹, ?_, ?_⟩
    · exact (associatedSubgroup c f).mul_mem
        ((mem_associatedSubgroup_iff hf).mpr ⟨i, rfl⟩)
        ((associatedSubgroup c f).inv_mem ((mem_associatedSubgroup_iff hf).mpr ⟨i₀, rfl⟩))
    · change lam * ((bivariateLPPEquivPPTuple c f).1 i *
          ((bivariateLPPEquivPPTuple c f).1 i₀)⁻¹) * lam⁻¹ = x
      rw [← hi, ← hls i, hsigma]
      simp [mul_assoc]
  · rintro ⟨y, hy, rfl⟩
    have hyb : y * (bivariateLPPEquivPPTuple c f).1 i₀ ∈ associatedSubgroup c f :=
      (associatedSubgroup c f).mul_mem hy ((mem_associatedSubgroup_iff hf).mpr ⟨i₀, rfl⟩)
    obtain ⟨i, hi⟩ := (mem_associatedSubgroup_iff hf).mp hyb
    refine ⟨i, ?_⟩
    change (bivariateLPPEquivPPTuple c g).1 i = lam * y * lam⁻¹
    rw [← hls i, hsigma]
    have hy_eq : (bivariateLPPEquivPPTuple c f).1 i *
        ((bivariateLPPEquivPPTuple c f).1 i₀)⁻¹ = y := by
      rw [hi, mul_inv_cancel_right]
    calc
      lam * (bivariateLPPEquivPPTuple c f).1 i *
            (((bivariateLPPEquivPPTuple c f).1 i₀)⁻¹ * lam⁻¹)
          = lam * ((bivariateLPPEquivPPTuple c f).1 i *
              ((bivariateLPPEquivPPTuple c f).1 i₀)⁻¹) * lam⁻¹ := by
            simp [mul_assoc]
      _ = lam * y * lam⁻¹ := by rw [hy_eq]

/-- Equivalent permutation group polynomials have the same form (isomorphic associated subgroups).
-/
theorem sameForm_of_lppEquiv {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) {f g : ReducedBivariateLPP F}
    (hf : IsPermutationGroupPoly c f) (hg : IsPermutationGroupPoly c g)
    (heq : LPPEquiv c f g) : SameForm c f g := by
  obtain ⟨lam, hconj⟩ := exists_conj_associatedSubgroup_of_lppEquiv c hf hg heq
  refine ⟨((associatedSubgroup c f).equivMapOfInjective (MulAut.conj lam).toMonoidHom
    (MulAut.conj lam).injective).trans (MulEquiv.subgroupCongr hconj.symm)⟩

/-- If the range of a permutation polynomial tuple `β` equals the carrier of a subgroup `H`, then
the corresponding reduced bivariate LPP is a permutation group polynomial with associated subgroup
equal to `H`. -/
theorem isPermutationGroupPoly_symm_of_eq {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F)
    (β : {β : Fin (Fintype.card F) → Equiv.Perm F // IsPPTuple β})
    {H : Subgroup (Equiv.Perm F)} (hH : Set.range β.1 = (H : Set (Equiv.Perm F))) :
    IsPermutationGroupPoly c ((bivariateLPPEquivPPTuple c).symm β) ∧
      associatedSubgroup c ((bivariateLPPEquivPPTuple c).symm β) = H := by
  have hpg : IsPermutationGroupPoly c ((bivariateLPPEquivPPTuple c).symm β) :=
    ⟨H, by simpa using hH⟩
  refine ⟨hpg, SetLike.ext fun x ↦ ?_⟩
  rw [mem_associatedSubgroup_iff hpg, Equiv.apply_symm_apply, hH, SetLike.mem_coe]

/-- The `Nat.card` of the centralizer of the associated subgroup of a permutation group polynomial
divides `Fintype.card F`. -/
theorem natCard_centralizer_associatedSubgroup_dvd_card_field {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) {f : ReducedBivariateLPP F}
    (hf : IsPermutationGroupPoly c f) :
    Nat.card (Subgroup.centralizer (associatedSubgroup c f : Set (Equiv.Perm F))) ∣
      Fintype.card F := by
  have htrans : MulAction.IsPretransitive (associatedSubgroup c f) F :=
    (associatedSubgroup_isSimplyTransitive c hf).toIsPretransitive
  simpa [Nat.card_eq_fintype_card] using
    Subgroup.card_centralizer_dvd (G := associatedSubgroup c f) htrans

/-- The `Nat.card` of the centralizer of `associatedSubgroup c f` divides `(Fintype.card F)!`. -/
theorem natCard_centralizer_associatedSubgroup_dvd {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (f : ReducedBivariateLPP F) :
    Nat.card (Subgroup.centralizer (associatedSubgroup c f : Set (Equiv.Perm F))) ∣
      (Fintype.card F)! := by
  have hdvd := Subgroup.card_subgroup_dvd_card
    (Subgroup.centralizer (associatedSubgroup c f : Set (Equiv.Perm F)))
  rwa [Nat.card_perm, Nat.card_eq_fintype_card (α := F)] at hdvd

/-- The order of the centralizer of `associatedSubgroup c f` divides `(Fintype.card F)!`. -/
theorem card_centralizer_associatedSubgroup_dvd {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) (f : ReducedBivariateLPP F)
    [Fintype (Subgroup.centralizer (associatedSubgroup c f : Set (Equiv.Perm F)))] :
    Fintype.card (Subgroup.centralizer (associatedSubgroup c f : Set (Equiv.Perm F))) ∣
      (Fintype.card F)! := by
  simpa only [← Nat.card_eq_fintype_card] using natCard_centralizer_associatedSubgroup_dvd c f

/-- `Nat.card` enumeration of permutation group polynomials equivalent to a given permutation group
polynomial `f`: there are `|F| * (|F|)! / |C_{S_{|F|}}(G)|` such polynomials. -/
theorem natCard_equivPGP {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) {f : ReducedBivariateLPP F}
    (hf : IsPermutationGroupPoly c f) :
    Nat.card {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ LPPEquiv c f g} =
      Fintype.card F * (Fintype.card F)! /
        Nat.card (Subgroup.centralizer (associatedSubgroup c f : Set (Equiv.Perm F))) := by
  classical
  let E := {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ LPPEquiv c f g}
  let G := associatedSubgroup c f
  let C := Subgroup.centralizer (G : Set (Equiv.Perm F))
  let β := (bivariateLPPEquivPPTuple c f).1
  let D := {p : Equiv.Perm F × Equiv.Perm F // ∃ i, p.1 * β i * p.2 = 1}
  have pair_isPGP (p : D) :
      IsPermutationGroupPoly c ((bivariateLPPEquivPPTuple c).symm
        ⟨fun i ↦ p.1.1 * β i * p.1.2,
          ((bivariateLPPEquivPPTuple c f).2.mul_left p.1.1).mul_right p.1.2⟩) := by
    obtain ⟨i₀, hi₀⟩ := p.2
    have hsigma : p.1.2 = (β i₀)⁻¹ * p.1.1⁻¹ :=
      (eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hi₀)).trans
        (mul_inv_rev p.1.1 (β i₀))
    refine ⟨Subgroup.map (MulAut.conj p.1.1).toMonoidHom G, ?_⟩
    rw [Equiv.apply_symm_apply]
    ext x
    simp only [Set.mem_range, SetLike.mem_coe, Subgroup.mem_map]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      refine ⟨β i * (β i₀)⁻¹, ?_, ?_⟩
      · exact G.mul_mem ((mem_associatedSubgroup_iff hf).mpr ⟨i, rfl⟩)
          (G.inv_mem ((mem_associatedSubgroup_iff hf).mpr ⟨i₀, rfl⟩))
      · change p.1.1 * (β i * (β i₀)⁻¹) * p.1.1⁻¹ = p.1.1 * β i * p.1.2
        rw [hsigma]
        simp [mul_assoc]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := (mem_associatedSubgroup_iff hf).mp
        (G.mul_mem hy ((mem_associatedSubgroup_iff hf).mpr ⟨i₀, rfl⟩))
      change β i = y * β i₀ at hi
      refine ⟨i, ?_⟩
      have hy_eq : β i * (β i₀)⁻¹ = y := by rw [hi, mul_inv_cancel_right]
      change p.1.1 * β i * p.1.2 = p.1.1 * y * p.1.1⁻¹
      rw [hsigma]
      calc
        p.1.1 * β i * ((β i₀)⁻¹ * p.1.1⁻¹) = p.1.1 * (β i * (β i₀)⁻¹) * p.1.1⁻¹ := by
          simp [mul_assoc]
        _ = p.1.1 * y * p.1.1⁻¹ := by rw [hy_eq]
  let pairToLPP (p : D) : E :=
    ⟨(bivariateLPPEquivPPTuple c).symm
        ⟨fun i ↦ p.1.1 * β i * p.1.2,
          ((bivariateLPPEquivPPTuple c f).2.mul_left p.1.1).mul_right p.1.2⟩,
      pair_isPGP p,
      ⟨p.1.1, p.1.2, fun i ↦ by
        simp only [Equiv.apply_symm_apply]
        rfl⟩⟩
  have hsurj : Function.Surjective pairToLPP := by
    rintro ⟨g, hg, ⟨lam, sigma, hls⟩⟩
    obtain ⟨i₀, hi₀⟩ := (mem_associatedSubgroup_iff hg).mp (associatedSubgroup c g).one_mem
    refine ⟨⟨(lam, sigma), ⟨i₀, (hls i₀).trans hi₀⟩⟩, ?_⟩
    ext1
    apply (bivariateLPPEquivPPTuple c).injective
    ext i x
    simp [pairToLPP, β, hls i]
  let act (a : C) (p : D) : D :=
    ⟨(p.1.1 * (a : Equiv.Perm F)⁻¹, (a : Equiv.Perm F) * p.1.2), by
      obtain ⟨i₀, hi₀⟩ := p.2
      have hcomm : β i₀ * (a : Equiv.Perm F)⁻¹ = (a : Equiv.Perm F)⁻¹ * β i₀ :=
        Subgroup.mem_centralizer_iff.mp (C.inv_mem a.2) (β i₀)
          ((mem_associatedSubgroup_iff hf).mpr ⟨i₀, rfl⟩)
      refine ⟨i₀, ?_⟩
      calc
        p.1.1 * (a : Equiv.Perm F)⁻¹ * β i₀ * ((a : Equiv.Perm F) * p.1.2)
            = p.1.1 * ((a : Equiv.Perm F)⁻¹ * β i₀ * (a : Equiv.Perm F)) * p.1.2 := by
              simp [mul_assoc]
        _ = p.1.1 * (β i₀ * (a : Equiv.Perm F)⁻¹ * (a : Equiv.Perm F)) * p.1.2 := by rw [hcomm]
        _ = p.1.1 * β i₀ * p.1.2 := by simp [mul_assoc]
        _ = 1 := hi₀⟩
  have hact_inv (a : C) (p : D) : pairToLPP (act a p) = pairToLPP p := by
    ext1
    apply (bivariateLPPEquivPPTuple c).injective
    ext i x
    have hcomm : β i * (a : Equiv.Perm F)⁻¹ = (a : Equiv.Perm F)⁻¹ * β i :=
      Subgroup.mem_centralizer_iff.mp (C.inv_mem a.2) (β i)
        ((mem_associatedSubgroup_iff hf).mpr ⟨i, rfl⟩)
    simp only [pairToLPP, act, Equiv.apply_symm_apply]
    have hprod : p.1.1 * (a : Equiv.Perm F)⁻¹ * β i * ((a : Equiv.Perm F) * p.1.2) =
        p.1.1 * β i * p.1.2 := by
      calc
        p.1.1 * (a : Equiv.Perm F)⁻¹ * β i * ((a : Equiv.Perm F) * p.1.2)
            = p.1.1 * ((a : Equiv.Perm F)⁻¹ * β i * (a : Equiv.Perm F)) * p.1.2 := by
              simp [mul_assoc]
        _ = p.1.1 * (β i * (a : Equiv.Perm F)⁻¹ * (a : Equiv.Perm F)) * p.1.2 := by rw [hcomm]
        _ = p.1.1 * β i * p.1.2 := by simp [mul_assoc]
    rw [hprod]
  have hact_free (p : D) {a₁ a₂ : C} (h : act a₁ p = act a₂ p) : a₁ = a₂ := by
    have h1 := congrArg (fun q : D ↦ q.1.1) h
    dsimp only [act] at h1
    exact Subtype.ext (inv_injective (mul_left_cancel h1))
  have hfiber {p₁ p₂ : D} (h : pairToLPP p₁ = pairToLPP p₂) : ∃ a : C, act a p₁ = p₂ := by
    have htup := congrArg (fun e : E ↦ (bivariateLPPEquivPPTuple c e.1).1) h
    simp only [pairToLPP, Equiv.apply_symm_apply] at htup
    have hpt : ∀ i, p₁.1.1 * β i * p₁.1.2 = p₂.1.1 * β i * p₂.1.2 := fun i ↦ congrFun htup i
    obtain ⟨i₁, hi₁⟩ := (mem_associatedSubgroup_iff hf).mp G.one_mem
    change β i₁ = 1 at hi₁
    have h1 : p₁.1.1 * p₁.1.2 = p₂.1.1 * p₂.1.2 := by
      have hi1 := hpt i₁
      simpa [hi₁] using hi1
    let aPerm : Equiv.Perm F := p₂.1.1⁻¹ * p₁.1.1
    have ha_sigma : aPerm * p₁.1.2 = p₂.1.2 := by
      calc
        p₂.1.1⁻¹ * p₁.1.1 * p₁.1.2 = p₂.1.1⁻¹ * (p₁.1.1 * p₁.1.2) := by rw [mul_assoc]
        _ = p₂.1.1⁻¹ * (p₂.1.1 * p₂.1.2) := by rw [h1]
        _ = p₂.1.2 := by simp
    have ha_mem : aPerm ∈ C := by
      intro k hk
      obtain ⟨i, hi⟩ := (mem_associatedSubgroup_iff hf).mp hk
      change β i = k at hi
      have hi' := hpt i
      rw [hi] at hi'
      have hinv : p₁.1.2 * p₂.1.2⁻¹ = aPerm⁻¹ := by
        calc
          p₁.1.2 * p₂.1.2⁻¹ = p₁.1.1⁻¹ * (p₁.1.1 * p₁.1.2) * p₂.1.2⁻¹ := by simp
          _ = p₁.1.1⁻¹ * (p₂.1.1 * p₂.1.2) * p₂.1.2⁻¹ := by rw [h1]
          _ = aPerm⁻¹ := by simp [aPerm, mul_assoc]
      have hconj : aPerm * k * aPerm⁻¹ = k := by
        calc
          aPerm * k * aPerm⁻¹ = p₂.1.1⁻¹ * p₁.1.1 * k * (p₁.1.2 * p₂.1.2⁻¹) := by rw [hinv]
          _ = p₂.1.1⁻¹ * (p₁.1.1 * k * p₁.1.2) * p₂.1.2⁻¹ := by simp [mul_assoc]
          _ = p₂.1.1⁻¹ * (p₂.1.1 * k * p₂.1.2) * p₂.1.2⁻¹ := by rw [hi']
          _ = k := by simp [mul_assoc]
      calc
        k * aPerm = (aPerm * k * aPerm⁻¹) * aPerm := by rw [hconj]
        _ = aPerm * k := by simp [mul_assoc]
    refine ⟨⟨aPerm, ha_mem⟩, Subtype.ext (Prod.ext ?_ ha_sigma)⟩
    calc
      p₁.1.1 * aPerm⁻¹ = p₁.1.1 * (p₁.1.1⁻¹ * p₂.1.1) := by simp [aPerm]
      _ = p₂.1.1 := by simp
  let rep (g : E) : D := Classical.choose (hsurj g)
  have hrep (g : E) : pairToLPP (rep g) = g := Classical.choose_spec (hsurj g)
  let equivEC : E × C ≃ D := Equiv.ofBijective (fun x ↦ act x.2 (rep x.1))
    ⟨fun ⟨g₁, a₁⟩ ⟨g₂, a₂⟩ h ↦ by
      have hg : g₁ = g₂ := by
        have h' := congrArg pairToLPP h
        simpa only [hact_inv, hrep] using h'
      subst hg
      exact Prod.ext rfl (hact_free (rep g₁) h),
    fun p ↦ by
      obtain ⟨a, ha⟩ := hfiber (hrep (pairToLPP p))
      exact ⟨(pairToLPP p, a), ha⟩⟩
  let equivD : Equiv.Perm F × Fin (Fintype.card F) ≃ D :=
    Equiv.ofBijective (fun q ↦ ⟨(q.1, (q.1 * β q.2)⁻¹), ⟨q.2, by simp [mul_assoc]⟩⟩)
      ⟨fun ⟨lam₁, i₁⟩ ⟨lam₂, i₂⟩ h ↦ by
        have hlam : lam₁ = lam₂ := congrArg (fun p : D ↦ p.1.1) h
        subst hlam
        have hsig : (lam₁ * β i₁)⁻¹ = (lam₁ * β i₂)⁻¹ := congrArg (fun p : D ↦ p.1.2) h
        have hi : i₁ = i₂ := (bivariateLPPEquivPPTuple c f).2.injective
          (mul_left_cancel (inv_injective hsig))
        exact Prod.ext rfl hi,
      fun ⟨⟨lam, sigma⟩, ⟨i, hi⟩⟩ ↦ by
        refine ⟨(lam, i), Subtype.ext (Prod.ext rfl ?_)⟩
        exact (eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hi)).symm⟩
  have hmul : Nat.card E * Nat.card C = Fintype.card F * (Fintype.card F)! := by
    calc
      Nat.card E * Nat.card C = Nat.card (E × C) := (Nat.card_prod E C).symm
      _ = Nat.card D := Nat.card_congr equivEC
      _ = Nat.card (Equiv.Perm F × Fin (Fintype.card F)) := (Nat.card_congr equivD).symm
      _ = Nat.card (Equiv.Perm F) * Nat.card (Fin (Fintype.card F)) := Nat.card_prod _ _
      _ = (Fintype.card F)! * Fintype.card F := by
        rw [Nat.card_perm, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
      _ = Fintype.card F * (Fintype.card F)! := mul_comm _ _
  have hC_pos : 0 < Nat.card C := @Nat.card_pos C ⟨(1 : C)⟩ inferInstance
  exact Nat.eq_div_of_mul_eq_left hC_pos.ne' hmul

/-- Enumeration of permutation group polynomials equivalent to a given permutation group polynomial
`f`: there are `|F| * (|F|)! / |C_{S_{|F|}}(G)|` such polynomials. -/
theorem card_equivPGP {F : Type*} [Field F] [Fintype F]
    (c : Fin (Fintype.card F) ≃ F) {f : ReducedBivariateLPP F}
    (hf : IsPermutationGroupPoly c f)
    [Fintype {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ LPPEquiv c f g}]
    [Fintype (Subgroup.centralizer (associatedSubgroup c f : Set (Equiv.Perm F)))] :
    Fintype.card {g : ReducedBivariateLPP F // IsPermutationGroupPoly c g ∧ LPPEquiv c f g} =
      Fintype.card F * (Fintype.card F)! /
        Fintype.card (Subgroup.centralizer (associatedSubgroup c f : Set (Equiv.Perm F))) := by
  simpa only [← Nat.card_eq_fintype_card] using natCard_equivPGP c hf

end EquivalenceAndPGP

end Papers.arxiv_2608_28118
