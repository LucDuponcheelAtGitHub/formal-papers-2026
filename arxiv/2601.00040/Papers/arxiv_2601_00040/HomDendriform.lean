module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelkader Hamdouni, Imed Basdouri, Mariem
   Jendoubi, Ahmed Zahari Abdou Damdji, "Splitting of operations for Hom-diassociative and
   Hom-triassociative Algebras", arXiv:2601.00040, https://arxiv.org/abs/2601.00040. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.HomAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hom-Dendriform and Hom-Diassociative Algebras (`arXiv:2601.00040v2`, Section 1)

Formalization of Section 1 of Abdelkader Hamdouni, Imed Basdouri, Mariem Jendoubi, and Ahmed
Zahari Abdou Damdji, *Splitting of operations for Hom-diassociative and Hom-triassociative
Algebras* (`arXiv:2601.00040v2`,
`Homquadri_six_dendriformVersion2.tex`):

- **Hom-dendriform algebras**: general (not necessarily
  multiplicative) Hom-dendriform algebras `HomDendriform R D`, multiplicativity predicate
  `HomDendriform.IsMultiplicative`, morphisms `HomDendriformHom`, equivalences
  `HomDendriformEquiv`, and the 3-dimensional family `example1_3 b η`.
- **Representations of Hom-dendriform algebras**: `HomDendriformRep A M` with the
  nine Left, Right, and Mixed compatibility axioms, together with `HomDendriform.adjointRep`.
- **Hom-diassociative algebras and averaging operators**:
  `HomDiassociative R D`, morphisms `HomDiassociativeHom`, equivalences `HomDiassociativeEquiv`,
  general Hom-associative algebras `HomAssociative R D`, averaging operators
  `HomAssociative.IsAveragingOp` (including commutation `H ∘ α = α ∘ H`), and Aguiar's induced
  Hom-diassociative structure `HomAssociative.toHomDiassociative`.
- **Rota–Baxter operators of weight `0`**: `HomDiassociative.IsRotaBaxterZero`,
  the double Hom-diassociative algebra `HomDiassociative.rbDouble`, closure
  `HomDiassociative.isRotaBaxterZero_rbDouble`, and the 3-dimensional Example `1.9`
  (`example1_9 a`, `example1_9R1`, `example1_9R2`, `example1_9R3`) with exact commutation
  characterization `(a - 1) * r₃₂ = 0`.

## Main declarations

- `HomDendriform`, `HomDendriform.IsMultiplicative`, `HomDendriformHom`, `HomDendriformEquiv`
- `example1_3`
- `HomDendriformRep`, `HomDendriform.adjointRep`
- `HomDiassociative`, `HomDiassociativeHom`, `HomDiassociativeEquiv`
- `HomAssociative`, `HomAssociative.IsMultiplicative`, `HomAssociative.IsAveragingOp`,
  `HomAssociative.toHomDiassociative`
- `HomDiassociative.IsRotaBaxterZero`, `HomDiassociative.rbDouble`,
  `HomDiassociative.isRotaBaxterZero_rbDouble`
- `example1_9`, `example1_9R1`, `example1_9R2`, `example1_9R3`

## Source correspondence

- `Homquadri_six_dendriformVersion2.tex` (Section 1):
  - `\label{d1}` — `HomDendriform`, `HomDendriform.IsMultiplicative`
  - `\label{d2}` — `HomDendriformHom`, `HomDendriformEquiv`
  - Example 1.3 — `example1_3`
  - `\label{d5}` — `HomDendriformRep`, `HomDendriform.adjointRep`
  - `\label{d6}` — `HomDiassociative`, `HomDiassociativeHom`, `HomDiassociativeEquiv`
  - `\label{d3}` — `HomAssociative`, `HomAssociative.IsMultiplicative`,
    `HomAssociative.IsAveragingOp`, `HomAssociative.toHomDiassociative`
  - `\label{d7}` — `HomDiassociative.IsRotaBaxterZero`, `HomDiassociative.rbDouble`,
    `HomDiassociative.isRotaBaxterZero_rbDouble`
  - Example 1.9 — `example1_9`, `example1_9R1`, `example1_9R2`, `example1_9R3`

## Formalization Notes

1. In Definition `\label{d3}` (lines 213–223), the statement omits the hypothesis `H ∘ α = α ∘ H`
   for an averaging operator `H` on a Hom-associative algebra `(A, μ, α)` to induce a
   Hom-diassociative algebra; without it, e.g. `(x ⊣ y) ⊣ α(z) = α(x) ⊣ (y ⊣ z)` compares
   `μ(μ(x, H y), H(α z))` against `μ(μ(α x, H y), α(H z))`, which fails in general.
2. In Example 1.9 (lines 253–288), the three matrices satisfy the two bilinear Rota–Baxter
   identities unconditionally, but commute with `α` (and hence are `IsRotaBaxterZero`) if and
   only if `(a - 1) * r₃₂ = 0` (so for general `a ≠ 1`, `r₃₂ = 0` is required).
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2601_00040

/-! ### 1. Hom-Dendriform Algebras and Morphisms -/

section HomDendriform

/-- A *Hom-dendriform algebra* over a commutative ring `R` is a Hom-module `(D, α)` equipped with
two `R`-bilinear operations `≺` (`prec`) and `≻` (`succ`) satisfying the three twisted dendriform
identities (without assuming multiplicativity of `α`). -/
@[ext]
structure HomDendriform (R : Type u) (D : Type v) [CommRing R] [AddCommGroup D] [Module R D]
    extends HomModule R D where
  /-- Left Hom-dendriform operation `x ≺ y`. -/
  prec : D →ₗ[R] D →ₗ[R] D
  /-- Right Hom-dendriform operation `x ≻ y`. -/
  succ : D →ₗ[R] D →ₗ[R] D
  /-- First Hom-dendriform identity: `α(x) ≺ (y ≺ z + y ≻ z) = (x ≺ y) ≺ α(z)`. -/
  prec_prec' : ∀ x y z : D,
    prec (twist x) (prec y z + succ y z) = prec (prec x y) (twist z)
  /-- Second Hom-dendriform identity: `α(x) ≻ (y ≺ z) = (x ≻ y) ≺ α(z)`. -/
  succ_prec' : ∀ x y z : D,
    succ (twist x) (prec y z) = prec (succ x y) (twist z)
  /-- Third Hom-dendriform identity: `α(x) ≻ (y ≻ z) = (x ≺ y + x ≻ y) ≻ α(z)`. -/
  succ_succ' : ∀ x y z : D,
    succ (twist x) (succ y z) = succ (prec x y + succ x y) (twist z)

namespace HomDendriform

variable {R : Type u} [CommRing R]
variable {D : Type v} [AddCommGroup D] [Module R D]

/-- First Hom-dendriform identity on `A`. -/
theorem prec_prec (A : HomDendriform R D) (x y z : D) :
    A.prec (A.twist x) (A.prec y z + A.succ y z) = A.prec (A.prec x y) (A.twist z) :=
  A.prec_prec' x y z

/-- Second Hom-dendriform identity on `A`. -/
theorem succ_prec (A : HomDendriform R D) (x y z : D) :
    A.succ (A.twist x) (A.prec y z) = A.prec (A.succ x y) (A.twist z) :=
  A.succ_prec' x y z

/-- Third Hom-dendriform identity on `A`. -/
theorem succ_succ (A : HomDendriform R D) (x y z : D) :
    A.succ (A.twist x) (A.succ y z) = A.succ (A.prec x y + A.succ x y) (A.twist z) :=
  A.succ_succ' x y z

/-- Total multiplication `x * y = x ≺ y + x ≻ y` associated with a Hom-dendriform algebra. -/
def totalMul (A : HomDendriform R D) : D →ₗ[R] D →ₗ[R] D :=
  A.prec + A.succ

/-- Definitional unfolding of `HomDendriform.totalMul`. -/
theorem totalMul_def (A : HomDendriform R D) : A.totalMul = A.prec + A.succ := rfl

/-- Evaluation of `HomDendriform.totalMul`. -/
@[simp, grind =]
theorem totalMul_apply (A : HomDendriform R D) (x y : D) :
    A.totalMul x y = A.prec x y + A.succ x y := rfl

/-- A Hom-dendriform algebra `(D, ≺, ≻, α)` is *multiplicative* if `α` distributes over both
`≺` and `≻`. -/
class IsMultiplicative (A : HomDendriform R D) : Prop where
  /-- Multiplicativity with respect to `prec`: `α(x ≺ y) = α(x) ≺ α(y)`. -/
  map_prec : ∀ x y : D, A.twist (A.prec x y) = A.prec (A.twist x) (A.twist y)
  /-- Multiplicativity with respect to `succ`: `α(x ≻ y) = α(x) ≻ α(y)`. -/
  map_succ : ∀ x y : D, A.twist (A.succ x y) = A.succ (A.twist x) (A.twist y)

/-- Characterization of `HomDendriform.IsMultiplicative`. -/
@[simp, grind =]
theorem isMultiplicative_iff (A : HomDendriform R D) :
    A.IsMultiplicative ↔
      (∀ x y : D, A.twist (A.prec x y) = A.prec (A.twist x) (A.twist y)) ∧
      (∀ x y : D, A.twist (A.succ x y) = A.succ (A.twist x) (A.twist y)) :=
  ⟨fun h ↦ ⟨h.map_prec, h.map_succ⟩, fun ⟨hp, hs⟩ ↦ ⟨hp, hs⟩⟩

variable (R D) in
/-- The zero Hom-dendriform algebra on `D` with identity twist and zero products. -/
def zero : HomDendriform R D where
  twist := LinearMap.id
  prec := 0
  succ := 0
  prec_prec' _ _ _ := by simp
  succ_prec' _ _ _ := by simp
  succ_succ' _ _ _ := by simp

/-- Evaluation of the twist map on `HomDendriform.zero`. -/
@[simp, grind =]
theorem zero_twist (x : D) : (HomDendriform.zero R D).twist x = x := rfl

/-- Evaluation of `prec` on `HomDendriform.zero`. -/
@[simp, grind =]
theorem zero_prec (x y : D) : (HomDendriform.zero R D).prec x y = 0 := rfl

/-- Evaluation of `succ` on `HomDendriform.zero`. -/
@[simp, grind =]
theorem zero_succ (x y : D) : (HomDendriform.zero R D).succ x y = 0 := rfl

/-- Inhabited instance on `HomDendriform R D`. -/
instance instInhabited : Inhabited (HomDendriform R D) := ⟨HomDendriform.zero R D⟩

end HomDendriform

/-- A morphism of Hom-dendriform algebras `T : (D, ≺, ≻, α) → (D', ≺', ≻', α')` is a Hom-module
morphism preserving `prec` and `succ`. -/
@[ext]
structure HomDendriformHom {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D]
    {D' : Type w} [AddCommGroup D'] [Module R D']
    (A : HomDendriform R D) (B : HomDendriform R D')
    extends HomModuleHom A.toHomModule B.toHomModule where
  /-- Preservation of `prec`: `T (x ≺ y) = T x ≺' T y`. -/
  map_prec' : ∀ x y : D, toLinearMap (A.prec x y) = B.prec (toLinearMap x) (toLinearMap y)
  /-- Preservation of `succ`: `T (x ≻ y) = T x ≻' T y`. -/
  map_succ' : ∀ x y : D, toLinearMap (A.succ x y) = B.succ (toLinearMap x) (toLinearMap y)

namespace HomDendriformHom

variable {R : Type u} [CommRing R]
variable {D : Type v} [AddCommGroup D] [Module R D]
variable {D' : Type w} [AddCommGroup D'] [Module R D']
variable {D'' : Type*} [AddCommGroup D''] [Module R D'']
variable {A : HomDendriform R D} {B : HomDendriform R D'} {C : HomDendriform R D''}

/-- Coercion of a Hom-dendriform morphism to a function `D → D'`. -/
instance : FunLike (HomDendriformHom A B) D D' where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g
    congr
    exact HomModuleHom.ext (LinearMap.ext fun x ↦ congrFun h x)

/-- Coercion to `HomModuleHom` agrees with coercion to functions. -/
@[simp, grind =] theorem coe_toHomModuleHom (f : HomDendriformHom A B) (x : D) :
    f.toHomModuleHom x = f x := rfl
/-- A Hom-dendriform morphism preserves `prec`. -/
@[simp, grind =] theorem map_prec (f : HomDendriformHom A B) (x y : D) :
    f (A.prec x y) = B.prec (f x) (f y) := f.map_prec' x y
/-- A Hom-dendriform morphism preserves `succ`. -/
@[simp, grind =] theorem map_succ (f : HomDendriformHom A B) (x y : D) :
    f (A.succ x y) = B.succ (f x) (f y) := f.map_succ' x y
/-- A Hom-dendriform morphism commutes with the twisting maps. -/
@[simp, grind =] theorem map_twist (f : HomDendriformHom A B) (x : D) :
    f (A.twist x) = B.twist (f x) := f.map_twist' x
/-- A Hom-dendriform morphism preserves addition. -/
@[simp] theorem map_add (f : HomDendriformHom A B) (x y : D) : f (x + y) = f x + f y :=
  f.toLinearMap.map_add x y
/-- A Hom-dendriform morphism preserves zero. -/
@[simp] theorem map_zero (f : HomDendriformHom A B) : f 0 = 0 := f.toLinearMap.map_zero
/-- A Hom-dendriform morphism preserves negation. -/
@[simp] theorem map_neg (f : HomDendriformHom A B) (x : D) : f (-x) = -f x :=
  f.toLinearMap.map_neg x
/-- A Hom-dendriform morphism preserves subtraction. -/
@[simp] theorem map_sub (f : HomDendriformHom A B) (x y : D) : f (x - y) = f x - f y :=
  f.toLinearMap.map_sub x y
/-- A Hom-dendriform morphism preserves scalar multiplication. -/
@[simp] theorem map_smul (f : HomDendriformHom A B) (r : R) (x : D) : f (r • x) = r • f x :=
  f.toLinearMap.map_smul r x

/-- Identity Hom-dendriform morphism. -/
def id (A : HomDendriform R D) : HomDendriformHom A A where
  toHomModuleHom := HomModuleHom.id A.toHomModule
  map_prec' _ _ := rfl
  map_succ' _ _ := rfl

/-- Evaluation of the identity Hom-dendriform morphism. -/
@[simp, grind =] theorem id_apply (A : HomDendriform R D) (x : D) :
    HomDendriformHom.id A x = x := rfl

/-- Composition of Hom-dendriform morphisms. -/
def comp (g : HomDendriformHom B C) (f : HomDendriformHom A B) : HomDendriformHom A C where
  toHomModuleHom := g.toHomModuleHom.comp f.toHomModuleHom
  map_prec' x y := by change g (f (A.prec x y)) = _; simp
  map_succ' x y := by change g (f (A.succ x y)) = _; simp

/-- Evaluation of a composition of Hom-dendriform morphisms. -/
@[simp, grind =] theorem comp_apply (g : HomDendriformHom B C) (f : HomDendriformHom A B) (x : D) :
    (g.comp f) x = g (f x) := rfl

end HomDendriformHom

/-- An isomorphism (equivalence) of Hom-dendriform algebras. -/
@[ext]
structure HomDendriformEquiv {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D]
    {D' : Type w} [AddCommGroup D'] [Module R D']
    (A : HomDendriform R D) (B : HomDendriform R D')
    extends HomModuleEquiv A.toHomModule B.toHomModule where
  /-- Preservation of `prec`: `e (x ≺ y) = e x ≺' e y`. -/
  map_prec' : ∀ x y : D, toLinearEquiv (A.prec x y) = B.prec (toLinearEquiv x) (toLinearEquiv y)
  /-- Preservation of `succ`: `e (x ≻ y) = e x ≻' e y`. -/
  map_succ' : ∀ x y : D, toLinearEquiv (A.succ x y) = B.succ (toLinearEquiv x) (toLinearEquiv y)

namespace HomDendriformEquiv

variable {R : Type u} [CommRing R]
variable {D : Type v} [AddCommGroup D] [Module R D]
variable {D' : Type w} [AddCommGroup D'] [Module R D']
variable {A : HomDendriform R D} {B : HomDendriform R D'}

/-- Coercion of a Hom-dendriform equivalence to a function `D → D'`. -/
instance : FunLike (HomDendriformEquiv A B) D D' where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂
    congr
    exact HomModuleEquiv.ext (LinearEquiv.ext fun x ↦ congrFun h x)

/-- Underlying Hom-dendriform morphism of an equivalence. -/
def toHomDendriformHom (e : HomDendriformEquiv A B) : HomDendriformHom A B where
  toHomModuleHom := e.toHomModuleEquiv.toHomModuleHom
  map_prec' := e.map_prec'
  map_succ' := e.map_succ'

/-- Evaluation of `toHomDendriformHom`. -/
@[simp, grind =]
theorem toHomDendriformHom_apply (e : HomDendriformEquiv A B) (x : D) :
    e.toHomDendriformHom x = e x := rfl

/-- Commutation with the twisting maps. -/
@[simp, grind =]
theorem map_twist (e : HomDendriformEquiv A B) (x : D) : e (A.twist x) = B.twist (e x) :=
  e.map_twist' x

/-- Preservation of `prec`. -/
@[simp, grind =]
theorem map_prec (e : HomDendriformEquiv A B) (x y : D) :
    e (A.prec x y) = B.prec (e x) (e y) :=
  e.map_prec' x y

/-- Preservation of `succ`. -/
@[simp, grind =]
theorem map_succ (e : HomDendriformEquiv A B) (x y : D) :
    e (A.succ x y) = B.succ (e x) (e y) :=
  e.map_succ' x y

/-- Inverse of a Hom-dendriform equivalence. -/
def symm (e : HomDendriformEquiv A B) : HomDendriformEquiv B A where
  toHomModuleEquiv := e.toHomModuleEquiv.symm
  map_prec' x y := e.toLinearEquiv.injective (by
    have h1 := e.toLinearEquiv.apply_symm_apply (B.prec x y)
    have h2 := e.toLinearEquiv.apply_symm_apply x
    have h3 := e.toLinearEquiv.apply_symm_apply y
    change e.toLinearEquiv (e.toLinearEquiv.symm (B.prec x y)) =
      e.toLinearEquiv (A.prec (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [h1, e.map_prec', h2, h3])
  map_succ' x y := e.toLinearEquiv.injective (by
    have h1 := e.toLinearEquiv.apply_symm_apply (B.succ x y)
    have h2 := e.toLinearEquiv.apply_symm_apply x
    have h3 := e.toLinearEquiv.apply_symm_apply y
    change e.toLinearEquiv (e.toLinearEquiv.symm (B.succ x y)) =
      e.toLinearEquiv (A.succ (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [h1, e.map_succ', h2, h3])

/-- Left inverse identity for `HomDendriformEquiv.symm`. -/
@[simp, grind =]
theorem symm_apply_apply (e : HomDendriformEquiv A B) (x : D) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

/-- Right inverse identity for `HomDendriformEquiv.symm`. -/
@[simp, grind =]
theorem apply_symm_apply (e : HomDendriformEquiv A B) (y : D') : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

/-- A bijective Hom-dendriform morphism defines a Hom-dendriform equivalence. -/
noncomputable def ofBijective (f : HomDendriformHom A B) (hf : Function.Bijective f) :
    HomDendriformEquiv A B where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_twist' := f.map_twist'
  map_prec' := f.map_prec'
  map_succ' := f.map_succ'

/-- Evaluation of `HomDendriformEquiv.ofBijective`. -/
@[simp, grind =]
theorem ofBijective_apply (f : HomDendriformHom A B) (hf : Function.Bijective f) (x : D) :
    ofBijective f hf x = f x := rfl

end HomDendriformEquiv

end HomDendriform

/-- Standard basis vector `e_i` of `Fin 3 → K`. -/
def basis3 (K : Type*) [Semiring K] (i : Fin 3) : Fin 3 → K :=
  Pi.single i 1

@[simp, grind =]
theorem basis3_apply {K : Type*} [Semiring K] (i j : Fin 3) :
    basis3 K i j = if j = i then 1 else 0 := by
  simp [basis3, Pi.single_apply]

/-! ### 2. Example 1.3: A 3-Dimensional Family of Hom-Dendriform Algebras `D(η)` -/

section Example1_3

variable {K : Type*} [Field K] [CharZero K]

/-- Three-dimensional family `D(η)` of Hom-dendriform algebras over a field `K` of characteristic
zero, on `Fin 3 → K` with parameters `b, η : K`. -/
def example1_3 (b η : K) : HomDendriform K (Fin 3 → K) where
  twist := (Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 1 => (1 : K)
    | 2, 2 => b
    | _, _ => 0).toLin'
  prec := LinearMap.mk₂ K
    (fun x y i ↦ match i with
      | 0 => 0
      | 1 => 0
      | 2 => η * x 0 * y 1 - (1 / 2 : K) * x 1 * y 1 + x 2 * y 1)
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp; ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp; ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp; ring)
  succ := LinearMap.mk₂ K
    (fun x y i ↦ match i with
      | 0 => x 1 * y 1 + η * x 2 * y 1
      | 1 => 0
      | 2 => x 1 * y 0 + (1 / 4 : K) * x 1 * y 1 + x 2 * y 1)
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
  prec_prec' x y z := by
    ext i
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      LinearMap.mk₂_apply]
    fin_cases i <;> simp
  succ_prec' x y z := by
    ext i
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      LinearMap.mk₂_apply]
    fin_cases i <;> simp
  succ_succ' x y z := by
    ext i
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      LinearMap.mk₂_apply]
    fin_cases i <;> simp

/-- Evaluation of the twist map of `example1_3 b η`. -/
@[simp, grind =]
theorem example1_3_twist_apply (b η : K) (x : Fin 3 → K) (i : Fin 3) :
    (example1_3 b η).twist x i = match i with
      | 0 => x 1
      | 1 => 0
      | 2 => b * x 2 := by
  simp only [example1_3, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply]
  fin_cases i <;> simp

/-- Evaluation of `prec` on `example1_3 b η`. -/
@[simp, grind =]
theorem example1_3_prec_apply (b η : K) (x y : Fin 3 → K) (i : Fin 3) :
    (example1_3 b η).prec x y i = match i with
      | 0 => 0
      | 1 => 0
      | 2 => η * x 0 * y 1 - (1 / 2 : K) * x 1 * y 1 + x 2 * y 1 := by
  fin_cases i <;> simp [example1_3]

/-- Evaluation of `succ` on `example1_3 b η`. -/
@[simp, grind =]
theorem example1_3_succ_apply (b η : K) (x y : Fin 3 → K) (i : Fin 3) :
    (example1_3 b η).succ x y i = match i with
      | 0 => x 1 * y 1 + η * x 2 * y 1
      | 1 => 0
      | 2 => x 1 * y 0 + (1 / 4 : K) * x 1 * y 1 + x 2 * y 1 := by
  fin_cases i <;> simp [example1_3]

/-- Basis table check for `example1_3 b η`: `e₀ ≺ e₁ = η • e₂`, `e₁ ≺ e₁ = -(1/2) • e₂`,
`e₂ ≺ e₁ = e₂`, `e₁ ≻ e₀ = e₂`, `e₁ ≻ e₁ = e₀ + (1/4) • e₂`, `e₂ ≻ e₁ = η • e₀ + e₂`. -/
theorem example1_3_basis_table (b η : K) :
    (example1_3 b η).prec (basis3 K 0) (basis3 K 1) = η • basis3 K 2 ∧
    (example1_3 b η).prec (basis3 K 1) (basis3 K 1) = (-(1 / 2 : K)) • basis3 K 2 ∧
    (example1_3 b η).prec (basis3 K 2) (basis3 K 1) = basis3 K 2 ∧
    (example1_3 b η).succ (basis3 K 1) (basis3 K 0) = basis3 K 2 ∧
    (example1_3 b η).succ (basis3 K 1) (basis3 K 1) = basis3 K 0 + (1 / 4 : K) • basis3 K 2 ∧
    (example1_3 b η).succ (basis3 K 2) (basis3 K 1) = η • basis3 K 0 + basis3 K 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- `example1_3 b η` is non-multiplicative in general: `α(e₁ ≻ e₁) ≠ α(e₁) ≻ α(e₁)` because
the `e₂`-coordinate of `α(e₁ ≻ e₁)` is `(1 / 4) * b` while `α(e₁) ≻ α(e₁) = 0`. -/
theorem example1_3_not_isMultiplicative (b η : K) (hb : b ≠ 0) :
    ¬ (example1_3 b η).IsMultiplicative := by
  intro hm
  have h := congrFun (hm.map_succ (basis3 K 1) (basis3 K 1)) 2
  simp only [example1_3_twist_apply, example1_3_succ_apply, basis3_apply] at h
  norm_num at h
  exact hb h

end Example1_3

/-! ### 3. Representations of Hom-Dendriform Algebras -/

section HomDendriformRep

/-- A *representation* of a Hom-dendriform algebra `(D, ≺, ≻, α)` is a Hom-module `(M, β)`
equipped with four `R`-bilinear maps `precL, succL : D →ₗ[R] M →ₗ[R] M` and
`precR, succR : M →ₗ[R] D →ₗ[R] M` satisfying the nine Left, Right, and Mixed compatibility
axioms. -/
@[ext]
structure HomDendriformRep {R : Type u} {D : Type v} {M : Type w}
    [CommRing R] [AddCommGroup D] [Module R D] [AddCommGroup M] [Module R M]
    (A : HomDendriform R D) extends HomModule R M where
  /-- Left action `x ≺_l m`. -/
  precL : D →ₗ[R] M →ₗ[R] M
  /-- Left action `x ≻_l m`. -/
  succL : D →ₗ[R] M →ₗ[R] M
  /-- Right action `m ≺_r x`. -/
  precR : M →ₗ[R] D →ₗ[R] M
  /-- Right action `m ≻_r x`. -/
  succR : M →ₗ[R] D →ₗ[R] M
  /-- Left compatibility I.1: `(x ≺ y) ≺_l β(m) = α(x) ≺_l (y ≺_l m + y ≻_l m)`. -/
  left_prec_prec' : ∀ (x y : D) (m : M),
    precL (A.prec x y) (twist m) = precL (A.twist x) (precL y m + succL y m)
  /-- Left compatibility I.2: `(x ≻ y) ≺_l β(m) = α(x) ≻_l (y ≺_l m)`. -/
  left_succ_prec' : ∀ (x y : D) (m : M),
    precL (A.succ x y) (twist m) = succL (A.twist x) (precL y m)
  /-- Left compatibility I.3: `α(x) ≻_l (y ≻_l m) = (x ≺ y + x ≻ y) ≻_l β(m)`. -/
  left_succ_succ' : ∀ (x y : D) (m : M),
    succL (A.twist x) (succL y m) = succL (A.prec x y + A.succ x y) (twist m)
  /-- Right compatibility II.1: `β(m) ≺_r (x ≺ y + x ≻ y) = (m ≺_r x) ≺_r α(y)`. -/
  right_prec_prec' : ∀ (m : M) (x y : D),
    precR (twist m) (A.prec x y + A.succ x y) = precR (precR m x) (A.twist y)
  /-- Right compatibility II.2: `β(m) ≻_r (x ≺ y) = (m ≻_r x) ≺_r α(y)`. -/
  right_succ_prec' : ∀ (m : M) (x y : D),
    succR (twist m) (A.prec x y) = precR (succR m x) (A.twist y)
  /-- Right compatibility II.3: `(m ≺_r x + m ≻_r x) ≻_r α(y) = β(m) ≻_r (x ≻ y)`. -/
  right_succ_succ' : ∀ (m : M) (x y : D),
    succR (precR m x + succR m x) (A.twist y) = succR (twist m) (A.succ x y)
  /-- Mixed compatibility III.1: `(x ≺_l m) ≺_r α(y) = α(x) ≺_l (m ≺_r y + m ≻_r y)`. -/
  mixed_prec_prec' : ∀ (x : D) (m : M) (y : D),
    precR (precL x m) (A.twist y) = precL (A.twist x) (precR m y + succR m y)
  /-- Mixed compatibility III.2: `(x ≻_l m) ≺_r α(y) = α(x) ≻_l (m ≺_r y)`. -/
  mixed_succ_prec' : ∀ (x : D) (m : M) (y : D),
    precR (succL x m) (A.twist y) = succL (A.twist x) (precR m y)
  /-- Mixed compatibility III.3: `(x ≺_l m + x ≻_l m) ≻_r α(y) = α(x) ≻_l (m ≻_r y)`. -/
  mixed_succ_succ' : ∀ (x : D) (m : M) (y : D),
    succR (precL x m + succL x m) (A.twist y) = succL (A.twist x) (succR m y)

namespace HomDendriformRep

variable {R : Type u} [CommRing R]
variable {D : Type v} [AddCommGroup D] [Module R D]
variable {M : Type w} [AddCommGroup M] [Module R M]
variable {A : HomDendriform R D}

/-- Left compatibility I.1 on `R_A`. -/
theorem left_prec_prec (R_A : HomDendriformRep A) (x y : D) (m : M) :
    R_A.precL (A.prec x y) (R_A.twist m) =
      R_A.precL (A.twist x) (R_A.precL y m + R_A.succL y m) :=
  R_A.left_prec_prec' x y m

/-- Left compatibility I.2 on `R_A`. -/
theorem left_succ_prec (R_A : HomDendriformRep A) (x y : D) (m : M) :
    R_A.precL (A.succ x y) (R_A.twist m) = R_A.succL (A.twist x) (R_A.precL y m) :=
  R_A.left_succ_prec' x y m

/-- Left compatibility I.3 on `R_A`. -/
theorem left_succ_succ (R_A : HomDendriformRep A) (x y : D) (m : M) :
    R_A.succL (A.twist x) (R_A.succL y m) =
      R_A.succL (A.prec x y + A.succ x y) (R_A.twist m) :=
  R_A.left_succ_succ' x y m

/-- Right compatibility II.1 on `R_A`. -/
theorem right_prec_prec (R_A : HomDendriformRep A) (m : M) (x y : D) :
    R_A.precR (R_A.twist m) (A.prec x y + A.succ x y) =
      R_A.precR (R_A.precR m x) (A.twist y) :=
  R_A.right_prec_prec' m x y

/-- Right compatibility II.2 on `R_A`. -/
theorem right_succ_prec (R_A : HomDendriformRep A) (m : M) (x y : D) :
    R_A.succR (R_A.twist m) (A.prec x y) = R_A.precR (R_A.succR m x) (A.twist y) :=
  R_A.right_succ_prec' m x y

/-- Right compatibility II.3 on `R_A`. -/
theorem right_succ_succ (R_A : HomDendriformRep A) (m : M) (x y : D) :
    R_A.succR (R_A.precR m x + R_A.succR m x) (A.twist y) =
      R_A.succR (R_A.twist m) (A.succ x y) :=
  R_A.right_succ_succ' m x y

/-- Mixed compatibility III.1 on `R_A`. -/
theorem mixed_prec_prec (R_A : HomDendriformRep A) (x : D) (m : M) (y : D) :
    R_A.precR (R_A.precL x m) (A.twist y) =
      R_A.precL (A.twist x) (R_A.precR m y + R_A.succR m y) :=
  R_A.mixed_prec_prec' x m y

/-- Mixed compatibility III.2 on `R_A`. -/
theorem mixed_succ_prec (R_A : HomDendriformRep A) (x : D) (m : M) (y : D) :
    R_A.precR (R_A.succL x m) (A.twist y) = R_A.succL (A.twist x) (R_A.precR m y) :=
  R_A.mixed_succ_prec' x m y

/-- Mixed compatibility III.3 on `R_A`. -/
theorem mixed_succ_succ (R_A : HomDendriformRep A) (x : D) (m : M) (y : D) :
    R_A.succR (R_A.precL x m + R_A.succL x m) (A.twist y) =
      R_A.succL (A.twist x) (R_A.succR m y) :=
  R_A.mixed_succ_succ' x m y

end HomDendriformRep

/-- The *adjoint representation* of a Hom-dendriform algebra `(D, ≺, ≻, α)` on itself, with
`precL = precR = prec`, `succL = succR = succ`, and `β = α`. -/
def HomDendriform.adjointRep {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D]
    (A : HomDendriform R D) : HomDendriformRep (M := D) A where
  twist := A.twist
  precL := A.prec
  succL := A.succ
  precR := A.prec
  succR := A.succ
  left_prec_prec' x y m := (A.prec_prec x y m).symm
  left_succ_prec' x y m := (A.succ_prec x y m).symm
  left_succ_succ' x y m := A.succ_succ x y m
  right_prec_prec' m x y := A.prec_prec m x y
  right_succ_prec' m x y := A.succ_prec m x y
  right_succ_succ' m x y := (A.succ_succ m x y).symm
  mixed_prec_prec' x m y := (A.prec_prec x m y).symm
  mixed_succ_prec' x m y := (A.succ_prec x m y).symm
  mixed_succ_succ' x m y := (A.succ_succ x m y).symm

/-- Twisting map of `HomDendriform.adjointRep`. -/
@[simp, grind =]
theorem HomDendriform.adjointRep_twist {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D] (A : HomDendriform R D) :
    A.adjointRep.twist = A.twist := rfl

/-- Left `prec` action of `HomDendriform.adjointRep`. -/
@[simp, grind =]
theorem HomDendriform.adjointRep_precL {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D] (A : HomDendriform R D) :
    A.adjointRep.precL = A.prec := rfl

/-- Left `succ` action of `HomDendriform.adjointRep`. -/
@[simp, grind =]
theorem HomDendriform.adjointRep_succL {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D] (A : HomDendriform R D) :
    A.adjointRep.succL = A.succ := rfl

/-- Right `prec` action of `HomDendriform.adjointRep`. -/
@[simp, grind =]
theorem HomDendriform.adjointRep_precR {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D] (A : HomDendriform R D) :
    A.adjointRep.precR = A.prec := rfl

/-- Right `succ` action of `HomDendriform.adjointRep`. -/
@[simp, grind =]
theorem HomDendriform.adjointRep_succR {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D] (A : HomDendriform R D) :
    A.adjointRep.succR = A.succ := rfl

end HomDendriformRep

/-! ### 4. Hom-Diassociative Algebras -/

section HomDiassociative

/-- A *Hom-diassociative algebra* over a commutative ring `R` is a Hom-module `(D, α)` equipped
with two `R`-bilinear operations `⊣` (`dashv`) and `⊢` (`vdash`) satisfying the five twisted
diassociative identities `(eq4)`–`(eq8)`. -/
@[ext]
structure HomDiassociative (R : Type u) (D : Type v) [CommRing R] [AddCommGroup D] [Module R D]
    extends HomModule R D where
  /-- Left Hom-diassociative product `x ⊣ y`. -/
  dashv : D →ₗ[R] D →ₗ[R] D
  /-- Right Hom-diassociative product `x ⊢ y`. -/
  vdash : D →ₗ[R] D →ₗ[R] D
  /-- Axiom `(eq4)`: `(x ⊣ y) ⊣ α(z) = α(x) ⊣ (y ⊣ z)`. -/
  dashv_dashv' : ∀ x y z : D, dashv (dashv x y) (twist z) = dashv (twist x) (dashv y z)
  /-- Axiom `(eq5)`: `(x ⊣ y) ⊣ α(z) = α(x) ⊣ (y ⊢ z)`. -/
  dashv_vdash' : ∀ x y z : D, dashv (dashv x y) (twist z) = dashv (twist x) (vdash y z)
  /-- Axiom `(eq6)`: `(x ⊢ y) ⊣ α(z) = α(x) ⊢ (y ⊣ z)`. -/
  vdash_dashv' : ∀ x y z : D, dashv (vdash x y) (twist z) = vdash (twist x) (dashv y z)
  /-- Axiom `(eq7)`: `(x ⊣ y) ⊢ α(z) = α(x) ⊢ (y ⊢ z)`. -/
  dashv_vdash_right' : ∀ x y z : D, vdash (dashv x y) (twist z) = vdash (twist x) (vdash y z)
  /-- Axiom `(eq8)`: `(x ⊢ y) ⊢ α(z) = α(x) ⊢ (y ⊢ z)`. -/
  vdash_vdash' : ∀ x y z : D, vdash (vdash x y) (twist z) = vdash (twist x) (vdash y z)

namespace HomDiassociative

variable {R : Type u} [CommRing R]
variable {D : Type v} [AddCommGroup D] [Module R D]

/-- Axiom `(eq4)` on `A`. -/
theorem dashv_dashv (A : HomDiassociative R D) (x y z : D) :
    A.dashv (A.dashv x y) (A.twist z) = A.dashv (A.twist x) (A.dashv y z) :=
  A.dashv_dashv' x y z

/-- Axiom `(eq5)` on `A`. -/
theorem dashv_vdash (A : HomDiassociative R D) (x y z : D) :
    A.dashv (A.dashv x y) (A.twist z) = A.dashv (A.twist x) (A.vdash y z) :=
  A.dashv_vdash' x y z

/-- Axiom `(eq6)` on `A`. -/
theorem vdash_dashv (A : HomDiassociative R D) (x y z : D) :
    A.dashv (A.vdash x y) (A.twist z) = A.vdash (A.twist x) (A.dashv y z) :=
  A.vdash_dashv' x y z

/-- Axiom `(eq7)` on `A`. -/
theorem dashv_vdash_right (A : HomDiassociative R D) (x y z : D) :
    A.vdash (A.dashv x y) (A.twist z) = A.vdash (A.twist x) (A.vdash y z) :=
  A.dashv_vdash_right' x y z

/-- Axiom `(eq8)` on `A`. -/
theorem vdash_vdash (A : HomDiassociative R D) (x y z : D) :
    A.vdash (A.vdash x y) (A.twist z) = A.vdash (A.twist x) (A.vdash y z) :=
  A.vdash_vdash' x y z

variable (R D) in
/-- The zero Hom-diassociative algebra on `D`. -/
def zero : HomDiassociative R D where
  twist := LinearMap.id
  dashv := 0
  vdash := 0
  dashv_dashv' _ _ _ := by simp
  dashv_vdash' _ _ _ := by simp
  vdash_dashv' _ _ _ := by simp
  dashv_vdash_right' _ _ _ := by simp
  vdash_vdash' _ _ _ := by simp

/-- Evaluation of the twist map on `HomDiassociative.zero`. -/
@[simp, grind =]
theorem zero_twist (x : D) : (HomDiassociative.zero R D).twist x = x := rfl

/-- Evaluation of `dashv` on `HomDiassociative.zero`. -/
@[simp, grind =]
theorem zero_dashv (x y : D) : (HomDiassociative.zero R D).dashv x y = 0 := rfl

/-- Evaluation of `vdash` on `HomDiassociative.zero`. -/
@[simp, grind =]
theorem zero_vdash (x y : D) : (HomDiassociative.zero R D).vdash x y = 0 := rfl

/-- Inhabited instance on `HomDiassociative R D`. -/
instance instInhabited : Inhabited (HomDiassociative R D) := ⟨HomDiassociative.zero R D⟩

end HomDiassociative

/-- A morphism of Hom-diassociative algebras `T : A → B` is a Hom-module morphism preserving
`dashv` and `vdash`. -/
@[ext]
structure HomDiassociativeHom {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D]
    {D' : Type w} [AddCommGroup D'] [Module R D']
    (A : HomDiassociative R D) (B : HomDiassociative R D')
    extends HomModuleHom A.toHomModule B.toHomModule where
  /-- Preservation of `dashv`: `T (x ⊣ y) = T x ⊣' T y`. -/
  map_dashv' : ∀ x y : D, toLinearMap (A.dashv x y) = B.dashv (toLinearMap x) (toLinearMap y)
  /-- Preservation of `vdash`: `T (x ⊢ y) = T x ⊢' T y`. -/
  map_vdash' : ∀ x y : D, toLinearMap (A.vdash x y) = B.vdash (toLinearMap x) (toLinearMap y)

namespace HomDiassociativeHom

variable {R : Type u} [CommRing R]
variable {D : Type v} [AddCommGroup D] [Module R D]
variable {D' : Type w} [AddCommGroup D'] [Module R D']
variable {D'' : Type*} [AddCommGroup D''] [Module R D'']
variable {A : HomDiassociative R D} {B : HomDiassociative R D'} {C : HomDiassociative R D''}

/-- Coercion of a Hom-diassociative morphism to a function `D → D'`. -/
instance : FunLike (HomDiassociativeHom A B) D D' where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g
    congr
    exact HomModuleHom.ext (LinearMap.ext fun x ↦ congrFun h x)

/-- Coercion to `HomModuleHom` agrees with coercion to functions. -/
@[simp, grind =] theorem coe_toHomModuleHom (f : HomDiassociativeHom A B) (x : D) :
    f.toHomModuleHom x = f x := rfl
/-- A Hom-diassociative morphism preserves `dashv`. -/
@[simp, grind =] theorem map_dashv (f : HomDiassociativeHom A B) (x y : D) :
    f (A.dashv x y) = B.dashv (f x) (f y) := f.map_dashv' x y
/-- A Hom-diassociative morphism preserves `vdash`. -/
@[simp, grind =] theorem map_vdash (f : HomDiassociativeHom A B) (x y : D) :
    f (A.vdash x y) = B.vdash (f x) (f y) := f.map_vdash' x y
/-- A Hom-diassociative morphism commutes with the twisting maps. -/
@[simp, grind =] theorem map_twist (f : HomDiassociativeHom A B) (x : D) :
    f (A.twist x) = B.twist (f x) := f.map_twist' x
/-- A Hom-diassociative morphism preserves addition. -/
@[simp] theorem map_add (f : HomDiassociativeHom A B) (x y : D) : f (x + y) = f x + f y :=
  f.toLinearMap.map_add x y
/-- A Hom-diassociative morphism preserves zero. -/
@[simp] theorem map_zero (f : HomDiassociativeHom A B) : f 0 = 0 := f.toLinearMap.map_zero
/-- A Hom-diassociative morphism preserves negation. -/
@[simp] theorem map_neg (f : HomDiassociativeHom A B) (x : D) : f (-x) = -f x :=
  f.toLinearMap.map_neg x
/-- A Hom-diassociative morphism preserves subtraction. -/
@[simp] theorem map_sub (f : HomDiassociativeHom A B) (x y : D) : f (x - y) = f x - f y :=
  f.toLinearMap.map_sub x y
/-- A Hom-diassociative morphism preserves scalar multiplication. -/
@[simp] theorem map_smul (f : HomDiassociativeHom A B) (r : R) (x : D) : f (r • x) = r • f x :=
  f.toLinearMap.map_smul r x

/-- Identity Hom-diassociative morphism. -/
def id (A : HomDiassociative R D) : HomDiassociativeHom A A where
  toHomModuleHom := HomModuleHom.id A.toHomModule
  map_dashv' _ _ := rfl
  map_vdash' _ _ := rfl

/-- Evaluation of the identity Hom-diassociative morphism. -/
@[simp, grind =] theorem id_apply (A : HomDiassociative R D) (x : D) :
    HomDiassociativeHom.id A x = x := rfl

/-- Composition of Hom-diassociative morphisms. -/
def comp (g : HomDiassociativeHom B C) (f : HomDiassociativeHom A B) :
    HomDiassociativeHom A C where
  toHomModuleHom := g.toHomModuleHom.comp f.toHomModuleHom
  map_dashv' x y := by change g (f (A.dashv x y)) = _; simp
  map_vdash' x y := by change g (f (A.vdash x y)) = _; simp

/-- Evaluation of a composition of Hom-diassociative morphisms. -/
@[simp, grind =] theorem comp_apply (g : HomDiassociativeHom B C) (f : HomDiassociativeHom A B)
    (x : D) : (g.comp f) x = g (f x) := rfl

end HomDiassociativeHom

/-- An isomorphism (equivalence) of Hom-diassociative algebras. -/
@[ext]
structure HomDiassociativeEquiv {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D]
    {D' : Type w} [AddCommGroup D'] [Module R D']
    (A : HomDiassociative R D) (B : HomDiassociative R D')
    extends HomModuleEquiv A.toHomModule B.toHomModule where
  /-- Preservation of `dashv`. -/
  map_dashv' : ∀ x y : D, toLinearEquiv (A.dashv x y) = B.dashv (toLinearEquiv x) (toLinearEquiv y)
  /-- Preservation of `vdash`. -/
  map_vdash' : ∀ x y : D, toLinearEquiv (A.vdash x y) = B.vdash (toLinearEquiv x) (toLinearEquiv y)

namespace HomDiassociativeEquiv

variable {R : Type u} [CommRing R]
variable {D : Type v} [AddCommGroup D] [Module R D]
variable {D' : Type w} [AddCommGroup D'] [Module R D']
variable {A : HomDiassociative R D} {B : HomDiassociative R D'}

/-- Coercion of a Hom-diassociative equivalence to a function `D → D'`. -/
instance : FunLike (HomDiassociativeEquiv A B) D D' where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂
    congr
    exact HomModuleEquiv.ext (LinearEquiv.ext fun x ↦ congrFun h x)

/-- Underlying Hom-diassociative morphism of an equivalence. -/
def toHomDiassociativeHom (e : HomDiassociativeEquiv A B) : HomDiassociativeHom A B where
  toHomModuleHom := e.toHomModuleEquiv.toHomModuleHom
  map_dashv' := e.map_dashv'
  map_vdash' := e.map_vdash'

/-- Evaluation of `toHomDiassociativeHom`. -/
@[simp, grind =] theorem toHomDiassociativeHom_apply (e : HomDiassociativeEquiv A B) (x : D) :
    e.toHomDiassociativeHom x = e x := rfl
/-- Commutation with the twisting maps. -/
@[simp, grind =] theorem map_twist (e : HomDiassociativeEquiv A B) (x : D) :
    e (A.twist x) = B.twist (e x) := e.map_twist' x
/-- Preservation of `dashv`. -/
@[simp, grind =] theorem map_dashv (e : HomDiassociativeEquiv A B) (x y : D) :
    e (A.dashv x y) = B.dashv (e x) (e y) := e.map_dashv' x y
/-- Preservation of `vdash`. -/
@[simp, grind =] theorem map_vdash (e : HomDiassociativeEquiv A B) (x y : D) :
    e (A.vdash x y) = B.vdash (e x) (e y) := e.map_vdash' x y

/-- Inverse of a Hom-diassociative equivalence. -/
def symm (e : HomDiassociativeEquiv A B) : HomDiassociativeEquiv B A where
  toHomModuleEquiv := e.toHomModuleEquiv.symm
  map_dashv' x y := e.toLinearEquiv.injective (by
    have h1 := e.toLinearEquiv.apply_symm_apply (B.dashv x y)
    have h2 := e.toLinearEquiv.apply_symm_apply x
    have h3 := e.toLinearEquiv.apply_symm_apply y
    change e.toLinearEquiv (e.toLinearEquiv.symm (B.dashv x y)) =
      e.toLinearEquiv (A.dashv (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [h1, e.map_dashv', h2, h3])
  map_vdash' x y := e.toLinearEquiv.injective (by
    have h1 := e.toLinearEquiv.apply_symm_apply (B.vdash x y)
    have h2 := e.toLinearEquiv.apply_symm_apply x
    have h3 := e.toLinearEquiv.apply_symm_apply y
    change e.toLinearEquiv (e.toLinearEquiv.symm (B.vdash x y)) =
      e.toLinearEquiv (A.vdash (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [h1, e.map_vdash', h2, h3])

/-- Left inverse identity for `HomDiassociativeEquiv.symm`. -/
@[simp, grind =] theorem symm_apply_apply (e : HomDiassociativeEquiv A B) (x : D) :
    e.symm (e x) = x := e.toLinearEquiv.symm_apply_apply x
/-- Right inverse identity for `HomDiassociativeEquiv.symm`. -/
@[simp, grind =] theorem apply_symm_apply (e : HomDiassociativeEquiv A B) (y : D') :
    e (e.symm y) = y := e.toLinearEquiv.apply_symm_apply y

/-- A bijective Hom-diassociative morphism defines a Hom-diassociative equivalence. -/
noncomputable def ofBijective (f : HomDiassociativeHom A B) (hf : Function.Bijective f) :
    HomDiassociativeEquiv A B where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_twist' := f.map_twist'
  map_dashv' := f.map_dashv'
  map_vdash' := f.map_vdash'

/-- Evaluation of `HomDiassociativeEquiv.ofBijective`. -/
@[simp, grind =] theorem ofBijective_apply (f : HomDiassociativeHom A B)
    (hf : Function.Bijective f) (x : D) : ofBijective f hf x = f x := rfl

end HomDiassociativeEquiv

end HomDiassociative

/-! ### 5. Hom-Associative Algebras and Averaging Operators -/

section HomAssociative

/-- A general (not necessarily multiplicative) *Hom-associative algebra* `(D, μ, α)` over a
commutative ring `R`, satisfying `μ (μ x y) (α z) = μ (α x) (μ y z)` for all `x, y, z`. -/
@[ext]
structure HomAssociative (R : Type u) (D : Type v) [CommRing R] [AddCommGroup D] [Module R D]
    extends HomModule R D where
  /-- The `R`-bilinear multiplication `μ : D × D → D`. -/
  mul : D →ₗ[R] D →ₗ[R] D
  /-- Hom-associativity: `(x * y) * α(z) = α(x) * (y * z)`. -/
  hom_assoc' : ∀ x y z : D, mul (mul x y) (twist z) = mul (twist x) (mul y z)

namespace HomAssociative

variable {R : Type u} [CommRing R]
variable {D : Type v} [AddCommGroup D] [Module R D]

/-- Hom-associativity identity on `A`. -/
theorem hom_assoc (A : HomAssociative R D) (x y z : D) :
    A.mul (A.mul x y) (A.twist z) = A.mul (A.twist x) (A.mul y z) :=
  A.hom_assoc' x y z

/-- A Hom-associative algebra `(D, μ, α)` is *multiplicative* if `α (x * y) = α(x) * α(y)`. -/
class IsMultiplicative (A : HomAssociative R D) : Prop where
  /-- Multiplicativity of the twisting map: `α (x * y) = α(x) * α(y)`. -/
  map_mul : ∀ x y : D, A.twist (A.mul x y) = A.mul (A.twist x) (A.twist y)

/-- Characterization of `HomAssociative.IsMultiplicative`. -/
@[simp, grind =]
theorem isMultiplicative_iff (A : HomAssociative R D) :
    A.IsMultiplicative ↔ ∀ x y : D, A.twist (A.mul x y) = A.mul (A.twist x) (A.twist y) :=
  ⟨fun h ↦ h.map_mul, fun h ↦ ⟨h⟩⟩

/-- Convert a multiplicative `HomAlgebra` satisfying `IsHomAssociative` into a `HomAssociative`
algebra. -/
def ofHomAlgebra (H : HomAlgebra R D) [H.IsHomAssociative] : HomAssociative R D where
  twist := H.twist
  mul := H.mul
  hom_assoc' := HomAlgebra.IsHomAssociative.mul_mul_twist

/-- Every `HomAssociative` obtained from a `HomAlgebra` is multiplicative. -/
instance isMultiplicative_ofHomAlgebra (H : HomAlgebra R D) [H.IsHomAssociative] :
    (ofHomAlgebra H).IsMultiplicative where
  map_mul := H.map_mul

/-- Convert a multiplicative `HomAssociative` algebra into an upstream `HomAlgebra`. -/
def toHomAlgebra (A : HomAssociative R D) [A.IsMultiplicative] : HomAlgebra R D where
  twist := A.twist
  mul := A.mul
  map_mul' := IsMultiplicative.map_mul (A := A)

/-- The `HomAlgebra` associated to a multiplicative `HomAssociative` algebra is Hom-associative. -/
instance isHomAssociative_toHomAlgebra (A : HomAssociative R D) [A.IsMultiplicative] :
    A.toHomAlgebra.IsHomAssociative where
  homAssociator_eq_zero x y z := by
    rw [HomAlgebra.homAssociator_def, sub_eq_zero]; exact A.hom_assoc x y z

end HomAssociative

/-- Every Hom-dendriform algebra `(D, ≺, ≻, α)` splits a Hom-associative algebra `(D, *, α)`
with `x * y = x ≺ y + x ≻ y`. -/
def HomDendriform.toHomAssociative {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D]
    [Module R D] (A : HomDendriform R D) : HomAssociative R D where
  twist := A.twist
  mul := A.totalMul
  hom_assoc' x y z := by
    have h1 := (A.prec_prec x y z).symm
    have h2 := (A.succ_prec x y z).symm
    have h3 := (A.succ_succ x y z).symm
    simp only [HomDendriform.totalMul_apply, map_add, LinearMap.add_apply] at h1 h3 ⊢
    have h3' : A.succ (A.prec x y) (A.twist z) =
        A.succ (A.twist x) (A.succ y z) - A.succ (A.succ x y) (A.twist z) :=
      eq_sub_of_add_eq h3
    rw [h1, h2, h3']; abel

/-- Twist map of `HomDendriform.toHomAssociative`. -/
@[simp, grind =]
theorem HomDendriform.toHomAssociative_twist {R : Type u} [CommRing R] {D : Type v}
    [AddCommGroup D] [Module R D] (A : HomDendriform R D) :
    A.toHomAssociative.twist = A.twist := rfl

/-- Multiplication of `HomDendriform.toHomAssociative`. -/
@[simp, grind =]
theorem HomDendriform.toHomAssociative_mul {R : Type u} [CommRing R] {D : Type v}
    [AddCommGroup D] [Module R D] (A : HomDendriform R D) (x y : D) :
    A.toHomAssociative.mul x y = A.prec x y + A.succ x y := rfl

/-- Multiplicativity of `A` implies multiplicativity of `A.toHomAssociative`. -/
instance HomDendriform.IsMultiplicative.toHomAssociative {R : Type u} [CommRing R] {D : Type v}
    [AddCommGroup D] [Module R D] (A : HomDendriform R D) [A.IsMultiplicative] :
    A.toHomAssociative.IsMultiplicative where
  map_mul x y := by
    simp [IsMultiplicative.map_prec (A := A), IsMultiplicative.map_succ (A := A)]

namespace HomAssociative

variable {R : Type u} [CommRing R]
variable {D : Type v} [AddCommGroup D] [Module R D]

/-- A linear map `H : D →ₗ[R] D` is an *averaging operator* on a Hom-associative algebra `A` if it
commutes with `A.twist` and satisfies `H a * H b = H (H a * b) = H (a * H b)`. -/
class IsAveragingOp (A : HomAssociative R D) (H : D →ₗ[R] D) : Prop where
  /-- Commutation with the twisting map: `H (α x) = α (H x)`. -/
  comm_twist : ∀ x : D, H (A.twist x) = A.twist (H x)
  /-- Left averaging identity: `H a * H b = H (H a * b)`. -/
  map_mul_left : ∀ a b : D, A.mul (H a) (H b) = H (A.mul (H a) b)
  /-- Right averaging identity: `H a * H b = H (a * H b)`. -/
  map_mul_right : ∀ a b : D, A.mul (H a) (H b) = H (A.mul a (H b))

/-- Characterization of `HomAssociative.IsAveragingOp`. -/
@[simp, grind =]
theorem isAveragingOp_iff (A : HomAssociative R D) (H : D →ₗ[R] D) :
    A.IsAveragingOp H ↔
      (∀ x : D, H (A.twist x) = A.twist (H x)) ∧
      (∀ a b : D, A.mul (H a) (H b) = H (A.mul (H a) b)) ∧
      (∀ a b : D, A.mul (H a) (H b) = H (A.mul a (H b))) :=
  ⟨fun h ↦ ⟨h.comm_twist, h.map_mul_left, h.map_mul_right⟩, fun ⟨hc, hl, hr⟩ ↦ ⟨hc, hl, hr⟩⟩

/-- Aguiar's construction for Hom-algebras: an averaging operator `H` on a Hom-associative algebra
`(A, μ, α)` induces a Hom-diassociative algebra `(A, ⊣, ⊢, α)` with `a ⊣ b = μ(a, H b)` and
`a ⊢ b = μ(H a, b)`. -/
def toHomDiassociative (A : HomAssociative R D) (H : D →ₗ[R] D) [A.IsAveragingOp H] :
    HomDiassociative R D where
  twist := A.twist
  dashv := A.mul.compl₂ H
  vdash := A.mul.comp H
  dashv_dashv' x y z := by
    simp only [LinearMap.compl₂_apply, IsAveragingOp.comm_twist (A := A) (H := H)]
    rw [A.hom_assoc, ← IsAveragingOp.map_mul_right (A := A) (H := H)]
  dashv_vdash' x y z := by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply,
      IsAveragingOp.comm_twist (A := A) (H := H)]
    rw [A.hom_assoc, ← IsAveragingOp.map_mul_left (A := A) (H := H)]
  vdash_dashv' x y z := by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply,
      IsAveragingOp.comm_twist (A := A) (H := H)]
    rw [A.hom_assoc]
  dashv_vdash_right' x y z := by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply]
    rw [← IsAveragingOp.map_mul_right (A := A) (H := H), A.hom_assoc,
      ← IsAveragingOp.comm_twist (A := A) (H := H)]
  vdash_vdash' x y z := by
    simp only [LinearMap.comp_apply]
    rw [← IsAveragingOp.map_mul_left (A := A) (H := H), A.hom_assoc,
      ← IsAveragingOp.comm_twist (A := A) (H := H)]

/-- Evaluation of the twist map on `HomAssociative.toHomDiassociative`. -/
@[simp, grind =]
theorem toHomDiassociative_twist (A : HomAssociative R D) (H : D →ₗ[R] D)
    [A.IsAveragingOp H] : (A.toHomDiassociative H).twist = A.twist := rfl

/-- Evaluation of `dashv` on `HomAssociative.toHomDiassociative`. -/
@[simp, grind =]
theorem toHomDiassociative_dashv (A : HomAssociative R D) (H : D →ₗ[R] D)
    [A.IsAveragingOp H] (a b : D) : (A.toHomDiassociative H).dashv a b = A.mul a (H b) := rfl

/-- Evaluation of `vdash` on `HomAssociative.toHomDiassociative`. -/
@[simp, grind =]
theorem toHomDiassociative_vdash (A : HomAssociative R D) (H : D →ₗ[R] D)
    [A.IsAveragingOp H] (a b : D) : (A.toHomDiassociative H).vdash a b = A.mul (H a) b := rfl

end HomAssociative

end HomAssociative

/-! ### 6. Rota–Baxter Operators of Weight 0 on Hom-Diassociative Algebras -/

section RotaBaxterZero

namespace HomDiassociative

variable {R : Type u} [CommRing R]
variable {D : Type v} [AddCommGroup D] [Module R D]

/-- A linear operator `P : D →ₗ[R] D` on a Hom-diassociative algebra `(D, ⊣, ⊢, α)` is a
*Rota–Baxter operator of weight zero* if it commutes with `α` and satisfies the Rota–Baxter
identity of weight `0` for both `⊣` and `⊢`. -/
class IsRotaBaxterZero (A : HomDiassociative R D) (P : D →ₗ[R] D) : Prop where
  /-- Commutation with the twisting map: `P (α x) = α (P x)`. -/
  comm_twist : ∀ x : D, P (A.twist x) = A.twist (P x)
  /-- Rota–Baxter identity for `dashv`: `P x ⊣ P y = P (P x ⊣ y + x ⊣ P y)`. -/
  rb_dashv : ∀ x y : D, A.dashv (P x) (P y) = P (A.dashv (P x) y + A.dashv x (P y))
  /-- Rota–Baxter identity for `vdash`: `P x ⊢ P y = P (P x ⊢ y + x ⊢ P y)`. -/
  rb_vdash : ∀ x y : D, A.vdash (P x) (P y) = P (A.vdash (P x) y + A.vdash x (P y))

/-- Characterization of `HomDiassociative.IsRotaBaxterZero`. -/
@[simp, grind =]
theorem isRotaBaxterZero_iff (A : HomDiassociative R D) (P : D →ₗ[R] D) :
    A.IsRotaBaxterZero P ↔
      (∀ x : D, P (A.twist x) = A.twist (P x)) ∧
      (∀ x y : D, A.dashv (P x) (P y) = P (A.dashv (P x) y + A.dashv x (P y))) ∧
      (∀ x y : D, A.vdash (P x) (P y) = P (A.vdash (P x) y + A.vdash x (P y))) :=
  ⟨fun h ↦ ⟨h.comm_twist, h.rb_dashv, h.rb_vdash⟩, fun ⟨hc, hd, hv⟩ ↦ ⟨hc, hd, hv⟩⟩

/-- Any linear map `P` satisfying `A.IsRotaBaxterZero P` satisfies the 6-term Rota–Baxter identity
used in the double Hom-diassociative algebra. -/
private lemma rbDouble_axiom_aux {f₁ f₂ g₁ g₂ : D →ₗ[R] D →ₗ[R] D} (α P : D →ₗ[R] D)
    (hcomm : ∀ w, P (α w) = α (P w))
    (hrb1 : ∀ a b, f₁ (P a) (P b) = P (f₁ (P a) b + f₁ a (P b)))
    (hrb2 : ∀ a b, g₂ (P a) (P b) = P (g₂ (P a) b + g₂ a (P b)))
    (h1 : ∀ a b c, f₂ (f₁ a b) (α c) = g₁ (α a) (g₂ b c))
    (x y z : D) :
    f₂ (P (f₁ (P x) y + f₁ x (P y))) (α z) +
        f₂ (f₁ (P x) y + f₁ x (P y)) (P (α z)) =
      g₁ (P (α x)) (g₂ (P y) z + g₂ y (P z)) +
        g₁ (α x) (P (g₂ (P y) z + g₂ y (P z))) := by
  have hx := congrArg (f₂ · (α z)) (hrb1 x y)
  have hz := congrArg (g₁ (α x) ·) (hrb2 y z)
  rw [hcomm x, hcomm z]
  simp only [map_add, LinearMap.add_apply] at hx hz ⊢
  have hL : f₂ (P (f₁ (P x) y)) (α z) + f₂ (P (f₁ x (P y))) (α z) =
      g₁ (α (P x)) (g₂ (P y) z) := by
    rw [← h1 (P x) (P y) z, hx]
  have hR : g₁ (α x) (P (g₂ (P y) z)) + g₁ (α x) (P (g₂ y (P z))) =
      f₂ (f₁ x (P y)) (α (P z)) := by
    rw [h1 x (P y) (P z), hz]
  rw [hL, hR, h1 (P x) y (P z)]
  abel

/-- The *double Hom-diassociative algebra* `(D, ◁, ▷, α)` associated with a Rota–Baxter operator
`P` of weight `0` on `A`, with `x ◁ y = P x ⊣ y + x ⊣ P y` and `x ▷ y = P x ⊢ y + x ⊢ P y`. -/
def rbDouble (A : HomDiassociative R D) (P : D →ₗ[R] D) [A.IsRotaBaxterZero P] :
    HomDiassociative R D where
  twist := A.twist
  dashv := A.dashv.comp P + A.dashv.compl₂ P
  vdash := A.vdash.comp P + A.vdash.compl₂ P
  dashv_dashv' x y z := by
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply] using
      rbDouble_axiom_aux A.twist P (IsRotaBaxterZero.comm_twist (A := A))
        (IsRotaBaxterZero.rb_dashv (A := A)) (IsRotaBaxterZero.rb_dashv (A := A))
        A.dashv_dashv x y z
  dashv_vdash' x y z := by
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply] using
      rbDouble_axiom_aux A.twist P (IsRotaBaxterZero.comm_twist (A := A))
        (IsRotaBaxterZero.rb_dashv (A := A)) (IsRotaBaxterZero.rb_vdash (A := A))
        A.dashv_vdash x y z
  vdash_dashv' x y z := by
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply] using
      rbDouble_axiom_aux A.twist P (IsRotaBaxterZero.comm_twist (A := A))
        (IsRotaBaxterZero.rb_vdash (A := A)) (IsRotaBaxterZero.rb_dashv (A := A))
        A.vdash_dashv x y z
  dashv_vdash_right' x y z := by
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply] using
      rbDouble_axiom_aux A.twist P (IsRotaBaxterZero.comm_twist (A := A))
        (IsRotaBaxterZero.rb_dashv (A := A)) (IsRotaBaxterZero.rb_vdash (A := A))
        A.dashv_vdash_right x y z
  vdash_vdash' x y z := by
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply] using
      rbDouble_axiom_aux A.twist P (IsRotaBaxterZero.comm_twist (A := A))
        (IsRotaBaxterZero.rb_vdash (A := A)) (IsRotaBaxterZero.rb_vdash (A := A))
        A.vdash_vdash x y z

/-- Evaluation of the twist map of `HomDiassociative.rbDouble`. -/
@[simp, grind =]
theorem rbDouble_twist (A : HomDiassociative R D) (P : D →ₗ[R] D) [A.IsRotaBaxterZero P] :
    (A.rbDouble P).twist = A.twist := rfl

/-- Evaluation of `dashv` on `HomDiassociative.rbDouble`. -/
@[simp, grind =]
theorem rbDouble_dashv_apply (A : HomDiassociative R D) (P : D →ₗ[R] D) [A.IsRotaBaxterZero P]
    (x y : D) : (A.rbDouble P).dashv x y = A.dashv (P x) y + A.dashv x (P y) := rfl

/-- Evaluation of `vdash` on `HomDiassociative.rbDouble`. -/
@[simp, grind =]
theorem rbDouble_vdash_apply (A : HomDiassociative R D) (P : D →ₗ[R] D) [A.IsRotaBaxterZero P]
    (x y : D) : (A.rbDouble P).vdash x y = A.vdash (P x) y + A.vdash x (P y) := rfl

/-- Any Rota–Baxter operator `P` of weight `0` on `A` remains a Rota–Baxter operator of weight `0`
on the double Hom-diassociative algebra `A.rbDouble P`. -/
theorem isRotaBaxterZero_rbDouble (A : HomDiassociative R D) (P : D →ₗ[R] D)
    [A.IsRotaBaxterZero P] : (A.rbDouble P).IsRotaBaxterZero P where
  comm_twist := IsRotaBaxterZero.comm_twist (A := A) (P := P)
  rb_dashv x y := by
    simp only [rbDouble_dashv_apply, IsRotaBaxterZero.rb_dashv (A := A) (P := P), map_add]
  rb_vdash x y := by
    simp only [rbDouble_vdash_apply, IsRotaBaxterZero.rb_vdash (A := A) (P := P), map_add]

end HomDiassociative

end RotaBaxterZero

/-! ### 7. Example 1.9: 3-Dimensional Hom-Diassociative Algebra and Rota–Baxter Operators -/

section Example1_9

variable {K : Type*} [Field K]

/-- First 3-by-3 operator family `[[0, 0, 0], [0, 0, 0], [0, r₃₂, r₃₃]]` on `Fin 3 → K`. -/
def example1_9R1 (r32 r33 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  (Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 2, 1 => r32
    | 2, 2 => r33
    | _, _ => 0).toLin'

/-- Second 3-by-3 operator family `[[0, 0, 0], [0, 0, 0], [0, r₃₂, 0]]` on `Fin 3 → K`. -/
def example1_9R2 (r32 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  (Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 2, 1 => r32
    | _, _ => 0).toLin'

/-- Third 3-by-3 operator family `[[2 r₃₃, 0, 0], [0, 2 r₃₃, 0], [0, r₃₂, r₃₃]]` on `Fin 3 → K`. -/
def example1_9R3 (r32 r33 : K) : (Fin 3 → K) →ₗ[K] (Fin 3 → K) :=
  (Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => 2 * r33
    | 1, 1 => 2 * r33
    | 2, 1 => r32
    | 2, 2 => r33
    | _, _ => 0).toLin'

@[simp, grind =]
theorem example1_9R1_apply (r32 r33 : K) (x : Fin 3 → K) (i : Fin 3) :
    example1_9R1 r32 r33 x i = match i with
      | 0 => 0
      | 1 => 0
      | 2 => r32 * x 1 + r33 * x 2 := by
  simp only [example1_9R1, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply]
  fin_cases i <;> simp

@[simp, grind =]
theorem example1_9R2_apply (r32 : K) (x : Fin 3 → K) (i : Fin 3) :
    example1_9R2 r32 x i = match i with
      | 0 => 0
      | 1 => 0
      | 2 => r32 * x 1 := by
  simp only [example1_9R2, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply]
  fin_cases i <;> simp

@[simp, grind =]
theorem example1_9R3_apply (r32 r33 : K) (x : Fin 3 → K) (i : Fin 3) :
    example1_9R3 r32 r33 x i = match i with
      | 0 => 2 * r33 * x 0
      | 1 => 2 * r33 * x 1
      | 2 => r32 * x 1 + r33 * x 2 := by
  simp only [example1_9R3, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply]
  fin_cases i <;> simp

variable [CharZero K]

/-- Three-dimensional Hom-diassociative algebra over a field `K` of characteristic zero on
`Fin 3 → K` with twist parameter `a : K`. -/
def example1_9 (a : K) : HomDiassociative K (Fin 3 → K) where
  twist := (Matrix.of fun i j : Fin 3 ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => 1
    | 1, 1 => a
    | 2, 2 => 1
    | _, _ => 0).toLin'
  dashv := LinearMap.mk₂ K
    (fun x y i ↦ match i with
      | 0 => 0
      | 1 => 0
      | 2 => -(2 : K) * x 0 * y 1 + x 1 * y 0 + x 1 * y 1)
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
  vdash := LinearMap.mk₂ K
    (fun x y i ↦ match i with
      | 0 => 0
      | 1 => 0
      | 2 => (1 / 4 : K) * x 0 * y 0 + x 0 * y 1 + x 1 * y 1)
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> dsimp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> dsimp <;> ring)
  dashv_dashv' x y z := by
    ext i
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      LinearMap.mk₂_apply]
    fin_cases i <;> simp
  dashv_vdash' x y z := by
    ext i
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      LinearMap.mk₂_apply]
    fin_cases i <;> simp
  vdash_dashv' x y z := by
    ext i
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      LinearMap.mk₂_apply]
    fin_cases i <;> simp
  dashv_vdash_right' x y z := by
    ext i
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      LinearMap.mk₂_apply]
    fin_cases i <;> simp
  vdash_vdash' x y z := by
    ext i
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      LinearMap.mk₂_apply]
    fin_cases i <;> simp

/-- Evaluation of the twist map of `example1_9 a`. -/
@[simp, grind =]
theorem example1_9_twist_apply (a : K) (x : Fin 3 → K) (i : Fin 3) :
    (example1_9 a).twist x i = match i with
      | 0 => a * x 0 + x 1
      | 1 => a * x 1
      | 2 => x 2 := by
  simp only [example1_9, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply]
  fin_cases i <;> simp

/-- Evaluation of `dashv` on `example1_9 a`. -/
@[simp, grind =]
theorem example1_9_dashv_apply (a : K) (x y : Fin 3 → K) (i : Fin 3) :
    (example1_9 a).dashv x y i = match i with
      | 0 => 0
      | 1 => 0
      | 2 => -(2 : K) * x 0 * y 1 + x 1 * y 0 + x 1 * y 1 := by
  fin_cases i <;> simp [example1_9]

/-- Evaluation of `vdash` on `example1_9 a`. -/
@[simp, grind =]
theorem example1_9_vdash_apply (a : K) (x y : Fin 3 → K) (i : Fin 3) :
    (example1_9 a).vdash x y i = match i with
      | 0 => 0
      | 1 => 0
      | 2 => (1 / 4 : K) * x 0 * y 0 + x 0 * y 1 + x 1 * y 1 := by
  fin_cases i <;> simp [example1_9]

/-- Basis table check for `example1_9 a`: `e₀ ⊣ e₁ = -2 • e₂`, `e₁ ⊣ e₀ = e₂`, `e₁ ⊣ e₁ = e₂`,
`e₀ ⊢ e₀ = (1/4) • e₂`, `e₀ ⊢ e₁ = e₂`, `e₁ ⊢ e₁ = e₂`. -/
theorem example1_9_basis_table (a : K) :
    (example1_9 a).dashv (basis3 K 0) (basis3 K 1) = (-(2 : K)) • basis3 K 2 ∧
    (example1_9 a).dashv (basis3 K 1) (basis3 K 0) = basis3 K 2 ∧
    (example1_9 a).dashv (basis3 K 1) (basis3 K 1) = basis3 K 2 ∧
    (example1_9 a).vdash (basis3 K 0) (basis3 K 0) = (1 / 4 : K) • basis3 K 2 ∧
    (example1_9 a).vdash (basis3 K 0) (basis3 K 1) = basis3 K 2 ∧
    (example1_9 a).vdash (basis3 K 1) (basis3 K 1) = basis3 K 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- `example1_9R1 r32 r33` satisfies the Rota–Baxter identities of weight `0` for `dashv` and
`vdash` unconditionally. -/
theorem example1_9R1_rb (a r32 r33 : K) :
    (∀ x y : Fin 3 → K,
      (example1_9 a).dashv (example1_9R1 r32 r33 x) (example1_9R1 r32 r33 y) =
        example1_9R1 r32 r33
          ((example1_9 a).dashv (example1_9R1 r32 r33 x) y +
            (example1_9 a).dashv x (example1_9R1 r32 r33 y))) ∧
    (∀ x y : Fin 3 → K,
      (example1_9 a).vdash (example1_9R1 r32 r33 x) (example1_9R1 r32 r33 y) =
        example1_9R1 r32 r33
          ((example1_9 a).vdash (example1_9R1 r32 r33 x) y +
            (example1_9 a).vdash x (example1_9R1 r32 r33 y))) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- `example1_9R2 r32` satisfies the Rota–Baxter identities of weight `0` for `dashv` and
`vdash` unconditionally. -/
theorem example1_9R2_rb (a r32 : K) :
    (∀ x y : Fin 3 → K,
      (example1_9 a).dashv (example1_9R2 r32 x) (example1_9R2 r32 y) =
        example1_9R2 r32
          ((example1_9 a).dashv (example1_9R2 r32 x) y +
            (example1_9 a).dashv x (example1_9R2 r32 y))) ∧
    (∀ x y : Fin 3 → K,
      (example1_9 a).vdash (example1_9R2 r32 x) (example1_9R2 r32 y) =
        example1_9R2 r32
          ((example1_9 a).vdash (example1_9R2 r32 x) y +
            (example1_9 a).vdash x (example1_9R2 r32 y))) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> ext i <;> fin_cases i <;> simp

/-- `example1_9R3 r32 r33` satisfies the Rota–Baxter identities of weight `0` for `dashv` and
`vdash` unconditionally. -/
theorem example1_9R3_rb (a r32 r33 : K) :
    (∀ x y : Fin 3 → K,
      (example1_9 a).dashv (example1_9R3 r32 r33 x) (example1_9R3 r32 r33 y) =
        example1_9R3 r32 r33
          ((example1_9 a).dashv (example1_9R3 r32 r33 x) y +
            (example1_9 a).dashv x (example1_9R3 r32 r33 y))) ∧
    (∀ x y : Fin 3 → K,
      (example1_9 a).vdash (example1_9R3 r32 r33 x) (example1_9R3 r32 r33 y) =
        example1_9R3 r32 r33
          ((example1_9 a).vdash (example1_9R3 r32 r33 x) y +
            (example1_9 a).vdash x (example1_9R3 r32 r33 y))) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> ext i <;> fin_cases i <;> simp <;> ring

/-- Exact Rota–Baxter characterization for `example1_9R1 r32 r33` on `example1_9 a`: it is a
Rota–Baxter operator of weight `0` if and only if `(a - 1) * r32 = 0`. -/
theorem example1_9R1_isRotaBaxterZero_iff (a r32 r33 : K) :
    (example1_9 a).IsRotaBaxterZero (example1_9R1 r32 r33) ↔ (a - 1) * r32 = 0 := by
  have ⟨hd, hv⟩ := example1_9R1_rb (K := K) a r32 r33
  rw [HomDiassociative.isRotaBaxterZero_iff]
  refine ⟨fun ⟨hc, _⟩ ↦ ?_, fun h ↦ ⟨fun x ↦ ?_, hd, hv⟩⟩
  · have h2 := congrFun (hc (basis3 K 1)) 2
    simp only [example1_9R1_apply, example1_9_twist_apply, basis3_apply] at h2
    norm_num at h2
    linear_combination h2
  · ext i
    fin_cases i <;> simp only [example1_9R1_apply, example1_9_twist_apply]
    · simp
    · simp
    · linear_combination x 1 * h

/-- Exact Rota–Baxter characterization for `example1_9R2 r32` on `example1_9 a`: it is a
Rota–Baxter operator of weight `0` if and only if `(a - 1) * r32 = 0`. -/
theorem example1_9R2_isRotaBaxterZero_iff (a r32 : K) :
    (example1_9 a).IsRotaBaxterZero (example1_9R2 r32) ↔ (a - 1) * r32 = 0 := by
  have ⟨hd, hv⟩ := example1_9R2_rb (K := K) a r32
  rw [HomDiassociative.isRotaBaxterZero_iff]
  refine ⟨fun ⟨hc, _⟩ ↦ ?_, fun h ↦ ⟨fun x ↦ ?_, hd, hv⟩⟩
  · have h2 := congrFun (hc (basis3 K 1)) 2
    simp only [example1_9R2_apply, example1_9_twist_apply, basis3_apply] at h2
    norm_num at h2
    linear_combination h2
  · ext i
    fin_cases i <;> simp only [example1_9R2_apply, example1_9_twist_apply]
    · simp
    · simp
    · linear_combination x 1 * h

/-- Exact Rota–Baxter characterization for `example1_9R3 r32 r33` on `example1_9 a`: it is a
Rota–Baxter operator of weight `0` if and only if `(a - 1) * r32 = 0`. -/
theorem example1_9R3_isRotaBaxterZero_iff (a r32 r33 : K) :
    (example1_9 a).IsRotaBaxterZero (example1_9R3 r32 r33) ↔ (a - 1) * r32 = 0 := by
  have ⟨hd, hv⟩ := example1_9R3_rb (K := K) a r32 r33
  rw [HomDiassociative.isRotaBaxterZero_iff]
  refine ⟨fun ⟨hc, _⟩ ↦ ?_, fun h ↦ ⟨fun x ↦ ?_, hd, hv⟩⟩
  · have h2 := congrFun (hc (basis3 K 1)) 2
    simp only [example1_9R3_apply, example1_9_twist_apply, basis3_apply] at h2
    norm_num at h2
    linear_combination h2
  · ext i
    fin_cases i <;> simp only [example1_9R3_apply, example1_9_twist_apply]
    · ring
    · ring
    · linear_combination x 1 * h

/-- For `a ≠ 1` and `r32 ≠ 0`, `example1_9R1 r32 r33`, `example1_9R2 r32`, and
`example1_9R3 r32 r33` satisfy the bilinear Rota–Baxter identities on `example1_9 a` yet fail to
commute with `α` (so none is a weight-0 Rota–Baxter operator). -/
theorem example1_9_not_isRotaBaxterZero_of_ne (a r32 r33 : K) (ha : a ≠ 1) (hr : r32 ≠ 0) :
    ¬ (example1_9 a).IsRotaBaxterZero (example1_9R1 r32 r33) ∧
    ¬ (example1_9 a).IsRotaBaxterZero (example1_9R2 r32) ∧
    ¬ (example1_9 a).IsRotaBaxterZero (example1_9R3 r32 r33) := by
  have hne : (a - 1) * r32 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr ha) hr
  refine ⟨?_, ?_, ?_⟩
  · rw [example1_9R1_isRotaBaxterZero_iff]; exact hne
  · rw [example1_9R2_isRotaBaxterZero_iff]; exact hne
  · rw [example1_9R3_isRotaBaxterZero_iff]; exact hne

end Example1_9

section AveragingErratum

/-- On `ℚ × ℚ` with componentwise multiplication `μ((u₁, v₁), (u₂, v₂)) = (u₁ u₂, v₁ v₂)` and
multiplicative twist `α(u, v) = (u, 0)`, the linear map `H(u, v) = (u, u)` satisfies
`H a * H b = H (H a * b) = H (a * H b)` everywhere yet fails `H ∘ α = α ∘ H`, and the induced
operations `a ⊣ b = a * H b` and `a ⊢ b = H a * b` fail `(x ⊣ y) ⊣ α z = α x ⊣ (y ⊣ z)` at
`x = (0, 1)`, `y = (1, 0)`, `z = (1, 0)`. -/
theorem averaging_without_comm_fails_dashv_dashv :
    ∃ (A : HomAssociative ℚ (ℚ × ℚ)) (H : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ)),
      A.IsMultiplicative ∧
      (∀ a b, A.mul (H a) (H b) = H (A.mul (H a) b)) ∧
      (∀ a b, A.mul (H a) (H b) = H (A.mul a (H b))) ∧
      ∃ x y z : ℚ × ℚ,
        A.mul (A.mul x (H y)) (H (A.twist z)) ≠
          A.mul (A.twist x) (H (A.mul y (H z))) := by
  let α : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun p ↦ (p.1, 0)
      map_add' := fun p q ↦ by ext <;> simp
      map_smul' := fun c p ↦ by ext <;> simp }
  let μ : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    LinearMap.mk₂ ℚ (fun p q ↦ (p.1 * q.1, p.2 * q.2))
      (fun p₁ p₂ q ↦ by ext <;> simp <;> ring)
      (fun c p q ↦ by ext <;> simp <;> ring)
      (fun p q₁ q₂ ↦ by ext <;> simp <;> ring)
      (fun c p q ↦ by ext <;> simp <;> ring)
  let A : HomAssociative ℚ (ℚ × ℚ) :=
    { twist := α
      mul := μ
      hom_assoc' := fun x y z ↦ by
        ext <;> simp [α, μ]; ring }
  let H : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun p ↦ (p.1, p.1)
      map_add' := fun p q ↦ by ext <;> simp
      map_smul' := fun c p ↦ by ext <;> simp }
  refine ⟨A, H, ⟨fun x y ↦ by ext <;> simp [A, α, μ]⟩, ?_, ?_, (0, 1), (1, 0), (1, 0), ?_⟩
  · intro a b; ext <;> simp [A, H, μ]
  · intro a b; ext <;> simp [A, H, μ]
  · simp [A, H, α, μ]

end AveragingErratum

end Papers.arxiv_2601_00040
