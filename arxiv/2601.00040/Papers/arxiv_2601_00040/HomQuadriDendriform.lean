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

public import Papers.arxiv_2601_00040.HomDendriform
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hom-Quadri-Dendriform Algebras and Relative Averaging (`arXiv:2601.00040v2`, Section 2)

Formalization of Section 2 of A. Hamdouni, I. Basdouri, M. Jendoubi, and A. Z. A. Damdji,
*Splitting of operations for Hom-diassociative and Hom-triassociative Algebras*
(`arXiv:2601.00040v2`, `Homquadri_six_dendriformVersion2.tex`):

## Main declarations

- `HomQuadriDendriform`, `HomQuadriDendriform.IsMultiplicative`, `HomQuadriDendriform.zero`
- `HomDendriform.toHomQuadriDendriform`, `HomQuadriDendriform.toHomDendriform`
- `HomQuadriDendriformHom`, `HomQuadriDendriformEquiv`, `HomQuadriDendriform.toHomDiassociative`
- `HomQuadriDendriform.IsSubalgebra`, `HomQuadriDendriform.IsIdeal`
- `HomQuadriDendriform.diffIdeal`, `HomQuadriDendriform.isIdeal_diffIdeal`,
  `HomQuadriDendriform.quotDendriform`
- `HomQuadriDendriform.prod`, `isHomQuadriDendriformHom_iff_isSubalgebra_graph`
- `HomDendriformRep.hemiSemidirect`, `HomDendriformRep.IsRelativeAveragingOp`,
  `HomDendriform.IsAveragingOp`, `AveragingHomDendriform`
- `isRelativeAveragingOp_iff_isSubalgebra_graph`, `HomDendriformRep.toHomQuadriDendriform`,
  `HomDendriform.averagingToHomQuadriDendriform`
- `HomQuadriDendriform.quotRep`, `HomQuadriDendriform.isRelativeAveragingOp_quotMkQ`

## Source correspondence

- `Homquadri_six_dendriformVersion2.tex` (Section 2):
  - `\label{d8}` — `HomQuadriDendriform`, `HomQuadriDendriform.IsMultiplicative`,
    `HomDendriform.toHomQuadriDendriform`
  - Definition 2.2 — `HomQuadriDendriformHom`, `HomQuadriDendriformEquiv`
  - `\label{qpro}` — `HomQuadriDendriform.toHomDiassociative`
  - `\label{d9}` — `HomQuadriDendriform.IsSubalgebra`, `HomQuadriDendriform.IsIdeal`
  - `\label{exemple3.5}` — `HomQuadriDendriform.diffIdeal`,
    `diffIdeal_eq_bot_iff_eq_toHomQuadriDendriform`, `HomQuadriDendriform.isIdeal_diffIdeal`,
    `HomQuadriDendriform.quotDendriform`
  - Proposition 2.6 — `HomQuadriDendriform.prod`, `isHomQuadriDendriformHom_iff_isSubalgebra_graph`
  - `\label{rpro}` — `HomDendriformRep.hemiSemidirect`
  - `\label{d10}` / `\label{d11}` — `HomDendriformRep.IsRelativeAveragingOp`,
    `HomDendriform.IsAveragingOp`, `AveragingHomDendriform`
  - Theorem 2.10 — `isRelativeAveragingOp_iff_isSubalgebra_graph`
  - `\label{prop3.11}` / Corollary 2.12 — `HomDendriformRep.toHomQuadriDendriform`,
    `HomDendriformRep.averagingToQuadriHom`, `HomDendriform.averagingToHomQuadriDendriform`,
    `HomDendriform.averagingToQuadriHom`
  - Theorem 2.13 — `HomQuadriDendriform.quotRep`,
    `HomQuadriDendriform.isRelativeAveragingOp_quotMkQ`

## Formalization Notes

1. Example `\label{exemple3.5}` (lines 377–391) requires `∀ z ∈ I_D, α(z) ∈ I_D` (even for
   invertible `α`, cf. `diffIdeal_not_twist_invariant_ex`) and surjectivity of `α` (even when `D`
   is multiplicative and `α(I_D) ⊆ I_D`, cf. `diffIdeal_not_ideal_of_nonSurj_ex`).
2. Theorem 2.13 (lines 537–578) requires surjectivity of `α` for `quotRep` on `D / I_D` to be
   well-defined (even when `D` is multiplicative and `I_D` is an `α`-invariant ideal, cf.
   `quotRep_not_wellDefined_of_nonSurj`).
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2601_00040

/-! ### 1. Hom-Quadri-Dendriform Algebras -/

section HomQuadriDendriform

/-- A *Hom-quadri-dendriform algebra* over a commutative ring `R` is a Hom-module `(D, α)` equipped
with four `R`-bilinear operations `≺_⊢`, `≺_⊣`, `≻_⊢`, `≻_⊣` satisfying `(Hq1)`–`(Hq11)` (without
assuming multiplicativity of `α`). -/
@[ext]
structure HomQuadriDendriform (R : Type u) (D : Type v) [CommRing R] [AddCommGroup D] [Module R D]
    extends HomModule R D where
  /-- Operation `x ≺_⊢ y`. -/
  precVdash : D →ₗ[R] D →ₗ[R] D
  /-- Operation `x ≺_⊣ y`. -/
  precDashv : D →ₗ[R] D →ₗ[R] D
  /-- Operation `x ≻_⊢ y`. -/
  succVdash : D →ₗ[R] D →ₗ[R] D
  /-- Operation `x ≻_⊣ y`. -/
  succDashv : D →ₗ[R] D →ₗ[R] D
  /-- First part of `(Hq1)`: `(x ≺_⊢ y) ≺_⊢ α z = α x ≺_⊢ (y ≺_⊢ z + y ≻_⊢ z)`. -/
  hq1_left' : ∀ x y z : D,
    precVdash (precVdash x y) (twist z) = precVdash (twist x) (precVdash y z + succVdash y z)
  /-- Second part of `(Hq1)`: `(x ≺_⊣ y) ≺_⊢ α z = α x ≺_⊢ (y ≺_⊢ z + y ≻_⊢ z)`. -/
  hq1_right' : ∀ x y z : D,
    precVdash (precDashv x y) (twist z) = precVdash (twist x) (precVdash y z + succVdash y z)
  /-- First part of `(Hq2)`: `(x ≻_⊢ y) ≺_⊢ α z = α x ≻_⊢ (y ≺_⊢ z)`. -/
  hq2_left' : ∀ x y z : D,
    precVdash (succVdash x y) (twist z) = succVdash (twist x) (precVdash y z)
  /-- Second part of `(Hq2)`: `(x ≻_⊣ y) ≺_⊢ α z = α x ≻_⊢ (y ≺_⊢ z)`. -/
  hq2_right' : ∀ x y z : D,
    precVdash (succDashv x y) (twist z) = succVdash (twist x) (precVdash y z)
  /-- First part of `(Hq3)`: `α x ≻_⊢ (y ≻_⊢ z) = (x ≺_⊢ y + x ≻_⊢ y) ≻_⊢ α z`. -/
  hq3_left' : ∀ x y z : D,
    succVdash (twist x) (succVdash y z) = succVdash (precVdash x y + succVdash x y) (twist z)
  /-- Second part of `(Hq3)`: `α x ≻_⊢ (y ≻_⊢ z) = (x ≺_⊣ y + x ≻_⊣ y) ≻_⊢ α z`. -/
  hq3_right' : ∀ x y z : D,
    succVdash (twist x) (succVdash y z) = succVdash (precDashv x y + succDashv x y) (twist z)
  /-- First part of `(Hq4)`: `α x ≻_⊢ (y ≻_⊢ z) = (x ≺_⊣ y + x ≻_⊢ y) ≻_⊢ α z`. -/
  hq4_left' : ∀ x y z : D,
    succVdash (twist x) (succVdash y z) = succVdash (precDashv x y + succVdash x y) (twist z)
  /-- Second part of `(Hq4)`: `α x ≻_⊢ (y ≻_⊢ z) = (x ≺_⊢ y + x ≻_⊣ y) ≻_⊢ α z`. -/
  hq4_right' : ∀ x y z : D,
    succVdash (twist x) (succVdash y z) = succVdash (precVdash x y + succDashv x y) (twist z)
  /-- Identity `(Hq5)`: `(x ≺_⊢ y) ≺_⊣ α z = α x ≺_⊢ (y ≺_⊣ z + y ≻_⊣ z)`. -/
  hq5' : ∀ x y z : D,
    precDashv (precVdash x y) (twist z) = precVdash (twist x) (precDashv y z + succDashv y z)
  /-- Identity `(Hq6)`: `(x ≻_⊢ y) ≺_⊣ α z = α x ≻_⊢ (y ≺_⊣ z)`. -/
  hq6' : ∀ x y z : D, precDashv (succVdash x y) (twist z) = succVdash (twist x) (precDashv y z)
  /-- Identity `(Hq7)`: `α x ≻_⊢ (y ≻_⊣ z) = (x ≺_⊢ y + x ≻_⊢ y) ≻_⊣ α z`. -/
  hq7' : ∀ x y z : D,
    succVdash (twist x) (succDashv y z) = succDashv (precVdash x y + succVdash x y) (twist z)
  /-- First part of `(Hq8)`: `(x ≺_⊣ y) ≺_⊣ α z = α x ≺_⊣ (y ≺_⊢ z + y ≻_⊢ z)`. -/
  hq8_left' : ∀ x y z : D,
    precDashv (precDashv x y) (twist z) = precDashv (twist x) (precVdash y z + succVdash y z)
  /-- Second part of `(Hq8)`: `(x ≺_⊣ y) ≺_⊣ α z = α x ≺_⊣ (y ≺_⊣ z + y ≻_⊣ z)`. -/
  hq8_right' : ∀ x y z : D,
    precDashv (precDashv x y) (twist z) = precDashv (twist x) (precDashv y z + succDashv y z)
  /-- First part of `(Hq9)`: `(x ≺_⊣ y) ≺_⊣ α z = α x ≺_⊣ (y ≺_⊢ z + y ≻_⊣ z)`. -/
  hq9_left' : ∀ x y z : D,
    precDashv (precDashv x y) (twist z) = precDashv (twist x) (precVdash y z + succDashv y z)
  /-- Second part of `(Hq9)`: `(x ≺_⊣ y) ≺_⊣ α z = α x ≺_⊣ (y ≺_⊣ z + y ≻_⊢ z)`. -/
  hq9_right' : ∀ x y z : D,
    precDashv (precDashv x y) (twist z) = precDashv (twist x) (precDashv y z + succVdash y z)
  /-- First part of `(Hq10)`: `(x ≻_⊣ y) ≺_⊣ α z = α x ≻_⊣ (y ≺_⊢ z)`. -/
  hq10_left' : ∀ x y z : D,
    precDashv (succDashv x y) (twist z) = succDashv (twist x) (precVdash y z)
  /-- Second part of `(Hq10)`: `(x ≻_⊣ y) ≺_⊣ α z = α x ≻_⊣ (y ≺_⊣ z)`. -/
  hq10_right' : ∀ x y z : D,
    precDashv (succDashv x y) (twist z) = succDashv (twist x) (precDashv y z)
  /-- First part of `(Hq11)`: `α x ≻_⊣ (y ≻_⊢ z) = (x ≺_⊣ y + x ≻_⊣ y) ≻_⊣ α z`. -/
  hq11_left' : ∀ x y z : D,
    succDashv (twist x) (succVdash y z) = succDashv (precDashv x y + succDashv x y) (twist z)
  /-- Second part of `(Hq11)`: `α x ≻_⊣ (y ≻_⊣ z) = (x ≺_⊣ y + x ≻_⊣ y) ≻_⊣ α z`. -/
  hq11_right' : ∀ x y z : D,
    succDashv (twist x) (succDashv y z) = succDashv (precDashv x y + succDashv x y) (twist z)

namespace HomQuadriDendriform

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]

section Axioms
variable (A : HomQuadriDendriform R D) (x y z : D)
/-- First part of `(Hq1)` on `A`. -/
theorem hq1_left : A.precVdash (A.precVdash x y) (A.twist z) =
    A.precVdash (A.twist x) (A.precVdash y z + A.succVdash y z) := A.hq1_left' x y z
/-- Second part of `(Hq1)` on `A`. -/
theorem hq1_right : A.precVdash (A.precDashv x y) (A.twist z) =
    A.precVdash (A.twist x) (A.precVdash y z + A.succVdash y z) := A.hq1_right' x y z
/-- First part of `(Hq2)` on `A`. -/
theorem hq2_left :
    A.precVdash (A.succVdash x y) (A.twist z) = A.succVdash (A.twist x) (A.precVdash y z) :=
  A.hq2_left' x y z
/-- Second part of `(Hq2)` on `A`. -/
theorem hq2_right :
    A.precVdash (A.succDashv x y) (A.twist z) = A.succVdash (A.twist x) (A.precVdash y z) :=
  A.hq2_right' x y z
/-- First part of `(Hq3)` on `A`. -/
theorem hq3_left : A.succVdash (A.twist x) (A.succVdash y z) =
    A.succVdash (A.precVdash x y + A.succVdash x y) (A.twist z) := A.hq3_left' x y z
/-- Second part of `(Hq3)` on `A`. -/
theorem hq3_right : A.succVdash (A.twist x) (A.succVdash y z) =
    A.succVdash (A.precDashv x y + A.succDashv x y) (A.twist z) := A.hq3_right' x y z
/-- First part of `(Hq4)` on `A`. -/
theorem hq4_left : A.succVdash (A.twist x) (A.succVdash y z) =
    A.succVdash (A.precDashv x y + A.succVdash x y) (A.twist z) := A.hq4_left' x y z
/-- Second part of `(Hq4)` on `A`. -/
theorem hq4_right : A.succVdash (A.twist x) (A.succVdash y z) =
    A.succVdash (A.precVdash x y + A.succDashv x y) (A.twist z) := A.hq4_right' x y z
/-- Identity `(Hq5)` on `A`. -/
theorem hq5 : A.precDashv (A.precVdash x y) (A.twist z) =
    A.precVdash (A.twist x) (A.precDashv y z + A.succDashv y z) := A.hq5' x y z
/-- Identity `(Hq6)` on `A`. -/
theorem hq6 :
    A.precDashv (A.succVdash x y) (A.twist z) = A.succVdash (A.twist x) (A.precDashv y z) :=
  A.hq6' x y z
/-- Identity `(Hq7)` on `A`. -/
theorem hq7 : A.succVdash (A.twist x) (A.succDashv y z) =
    A.succDashv (A.precVdash x y + A.succVdash x y) (A.twist z) := A.hq7' x y z
/-- First part of `(Hq8)` on `A`. -/
theorem hq8_left : A.precDashv (A.precDashv x y) (A.twist z) =
    A.precDashv (A.twist x) (A.precVdash y z + A.succVdash y z) := A.hq8_left' x y z
/-- Second part of `(Hq8)` on `A`. -/
theorem hq8_right : A.precDashv (A.precDashv x y) (A.twist z) =
    A.precDashv (A.twist x) (A.precDashv y z + A.succDashv y z) := A.hq8_right' x y z
/-- First part of `(Hq9)` on `A`. -/
theorem hq9_left : A.precDashv (A.precDashv x y) (A.twist z) =
    A.precDashv (A.twist x) (A.precVdash y z + A.succDashv y z) := A.hq9_left' x y z
/-- Second part of `(Hq9)` on `A`. -/
theorem hq9_right : A.precDashv (A.precDashv x y) (A.twist z) =
    A.precDashv (A.twist x) (A.precDashv y z + A.succVdash y z) := A.hq9_right' x y z
/-- First part of `(Hq10)` on `A`. -/
theorem hq10_left :
    A.precDashv (A.succDashv x y) (A.twist z) = A.succDashv (A.twist x) (A.precVdash y z) :=
  A.hq10_left' x y z
/-- Second part of `(Hq10)` on `A`. -/
theorem hq10_right :
    A.precDashv (A.succDashv x y) (A.twist z) = A.succDashv (A.twist x) (A.precDashv y z) :=
  A.hq10_right' x y z
/-- First part of `(Hq11)` on `A`. -/
theorem hq11_left : A.succDashv (A.twist x) (A.succVdash y z) =
    A.succDashv (A.precDashv x y + A.succDashv x y) (A.twist z) := A.hq11_left' x y z
/-- Second part of `(Hq11)` on `A`. -/
theorem hq11_right : A.succDashv (A.twist x) (A.succDashv y z) =
    A.succDashv (A.precDashv x y + A.succDashv x y) (A.twist z) := A.hq11_right' x y z
end Axioms

/-- A Hom-quadri-dendriform algebra `(D, ≺_⊢, ≺_⊣, ≻_⊢, ≻_⊣, α)` is *multiplicative* if `α`
distributes over all four binary operations. -/
class IsMultiplicative (A : HomQuadriDendriform R D) : Prop where
  /-- Multiplicativity with respect to `precVdash`. -/
  map_precVdash : ∀ x y : D, A.twist (A.precVdash x y) = A.precVdash (A.twist x) (A.twist y)
  /-- Multiplicativity with respect to `precDashv`. -/
  map_precDashv : ∀ x y : D, A.twist (A.precDashv x y) = A.precDashv (A.twist x) (A.twist y)
  /-- Multiplicativity with respect to `succVdash`. -/
  map_succVdash : ∀ x y : D, A.twist (A.succVdash x y) = A.succVdash (A.twist x) (A.twist y)
  /-- Multiplicativity with respect to `succDashv`. -/
  map_succDashv : ∀ x y : D, A.twist (A.succDashv x y) = A.succDashv (A.twist x) (A.twist y)

/-- Characterization of `HomQuadriDendriform.IsMultiplicative`. -/
@[simp, grind =] theorem isMultiplicative_iff (A : HomQuadriDendriform R D) :
    A.IsMultiplicative ↔
      (∀ x y : D, A.twist (A.precVdash x y) = A.precVdash (A.twist x) (A.twist y)) ∧
      (∀ x y : D, A.twist (A.precDashv x y) = A.precDashv (A.twist x) (A.twist y)) ∧
      (∀ x y : D, A.twist (A.succVdash x y) = A.succVdash (A.twist x) (A.twist y)) ∧
      (∀ x y : D, A.twist (A.succDashv x y) = A.succDashv (A.twist x) (A.twist y)) :=
  ⟨fun h ↦ ⟨h.map_precVdash, h.map_precDashv, h.map_succVdash, h.map_succDashv⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

variable (R D) in
/-- The zero Hom-quadri-dendriform algebra on `D` with identity twist and zero operations. -/
def zero : HomQuadriDendriform R D :=
  { twist := LinearMap.id, precVdash := 0, precDashv := 0, succVdash := 0, succDashv := 0
    hq1_left' := fun _ _ _ ↦ by simp, hq1_right' := fun _ _ _ ↦ by simp
    hq2_left' := fun _ _ _ ↦ by simp, hq2_right' := fun _ _ _ ↦ by simp
    hq3_left' := fun _ _ _ ↦ by simp, hq3_right' := fun _ _ _ ↦ by simp
    hq4_left' := fun _ _ _ ↦ by simp, hq4_right' := fun _ _ _ ↦ by simp
    hq5' := fun _ _ _ ↦ by simp, hq6' := fun _ _ _ ↦ by simp, hq7' := fun _ _ _ ↦ by simp
    hq8_left' := fun _ _ _ ↦ by simp, hq8_right' := fun _ _ _ ↦ by simp
    hq9_left' := fun _ _ _ ↦ by simp, hq9_right' := fun _ _ _ ↦ by simp
    hq10_left' := fun _ _ _ ↦ by simp, hq10_right' := fun _ _ _ ↦ by simp
    hq11_left' := fun _ _ _ ↦ by simp, hq11_right' := fun _ _ _ ↦ by simp }

@[simp, grind =] theorem zero_twist (x : D) : (zero R D).twist x = x := rfl
@[simp, grind =] theorem zero_precVdash (x y : D) : (zero R D).precVdash x y = 0 := rfl
@[simp, grind =] theorem zero_precDashv (x y : D) : (zero R D).precDashv x y = 0 := rfl
@[simp, grind =] theorem zero_succVdash (x y : D) : (zero R D).succVdash x y = 0 := rfl
@[simp, grind =] theorem zero_succDashv (x y : D) : (zero R D).succDashv x y = 0 := rfl

/-- Inhabited instance on `HomQuadriDendriform R D`. -/
instance instInhabited : Inhabited (HomQuadriDendriform R D) := ⟨HomQuadriDendriform.zero R D⟩

end HomQuadriDendriform

namespace HomDendriform

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]

/-- Every Hom-dendriform algebra `(D, ≺, ≻, α)` defines a Hom-quadri-dendriform algebra by
setting `≺_⊢ = ≺_⊣ = ≺` and `≻_⊢ = ≻_⊣ = ≻`. -/
def toHomQuadriDendriform (A : HomDendriform R D) : HomQuadriDendriform R D :=
  let hp := fun x y z ↦ (A.prec_prec x y z).symm
  let hs := fun x y z ↦ (A.succ_prec x y z).symm
  { twist := A.twist, precVdash := A.prec, precDashv := A.prec
    succVdash := A.succ, succDashv := A.succ
    hq1_left' := hp, hq1_right' := hp, hq2_left' := hs, hq2_right' := hs
    hq3_left' := A.succ_succ, hq3_right' := A.succ_succ
    hq4_left' := A.succ_succ, hq4_right' := A.succ_succ
    hq5' := hp, hq6' := hs, hq7' := A.succ_succ
    hq8_left' := hp, hq8_right' := hp, hq9_left' := hp, hq9_right' := hp
    hq10_left' := hs, hq10_right' := hs, hq11_left' := A.succ_succ, hq11_right' := A.succ_succ }

@[simp, grind =] theorem toHomQuadriDendriform_twist (A : HomDendriform R D) :
    A.toHomQuadriDendriform.twist = A.twist := rfl
@[simp, grind =] theorem toHomQuadriDendriform_precVdash (A : HomDendriform R D) (x y : D) :
    A.toHomQuadriDendriform.precVdash x y = A.prec x y := rfl
@[simp, grind =] theorem toHomQuadriDendriform_precDashv (A : HomDendriform R D) (x y : D) :
    A.toHomQuadriDendriform.precDashv x y = A.prec x y := rfl
@[simp, grind =] theorem toHomQuadriDendriform_succVdash (A : HomDendriform R D) (x y : D) :
    A.toHomQuadriDendriform.succVdash x y = A.succ x y := rfl
@[simp, grind =] theorem toHomQuadriDendriform_succDashv (A : HomDendriform R D) (x y : D) :
    A.toHomQuadriDendriform.succDashv x y = A.succ x y := rfl

end HomDendriform

end HomQuadriDendriform

/-! ### 2. Morphisms and Equivalences of Hom-Quadri-Dendriform Algebras -/

section HomQuadriDendriformHom

/-- A morphism of Hom-quadri-dendriform algebras `T : A → B` is a Hom-module morphism preserving
all four binary operations `precVdash`, `precDashv`, `succVdash`, and `succDashv`. -/
@[ext]
structure HomQuadriDendriformHom {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D] {D' : Type w} [AddCommGroup D'] [Module R D']
    (A : HomQuadriDendriform R D) (B : HomQuadriDendriform R D')
    extends HomModuleHom A.toHomModule B.toHomModule where
  /-- Preservation of `precVdash`. -/
  map_precVdash' : ∀ x y : D,
    toLinearMap (A.precVdash x y) = B.precVdash (toLinearMap x) (toLinearMap y)
  /-- Preservation of `precDashv`. -/
  map_precDashv' : ∀ x y : D,
    toLinearMap (A.precDashv x y) = B.precDashv (toLinearMap x) (toLinearMap y)
  /-- Preservation of `succVdash`. -/
  map_succVdash' : ∀ x y : D,
    toLinearMap (A.succVdash x y) = B.succVdash (toLinearMap x) (toLinearMap y)
  /-- Preservation of `succDashv`. -/
  map_succDashv' : ∀ x y : D,
    toLinearMap (A.succDashv x y) = B.succDashv (toLinearMap x) (toLinearMap y)

namespace HomQuadriDendriformHom

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
  {D' : Type w} [AddCommGroup D'] [Module R D'] {D'' : Type*} [AddCommGroup D''] [Module R D'']
  {A : HomQuadriDendriform R D} {B : HomQuadriDendriform R D'} {C : HomQuadriDendriform R D''}

/-- Coercion of a Hom-quadri-dendriform morphism to a function `D → D'`. -/
instance : FunLike (HomQuadriDendriformHom A B) D D' where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr; exact HomModuleHom.ext (LinearMap.ext fun x ↦ congrFun h x)

section SimpLemmas
variable (f : HomQuadriDendriformHom A B)
@[simp, grind =] theorem coe_toHomModuleHom (x : D) : f.toHomModuleHom x = f x := rfl
@[simp, grind =] theorem map_precVdash (x y : D) :
    f (A.precVdash x y) = B.precVdash (f x) (f y) := f.map_precVdash' x y
@[simp, grind =] theorem map_precDashv (x y : D) :
    f (A.precDashv x y) = B.precDashv (f x) (f y) := f.map_precDashv' x y
@[simp, grind =] theorem map_succVdash (x y : D) :
    f (A.succVdash x y) = B.succVdash (f x) (f y) := f.map_succVdash' x y
@[simp, grind =] theorem map_succDashv (x y : D) :
    f (A.succDashv x y) = B.succDashv (f x) (f y) := f.map_succDashv' x y
@[simp, grind =] theorem map_twist (x : D) : f (A.twist x) = B.twist (f x) := f.map_twist' x
@[simp] theorem map_add (x y : D) : f (x + y) = f x + f y := f.toLinearMap.map_add x y
@[simp] theorem map_zero : f 0 = 0 := f.toLinearMap.map_zero
@[simp] theorem map_neg (x : D) : f (-x) = -f x := f.toLinearMap.map_neg x
@[simp] theorem map_sub (x y : D) : f (x - y) = f x - f y := f.toLinearMap.map_sub x y
@[simp] theorem map_smul (r : R) (x : D) : f (r • x) = r • f x := f.toLinearMap.map_smul r x
end SimpLemmas

/-- Identity Hom-quadri-dendriform morphism. -/
def id (A : HomQuadriDendriform R D) : HomQuadriDendriformHom A A where
  toHomModuleHom := HomModuleHom.id A.toHomModule
  map_precVdash' _ _ := rfl
  map_precDashv' _ _ := rfl
  map_succVdash' _ _ := rfl
  map_succDashv' _ _ := rfl

@[simp, grind =] theorem id_apply (A : HomQuadriDendriform R D) (x : D) :
    HomQuadriDendriformHom.id A x = x := rfl

/-- Composition of Hom-quadri-dendriform morphisms. -/
def comp (g : HomQuadriDendriformHom B C) (f : HomQuadriDendriformHom A B) :
    HomQuadriDendriformHom A C where
  toHomModuleHom := g.toHomModuleHom.comp f.toHomModuleHom
  map_precVdash' x y := by change g (f (A.precVdash x y)) = _; simp
  map_precDashv' x y := by change g (f (A.precDashv x y)) = _; simp
  map_succVdash' x y := by change g (f (A.succVdash x y)) = _; simp
  map_succDashv' x y := by change g (f (A.succDashv x y)) = _; simp

@[simp, grind =] theorem comp_apply (g : HomQuadriDendriformHom B C)
    (f : HomQuadriDendriformHom A B) (x : D) : (g.comp f) x = g (f x) := rfl

end HomQuadriDendriformHom

/-- An isomorphism (equivalence) of Hom-quadri-dendriform algebras. -/
@[ext]
structure HomQuadriDendriformEquiv {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D] {D' : Type w} [AddCommGroup D'] [Module R D']
    (A : HomQuadriDendriform R D) (B : HomQuadriDendriform R D')
    extends HomModuleEquiv A.toHomModule B.toHomModule where
  /-- Preservation of `precVdash`. -/
  map_precVdash' : ∀ x y : D,
    toLinearEquiv (A.precVdash x y) = B.precVdash (toLinearEquiv x) (toLinearEquiv y)
  /-- Preservation of `precDashv`. -/
  map_precDashv' : ∀ x y : D,
    toLinearEquiv (A.precDashv x y) = B.precDashv (toLinearEquiv x) (toLinearEquiv y)
  /-- Preservation of `succVdash`. -/
  map_succVdash' : ∀ x y : D,
    toLinearEquiv (A.succVdash x y) = B.succVdash (toLinearEquiv x) (toLinearEquiv y)
  /-- Preservation of `succDashv`. -/
  map_succDashv' : ∀ x y : D,
    toLinearEquiv (A.succDashv x y) = B.succDashv (toLinearEquiv x) (toLinearEquiv y)

namespace HomQuadriDendriformEquiv

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
  {D' : Type w} [AddCommGroup D'] [Module R D']
  {A : HomQuadriDendriform R D} {B : HomQuadriDendriform R D'}

/-- Coercion of a Hom-quadri-dendriform equivalence to a function `D → D'`. -/
instance : FunLike (HomQuadriDendriformEquiv A B) D D' where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr; exact HomModuleEquiv.ext (LinearEquiv.ext fun x ↦ congrFun h x)

/-- Underlying Hom-quadri-dendriform morphism of an equivalence. -/
def toHomQuadriDendriformHom (e : HomQuadriDendriformEquiv A B) :
    HomQuadriDendriformHom A B where
  toHomModuleHom := e.toHomModuleEquiv.toHomModuleHom
  map_precVdash' := e.map_precVdash'
  map_precDashv' := e.map_precDashv'
  map_succVdash' := e.map_succVdash'
  map_succDashv' := e.map_succDashv'

section EquivSimp
variable (e : HomQuadriDendriformEquiv A B)
@[simp, grind =] theorem toHomQuadriDendriformHom_apply (x : D) :
    e.toHomQuadriDendriformHom x = e x := rfl
@[simp, grind =] theorem map_twist (x : D) : e (A.twist x) = B.twist (e x) := e.map_twist' x
@[simp, grind =] theorem map_precVdash (x y : D) :
    e (A.precVdash x y) = B.precVdash (e x) (e y) := e.map_precVdash' x y
@[simp, grind =] theorem map_precDashv (x y : D) :
    e (A.precDashv x y) = B.precDashv (e x) (e y) := e.map_precDashv' x y
@[simp, grind =] theorem map_succVdash (x y : D) :
    e (A.succVdash x y) = B.succVdash (e x) (e y) := e.map_succVdash' x y
@[simp, grind =] theorem map_succDashv (x y : D) :
    e (A.succDashv x y) = B.succDashv (e x) (e y) := e.map_succDashv' x y
end EquivSimp

private lemma symm_op_aux {e : D ≃ₗ[R] D'} {opA : D →ₗ[R] D →ₗ[R] D}
    {opB : D' →ₗ[R] D' →ₗ[R] D'} (hop : ∀ x y : D, e (opA x y) = opB (e x) (e y)) (x y : D') :
    e.symm (opB x y) = opA (e.symm x) (e.symm y) :=
  e.injective (by rw [e.apply_symm_apply, hop, e.apply_symm_apply, e.apply_symm_apply])

/-- Inverse of a Hom-quadri-dendriform equivalence. -/
def symm (e : HomQuadriDendriformEquiv A B) : HomQuadriDendriformEquiv B A where
  toHomModuleEquiv := e.toHomModuleEquiv.symm
  map_precVdash' x y := by exact symm_op_aux e.map_precVdash' x y
  map_precDashv' x y := by exact symm_op_aux e.map_precDashv' x y
  map_succVdash' x y := by exact symm_op_aux e.map_succVdash' x y
  map_succDashv' x y := by exact symm_op_aux e.map_succDashv' x y

@[simp, grind =] theorem symm_apply_apply (e : HomQuadriDendriformEquiv A B) (x : D) :
    e.symm (e x) = x := e.toLinearEquiv.symm_apply_apply x
@[simp, grind =] theorem apply_symm_apply (e : HomQuadriDendriformEquiv A B) (y : D') :
    e (e.symm y) = y := e.toLinearEquiv.apply_symm_apply y

/-- A bijective Hom-quadri-dendriform morphism defines a Hom-quadri-dendriform equivalence. -/
noncomputable def ofBijective (f : HomQuadriDendriformHom A B) (hf : Function.Bijective f) :
    HomQuadriDendriformEquiv A B where
  toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf
  map_twist' := f.map_twist'
  map_precVdash' := f.map_precVdash'
  map_precDashv' := f.map_precDashv'
  map_succVdash' := f.map_succVdash'
  map_succDashv' := f.map_succDashv'

/-- Evaluation of `HomQuadriDendriformEquiv.ofBijective`. -/
@[simp, grind =] theorem ofBijective_apply (f : HomQuadriDendriformHom A B)
    (hf : Function.Bijective f) (x : D) : ofBijective f hf x = f x := rfl

end HomQuadriDendriformEquiv

end HomQuadriDendriformHom

/-! ### 3. Splitting of Hom-Diassociative Algebras -/

section ToHomDiassociative

namespace HomQuadriDendriform

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]

private lemma toHomDiassociative_aux {α : D →ₗ[R] D}
    {p₁ s₁ p₂ s₂ p₃ s₃ p₄ s₄ : D →ₗ[R] D →ₗ[R] D} {x y z : D}
    (h1 : p₁ (p₂ x y) (α z) = p₃ (α x) (p₄ y z + s₄ y z))
    (h2 : p₁ (s₂ x y) (α z) = s₃ (α x) (p₄ y z))
    (h3 : s₃ (α x) (s₄ y z) = s₁ (p₂ x y + s₂ x y) (α z)) :
    (p₁ + s₁) ((p₂ + s₂) x y) (α z) = (p₃ + s₃) (α x) ((p₄ + s₄) y z) := by
  simp only [LinearMap.add_apply, map_add] at h1 h2 h3 ⊢
  have hs : s₁ (p₂ x y) (α z) = s₃ (α x) (s₄ y z) - s₁ (s₂ x y) (α z) :=
    eq_sub_of_add_eq h3.symm
  rw [h1, h2, hs]; abel

/-- A Hom-quadri-dendriform algebra `(D, ≺_⊢, ≺_⊣, ≻_⊢, ≻_⊣, α)` induces a Hom-diassociative
algebra `(D, ⊣, ⊢, α)` with `x ⊢ y = x ≺_⊢ y + x ≻_⊢ y` and `x ⊣ y = x ≺_⊣ y + x ≻_⊣ y`. -/
def toHomDiassociative (A : HomQuadriDendriform R D) : HomDiassociative R D where
  twist := A.twist
  dashv := A.precDashv + A.succDashv
  vdash := A.precVdash + A.succVdash
  dashv_dashv' x y z := by
    exact toHomDiassociative_aux (A.hq8_right x y z) (A.hq10_right x y z) (A.hq11_right x y z)
  dashv_vdash' x y z := by
    exact toHomDiassociative_aux (A.hq8_left x y z) (A.hq10_left x y z) (A.hq11_left x y z)
  vdash_dashv' x y z := by exact toHomDiassociative_aux (A.hq5 x y z) (A.hq6 x y z) (A.hq7 x y z)
  dashv_vdash_right' x y z := by
    exact toHomDiassociative_aux (A.hq1_right x y z) (A.hq2_right x y z) (A.hq3_right x y z)
  vdash_vdash' x y z := by
    exact toHomDiassociative_aux (A.hq1_left x y z) (A.hq2_left x y z) (A.hq3_left x y z)

@[simp, grind =] theorem toHomDiassociative_twist (A : HomQuadriDendriform R D) :
    A.toHomDiassociative.twist = A.twist := rfl
@[simp, grind =] theorem toHomDiassociative_dashv (A : HomQuadriDendriform R D) (x y : D) :
    A.toHomDiassociative.dashv x y = A.precDashv x y + A.succDashv x y := rfl
@[simp, grind =] theorem toHomDiassociative_vdash (A : HomQuadriDendriform R D) (x y : D) :
    A.toHomDiassociative.vdash x y = A.precVdash x y + A.succVdash x y := rfl

end HomQuadriDendriform

end ToHomDiassociative

/-! ### 4. Subalgebras and Ideals -/

section SubalgebraAndIdeal

namespace HomQuadriDendriform

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]

/-- A submodule `S` of `D` is a *Hom-quadri-dendriform subalgebra* of `A` if it is stable under
`A.twist` and all four operations `precVdash`, `precDashv`, `succVdash`, `succDashv`. -/
class IsSubalgebra (A : HomQuadriDendriform R D) (S : Submodule R D) : Prop where
  /-- Closure under `A.twist`. -/
  twist_mem : ∀ {x : D}, x ∈ S → A.twist x ∈ S
  /-- Closure under `A.precVdash`. -/
  precVdash_mem : ∀ {x y : D}, x ∈ S → y ∈ S → A.precVdash x y ∈ S
  /-- Closure under `A.precDashv`. -/
  precDashv_mem : ∀ {x y : D}, x ∈ S → y ∈ S → A.precDashv x y ∈ S
  /-- Closure under `A.succVdash`. -/
  succVdash_mem : ∀ {x y : D}, x ∈ S → y ∈ S → A.succVdash x y ∈ S
  /-- Closure under `A.succDashv`. -/
  succDashv_mem : ∀ {x y : D}, x ∈ S → y ∈ S → A.succDashv x y ∈ S

/-- Characterization of `HomQuadriDendriform.IsSubalgebra`. -/
@[simp, grind =] theorem isSubalgebra_iff (A : HomQuadriDendriform R D) (S : Submodule R D) :
    A.IsSubalgebra S ↔
      (∀ {x : D}, x ∈ S → A.twist x ∈ S) ∧
      (∀ {x y : D}, x ∈ S → y ∈ S → A.precVdash x y ∈ S) ∧
      (∀ {x y : D}, x ∈ S → y ∈ S → A.precDashv x y ∈ S) ∧
      (∀ {x y : D}, x ∈ S → y ∈ S → A.succVdash x y ∈ S) ∧
      (∀ {x y : D}, x ∈ S → y ∈ S → A.succDashv x y ∈ S) :=
  ⟨fun h ↦ ⟨h.twist_mem, h.precVdash_mem, h.precDashv_mem, h.succVdash_mem, h.succDashv_mem⟩,
    fun ⟨ht, h1, h2, h3, h4⟩ ↦ ⟨ht, h1, h2, h3, h4⟩⟩

/-- Restriction of a Hom-quadri-dendriform algebra structure `A` to a subalgebra `S`. -/
def IsSubalgebra.toHomQuadriDendriform {A : HomQuadriDendriform R D} {S : Submodule R D}
    [A.IsSubalgebra S] : HomQuadriDendriform R S :=
  let e : ∀ {a b : S}, (a : D) = b → a = b := Subtype.ext
  let mkOp (B : D →ₗ[R] D →ₗ[R] D) (hB : ∀ {x y : D}, x ∈ S → y ∈ S → B x y ∈ S) :
      S →ₗ[R] S →ₗ[R] S :=
    LinearMap.mk₂ R (fun x y ↦ ⟨B x.1 y.1, hB x.2 y.2⟩)
      (fun _ _ _ ↦ e (by simp)) (fun _ _ _ ↦ e (by simp))
      (fun _ _ _ ↦ e (by simp)) (fun _ _ _ ↦ e (by simp))
  { twist :=
      { toFun := fun x ↦ ⟨A.twist x.1, IsSubalgebra.twist_mem x.2⟩
        map_add' := fun _ _ ↦ e (by simp), map_smul' := fun _ _ ↦ e (by simp) }
    precVdash := mkOp A.precVdash IsSubalgebra.precVdash_mem
    precDashv := mkOp A.precDashv IsSubalgebra.precDashv_mem
    succVdash := mkOp A.succVdash IsSubalgebra.succVdash_mem
    succDashv := mkOp A.succDashv IsSubalgebra.succDashv_mem
    hq1_left' _ _ _ := e (A.hq1_left _ _ _), hq1_right' _ _ _ := e (A.hq1_right _ _ _),
    hq2_left' _ _ _ := e (A.hq2_left _ _ _), hq2_right' _ _ _ := e (A.hq2_right _ _ _),
    hq3_left' _ _ _ := e (A.hq3_left _ _ _), hq3_right' _ _ _ := e (A.hq3_right _ _ _),
    hq4_left' _ _ _ := e (A.hq4_left _ _ _), hq4_right' _ _ _ := e (A.hq4_right _ _ _),
    hq5' _ _ _ := e (A.hq5 _ _ _), hq6' _ _ _ := e (A.hq6 _ _ _), hq7' _ _ _ := e (A.hq7 _ _ _),
    hq8_left' _ _ _ := e (A.hq8_left _ _ _), hq8_right' _ _ _ := e (A.hq8_right _ _ _),
    hq9_left' _ _ _ := e (A.hq9_left _ _ _), hq9_right' _ _ _ := e (A.hq9_right _ _ _),
    hq10_left' _ _ _ := e (A.hq10_left _ _ _), hq10_right' _ _ _ := e (A.hq10_right _ _ _),
    hq11_left' _ _ _ := e (A.hq11_left _ _ _), hq11_right' _ _ _ := e (A.hq11_right _ _ _) }

section SubalgebraCoe
variable {A : HomQuadriDendriform R D} {S : Submodule R D} [A.IsSubalgebra S]
@[simp, grind =] theorem IsSubalgebra.toHomQuadriDendriform_twist_coe (x : S) :
    ((IsSubalgebra.toHomQuadriDendriform (A := A) (S := S)).twist x : D) = A.twist x.1 := rfl
@[simp, grind =] theorem IsSubalgebra.toHomQuadriDendriform_precVdash_coe (x y : S) :
    ((IsSubalgebra.toHomQuadriDendriform (A := A) (S := S)).precVdash x y : D) =
      A.precVdash x.1 y.1 := rfl
@[simp, grind =] theorem IsSubalgebra.toHomQuadriDendriform_precDashv_coe (x y : S) :
    ((IsSubalgebra.toHomQuadriDendriform (A := A) (S := S)).precDashv x y : D) =
      A.precDashv x.1 y.1 := rfl
@[simp, grind =] theorem IsSubalgebra.toHomQuadriDendriform_succVdash_coe (x y : S) :
    ((IsSubalgebra.toHomQuadriDendriform (A := A) (S := S)).succVdash x y : D) =
      A.succVdash x.1 y.1 := rfl
@[simp, grind =] theorem IsSubalgebra.toHomQuadriDendriform_succDashv_coe (x y : S) :
    ((IsSubalgebra.toHomQuadriDendriform (A := A) (S := S)).succDashv x y : D) =
      A.succDashv x.1 y.1 := rfl
end SubalgebraCoe

/-- A submodule `I` of `D` is a (two-sided) *Hom-quadri-dendriform ideal* of `A` if it is stable
under `A.twist` and closed under left and right multiplication by arbitrary elements of `D` for all
four operations `precVdash`, `precDashv`, `succVdash`, and `succDashv`. -/
class IsIdeal (A : HomQuadriDendriform R D) (I : Submodule R D) : Prop where
  /-- Closure under `A.twist`. -/
  twist_mem : ∀ {x : D}, x ∈ I → A.twist x ∈ I
  /-- Left absorption under `precVdash`. -/
  precVdash_mem_left : ∀ {x : D} (y : D), x ∈ I → A.precVdash x y ∈ I
  /-- Right absorption under `precVdash`. -/
  precVdash_mem_right : ∀ (x : D) {y : D}, y ∈ I → A.precVdash x y ∈ I
  /-- Left absorption under `precDashv`. -/
  precDashv_mem_left : ∀ {x : D} (y : D), x ∈ I → A.precDashv x y ∈ I
  /-- Right absorption under `precDashv`. -/
  precDashv_mem_right : ∀ (x : D) {y : D}, y ∈ I → A.precDashv x y ∈ I
  /-- Left absorption under `succVdash`. -/
  succVdash_mem_left : ∀ {x : D} (y : D), x ∈ I → A.succVdash x y ∈ I
  /-- Right absorption under `succVdash`. -/
  succVdash_mem_right : ∀ (x : D) {y : D}, y ∈ I → A.succVdash x y ∈ I
  /-- Left absorption under `succDashv`. -/
  succDashv_mem_left : ∀ {x : D} (y : D), x ∈ I → A.succDashv x y ∈ I
  /-- Right absorption under `succDashv`. -/
  succDashv_mem_right : ∀ (x : D) {y : D}, y ∈ I → A.succDashv x y ∈ I

/-- Characterization of `HomQuadriDendriform.IsIdeal`. -/
@[simp, grind =] theorem isIdeal_iff (A : HomQuadriDendriform R D) (I : Submodule R D) :
    A.IsIdeal I ↔
      (∀ {x : D}, x ∈ I → A.twist x ∈ I) ∧
      (∀ {x : D} (y : D), x ∈ I → A.precVdash x y ∈ I) ∧
      (∀ (x : D) {y : D}, y ∈ I → A.precVdash x y ∈ I) ∧
      (∀ {x : D} (y : D), x ∈ I → A.precDashv x y ∈ I) ∧
      (∀ (x : D) {y : D}, y ∈ I → A.precDashv x y ∈ I) ∧
      (∀ {x : D} (y : D), x ∈ I → A.succVdash x y ∈ I) ∧
      (∀ (x : D) {y : D}, y ∈ I → A.succVdash x y ∈ I) ∧
      (∀ {x : D} (y : D), x ∈ I → A.succDashv x y ∈ I) ∧
      (∀ (x : D) {y : D}, y ∈ I → A.succDashv x y ∈ I) :=
  ⟨fun h ↦ ⟨h.twist_mem, h.precVdash_mem_left, h.precVdash_mem_right, h.precDashv_mem_left,
      h.precDashv_mem_right, h.succVdash_mem_left, h.succVdash_mem_right, h.succDashv_mem_left,
      h.succDashv_mem_right⟩,
    fun ⟨ht, h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨ht, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

end HomQuadriDendriform

end SubalgebraAndIdeal

/-! ### 5. The Difference Ideal and Quotient Hom-Dendriform Algebra -/

section DiffIdealAndQuotient

namespace HomQuadriDendriform

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]

/-- The `R`-submodule `I_D` spanned by all differences `x ≺_⊣ y - x ≺_⊢ y` and
`x ≻_⊣ y - x ≻_⊢ y` in a Hom-quadri-dendriform algebra `A`. -/
def diffIdeal (A : HomQuadriDendriform R D) : Submodule R D :=
  Submodule.span R
    { z | ∃ x y : D, z = A.precDashv x y - A.precVdash x y ∨ z = A.succDashv x y - A.succVdash x y }

/-- Every difference `x ≺_⊣ y - x ≺_⊢ y` lies in `A.diffIdeal`. -/
theorem precDashv_sub_precVdash_mem_diffIdeal (A : HomQuadriDendriform R D) (x y : D) :
    A.precDashv x y - A.precVdash x y ∈ A.diffIdeal := Submodule.subset_span ⟨x, y, Or.inl rfl⟩

/-- Every difference `x ≻_⊣ y - x ≻_⊢ y` lies in `A.diffIdeal`. -/
theorem succDashv_sub_succVdash_mem_diffIdeal (A : HomQuadriDendriform R D) (x y : D) :
    A.succDashv x y - A.succVdash x y ∈ A.diffIdeal := Submodule.subset_span ⟨x, y, Or.inr rfl⟩

/-- `A.diffIdeal ≤ S` iff `S` contains all `prec` and `succ` differences. -/
theorem diffIdeal_le_iff (A : HomQuadriDendriform R D) (S : Submodule R D) :
    A.diffIdeal ≤ S ↔
      (∀ x y : D, A.precDashv x y - A.precVdash x y ∈ S) ∧
      (∀ x y : D, A.succDashv x y - A.succVdash x y ∈ S) := by
  rw [diffIdeal, Submodule.span_le]
  refine ⟨fun h ↦ ⟨fun x y ↦ h ⟨x, y, Or.inl rfl⟩, fun x y ↦ h ⟨x, y, Or.inr rfl⟩⟩, ?_⟩
  rintro ⟨hp, hs⟩ _ ⟨x, y, rfl | rfl⟩
  · exact hp x y
  · exact hs x y

/-- `A.diffIdeal = ⊥` if and only if `A.precDashv = A.precVdash` and
`A.succDashv = A.succVdash`. -/
theorem diffIdeal_eq_bot_iff (A : HomQuadriDendriform R D) :
    A.diffIdeal = ⊥ ↔ A.precDashv = A.precVdash ∧ A.succDashv = A.succVdash := by
  rw [diffIdeal, Submodule.span_eq_bot]
  constructor
  · intro h
    exact ⟨LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ sub_eq_zero.mp (h _ ⟨x, y, Or.inl rfl⟩),
      LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ sub_eq_zero.mp (h _ ⟨x, y, Or.inr rfl⟩)⟩
  · rintro ⟨hp, hs⟩ z ⟨x, y, rfl | rfl⟩ <;> simp [hp, hs]

/-- Reinterpret a Hom-quadri-dendriform algebra `A` as a Hom-dendriform algebra via
`(precVdash, succVdash, twist)`; this is valid iff `A.diffIdeal = ⊥`
(`toHomDendriform_toHomQuadriDendriform`). -/
def toHomDendriform (A : HomQuadriDendriform R D) : HomDendriform R D where
  twist := A.twist
  prec := A.precVdash
  succ := A.succVdash
  prec_prec' x y z := (A.hq1_left x y z).symm
  succ_prec' x y z := (A.hq2_left x y z).symm
  succ_succ' x y z := A.hq3_left x y z

@[simp, grind =] theorem toHomDendriform_twist (A : HomQuadriDendriform R D) :
    A.toHomDendriform.twist = A.twist := rfl
@[simp, grind =] theorem toHomDendriform_prec (A : HomQuadriDendriform R D) (x y : D) :
    A.toHomDendriform.prec x y = A.precVdash x y := rfl
@[simp, grind =] theorem toHomDendriform_succ (A : HomQuadriDendriform R D) (x y : D) :
    A.toHomDendriform.succ x y = A.succVdash x y := rfl

/-- When `A.diffIdeal = ⊥`, `A.toHomDendriform.toHomQuadriDendriform = A`. -/
theorem toHomDendriform_toHomQuadriDendriform {A : HomQuadriDendriform R D}
    (h : A.diffIdeal = ⊥) : A.toHomDendriform.toHomQuadriDendriform = A := by
  obtain ⟨hp, hs⟩ := A.diffIdeal_eq_bot_iff.mp h; ext x y <;> simp [hp, hs]

/-- A Hom-quadri-dendriform algebra `A` comes from a Hom-dendriform algebra (via
`HomDendriform.toHomQuadriDendriform`) if and only if `A.diffIdeal = ⊥`. -/
theorem diffIdeal_eq_bot_iff_eq_toHomQuadriDendriform (A : HomQuadriDendriform R D) :
    A.diffIdeal = ⊥ ↔ ∃ B : HomDendriform R D, B.toHomQuadriDendriform = A :=
  ⟨fun h ↦ ⟨A.toHomDendriform, toHomDendriform_toHomQuadriDendriform h⟩,
    fun ⟨B, hB⟩ ↦ hB ▸ B.toHomQuadriDendriform.diffIdeal_eq_bot_iff.mpr ⟨rfl, rfl⟩⟩

/-- If `A` is multiplicative, then `A.diffIdeal` is invariant under `A.twist`. -/
theorem isMultiplicative_twist_mem_diffIdeal (A : HomQuadriDendriform R D)
    [A.IsMultiplicative] : ∀ z ∈ A.diffIdeal, A.twist z ∈ A.diffIdeal := by
  change A.diffIdeal ≤ A.diffIdeal.comap A.twist
  rw [diffIdeal, Submodule.span_le]; rintro _ ⟨x, y, rfl | rfl⟩
  · change A.twist (A.precDashv x y - A.precVdash x y) ∈ A.diffIdeal
    rw [map_sub, IsMultiplicative.map_precDashv, IsMultiplicative.map_precVdash]
    exact A.precDashv_sub_precVdash_mem_diffIdeal (A.twist x) (A.twist y)
  · change A.twist (A.succDashv x y - A.succVdash x y) ∈ A.diffIdeal
    rw [map_sub, IsMultiplicative.map_succDashv, IsMultiplicative.map_succVdash]
    exact A.succDashv_sub_succVdash_mem_diffIdeal (A.twist x) (A.twist y)

private lemma diffIdeal_precVdash_twist (A : HomQuadriDendriform R D) {z : D}
    (hz : z ∈ A.diffIdeal) (u : D) : A.precVdash z (A.twist u) = 0 := by
  change z ∈ LinearMap.ker (A.precVdash.flip (A.twist u))
  refine (Submodule.span_le.mpr ?_) hz
  rintro _ ⟨x, y, rfl | rfl⟩
  · change A.precVdash (A.precDashv x y - A.precVdash x y) (A.twist u) = 0
    rw [map_sub, LinearMap.sub_apply, A.hq1_right, A.hq1_left, sub_self]
  · change A.precVdash (A.succDashv x y - A.succVdash x y) (A.twist u) = 0
    rw [map_sub, LinearMap.sub_apply, A.hq2_right, A.hq2_left, sub_self]

private lemma diffIdeal_succVdash_twist (A : HomQuadriDendriform R D) {z : D}
    (hz : z ∈ A.diffIdeal) (u : D) : A.succVdash z (A.twist u) = 0 := by
  change z ∈ LinearMap.ker (A.succVdash.flip (A.twist u))
  refine (Submodule.span_le.mpr ?_) hz
  rintro _ ⟨x, y, rfl | rfl⟩
  · change A.succVdash (A.precDashv x y - A.precVdash x y) (A.twist u) = 0
    have h := (A.hq4_left x y u).symm.trans (A.hq3_left x y u)
    simp only [map_add, LinearMap.add_apply] at h
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]; exact add_right_cancel h
  · change A.succVdash (A.succDashv x y - A.succVdash x y) (A.twist u) = 0
    have h := (A.hq4_right x y u).symm.trans (A.hq3_left x y u)
    simp only [map_add, LinearMap.add_apply] at h
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]; exact add_left_cancel h

private lemma twist_precDashv_diffIdeal (A : HomQuadriDendriform R D) (u : D) {z : D}
    (hz : z ∈ A.diffIdeal) : A.precDashv (A.twist u) z = 0 := by
  change z ∈ LinearMap.ker (A.precDashv (A.twist u))
  refine (Submodule.span_le.mpr ?_) hz
  rintro _ ⟨x, y, rfl | rfl⟩
  · change A.precDashv (A.twist u) (A.precDashv x y - A.precVdash x y) = 0
    have h := (A.hq8_right u x y).symm.trans (A.hq9_left u x y)
    simp only [map_add] at h; rw [map_sub, sub_eq_zero]; exact add_right_cancel h
  · change A.precDashv (A.twist u) (A.succDashv x y - A.succVdash x y) = 0
    have h := (A.hq9_left u x y).symm.trans (A.hq8_left u x y)
    simp only [map_add] at h; rw [map_sub, sub_eq_zero]; exact add_left_cancel h

private lemma twist_succDashv_diffIdeal (A : HomQuadriDendriform R D) (u : D) {z : D}
    (hz : z ∈ A.diffIdeal) : A.succDashv (A.twist u) z = 0 := by
  change z ∈ LinearMap.ker (A.succDashv (A.twist u))
  refine (Submodule.span_le.mpr ?_) hz
  rintro _ ⟨x, y, rfl | rfl⟩
  · change A.succDashv (A.twist u) (A.precDashv x y - A.precVdash x y) = 0
    rw [map_sub, ← A.hq10_right u x y, ← A.hq10_left u x y, sub_self]
  · change A.succDashv (A.twist u) (A.succDashv x y - A.succVdash x y) = 0
    rw [map_sub, A.hq11_right u x y, A.hq11_left u x y, sub_self]

section QuotSection

variable (A : HomQuadriDendriform R D)
  (htwist : ∀ z ∈ A.diffIdeal, A.twist z ∈ A.diffIdeal)
  (hsurj : Function.Surjective A.twist)
include htwist hsurj

/-- Under `twist`-invariance of `A.diffIdeal` and surjectivity of `A.twist`, `A.diffIdeal` is an
ideal of `A`. -/
theorem isIdeal_diffIdeal : A.IsIdeal A.diffIdeal where
  twist_mem hz := htwist _ hz
  precVdash_mem_left {x} y hx := by
    obtain ⟨u, rfl⟩ := hsurj y; simp [A.diffIdeal_precVdash_twist hx u]
  precVdash_mem_right x {y} hy := by
    obtain ⟨u, rfl⟩ := hsurj x; have hm := A.precDashv_sub_precVdash_mem_diffIdeal (A.twist u) y
    rw [A.twist_precDashv_diffIdeal u hy, zero_sub] at hm; simpa using A.diffIdeal.neg_mem hm
  precDashv_mem_left {x} y hx := by
    obtain ⟨u, rfl⟩ := hsurj y; have hm := A.precDashv_sub_precVdash_mem_diffIdeal x (A.twist u)
    rwa [A.diffIdeal_precVdash_twist hx u, sub_zero] at hm
  precDashv_mem_right x {y} hy := by
    obtain ⟨u, rfl⟩ := hsurj x; simp [A.twist_precDashv_diffIdeal u hy]
  succVdash_mem_left {x} y hx := by
    obtain ⟨u, rfl⟩ := hsurj y; simp [A.diffIdeal_succVdash_twist hx u]
  succVdash_mem_right x {y} hy := by
    obtain ⟨u, rfl⟩ := hsurj x; have hm := A.succDashv_sub_succVdash_mem_diffIdeal (A.twist u) y
    rw [A.twist_succDashv_diffIdeal u hy, zero_sub] at hm; simpa using A.diffIdeal.neg_mem hm
  succDashv_mem_left {x} y hx := by
    obtain ⟨u, rfl⟩ := hsurj y; have hm := A.succDashv_sub_succVdash_mem_diffIdeal x (A.twist u)
    rwa [A.diffIdeal_succVdash_twist hx u, sub_zero] at hm
  succDashv_mem_right x {y} hy := by
    obtain ⟨u, rfl⟩ := hsurj x; simp [A.twist_succDashv_diffIdeal u hy]

/-- Under `twist`-invariance of `A.diffIdeal` and surjectivity of `A.twist`, the quotient
`D ⧸ A.diffIdeal` inherits a Hom-dendriform algebra structure. -/
def quotDendriform : HomDendriform R (D ⧸ A.diffIdeal) :=
  let hi := A.isIdeal_diffIdeal htwist hsurj
  let mkOp (B : D →ₗ[R] D →ₗ[R] D)
      (hL : ∀ {x : D} (y : D), x ∈ A.diffIdeal → B x y ∈ A.diffIdeal)
      (hR : ∀ (x : D) {y : D}, y ∈ A.diffIdeal → B x y ∈ A.diffIdeal) :
      (D ⧸ A.diffIdeal) →ₗ[R] (D ⧸ A.diffIdeal) →ₗ[R] (D ⧸ A.diffIdeal) :=
    A.diffIdeal.liftQ
      { toFun := fun x ↦ A.diffIdeal.liftQ (A.diffIdeal.mkQ.comp (B x)) fun y hy ↦ by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]; exact hR x hy
        map_add' := fun _ _ ↦ LinearMap.ext fun y ↦ Quotient.inductionOn y fun y ↦
          congrArg A.diffIdeal.mkQ (by simp)
        map_smul' := fun _ _ ↦ LinearMap.ext fun y ↦ Quotient.inductionOn y fun y ↦
          congrArg A.diffIdeal.mkQ (by simp) }
      (fun x hx ↦ LinearMap.ext fun y ↦ Quotient.inductionOn y fun y ↦ by
        change A.diffIdeal.mkQ (B x y) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hL y hx)
  { twist := A.diffIdeal.mapQ A.diffIdeal A.twist (fun _ hz ↦ htwist _ hz)
    prec := mkOp A.precVdash hi.precVdash_mem_left hi.precVdash_mem_right
    succ := mkOp A.succVdash hi.succVdash_mem_left hi.succVdash_mem_right
    prec_prec' x y z := Quotient.inductionOn₃ x y z fun x y z ↦
      congrArg A.diffIdeal.mkQ (A.hq1_left x y z).symm
    succ_prec' x y z := Quotient.inductionOn₃ x y z fun x y z ↦
      congrArg A.diffIdeal.mkQ (A.hq2_left x y z).symm
    succ_succ' x y z := Quotient.inductionOn₃ x y z fun x y z ↦
      congrArg A.diffIdeal.mkQ (A.hq3_left x y z) }

@[simp, grind =] theorem quotDendriform_twist_mkQ (x : D) :
    (A.quotDendriform htwist hsurj).twist (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (A.twist x) := rfl
@[simp, grind =] theorem quotDendriform_prec_mkQ (x y : D) :
    (A.quotDendriform htwist hsurj).prec (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (A.precVdash x y) := rfl
/-- Compatibility of `quotDendriform.prec` with `A.precDashv` at quotient classes. -/
theorem quotDendriform_prec_mkQ_eq_dashv (x y : D) :
    (A.quotDendriform htwist hsurj).prec (A.diffIdeal.mkQ x) (A.diffIdeal.mkQ y) =
      A.diffIdeal.mkQ (A.precDashv x y) := by
  change A.diffIdeal.mkQ (A.precVdash x y) = A.diffIdeal.mkQ (A.precDashv x y)
  rw [eq_comm, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact A.precDashv_sub_precVdash_mem_diffIdeal x y
@[simp, grind =] theorem quotDendriform_succ_mkQ (x y : D) :
    (A.quotDendriform htwist hsurj).succ (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (A.succVdash x y) := rfl
/-- Compatibility of `quotDendriform.succ` with `A.succDashv` at quotient classes. -/
theorem quotDendriform_succ_mkQ_eq_dashv (x y : D) :
    (A.quotDendriform htwist hsurj).succ (A.diffIdeal.mkQ x) (A.diffIdeal.mkQ y) =
      A.diffIdeal.mkQ (A.succDashv x y) := by
  change A.diffIdeal.mkQ (A.succVdash x y) = A.diffIdeal.mkQ (A.succDashv x y)
  rw [eq_comm, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact A.succDashv_sub_succVdash_mem_diffIdeal x y

end QuotSection

end HomQuadriDendriform

private def ofZeroProd {R : Type u} {D : Type v} [CommRing R] [AddCommGroup D] [Module R D]
    (α : D →ₗ[R] D) (pV pD sV sD : D →ₗ[R] D →ₗ[R] D) (P : (D →ₗ[R] D →ₗ[R] D) → Prop)
    (hpV : P pV) (hpD : P pD) (hsV : P sV) (hsD : P sD)
    (h₁ : ∀ {f g}, P f → P g → ∀ x y z : D, f (g x y) (α z) = 0)
    (h₂ : ∀ {f g}, P f → P g → ∀ x y z : D, f (α x) (g y z) = 0) :
    HomQuadriDendriform R D where
  twist := α; precVdash := pV; precDashv := pD; succVdash := sV; succDashv := sD
  hq1_left' x y z := by simp only [map_add, h₁ hpV hpV, h₂ hpV hpV, h₂ hpV hsV, add_zero]
  hq1_right' x y z := by simp only [map_add, h₁ hpV hpD, h₂ hpV hpV, h₂ hpV hsV, add_zero]
  hq2_left' x y z := by simp only [h₁ hpV hsV, h₂ hsV hpV]
  hq2_right' x y z := by simp only [h₁ hpV hsD, h₂ hsV hpV]
  hq3_left' x y z := by
    simp only [map_add, LinearMap.add_apply, h₂ hsV hsV, h₁ hsV hpV, h₁ hsV hsV, add_zero]
  hq3_right' x y z := by
    simp only [map_add, LinearMap.add_apply, h₂ hsV hsV, h₁ hsV hpD, h₁ hsV hsD, add_zero]
  hq4_left' x y z := by
    simp only [map_add, LinearMap.add_apply, h₂ hsV hsV, h₁ hsV hpD, h₁ hsV hsV, add_zero]
  hq4_right' x y z := by
    simp only [map_add, LinearMap.add_apply, h₂ hsV hsV, h₁ hsV hpV, h₁ hsV hsD, add_zero]
  hq5' x y z := by simp only [map_add, h₁ hpD hpV, h₂ hpV hpD, h₂ hpV hsD, add_zero]
  hq6' x y z := by simp only [h₁ hpD hsV, h₂ hsV hpD]
  hq7' x y z := by
    simp only [map_add, LinearMap.add_apply, h₂ hsV hsD, h₁ hsD hpV, h₁ hsD hsV, add_zero]
  hq8_left' x y z := by simp only [map_add, h₁ hpD hpD, h₂ hpD hpV, h₂ hpD hsV, add_zero]
  hq8_right' x y z := by simp only [map_add, h₁ hpD hpD, h₂ hpD hpD, h₂ hpD hsD, add_zero]
  hq9_left' x y z := by simp only [map_add, h₁ hpD hpD, h₂ hpD hpV, h₂ hpD hsD, add_zero]
  hq9_right' x y z := by simp only [map_add, h₁ hpD hpD, h₂ hpD hpD, h₂ hpD hsV, add_zero]
  hq10_left' x y z := by simp only [h₁ hpD hsD, h₂ hsD hpV]
  hq10_right' x y z := by simp only [h₁ hpD hsD, h₂ hsD hpD]
  hq11_left' x y z := by
    simp only [map_add, LinearMap.add_apply, h₂ hsD hsV, h₁ hsD hpD, h₁ hsD hsD, add_zero]
  hq11_right' x y z := by
    simp only [map_add, LinearMap.add_apply, h₂ hsD hsD, h₁ hsD hpD, h₁ hsD hsD, add_zero]

private def ofTwistZero {R : Type u} {D : Type v} [CommRing R] [AddCommGroup D] [Module R D]
    (pV pD sV sD : D →ₗ[R] D →ₗ[R] D) : HomQuadriDendriform R D :=
  ofZeroProd 0 pV pD sV sD (fun _ ↦ True) trivial trivial trivial trivial
    (fun _ _ _ _ _ ↦ by simp) (fun _ _ _ _ _ ↦ by simp)

private lemma ofTwistZero_isMultiplicative {R : Type u} {D : Type v} [CommRing R] [AddCommGroup D]
    [Module R D] (pV pD sV sD : D →ₗ[R] D →ₗ[R] D) :
    (ofTwistZero pV pD sV sD).IsMultiplicative :=
  ⟨fun _ _ ↦ by simp [ofTwistZero, ofZeroProd], fun _ _ ↦ by simp [ofTwistZero, ofZeroProd],
    fun _ _ ↦ by simp [ofTwistZero, ofZeroProd], fun _ _ ↦ by simp [ofTwistZero, ofZeroProd]⟩

private def mkBilin2 {K : Type*} [CommRing K] (f : (Fin 2 → K) → (Fin 2 → K) → Fin 2 → K)
    (ha₁ : ∀ x₁ x₂ y i, f (x₁ + x₂) y i = f x₁ y i + f x₂ y i := by
      intro _ _ _ i; fin_cases i <;> (dsimp; ring))
    (hs₁ : ∀ r x y i, f (r • x) y i = r * f x y i := by
      intro _ _ _ i; fin_cases i <;> (dsimp; ring))
    (ha₂ : ∀ x y₁ y₂ i, f x (y₁ + y₂) i = f x y₁ i + f x y₂ i := by
      intro _ _ _ i; fin_cases i <;> (dsimp; ring))
    (hs₂ : ∀ r x y i, f x (r • y) i = r * f x y i := by
      intro _ _ _ i; fin_cases i <;> (dsimp; ring)) :
    (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) :=
  LinearMap.mk₂ K f (fun _ _ _ ↦ funext (ha₁ _ _ _)) (fun _ _ _ ↦ funext (hs₁ _ _ _))
    (fun _ _ _ ↦ funext (ha₂ _ _ _)) (fun _ _ _ ↦ funext (hs₂ _ _ _))

/-- Counterexample showing `diffIdeal` need not be `twist`-invariant: on `Fin 2 → ℚ` with the
2-dimensional algebra `D₁` at parameter `a = 1`, `A.twist` is bijective yet `e₂ ∈ A.diffIdeal` and
`A.twist e₂ ∉ A.diffIdeal`, so `A.diffIdeal` is not an ideal. -/
theorem diffIdeal_not_twist_invariant_ex :
    ∃ (A : HomQuadriDendriform ℚ (Fin 2 → ℚ)) (e₂ : Fin 2 → ℚ),
      Function.Bijective A.twist ∧ e₂ ∈ A.diffIdeal ∧
      A.twist e₂ ∉ A.diffIdeal ∧ ¬ A.IsIdeal A.diffIdeal := by
  let α : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun x i ↦ match i with | 0 => x 0 + x 1 | 1 => x 1
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp [add_assoc, add_comm, add_left_comm]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add] }
  let mkOp : ℚ → (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) := fun k ↦
    mkBilin2 (fun x y i ↦ match i with | 0 => 0 | 1 => k * x 0 * y 0)
  have hP : ∀ k : ℚ, ∀ x y : Fin 2 → ℚ, (x 0 = 0 ∨ y 0 = 0 → mkOp k x y = 0) ∧ mkOp k x y 0 = 0 :=
    fun k x y ↦ ⟨by rintro (h | h) <;> ext i <;> fin_cases i <;> simp [mkOp, mkBilin2, h],
      by simp [mkOp, mkBilin2]⟩
  let A : HomQuadriDendriform ℚ (Fin 2 → ℚ) :=
    ofZeroProd α (mkOp 1) (mkOp 1) (mkOp 1) (mkOp (1 / 2 : ℚ))
      (fun f ↦ ∀ x y : Fin 2 → ℚ, (x 0 = 0 ∨ y 0 = 0 → f x y = 0) ∧ f x y 0 = 0)
      (hP 1) (hP 1) (hP 1) (hP (1 / 2))
      (fun hf hg _ _ _ ↦ (hf _ _).1 (Or.inl (hg _ _).2))
      (fun hf hg _ _ _ ↦ (hf _ _).1 (Or.inr (hg _ _).2))
  let e₁ : Fin 2 → ℚ := fun i ↦ match i with | 0 => 1 | 1 => 0
  let e₂ : Fin 2 → ℚ := fun i ↦ match i with | 0 => 0 | 1 => 1
  have hbij : Function.Bijective A.twist := by
    refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨fun i ↦ match i with | 0 => y 0 - y 1 | 1 => y 1, ?_⟩⟩
    · have h0 : x 0 + x 1 = y 0 + y 1 := congrFun h 0
      have h1 : x 1 = y 1 := congrFun h 1
      ext i; fin_cases i
      · change x 0 = y 0; linear_combination h0 - h1
      · exact h1
    · ext i; fin_cases i <;> simp [A, ofZeroProd, α]
  have he₂_mem : e₂ ∈ A.diffIdeal := by
    have heq : e₂ = (-2 : ℚ) • (A.succDashv e₁ e₁ - A.succVdash e₁ e₁) := by
      ext i; fin_cases i <;> simp [A, ofZeroProd, mkOp, mkBilin2, e₁, e₂]; norm_num
    rw [heq]; exact A.diffIdeal.smul_mem _ (A.succDashv_sub_succVdash_mem_diffIdeal e₁ e₁)
  have hnot : A.twist e₂ ∉ A.diffIdeal := fun hm ↦ by
    have hle : A.diffIdeal ≤ LinearMap.ker (LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0) :=
      by rw [HomQuadriDendriform.diffIdeal, Submodule.span_le]
         rintro _ ⟨x, y, rfl | rfl⟩ <;> simp [A, ofZeroProd, mkOp, mkBilin2]
    have h0 : (A.twist e₂) 0 = 0 := hle hm
    simp [A, ofZeroProd, α, e₂] at h0
  exact ⟨A, e₂, hbij, he₂_mem, hnot, fun hi ↦ hnot (hi.twist_mem he₂_mem)⟩

/-- Counterexample showing `diffIdeal` need not absorb multiplication without surjectivity of `α`:
on `ℚ × ℚ` with `α = 0`, `A` is multiplicative and `A.diffIdeal` is `twist`-invariant, yet
`e₀ ∈ A.diffIdeal` and `e₀ ≺_⊢ e₁ ∉ A.diffIdeal`, so `A.diffIdeal` is not an ideal. -/
theorem diffIdeal_not_ideal_of_nonSurj_ex :
    ∃ (A : HomQuadriDendriform ℚ (ℚ × ℚ)) (e₀ e₁ : ℚ × ℚ),
      A.IsMultiplicative ∧ (∀ z ∈ A.diffIdeal, A.twist z ∈ A.diffIdeal) ∧
      e₀ ∈ A.diffIdeal ∧ A.precVdash e₀ e₁ ∉ A.diffIdeal ∧ ¬ A.IsIdeal A.diffIdeal := by
  let mkP (k : ℚ) : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    LinearMap.mk₂ ℚ (fun x y ↦ (k * x.1 * y.1, x.1 * y.2))
      (fun _ _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring)
      (fun _ _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring)
  let A := ofTwistZero (mkP 1) (mkP 0) 0 0
  have he₀ : ((1 : ℚ), (0 : ℚ)) ∈ A.diffIdeal := by
    have h := A.diffIdeal.neg_mem (A.precDashv_sub_precVdash_mem_diffIdeal (1, 0) (1, 0))
    simpa [A, ofTwistZero, ofZeroProd, mkP] using h
  have hnot : A.precVdash (1, 0) (0, 1) ∉ A.diffIdeal := fun hm ↦ by
    have hle : A.diffIdeal ≤ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by
      rw [HomQuadriDendriform.diffIdeal, Submodule.span_le]
      rintro _ ⟨x, y, rfl | rfl⟩ <;> simp [A, ofTwistZero, ofZeroProd, mkP]
    have h2 : (A.precVdash (1, 0) (0, 1)).2 = 0 := hle hm
    simp [A, ofTwistZero, ofZeroProd, mkP] at h2
  exact ⟨A, (1, 0), (0, 1), ofTwistZero_isMultiplicative _ _ _ _,
    fun _ _ ↦ by simp [A, ofTwistZero, ofZeroProd], he₀, hnot,
    fun hi ↦ hnot (hi.precVdash_mem_left _ he₀)⟩

end DiffIdealAndQuotient

/-! ### 6. Product Algebra and Graph Characterization of Morphisms -/

section ProdAndGraph

variable {R : Type u} [CommRing R]
  {D : Type v} [AddCommGroup D] [Module R D] {D' : Type w} [AddCommGroup D'] [Module R D']

/-- Direct product of two Hom-quadri-dendriform algebras `A` and `B` on `D × D'`. -/
def HomQuadriDendriform.prod (A : HomQuadriDendriform R D) (B : HomQuadriDendriform R D') :
    HomQuadriDendriform R (D × D') :=
  let mkOp (B₁ : D →ₗ[R] D →ₗ[R] D) (B₂ : D' →ₗ[R] D' →ₗ[R] D') :
      (D × D') →ₗ[R] (D × D') →ₗ[R] (D × D') :=
    LinearMap.mk₂ R (fun x y ↦ (B₁ x.1 y.1, B₂ x.2 y.2))
      (fun _ _ _ ↦ Prod.ext (by simp) (by simp)) (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
      (fun _ _ _ ↦ Prod.ext (by simp) (by simp)) (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
  { twist := LinearMap.prodMap A.twist B.twist
    precVdash := mkOp A.precVdash B.precVdash, precDashv := mkOp A.precDashv B.precDashv
    succVdash := mkOp A.succVdash B.succVdash, succDashv := mkOp A.succDashv B.succDashv
    hq1_left' x y z := Prod.ext (A.hq1_left x.1 y.1 z.1) (B.hq1_left x.2 y.2 z.2),
    hq1_right' x y z := Prod.ext (A.hq1_right x.1 y.1 z.1) (B.hq1_right x.2 y.2 z.2),
    hq2_left' x y z := Prod.ext (A.hq2_left x.1 y.1 z.1) (B.hq2_left x.2 y.2 z.2),
    hq2_right' x y z := Prod.ext (A.hq2_right x.1 y.1 z.1) (B.hq2_right x.2 y.2 z.2),
    hq3_left' x y z := Prod.ext (A.hq3_left x.1 y.1 z.1) (B.hq3_left x.2 y.2 z.2),
    hq3_right' x y z := Prod.ext (A.hq3_right x.1 y.1 z.1) (B.hq3_right x.2 y.2 z.2),
    hq4_left' x y z := Prod.ext (A.hq4_left x.1 y.1 z.1) (B.hq4_left x.2 y.2 z.2),
    hq4_right' x y z := Prod.ext (A.hq4_right x.1 y.1 z.1) (B.hq4_right x.2 y.2 z.2),
    hq5' x y z := Prod.ext (A.hq5 x.1 y.1 z.1) (B.hq5 x.2 y.2 z.2),
    hq6' x y z := Prod.ext (A.hq6 x.1 y.1 z.1) (B.hq6 x.2 y.2 z.2),
    hq7' x y z := Prod.ext (A.hq7 x.1 y.1 z.1) (B.hq7 x.2 y.2 z.2),
    hq8_left' x y z := Prod.ext (A.hq8_left x.1 y.1 z.1) (B.hq8_left x.2 y.2 z.2),
    hq8_right' x y z := Prod.ext (A.hq8_right x.1 y.1 z.1) (B.hq8_right x.2 y.2 z.2),
    hq9_left' x y z := Prod.ext (A.hq9_left x.1 y.1 z.1) (B.hq9_left x.2 y.2 z.2),
    hq9_right' x y z := Prod.ext (A.hq9_right x.1 y.1 z.1) (B.hq9_right x.2 y.2 z.2),
    hq10_left' x y z := Prod.ext (A.hq10_left x.1 y.1 z.1) (B.hq10_left x.2 y.2 z.2),
    hq10_right' x y z := Prod.ext (A.hq10_right x.1 y.1 z.1) (B.hq10_right x.2 y.2 z.2),
    hq11_left' x y z := Prod.ext (A.hq11_left x.1 y.1 z.1) (B.hq11_left x.2 y.2 z.2),
    hq11_right' x y z := Prod.ext (A.hq11_right x.1 y.1 z.1) (B.hq11_right x.2 y.2 z.2) }

section ProdSimp
variable (A : HomQuadriDendriform R D) (B : HomQuadriDendriform R D')
@[simp, grind =] theorem HomQuadriDendriform.prod_twist_apply (x : D × D') :
    (A.prod B).twist x = (A.twist x.1, B.twist x.2) := rfl
@[simp, grind =] theorem HomQuadriDendriform.prod_precVdash_apply (x y : D × D') :
    (A.prod B).precVdash x y = (A.precVdash x.1 y.1, B.precVdash x.2 y.2) := rfl
@[simp, grind =] theorem HomQuadriDendriform.prod_precDashv_apply (x y : D × D') :
    (A.prod B).precDashv x y = (A.precDashv x.1 y.1, B.precDashv x.2 y.2) := rfl
@[simp, grind =] theorem HomQuadriDendriform.prod_succVdash_apply (x y : D × D') :
    (A.prod B).succVdash x y = (A.succVdash x.1 y.1, B.succVdash x.2 y.2) := rfl
@[simp, grind =] theorem HomQuadriDendriform.prod_succDashv_apply (x y : D × D') :
    (A.prod B).succDashv x y = (A.succDashv x.1 y.1, B.succDashv x.2 y.2) := rfl
end ProdSimp

/-- A linear map `ξ : D →ₗ[R] D'` is a Hom-quadri-dendriform morphism from `A` to `B` if and only
if its graph `{(x, ξ x) | x ∈ D}` is a subalgebra of `A.prod B`. -/
theorem isHomQuadriDendriformHom_iff_isSubalgebra_graph
    {A : HomQuadriDendriform R D} {B : HomQuadriDendriform R D'} (ξ : D →ₗ[R] D') :
    (∃ f : HomQuadriDendriformHom A B, f.toLinearMap = ξ) ↔
      (A.prod B).IsSubalgebra (LinearMap.range (LinearMap.id.prod ξ)) := by
  constructor
  · rintro ⟨f, rfl⟩; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact ⟨A.twist x, by simp⟩
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨A.precVdash x y, by simp⟩
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨A.precDashv x y, by simp⟩
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨A.succVdash x y, by simp⟩
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨A.succDashv x y, by simp⟩
  · intro hsub
    have hmap : ∀ {a : D} {b : D'}, (a, b) ∈ LinearMap.range (LinearMap.id.prod ξ) →
        ξ a = b := by
      rintro a b ⟨u, hu⟩
      have h1 : u = a := congrArg Prod.fst hu
      have h2 : ξ u = b := congrArg Prod.snd hu
      exact (congrArg ξ h1).symm.trans h2
    have hmem : ∀ x : D, (x, ξ x) ∈ LinearMap.range (LinearMap.id.prod ξ) := fun x ↦ ⟨x, rfl⟩
    refine ⟨{
      toLinearMap := ξ
      map_twist' := fun x ↦ hmap (hsub.twist_mem (hmem x))
      map_precVdash' := fun x y ↦ hmap (hsub.precVdash_mem (hmem x) (hmem y))
      map_precDashv' := fun x y ↦ hmap (hsub.precDashv_mem (hmem x) (hmem y))
      map_succVdash' := fun x y ↦ hmap (hsub.succVdash_mem (hmem x) (hmem y))
      map_succDashv' := fun x y ↦ hmap (hsub.succDashv_mem (hmem x) (hmem y)) }, rfl⟩

end ProdAndGraph

/-! ### 7. Hemi-Semidirect Product Hom-Quadri-Dendriform Algebra -/

section HemiSemidirect

namespace HomDendriformRep

variable {R : Type u} [CommRing R]
  {D : Type v} [AddCommGroup D] [Module R D] {V : Type w} [AddCommGroup V] [Module R V]

/-- The *hemi-semidirect product* Hom-quadri-dendriform algebra on `D × V` associated with a
representation `rep` of a Hom-dendriform algebra `A` on `V`. -/
def hemiSemidirect {A : HomDendriform R D} (rep : HomDendriformRep (M := V) A) :
    HomQuadriDendriform R (D × V) :=
  let mkL (mul : D →ₗ[R] D →ₗ[R] D) (actL : D →ₗ[R] V →ₗ[R] V) :
      (D × V) →ₗ[R] (D × V) →ₗ[R] (D × V) :=
    LinearMap.mk₂ R (fun x y ↦ (mul x.1 y.1, actL x.1 y.2))
      (fun _ _ _ ↦ Prod.ext (by simp) (by simp)) (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
      (fun _ _ _ ↦ Prod.ext (by simp) (by simp)) (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
  let mkR (mul : D →ₗ[R] D →ₗ[R] D) (actR : V →ₗ[R] D →ₗ[R] V) :
      (D × V) →ₗ[R] (D × V) →ₗ[R] (D × V) :=
    LinearMap.mk₂ R (fun x y ↦ (mul x.1 y.1, actR x.2 y.1))
      (fun _ _ _ ↦ Prod.ext (by simp) (by simp)) (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
      (fun _ _ _ ↦ Prod.ext (by simp) (by simp)) (fun _ _ _ ↦ Prod.ext (by simp) (by simp))
  { twist := LinearMap.prodMap A.twist rep.twist
    precVdash := mkL A.prec rep.precL, precDashv := mkR A.prec rep.precR
    succVdash := mkL A.succ rep.succL, succDashv := mkR A.succ rep.succR
    hq1_left' _ _ _ := Prod.ext (A.prec_prec _ _ _).symm (rep.left_prec_prec _ _ _)
    hq1_right' _ _ _ := Prod.ext (A.prec_prec _ _ _).symm (rep.left_prec_prec _ _ _)
    hq2_left' _ _ _ := Prod.ext (A.succ_prec _ _ _).symm (rep.left_succ_prec _ _ _)
    hq2_right' _ _ _ := Prod.ext (A.succ_prec _ _ _).symm (rep.left_succ_prec _ _ _)
    hq3_left' _ _ _ := Prod.ext (A.succ_succ _ _ _) (rep.left_succ_succ _ _ _)
    hq3_right' _ _ _ := Prod.ext (A.succ_succ _ _ _) (rep.left_succ_succ _ _ _)
    hq4_left' _ _ _ := Prod.ext (A.succ_succ _ _ _) (rep.left_succ_succ _ _ _)
    hq4_right' _ _ _ := Prod.ext (A.succ_succ _ _ _) (rep.left_succ_succ _ _ _)
    hq5' _ _ _ := Prod.ext (A.prec_prec _ _ _).symm (rep.mixed_prec_prec _ _ _)
    hq6' _ _ _ := Prod.ext (A.succ_prec _ _ _).symm (rep.mixed_succ_prec _ _ _)
    hq7' _ _ _ := Prod.ext (A.succ_succ _ _ _) (rep.mixed_succ_succ _ _ _).symm
    hq8_left' _ _ _ := Prod.ext (A.prec_prec _ _ _).symm (rep.right_prec_prec _ _ _).symm
    hq8_right' _ _ _ := Prod.ext (A.prec_prec _ _ _).symm (rep.right_prec_prec _ _ _).symm
    hq9_left' _ _ _ := Prod.ext (A.prec_prec _ _ _).symm (rep.right_prec_prec _ _ _).symm
    hq9_right' _ _ _ := Prod.ext (A.prec_prec _ _ _).symm (rep.right_prec_prec _ _ _).symm
    hq10_left' _ _ _ := Prod.ext (A.succ_prec _ _ _).symm (rep.right_succ_prec _ _ _).symm
    hq10_right' _ _ _ := Prod.ext (A.succ_prec _ _ _).symm (rep.right_succ_prec _ _ _).symm
    hq11_left' _ _ _ := Prod.ext (A.succ_succ _ _ _) (rep.right_succ_succ _ _ _).symm
    hq11_right' _ _ _ := Prod.ext (A.succ_succ _ _ _) (rep.right_succ_succ _ _ _).symm }

variable {A : HomDendriform R D} (rep : HomDendriformRep (M := V) A)

@[simp, grind =] theorem hemiSemidirect_twist_apply (x : D × V) :
    rep.hemiSemidirect.twist x = (A.twist x.1, rep.twist x.2) := rfl
@[simp, grind =] theorem hemiSemidirect_precVdash_apply (x y : D × V) :
    rep.hemiSemidirect.precVdash x y = (A.prec x.1 y.1, rep.precL x.1 y.2) := rfl
@[simp, grind =] theorem hemiSemidirect_precDashv_apply (x y : D × V) :
    rep.hemiSemidirect.precDashv x y = (A.prec x.1 y.1, rep.precR x.2 y.1) := rfl
@[simp, grind =] theorem hemiSemidirect_succVdash_apply (x y : D × V) :
    rep.hemiSemidirect.succVdash x y = (A.succ x.1 y.1, rep.succL x.1 y.2) := rfl
@[simp, grind =] theorem hemiSemidirect_succDashv_apply (x y : D × V) :
    rep.hemiSemidirect.succDashv x y = (A.succ x.1 y.1, rep.succR x.2 y.1) := rfl

end HomDendriformRep

end HemiSemidirect

/-! ### 8. Relative Averaging Operators and Graph Characterization -/

section RelativeAveraging

variable {R : Type u} [CommRing R]
  {D : Type v} [AddCommGroup D] [Module R D] {V : Type w} [AddCommGroup V] [Module R V]

/-- A linear map `T : V →ₗ[R] D` is a *relative averaging operator* on a Hom-dendriform algebra
`A` with respect to a representation `rep` on `V` if `T ∘ β = α ∘ T` and `T` satisfies the four
left/right averaging identities for `prec` and `succ`. -/
class HomDendriformRep.IsRelativeAveragingOp {A : HomDendriform R D}
    (rep : HomDendriformRep (M := V) A) (T : V →ₗ[R] D) : Prop where
  /-- Commutation with twisting maps: `T (β u) = α (T u)`. -/
  comm_twist : ∀ u : V, T (rep.twist u) = A.twist (T u)
  /-- Left `prec` averaging identity: `T u ≺ T v = T (T u ≺_l v)`. -/
  prec_left : ∀ u v : V, A.prec (T u) (T v) = T (rep.precL (T u) v)
  /-- Right `prec` averaging identity: `T u ≺ T v = T (u ≺_r T v)`. -/
  prec_right : ∀ u v : V, A.prec (T u) (T v) = T (rep.precR u (T v))
  /-- Left `succ` averaging identity: `T u ≻ T v = T (T u ≻_l v)`. -/
  succ_left : ∀ u v : V, A.succ (T u) (T v) = T (rep.succL (T u) v)
  /-- Right `succ` averaging identity: `T u ≻ T v = T (u ≻_r T v)`. -/
  succ_right : ∀ u v : V, A.succ (T u) (T v) = T (rep.succR u (T v))

/-- Characterization of `HomDendriformRep.IsRelativeAveragingOp`. -/
@[simp, grind =] theorem HomDendriformRep.isRelativeAveragingOp_iff {A : HomDendriform R D}
    (rep : HomDendriformRep (M := V) A) (T : V →ₗ[R] D) :
    rep.IsRelativeAveragingOp T ↔
      (∀ u : V, T (rep.twist u) = A.twist (T u)) ∧
      (∀ u v : V, A.prec (T u) (T v) = T (rep.precL (T u) v)) ∧
      (∀ u v : V, A.prec (T u) (T v) = T (rep.precR u (T v))) ∧
      (∀ u v : V, A.succ (T u) (T v) = T (rep.succL (T u) v)) ∧
      (∀ u v : V, A.succ (T u) (T v) = T (rep.succR u (T v))) :=
  ⟨fun h ↦ ⟨h.comm_twist, h.prec_left, h.prec_right, h.succ_left, h.succ_right⟩,
    fun ⟨hc, hpl, hpr, hsl, hsr⟩ ↦ ⟨hc, hpl, hpr, hsl, hsr⟩⟩

/-- An *averaging operator* on a Hom-dendriform algebra `A` is a relative averaging operator with
respect to the adjoint representation `A.adjointRep`. -/
abbrev HomDendriform.IsAveragingOp (A : HomDendriform R D) (T : D →ₗ[R] D) : Prop :=
  A.adjointRep.IsRelativeAveragingOp T

/-- Characterization of `HomDendriform.IsAveragingOp`. -/
@[grind =] theorem HomDendriform.isAveragingOp_iff (A : HomDendriform R D) (T : D →ₗ[R] D) :
    A.IsAveragingOp T ↔
      (∀ x : D, T (A.twist x) = A.twist (T x)) ∧
      (∀ x y : D, A.prec (T x) (T y) = T (A.prec (T x) y)) ∧
      (∀ x y : D, A.prec (T x) (T y) = T (A.prec x (T y))) ∧
      (∀ x y : D, A.succ (T x) (T y) = T (A.succ (T x) y)) ∧
      (∀ x y : D, A.succ (T x) (T y) = T (A.succ x (T y))) :=
  A.adjointRep.isRelativeAveragingOp_iff T

end RelativeAveraging

/-- An *averaging Hom-dendriform algebra* `(D, T)` consists of a Hom-dendriform algebra endowed
with an averaging operator `T : D →ₗ[R] D`. -/
@[ext]
structure AveragingHomDendriform (R : Type u) (D : Type v) [CommRing R] [AddCommGroup D]
    [Module R D] extends HomDendriform R D where
  /-- The averaging operator on `D`. -/
  op : D →ₗ[R] D
  /-- Proof that `op` is an averaging operator on `toHomDendriform`. -/
  isAveragingOp : toHomDendriform.IsAveragingOp op

attribute [instance] AveragingHomDendriform.isAveragingOp

/-- The zero averaging Hom-dendriform algebra on `D` with zero operator. -/
def AveragingHomDendriform.zero (R : Type u) (D : Type v) [CommRing R] [AddCommGroup D]
    [Module R D] : AveragingHomDendriform R D where
  toHomDendriform := HomDendriform.zero R D
  op := 0
  isAveragingOp := by simp

/-- Inhabited instance on `AveragingHomDendriform R D`. -/
instance {R : Type u} {D : Type v} [CommRing R] [AddCommGroup D] [Module R D] :
    Inhabited (AveragingHomDendriform R D) := ⟨AveragingHomDendriform.zero R D⟩

section RelativeAveragingGraph

variable {R : Type u} [CommRing R]
  {D : Type v} [AddCommGroup D] [Module R D] {V : Type w} [AddCommGroup V] [Module R V]

/-- A linear map `T : V →ₗ[R] D` is a relative averaging operator on `A` with respect to `rep` if
and only if its graph `{(T u, u) | u ∈ V}` is a subalgebra of `rep.hemiSemidirect`. -/
theorem isRelativeAveragingOp_iff_isSubalgebra_graph {A : HomDendriform R D}
    (rep : HomDendriformRep (M := V) A) (T : V →ₗ[R] D) :
    rep.IsRelativeAveragingOp T ↔
      (rep.hemiSemidirect).IsSubalgebra (LinearMap.range (T.prod LinearMap.id)) := by
  rw [rep.isRelativeAveragingOp_iff T, HomQuadriDendriform.isSubalgebra_iff]
  constructor
  · rintro ⟨hc, hpl, hpr, hsl, hsr⟩; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨u, rfl⟩; exact ⟨rep.twist u, by simp [hc u]⟩
    · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨rep.precL (T u) v, by simp [hpl u v]⟩
    · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨rep.precR u (T v), by simp [hpr u v]⟩
    · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨rep.succL (T u) v, by simp [hsl u v]⟩
    · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨rep.succR u (T v), by simp [hsr u v]⟩
  · rintro ⟨htw, h1, h2, h3, h4⟩
    have hmap : ∀ {a : D} {b : V}, (a, b) ∈ LinearMap.range (T.prod LinearMap.id) → a = T b := by
      rintro a b ⟨w, hw⟩
      have hfst : T w = a := congrArg Prod.fst hw
      have hsnd : w = b := congrArg Prod.snd hw
      exact hfst.symm.trans (congrArg T hsnd)
    have hmem : ∀ u : V, (T u, u) ∈ LinearMap.range (T.prod LinearMap.id) := fun u ↦ ⟨u, rfl⟩
    exact ⟨fun u ↦ (hmap (htw (hmem u))).symm,
      fun u v ↦ hmap (h1 (hmem u) (hmem v)),
      fun u v ↦ hmap (h2 (hmem u) (hmem v)),
      fun u v ↦ hmap (h3 (hmem u) (hmem v)),
      fun u v ↦ hmap (h4 (hmem u) (hmem v))⟩

end RelativeAveragingGraph

/-! ### 9. Induced Hom-Quadri-Dendriform Structures (`\label{prop3.11}`, Corollary 2.12) -/

section AveragingToQuadri

variable {R : Type u} [CommRing R]
  {D : Type v} [AddCommGroup D] [Module R D] {V : Type w} [AddCommGroup V] [Module R V]

namespace HomDendriformRep

variable {A : HomDendriform R D} (rep : HomDendriformRep (M := V) A)
  (T : V →ₗ[R] D) [havg : rep.IsRelativeAveragingOp T]

/-- A relative averaging operator `T : V →ₗ[R] D` on a Hom-dendriform algebra `A` with respect to
a representation `rep` induces a Hom-quadri-dendriform algebra structure on `V`. -/
def toHomQuadriDendriform : HomQuadriDendriform R V :=
  let hc := IsRelativeAveragingOp.comm_twist (rep := rep) (T := T)
  let hpl := IsRelativeAveragingOp.prec_left (rep := rep) (T := T)
  let hpr := IsRelativeAveragingOp.prec_right (rep := rep) (T := T)
  let hsl := IsRelativeAveragingOp.succ_left (rep := rep) (T := T)
  let hsr := IsRelativeAveragingOp.succ_right (rep := rep) (T := T)
  { twist := rep.twist
    precVdash := rep.precL.comp T, precDashv := rep.precR.compl₂ T
    succVdash := rep.succL.comp T, succDashv := rep.succR.compl₂ T
    hq1_left' _ _ _ := by
      simp only [LinearMap.comp_apply]; rw [← hpl, rep.left_prec_prec, ← hc]
    hq1_right' _ _ _ := by
      simp only [LinearMap.comp_apply, LinearMap.compl₂_apply]; rw [← hpr, rep.left_prec_prec, ← hc]
    hq2_left' _ _ _ := by
      simp only [LinearMap.comp_apply]; rw [← hsl, rep.left_succ_prec, ← hc]
    hq2_right' _ _ _ := by
      simp only [LinearMap.comp_apply, LinearMap.compl₂_apply]; rw [← hsr, rep.left_succ_prec, ← hc]
    hq3_left' _ _ _ := by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add]
      rw [hc, rep.left_succ_succ, hpl, hsl, map_add, LinearMap.add_apply]
    hq3_right' _ _ _ := by
      simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.add_apply, map_add]
      rw [hc, rep.left_succ_succ, hpr, hsr, map_add, LinearMap.add_apply]
    hq4_left' _ _ _ := by
      simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.add_apply, map_add]
      rw [hc, rep.left_succ_succ, hpr, hsl, map_add, LinearMap.add_apply]
    hq4_right' _ _ _ := by
      simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.add_apply, map_add]
      rw [hc, rep.left_succ_succ, hpl, hsr, map_add, LinearMap.add_apply]
    hq5' _ _ _ := by
      simp only [LinearMap.comp_apply, LinearMap.compl₂_apply]; rw [hc, rep.mixed_prec_prec, ← hc]
    hq6' _ _ _ := by
      simp only [LinearMap.comp_apply, LinearMap.compl₂_apply]; rw [hc, rep.mixed_succ_prec, ← hc]
    hq7' _ _ _ := by
      simp only [LinearMap.comp_apply, LinearMap.compl₂_apply]; rw [hc, ← rep.mixed_succ_succ, hc]
    hq8_left' _ _ _ := by
      simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, map_add]
      rw [hc, ← rep.right_prec_prec, hpl, hsl, map_add]
    hq8_right' _ _ _ := by
      simp only [LinearMap.compl₂_apply, map_add]; rw [hc, ← rep.right_prec_prec, hpr, hsr, map_add]
    hq9_left' _ _ _ := by
      simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, map_add]
      rw [hc, ← rep.right_prec_prec, hpl, hsr, map_add]
    hq9_right' _ _ _ := by
      simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, map_add]
      rw [hc, ← rep.right_prec_prec, hpr, hsl, map_add]
    hq10_left' _ _ _ := by
      simp only [LinearMap.comp_apply, LinearMap.compl₂_apply]; rw [hc, ← rep.right_succ_prec, hpl]
    hq10_right' _ _ _ := by
      simp only [LinearMap.compl₂_apply]; rw [hc, ← rep.right_succ_prec, hpr]
    hq11_left' _ _ _ := by
      simp only [LinearMap.comp_apply, LinearMap.compl₂_apply]
      rw [hc, ← hsl, ← rep.right_succ_succ]
    hq11_right' _ _ _ := by
      simp only [LinearMap.compl₂_apply]; rw [hc, ← hsr, ← rep.right_succ_succ] }

@[simp, grind =] theorem toHomQuadriDendriform_twist :
    (rep.toHomQuadriDendriform T).twist = rep.twist := rfl
@[simp, grind =] theorem toHomQuadriDendriform_precVdash (u v : V) :
    (rep.toHomQuadriDendriform T).precVdash u v = rep.precL (T u) v := rfl
@[simp, grind =] theorem toHomQuadriDendriform_precDashv (u v : V) :
    (rep.toHomQuadriDendriform T).precDashv u v = rep.precR u (T v) := rfl
@[simp, grind =] theorem toHomQuadriDendriform_succVdash (u v : V) :
    (rep.toHomQuadriDendriform T).succVdash u v = rep.succL (T u) v := rfl
@[simp, grind =] theorem toHomQuadriDendriform_succDashv (u v : V) :
    (rep.toHomQuadriDendriform T).succDashv u v = rep.succR u (T v) := rfl

/-- A relative averaging operator `T : V →ₗ[R] D` is a morphism of Hom-quadri-dendriform algebras
from `rep.toHomQuadriDendriform T` to `A.toHomQuadriDendriform`. -/
def averagingToQuadriHom :
    HomQuadriDendriformHom (rep.toHomQuadriDendriform T) A.toHomQuadriDendriform where
  toLinearMap := T
  map_twist' u := IsRelativeAveragingOp.comm_twist (rep := rep) (T := T) u
  map_precVdash' u v := (IsRelativeAveragingOp.prec_left (rep := rep) (T := T) u v).symm
  map_precDashv' u v := (IsRelativeAveragingOp.prec_right (rep := rep) (T := T) u v).symm
  map_succVdash' u v := (IsRelativeAveragingOp.succ_left (rep := rep) (T := T) u v).symm
  map_succDashv' u v := (IsRelativeAveragingOp.succ_right (rep := rep) (T := T) u v).symm

@[simp, grind =] theorem averagingToQuadriHom_apply (u : V) :
    rep.averagingToQuadriHom T u = T u := rfl

end HomDendriformRep

namespace HomDendriform

variable (A : HomDendriform R D) (T : D →ₗ[R] D) [A.IsAveragingOp T]

/-- An averaging operator `T` on a Hom-dendriform algebra `A` induces a Hom-quadri-dendriform
algebra structure on `D` via `x ≺^T_⊢ y = T x ≺ y`, `x ≺^T_⊣ y = x ≺ T y`,
`x ≻^T_⊢ y = T x ≻ y`, and `x ≻^T_⊣ y = x ≻ T y`. -/
def averagingToHomQuadriDendriform : HomQuadriDendriform R D :=
  A.adjointRep.toHomQuadriDendriform T

@[simp, grind =] theorem averagingToHomQuadriDendriform_twist :
    (A.averagingToHomQuadriDendriform T).twist = A.twist := rfl
@[simp, grind =] theorem averagingToHomQuadriDendriform_precVdash (x y : D) :
    (A.averagingToHomQuadriDendriform T).precVdash x y = A.prec (T x) y := rfl
@[simp, grind =] theorem averagingToHomQuadriDendriform_precDashv (x y : D) :
    (A.averagingToHomQuadriDendriform T).precDashv x y = A.prec x (T y) := rfl
@[simp, grind =] theorem averagingToHomQuadriDendriform_succVdash (x y : D) :
    (A.averagingToHomQuadriDendriform T).succVdash x y = A.succ (T x) y := rfl
@[simp, grind =] theorem averagingToHomQuadriDendriform_succDashv (x y : D) :
    (A.averagingToHomQuadriDendriform T).succDashv x y = A.succ x (T y) := rfl

/-- An averaging operator `T` on `A` is a Hom-quadri-dendriform morphism from
`A.averagingToHomQuadriDendriform T` to `A.toHomQuadriDendriform`. -/
def averagingToQuadriHom :
    HomQuadriDendriformHom (A.averagingToHomQuadriDendriform T) A.toHomQuadriDendriform :=
  A.adjointRep.averagingToQuadriHom T

@[simp, grind =] theorem averagingToQuadriHom_apply (x : D) :
    A.averagingToQuadriHom T x = T x := rfl

end HomDendriform

end AveragingToQuadri

/-! ### 10. Embedding into an Averaging Hom-Dendriform Quotient (Theorem 2.13) -/

section QuotientRep

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]

namespace HomQuadriDendriform

section QuotRepSec

variable (A : HomQuadriDendriform R D)
  (htwist : ∀ z ∈ A.diffIdeal, A.twist z ∈ A.diffIdeal)
  (hsurj : Function.Surjective A.twist)
include htwist hsurj

/-- Under `twist`-invariance of `A.diffIdeal` and surjectivity of `A.twist`, `D` carries a
representation of `A.quotDendriform htwist hsurj` given on quotient classes by `mkQ x ≺_l y =
x ≺_⊢ y`, `mkQ x ≻_l y = x ≻_⊢ y`, `y ≺_r mkQ x = y ≺_⊣ x`, and `y ≻_r mkQ x = y ≻_⊣ x`. -/
def quotRep : HomDendriformRep (M := D) (A.quotDendriform htwist hsurj) where
  twist := A.twist
  precL := A.diffIdeal.liftQ A.precVdash fun _ hx ↦ LinearMap.ext fun y ↦ by
    obtain ⟨u, rfl⟩ := hsurj y; exact A.diffIdeal_precVdash_twist hx u
  succL := A.diffIdeal.liftQ A.succVdash fun _ hx ↦ LinearMap.ext fun y ↦ by
    obtain ⟨u, rfl⟩ := hsurj y; exact A.diffIdeal_succVdash_twist hx u
  precR := (A.diffIdeal.liftQ A.precDashv.flip fun _ hx ↦ LinearMap.ext fun y ↦ by
    obtain ⟨u, rfl⟩ := hsurj y; exact A.twist_precDashv_diffIdeal u hx).flip
  succR := (A.diffIdeal.liftQ A.succDashv.flip fun _ hx ↦ LinearMap.ext fun y ↦ by
    obtain ⟨u, rfl⟩ := hsurj y; exact A.twist_succDashv_diffIdeal u hx).flip
  left_prec_prec' x y m := Quotient.inductionOn₂ x y fun x y ↦ A.hq1_left x y m
  left_succ_prec' x y m := Quotient.inductionOn₂ x y fun x y ↦ A.hq2_left x y m
  left_succ_succ' x y m := Quotient.inductionOn₂ x y fun x y ↦ A.hq3_left x y m
  right_prec_prec' m x y := Quotient.inductionOn₂ x y fun x y ↦ (A.hq8_left m x y).symm
  right_succ_prec' m x y := Quotient.inductionOn₂ x y fun x y ↦ (A.hq10_left m x y).symm
  right_succ_succ' m x y := Quotient.inductionOn₂ x y fun x y ↦ (A.hq11_left m x y).symm
  mixed_prec_prec' x m y := Quotient.inductionOn₂ x y fun x y ↦ A.hq5 x m y
  mixed_succ_prec' x m y := Quotient.inductionOn₂ x y fun x y ↦ A.hq6 x m y
  mixed_succ_succ' x m y := Quotient.inductionOn₂ x y fun x y ↦ (A.hq7 x m y).symm

/-- Twist map of `HomQuadriDendriform.quotRep`. -/
@[simp, grind =] theorem quotRep_twist : (A.quotRep htwist hsurj).twist = A.twist := rfl
/-- Evaluation of `precL` on `HomQuadriDendriform.quotRep` at quotient classes. -/
@[simp, grind =] theorem quotRep_precL_mkQ (x y : D) :
    (A.quotRep htwist hsurj).precL (Submodule.Quotient.mk x) y = A.precVdash x y := rfl
/-- Evaluation of `succL` on `HomQuadriDendriform.quotRep` at quotient classes. -/
@[simp, grind =] theorem quotRep_succL_mkQ (x y : D) :
    (A.quotRep htwist hsurj).succL (Submodule.Quotient.mk x) y = A.succVdash x y := rfl
/-- Evaluation of `precR` on `HomQuadriDendriform.quotRep` at quotient classes. -/
@[simp, grind =] theorem quotRep_precR_mkQ (y x : D) :
    (A.quotRep htwist hsurj).precR y (Submodule.Quotient.mk x) = A.precDashv y x := rfl
/-- Evaluation of `succR` on `HomQuadriDendriform.quotRep` at quotient classes. -/
@[simp, grind =] theorem quotRep_succR_mkQ (y x : D) :
    (A.quotRep htwist hsurj).succR y (Submodule.Quotient.mk x) = A.succDashv y x := rfl

/-- Under `twist`-invariance of `A.diffIdeal` and surjectivity of `A.twist`, the quotient map
`A.diffIdeal.mkQ : D →ₗ[R] D ⧸ A.diffIdeal` is a relative averaging operator on
`A.quotDendriform htwist hsurj` with respect to `A.quotRep htwist hsurj`. -/
theorem isRelativeAveragingOp_quotMkQ :
    (A.quotRep htwist hsurj).IsRelativeAveragingOp A.diffIdeal.mkQ where
  comm_twist _ := rfl; prec_left _ _ := rfl; succ_left _ _ := rfl
  prec_right u v := A.quotDendriform_prec_mkQ_eq_dashv htwist hsurj u v
  succ_right u v := A.quotDendriform_succ_mkQ_eq_dashv htwist hsurj u v

/-- Applying `HomDendriformRep.toHomQuadriDendriform` to the quotient representation
`A.quotRep htwist hsurj` and relative averaging operator `A.diffIdeal.mkQ` recovers `A`. -/
theorem quotRep_toHomQuadriDendriform_eq :
    (A.quotRep htwist hsurj).toHomQuadriDendriform A.diffIdeal.mkQ
      (havg := A.isRelativeAveragingOp_quotMkQ htwist hsurj) = A := by
  ext <;> rfl

end QuotRepSec

end HomQuadriDendriform

/-- Counterexample showing `quotRep` is ill-defined without surjectivity of `α`: on `D = ℚ` with
`α = 0`, `x ≺_⊢ y = x * y`, and `≺_⊣ = ≻_⊢ = ≻_⊣ = 0`, `A` is multiplicative and
`A.diffIdeal = ⊤` is an ideal, yet `1 ∈ A.diffIdeal` and `1 ≺_⊢ 1 ≠ 0`, so `x ↦ A.precVdash x y`
does not descend to `D ⧸ A.diffIdeal`. -/
theorem quotRep_not_wellDefined_of_nonSurj :
    ∃ (A : HomQuadriDendriform ℚ ℚ),
      A.IsMultiplicative ∧ A.IsIdeal A.diffIdeal ∧
      (1 : ℚ) ∈ A.diffIdeal ∧ A.precVdash 1 1 ≠ 0 ∧
      ¬ ∃ (precL : (ℚ ⧸ A.diffIdeal) →ₗ[ℚ] ℚ →ₗ[ℚ] ℚ),
          ∀ x y : ℚ, precL (A.diffIdeal.mkQ x) y = A.precVdash x y := by
  let A := ofTwistZero (LinearMap.mul ℚ ℚ) 0 0 0
  have h1mem : (1 : ℚ) ∈ A.diffIdeal := by
    simpa [A, ofTwistZero, ofZeroProd] using
      A.diffIdeal.neg_mem (A.precDashv_sub_precVdash_mem_diffIdeal 1 1)
  have htop : A.diffIdeal = ⊤ :=
    Submodule.eq_top_iff'.mpr fun x ↦ by simpa using A.diffIdeal.smul_mem x h1mem
  refine ⟨A, ofTwistZero_isMultiplicative _ _ _ _,
    by rw [htop]; constructor <;> intros <;> exact Submodule.mem_top, h1mem,
    by simp [A, ofTwistZero, ofZeroProd], fun ⟨precL, hfac⟩ ↦ ?_⟩
  have hmk : A.diffIdeal.mkQ (1 : ℚ) = 0 :=
    (Submodule.mkQ_apply A.diffIdeal 1 ▸ Submodule.Quotient.mk_eq_zero A.diffIdeal).mpr h1mem
  have hz : precL (A.diffIdeal.mkQ 1) 1 = 0 := by rw [hmk, map_zero, LinearMap.zero_apply]
  exact (by simp [A, ofTwistZero, ofZeroProd] : A.precVdash 1 1 ≠ 0) ((hfac 1 1).symm.trans hz)

end QuotientRep

end Papers.arxiv_2601_00040
