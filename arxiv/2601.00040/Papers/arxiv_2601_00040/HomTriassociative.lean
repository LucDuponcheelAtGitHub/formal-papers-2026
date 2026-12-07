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

public import Papers.arxiv_2601_00040.HomSixDendriform

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Hom-Triassociative Algebras and Six-Dendriform Quotients (`arXiv:2601.00040v2`, Section 3)

Second half of Section 3 of Abdelkader Hamdouni, Imed Basdouri, Mariem Jendoubi, and Ahmed Zahari
Abdou Damdji, *Splitting of operations for Hom-diassociative and Hom-triassociative Algebras*
(`arXiv:2601.00040v2`, `Homquadri_six_dendriformVersion2.tex`):
Hom-triassociative algebras and their splitting by Hom-six-dendriform algebras, induced
Hom-six-dendriform structures from homomorphic (relative) averaging operators, and the quotient
action and relative averaging theorem.

## Main declarations

- `HomTriassociative`, `HomTriassociative.toHomAssociativePerp`,
  `HomTriassociative.IsMultiplicative`, `HomTriassociative.zero`, `HomTriassociativeHom`,
  `HomTriassociativeEquiv`, `HomTriassociativeEquiv.ofBijective`
- `HomSixDendriform.toHomTriassociative`, `HomSixDendriform.IsMultiplicative.toHomTriassociative`
- `HomDendriformAction.toHomSixDendriform`, `HomDendriformAction.averagingToSixHom`,
  `HomDendriform.averagingToHomSixDendriform`, `HomDendriform.averagingToSixHom`
- `HomSixDendriform.sixDiffIdeal`, `HomSixDendriform.sixDiffIdeal_eq_bot_iff`,
  `HomSixDendriform.isIdeal_sixDiffIdeal`, `HomSixDendriform.isSixIdeal_sixDiffIdeal`,
  `HomSixDendriform.quotDendriform`, `HomSixDendriform.quotAction`,
  `HomSixDendriform.isHomomorphicRelativeAveragingOp_quotMkQ`,
  `HomSixDendriform.quotAction_toHomSixDendriform_eq`

## Source correspondence

- `Homquadri_six_dendriformVersion2.tex` (Section 3):
  - `\label{d16}` / Proposition 3.7 — `HomTriassociative`, `HomTriassociative.IsMultiplicative`,
    `HomSixDendriform.toHomTriassociative`
  - Theorem 3.8 / Corollary 3.9 — `HomDendriformAction.toHomSixDendriform`,
    `HomDendriformAction.averagingToSixHom`, `HomDendriform.averagingToHomSixDendriform`,
    `HomDendriform.averagingToSixHom`
  - Theorem 3.10 — `HomSixDendriform.sixDiffIdeal`, `HomSixDendriform.isIdeal_sixDiffIdeal`,
    `HomSixDendriform.isSixIdeal_sixDiffIdeal`, `HomSixDendriform.quotDendriform`,
    `HomSixDendriform.quotAction`, `HomSixDendriform.isHomomorphicRelativeAveragingOp_quotMkQ`,
    `HomSixDendriform.quotAction_toHomSixDendriform_eq`

## Formalization Notes

1. In `\label{d14}` (line 667), the as-printed `(sq15)` identity is insufficient for Proposition
   3.7 (`asPrinted_sq15_fails_homTriassoc`).
2. In Theorem 3.10 (lines 815–844), generating `I_D` only by `x ≺_⊣ y - x ≺_⊢ y` and
   `x ≻_⊣ y - x ≻_⊢ y` is insufficient (`thm3_10_unrepaired_ideal_fails`); `sixDiffIdeal` also
   includes `x ≺_⊥ y - x ≺_⊢ y` and `x ≻_⊥ y - x ≻_⊢ y`.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2601_00040

/-! ### 1. Hom-Triassociative Algebras and Splitting (`\label{d16}`, Proposition 3.7) -/

section HomTriassociative

/-- A *Hom-triassociative algebra* over a commutative ring `R` consists of a Hom-diassociative
algebra `(D, ⊣, ⊢, α)` equipped with an `R`-bilinear operation `⊥` (`perp`) making
`(D, ⊥, α)` a Hom-associative algebra and satisfying the five mixed triassociative axioms. -/
@[ext]
structure HomTriassociative (R : Type u) (D : Type v) [CommRing R] [AddCommGroup D] [Module R D]
    extends HomDiassociative R D where
  /-- Third Hom-triassociative product `x ⊥ y`. -/
  perp : D →ₗ[R] D →ₗ[R] D
  /-- Hom-associativity of `perp`: `(x ⊥ y) ⊥ α(z) = α(x) ⊥ (y ⊥ z)`. -/
  perp_assoc : ∀ x y z : D, perp (perp x y) (twist z) = perp (twist x) (perp y z)
  /-- Mixed identity `(x ⊣ y) ⊣ α(z) = α(x) ⊣ (y ⊥ z)`. -/
  dashv_dashv_perp : ∀ x y z : D, dashv (dashv x y) (twist z) = dashv (twist x) (perp y z)
  /-- Mixed identity `(x ⊢ y) ⊥ α(z) = α(x) ⊢ (y ⊥ z)`. -/
  vdash_perp : ∀ x y z : D, perp (vdash x y) (twist z) = vdash (twist x) (perp y z)
  /-- Mixed identity `(x ⊥ y) ⊣ α(z) = α(x) ⊥ (y ⊣ z)`. -/
  perp_dashv : ∀ x y z : D, dashv (perp x y) (twist z) = perp (twist x) (dashv y z)
  /-- Mixed identity `(x ⊥ y) ⊢ α(z) = α(x) ⊢ (y ⊢ z)`. -/
  perp_vdash : ∀ x y z : D, vdash (perp x y) (twist z) = vdash (twist x) (vdash y z)
  /-- Mixed identity `(x ⊣ y) ⊥ α(z) = α(x) ⊥ (y ⊢ z)`. -/
  dashv_perp : ∀ x y z : D, perp (dashv x y) (twist z) = perp (twist x) (vdash y z)

namespace HomTriassociative

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]

/-- Underlying Hom-associative algebra `(D, ⊥, α)` of a Hom-triassociative algebra. -/
def toHomAssociativePerp (A : HomTriassociative R D) : HomAssociative R D where
  twist := A.twist
  mul := A.perp
  hom_assoc' := A.perp_assoc

/-- Twist map of `HomTriassociative.toHomAssociativePerp`. -/
@[simp, grind =] theorem toHomAssociativePerp_twist (A : HomTriassociative R D) :
    A.toHomAssociativePerp.twist = A.twist := rfl
/-- Multiplication of `HomTriassociative.toHomAssociativePerp`. -/
@[simp, grind =] theorem toHomAssociativePerp_mul (A : HomTriassociative R D) (x y : D) :
    A.toHomAssociativePerp.mul x y = A.perp x y := rfl

/-- A Hom-triassociative algebra `(D, ⊣, ⊢, ⊥, α)` is *multiplicative* if `α` distributes over all
three binary operations `⊣`, `⊢`, and `⊥`. -/
class IsMultiplicative (A : HomTriassociative R D) : Prop where
  /-- Multiplicativity with respect to `dashv`. -/
  map_dashv : ∀ x y : D, A.twist (A.dashv x y) = A.dashv (A.twist x) (A.twist y)
  /-- Multiplicativity with respect to `vdash`. -/
  map_vdash : ∀ x y : D, A.twist (A.vdash x y) = A.vdash (A.twist x) (A.twist y)
  /-- Multiplicativity with respect to `perp`. -/
  map_perp : ∀ x y : D, A.twist (A.perp x y) = A.perp (A.twist x) (A.twist y)

/-- Characterization of `HomTriassociative.IsMultiplicative`. -/
@[simp, grind =] theorem isMultiplicative_iff (A : HomTriassociative R D) :
    A.IsMultiplicative ↔
      (∀ x y : D, A.twist (A.dashv x y) = A.dashv (A.twist x) (A.twist y)) ∧
      (∀ x y : D, A.twist (A.vdash x y) = A.vdash (A.twist x) (A.twist y)) ∧
      (∀ x y : D, A.twist (A.perp x y) = A.perp (A.twist x) (A.twist y)) :=
  ⟨fun h ↦ ⟨h.map_dashv, h.map_vdash, h.map_perp⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Multiplicativity of `A` implies multiplicativity of `A.toHomAssociativePerp`. -/
instance IsMultiplicative.toHomAssociativePerp (A : HomTriassociative R D) [A.IsMultiplicative] :
    A.toHomAssociativePerp.IsMultiplicative where
  map_mul x y := IsMultiplicative.map_perp (A := A) x y

variable (R D) in
/-- The zero Hom-triassociative algebra on `D` with identity twist and zero products. -/
def zero : HomTriassociative R D :=
  by refine ⟨HomDiassociative.zero R D, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro _ _ _; simp)

/-- Twist map on `HomTriassociative.zero`. -/
@[simp, grind =] theorem zero_twist (x : D) : (zero R D).twist x = x := rfl
/-- Evaluation of `dashv` on `HomTriassociative.zero`. -/
@[simp, grind =] theorem zero_dashv (x y : D) : (zero R D).dashv x y = 0 := rfl
/-- Evaluation of `vdash` on `HomTriassociative.zero`. -/
@[simp, grind =] theorem zero_vdash (x y : D) : (zero R D).vdash x y = 0 := rfl
/-- Evaluation of `perp` on `HomTriassociative.zero`. -/
@[simp, grind =] theorem zero_perp (x y : D) : (zero R D).perp x y = 0 := rfl
/-- Inhabited instance on `HomTriassociative R D`. -/
instance instInhabited : Inhabited (HomTriassociative R D) := ⟨HomTriassociative.zero R D⟩

end HomTriassociative

/-- A morphism of Hom-triassociative algebras `T : A → B` is a Hom-diassociative morphism
preserving `perp`. -/
@[ext]
structure HomTriassociativeHom {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D] {D' : Type w} [AddCommGroup D'] [Module R D']
    (A : HomTriassociative R D) (B : HomTriassociative R D')
    extends HomDiassociativeHom A.toHomDiassociative B.toHomDiassociative where
  /-- Preservation of `perp`. -/
  map_perp' : ∀ x y : D, toLinearMap (A.perp x y) = B.perp (toLinearMap x) (toLinearMap y)

namespace HomTriassociativeHom

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
  {D' : Type w} [AddCommGroup D'] [Module R D'] {D'' : Type*} [AddCommGroup D''] [Module R D'']
  {A : HomTriassociative R D} {B : HomTriassociative R D'} {C : HomTriassociative R D''}

/-- Coercion of a Hom-triassociative morphism to a function `D → D'`. -/
instance : FunLike (HomTriassociativeHom A B) D D' where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr
    exact HomDiassociativeHom.ext (LinearMap.ext fun x ↦ congrFun h x)

/-- Coercion to `HomDiassociativeHom` agrees with function coercion. -/
@[simp, grind =] theorem coe_toHomDiassociativeHom (f : HomTriassociativeHom A B) (x : D) :
    f.toHomDiassociativeHom x = f x := rfl
/-- Preservation of `perp`. -/
@[simp, grind =] theorem map_perp (f : HomTriassociativeHom A B) (x y : D) :
    f (A.perp x y) = B.perp (f x) (f y) := f.map_perp' x y
/-- Preservation of `dashv`. -/
@[simp, grind =] theorem map_dashv (f : HomTriassociativeHom A B) (x y : D) :
    f (A.dashv x y) = B.dashv (f x) (f y) := f.map_dashv' x y
/-- Preservation of `vdash`. -/
@[simp, grind =] theorem map_vdash (f : HomTriassociativeHom A B) (x y : D) :
    f (A.vdash x y) = B.vdash (f x) (f y) := f.map_vdash' x y
/-- Commutation with the twisting maps. -/
@[simp, grind =] theorem map_twist (f : HomTriassociativeHom A B) (x : D) :
    f (A.twist x) = B.twist (f x) := f.map_twist' x

/-- Identity Hom-triassociative morphism. -/
def id (A : HomTriassociative R D) : HomTriassociativeHom A A where
  toHomDiassociativeHom := HomDiassociativeHom.id A.toHomDiassociative
  map_perp' _ _ := rfl

/-- Evaluation of the identity Hom-triassociative morphism. -/
@[simp, grind =] theorem id_apply (A : HomTriassociative R D) (x : D) :
    HomTriassociativeHom.id A x = x := rfl

/-- Composition of Hom-triassociative morphisms. -/
def comp (g : HomTriassociativeHom B C) (f : HomTriassociativeHom A B) :
    HomTriassociativeHom A C where
  toHomDiassociativeHom := g.toHomDiassociativeHom.comp f.toHomDiassociativeHom
  map_perp' x y := by change g (f (A.perp x y)) = _; simp

/-- Evaluation of a composition of Hom-triassociative morphisms. -/
@[simp, grind =] theorem comp_apply (g : HomTriassociativeHom B C)
    (f : HomTriassociativeHom A B) (x : D) : (g.comp f) x = g (f x) := rfl

end HomTriassociativeHom

/-- An isomorphism (equivalence) of Hom-triassociative algebras. -/
@[ext]
structure HomTriassociativeEquiv {R : Type u} [CommRing R]
    {D : Type v} [AddCommGroup D] [Module R D] {D' : Type w} [AddCommGroup D'] [Module R D']
    (A : HomTriassociative R D) (B : HomTriassociative R D')
    extends HomDiassociativeEquiv A.toHomDiassociative B.toHomDiassociative where
  /-- Preservation of `perp`. -/
  map_perp' : ∀ x y : D, toLinearEquiv (A.perp x y) = B.perp (toLinearEquiv x) (toLinearEquiv y)

namespace HomTriassociativeEquiv

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
  {D' : Type w} [AddCommGroup D'] [Module R D']
  {A : HomTriassociative R D} {B : HomTriassociative R D'}

/-- Coercion of a Hom-triassociative equivalence to a function `D → D'`. -/
instance : FunLike (HomTriassociativeEquiv A B) D D' where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr
    exact HomDiassociativeEquiv.ext (LinearEquiv.ext fun x ↦ congrFun h x)

/-- Underlying Hom-triassociative morphism of an equivalence. -/
def toHomTriassociativeHom (e : HomTriassociativeEquiv A B) : HomTriassociativeHom A B where
  toHomDiassociativeHom := e.toHomDiassociativeEquiv.toHomDiassociativeHom
  map_perp' := e.map_perp'

/-- Evaluation of `toHomTriassociativeHom`. -/
@[simp, grind =] theorem toHomTriassociativeHom_apply (e : HomTriassociativeEquiv A B) (x : D) :
    e.toHomTriassociativeHom x = e x := rfl
/-- Commutation with the twisting maps. -/
@[simp, grind =] theorem map_twist (e : HomTriassociativeEquiv A B) (x : D) :
    e (A.twist x) = B.twist (e x) := e.map_twist' x
/-- Preservation of `perp`. -/
@[simp, grind =] theorem map_perp (e : HomTriassociativeEquiv A B) (x y : D) :
    e (A.perp x y) = B.perp (e x) (e y) := e.map_perp' x y
/-- Preservation of `dashv`. -/
@[simp, grind =] theorem map_dashv (e : HomTriassociativeEquiv A B) (x y : D) :
    e (A.dashv x y) = B.dashv (e x) (e y) := e.map_dashv' x y
/-- Preservation of `vdash`. -/
@[simp, grind =] theorem map_vdash (e : HomTriassociativeEquiv A B) (x y : D) :
    e (A.vdash x y) = B.vdash (e x) (e y) := e.map_vdash' x y

/-- Inverse of a Hom-triassociative equivalence. -/
def symm (e : HomTriassociativeEquiv A B) : HomTriassociativeEquiv B A where
  toHomDiassociativeEquiv := e.toHomDiassociativeEquiv.symm
  map_perp' x y := e.toLinearEquiv.injective (by
    have h1 := e.toLinearEquiv.apply_symm_apply (B.perp x y)
    have h2 := e.toLinearEquiv.apply_symm_apply x
    have h3 := e.toLinearEquiv.apply_symm_apply y
    change e.toLinearEquiv (e.toLinearEquiv.symm (B.perp x y)) =
      e.toLinearEquiv (A.perp (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [h1, e.map_perp', h2, h3])

/-- Left inverse identity for `HomTriassociativeEquiv.symm`. -/
@[simp, grind =] theorem symm_apply_apply (e : HomTriassociativeEquiv A B) (x : D) :
    e.symm (e x) = x := e.toLinearEquiv.symm_apply_apply x
/-- Right inverse identity for `HomTriassociativeEquiv.symm`. -/
@[simp, grind =] theorem apply_symm_apply (e : HomTriassociativeEquiv A B) (y : D') :
    e (e.symm y) = y := e.toLinearEquiv.apply_symm_apply y

/-- A bijective Hom-triassociative morphism defines a Hom-triassociative equivalence. -/
noncomputable def ofBijective (f : HomTriassociativeHom A B) (hf : Function.Bijective f) :
    HomTriassociativeEquiv A B where
  toHomDiassociativeEquiv := HomDiassociativeEquiv.ofBijective f.toHomDiassociativeHom hf
  map_perp' := f.map_perp'

/-- Evaluation of `HomTriassociativeEquiv.ofBijective`. -/
@[simp, grind =] theorem ofBijective_apply (f : HomTriassociativeHom A B)
    (hf : Function.Bijective f) (x : D) : ofBijective f hf x = f x := rfl

end HomTriassociativeEquiv

section ToHomTriassociative

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]

private lemma splitTriassoc_aux {α : D →ₗ[R] D}
    {p₁ s₁ p₂ s₂ p₃ s₃ p₄ s₄ : D →ₗ[R] D →ₗ[R] D} {x y z : D}
    (h1 : p₁ (p₂ x y) (α z) = p₃ (α x) (p₄ y z + s₄ y z))
    (h2 : p₁ (s₂ x y) (α z) = s₃ (α x) (p₄ y z))
    (h3 : s₃ (α x) (s₄ y z) = s₁ (p₂ x y + s₂ x y) (α z)) :
    (p₁ + s₁) ((p₂ + s₂) x y) (α z) = (p₃ + s₃) (α x) ((p₄ + s₄) y z) := by
  simp only [LinearMap.add_apply, map_add] at h1 h2 h3 ⊢
  have hs : s₁ (p₂ x y) (α z) = s₃ (α x) (s₄ y z) - s₁ (s₂ x y) (α z) :=
    eq_sub_of_add_eq h3.symm
  rw [h1, h2, hs]; abel

/-- Splitting of Hom-triassociative algebras: every Hom-six-dendriform algebra `A` defines a
Hom-triassociative algebra with `x ⊥ y = x ≺_⊥ y + x ≻_⊥ y`, `x ⊢ y = x ≺_⊢ y + x ≻_⊢ y`, and
`x ⊣ y = x ≺_⊣ y + x ≻_⊣ y`. -/
def HomSixDendriform.toHomTriassociative (A : HomSixDendriform R D) : HomTriassociative R D where
  toHomDiassociative := A.toHomQuadriDendriform.toHomDiassociative
  perp := A.precPerp + A.succPerp
  perp_assoc x y z := A.toHomDendriformPerp.toHomAssociative.hom_assoc x y z
  dashv_dashv_perp x y z := by
    simp only [HomQuadriDendriform.toHomDiassociative_twist]
    refine splitTriassoc_aux ?_ ?_ ?_
    · rw [A.hq8_left x y z, map_add, ← A.sq14_left, ← A.sq17_left, ← map_add]
    · rw [A.hq10_left x y z, A.sq15_left]
    · rw [A.sq16_left, A.hq11_left]
  vdash_perp x y z := by exact splitTriassoc_aux (A.sq1 x y z) (A.sq2 x y z) (A.sq3 x y z)
  perp_dashv x y z := by exact splitTriassoc_aux (A.sq7 x y z) (A.sq8 x y z) (A.sq9 x y z)
  perp_vdash x y z := by
    simp only [HomQuadriDendriform.toHomDiassociative_twist]
    refine splitTriassoc_aux ?_ ?_ ?_
    · rw [A.sq10_left, A.hq1_left]
    · rw [A.sq11_left, A.hq2_left]
    · rw [A.hq3_left, map_add, LinearMap.add_apply, ← A.sq12_left, ← A.sq13_left,
        ← LinearMap.add_apply, ← map_add]
  dashv_perp x y z := by exact splitTriassoc_aux (A.sq4 x y z) (A.sq5 x y z) (A.sq6 x y z)

section ToHomTriassociativeSimp

variable (A : HomSixDendriform R D)

/-- Underlying Hom-diassociative algebra of `HomSixDendriform.toHomTriassociative`. -/
@[simp, grind =] theorem HomSixDendriform.toHomTriassociative_toHomDiassociative :
    A.toHomTriassociative.toHomDiassociative = A.toHomQuadriDendriform.toHomDiassociative := rfl
/-- Twist map of `HomSixDendriform.toHomTriassociative`. -/
@[simp, grind =] theorem HomSixDendriform.toHomTriassociative_twist :
    A.toHomTriassociative.twist = A.twist := rfl
/-- Evaluation of `perp` on `HomSixDendriform.toHomTriassociative`. -/
@[simp, grind =] theorem HomSixDendriform.toHomTriassociative_perp (x y : D) :
    A.toHomTriassociative.perp x y = A.precPerp x y + A.succPerp x y := rfl
/-- Evaluation of `dashv` on `HomSixDendriform.toHomTriassociative`. -/
@[simp, grind =] theorem HomSixDendriform.toHomTriassociative_dashv (x y : D) :
    A.toHomTriassociative.dashv x y = A.precDashv x y + A.succDashv x y := rfl
/-- Evaluation of `vdash` on `HomSixDendriform.toHomTriassociative`. -/
@[simp, grind =] theorem HomSixDendriform.toHomTriassociative_vdash (x y : D) :
    A.toHomTriassociative.vdash x y = A.precVdash x y + A.succVdash x y := rfl

end ToHomTriassociativeSimp

/-- Multiplicativity of `A` implies multiplicativity of `A.toHomTriassociative`. -/
instance HomSixDendriform.IsMultiplicative.toHomTriassociative (A : HomSixDendriform R D)
    [A.IsMultiplicative] : A.toHomTriassociative.IsMultiplicative where
  map_dashv x y := by
    simp [IsMultiplicative.map_precDashv (A := A), IsMultiplicative.map_succDashv (A := A)]
  map_vdash x y := by
    simp [IsMultiplicative.map_precVdash (A := A), IsMultiplicative.map_succVdash (A := A)]
  map_perp x y := by
    simp [IsMultiplicative.map_precPerp (A := A), IsMultiplicative.map_succPerp (A := A)]

end ToHomTriassociative

end HomTriassociative

/-! ### 2. Induced Hom-Six-Dendriform Structures (Theorem 3.8, Corollary 3.9) -/

section HomomorphicAveragingToSix

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]
  {D' : Type w} [AddCommGroup D'] [Module R D']

namespace HomDendriformAction

section InducedSix

variable {A : HomDendriform R D} {B : HomDendriform R D'}
  (act : HomDendriformAction A B) (T : D' →ₗ[R] D) [havg : act.IsHomomorphicRelativeAveragingOp T]
include havg

open HomDendriformRep (IsRelativeAveragingOp) in
private lemma relAvg_comm (u : D') : T (B.twist u) = A.twist (T u) :=
  IsRelativeAveragingOp.comm_twist (rep := act.toHomDendriformRep) (T := T) u
open HomDendriformRep (IsRelativeAveragingOp) in
private lemma relAvg_eq_precL (u v : D') : T (B.prec u v) = T (act.precL (T u) v) := by
  rw [IsHomomorphicRelativeAveragingOp.map_prec (act := act) (T := T)]
  simpa using IsRelativeAveragingOp.prec_left (rep := act.toHomDendriformRep) (T := T) u v
open HomDendriformRep (IsRelativeAveragingOp) in
private lemma relAvg_eq_precR (u v : D') : T (B.prec u v) = T (act.precR u (T v)) := by
  rw [IsHomomorphicRelativeAveragingOp.map_prec (act := act) (T := T)]
  simpa using IsRelativeAveragingOp.prec_right (rep := act.toHomDendriformRep) (T := T) u v
open HomDendriformRep (IsRelativeAveragingOp) in
private lemma relAvg_eq_succL (u v : D') : T (B.succ u v) = T (act.succL (T u) v) := by
  rw [IsHomomorphicRelativeAveragingOp.map_succ (act := act) (T := T)]
  simpa using IsRelativeAveragingOp.succ_left (rep := act.toHomDendriformRep) (T := T) u v
open HomDendriformRep (IsRelativeAveragingOp) in
private lemma relAvg_eq_succR (u v : D') : T (B.succ u v) = T (act.succR u (T v)) := by
  rw [IsHomomorphicRelativeAveragingOp.map_succ (act := act) (T := T)]
  simpa using IsRelativeAveragingOp.succ_right (rep := act.toHomDendriformRep) (T := T) u v
private lemma ind_tw (u : D') :
    (act.toHomDendriformRep.toHomQuadriDendriform T).twist u = B.twist u := by simp
private lemma ind_pV (u v : D') :
    (act.toHomDendriformRep.toHomQuadriDendriform T).precVdash u v = act.precL (T u) v := by simp
private lemma ind_pD (u v : D') :
    (act.toHomDendriformRep.toHomQuadriDendriform T).precDashv u v = act.precR u (T v) := by simp
private lemma ind_sV (u v : D') :
    (act.toHomDendriformRep.toHomQuadriDendriform T).succVdash u v = act.succL (T u) v := by simp
private lemma ind_sD (u v : D') :
    (act.toHomDendriformRep.toHomQuadriDendriform T).succDashv u v = act.succR u (T v) := by simp

/-- A homomorphic relative averaging operator `T : D' →ₗ[R] D` with respect to an action
`act : HomDendriformAction A B` induces a Hom-six-dendriform algebra structure on `D'`, extending
`act.toHomDendriformRep.toHomQuadriDendriform T` with `precPerp = B.prec` and
`succPerp = B.succ`. -/
def toHomSixDendriform : HomSixDendriform R D' where
  toHomQuadriDendriform := act.toHomDendriformRep.toHomQuadriDendriform T
  precPerp := B.prec
  succPerp := B.succ
  perp_prec_prec' := B.prec_prec'
  perp_succ_prec' := B.succ_prec'
  perp_succ_succ' := B.succ_succ'
  sq1' _ _ _ := by simp only [ind_tw, ind_pV]; rw [act.eqtt, ← relAvg_comm act T]
  sq2' _ _ _ := by simp only [ind_tw, ind_sV]; rw [act.rq2, ← relAvg_comm act T]
  sq3' _ _ _ := by simp only [ind_tw, ind_pV, ind_sV]; rw [relAvg_comm act T, act.rq3]
  sq4' _ _ _ := by simp only [ind_tw, ind_pD, ind_pV, ind_sV]; exact act.rq4 _ _ _
  sq5' _ _ _ := by simp only [ind_tw, ind_sD, ind_pV]; exact act.rq5 _ _ _
  sq6' _ _ _ := by simp only [ind_tw, ind_sV, ind_pD, ind_sD]; exact act.rq6 _ _ _
  sq7' _ _ _ := by simp only [ind_tw, ind_pD, ind_sD]; rw [relAvg_comm act T, act.rq7]
  sq8' _ _ _ := by simp only [ind_tw, ind_pD]; rw [relAvg_comm act T, act.rq8]
  sq9' _ _ _ := by simp only [ind_tw, ind_sD]; rw [relAvg_comm act T, act.eqttc]
  sq10_left' _ _ _ := by simp only [ind_tw, ind_pV]; rw [relAvg_eq_precL act T]
  sq10_right' _ _ _ := by simp only [ind_tw, ind_pV, ind_pD]; rw [relAvg_eq_precR act T]
  sq11_left' _ _ _ := by simp only [ind_tw, ind_pV, ind_sV]; rw [relAvg_eq_succL act T]
  sq11_right' _ _ _ := by simp only [ind_tw, ind_pV, ind_sD]; rw [relAvg_eq_succR act T]
  sq12_left' _ _ _ := by simp only [ind_tw, ind_sV, ind_pV]; rw [relAvg_eq_precL act T]
  sq12_right' _ _ _ := by simp only [ind_tw, ind_sV, ind_pD]; rw [relAvg_eq_precR act T]
  sq13_left' _ _ _ := by simp only [ind_tw, ind_sV]; rw [relAvg_eq_succL act T]
  sq13_right' _ _ _ := by simp only [ind_tw, ind_sV, ind_sD]; rw [relAvg_eq_succR act T]
  sq14_left' _ _ _ := by simp only [ind_tw, ind_pD, ind_pV]; rw [relAvg_eq_precL act T]
  sq14_right' _ _ _ := by simp only [ind_tw, ind_pD]; rw [relAvg_eq_precR act T]
  sq15_left' _ _ _ := by simp only [ind_tw, ind_sD, ind_pV]; rw [relAvg_eq_precL act T]
  sq15_right' _ _ _ := by simp only [ind_tw, ind_sD, ind_pD]; rw [relAvg_eq_precR act T]
  sq16_left' _ _ _ := by simp only [ind_tw, ind_sD, ind_sV]; rw [relAvg_eq_succL act T]
  sq16_right' _ _ _ := by simp only [ind_tw, ind_sD]; rw [relAvg_eq_succR act T]
  sq17_left' _ _ _ := by simp only [ind_tw, ind_pD, ind_sV]; rw [relAvg_eq_succL act T]
  sq17_right' _ _ _ := by simp only [ind_tw, ind_pD, ind_sD]; rw [relAvg_eq_succR act T]

/-- Underlying Hom-quadri-dendriform algebra of `HomDendriformAction.toHomSixDendriform`. -/
@[simp, grind =] theorem toHomSixDendriform_toHomQuadriDendriform :
    (act.toHomSixDendriform T).toHomQuadriDendriform =
      act.toHomDendriformRep.toHomQuadriDendriform T := rfl
/-- Twist map of `HomDendriformAction.toHomSixDendriform`. -/
@[simp, grind =] theorem toHomSixDendriform_twist :
    (act.toHomSixDendriform T).twist = B.twist := rfl
/-- Evaluation of `precPerp` on `HomDendriformAction.toHomSixDendriform`. -/
@[simp, grind =] theorem toHomSixDendriform_precPerp (u v : D') :
    (act.toHomSixDendriform T).precPerp u v = B.prec u v := rfl
/-- Evaluation of `succPerp` on `HomDendriformAction.toHomSixDendriform`. -/
@[simp, grind =] theorem toHomSixDendriform_succPerp (u v : D') :
    (act.toHomSixDendriform T).succPerp u v = B.succ u v := rfl
/-- Evaluation of `precVdash` on `HomDendriformAction.toHomSixDendriform`. -/
@[simp, grind =] theorem toHomSixDendriform_precVdash (u v : D') :
    (act.toHomSixDendriform T).precVdash u v = act.precL (T u) v := rfl
/-- Evaluation of `precDashv` on `HomDendriformAction.toHomSixDendriform`. -/
@[simp, grind =] theorem toHomSixDendriform_precDashv (u v : D') :
    (act.toHomSixDendriform T).precDashv u v = act.precR u (T v) := rfl
/-- Evaluation of `succVdash` on `HomDendriformAction.toHomSixDendriform`. -/
@[simp, grind =] theorem toHomSixDendriform_succVdash (u v : D') :
    (act.toHomSixDendriform T).succVdash u v = act.succL (T u) v := rfl
/-- Evaluation of `succDashv` on `HomDendriformAction.toHomSixDendriform`. -/
@[simp, grind =] theorem toHomSixDendriform_succDashv (u v : D') :
    (act.toHomSixDendriform T).succDashv u v = act.succR u (T v) := rfl

/-- A homomorphic relative averaging operator `T : D' →ₗ[R] D` is a morphism of
Hom-six-dendriform algebras from `act.toHomSixDendriform T` to `A.toHomSixDendriform`. -/
def averagingToSixHom :
    HomSixDendriformHom (act.toHomSixDendriform T) A.toHomSixDendriform where
  toHomQuadriDendriformHom := act.toHomDendriformRep.averagingToQuadriHom T
  map_precPerp' u v := IsHomomorphicRelativeAveragingOp.map_prec (act := act) (T := T) u v
  map_succPerp' u v := IsHomomorphicRelativeAveragingOp.map_succ (act := act) (T := T) u v

/-- Evaluation of `HomDendriformAction.averagingToSixHom`. -/
@[simp, grind =] theorem averagingToSixHom_apply (u : D') :
    act.averagingToSixHom T u = T u := rfl

end InducedSix

end HomDendriformAction

namespace HomDendriform

variable (A : HomDendriform R D) (T : D →ₗ[R] D) [A.IsHomomorphicAveragingOp T]

/-- A homomorphic averaging operator `T` on a Hom-dendriform algebra `A` induces a
Hom-six-dendriform algebra structure on `D` with `≺_⊥ = ≺`, `≻_⊥ = ≻`, `x ≺^T_⊢ y = T x ≺ y`,
`x ≺^T_⊣ y = x ≺ T y`, `x ≻^T_⊢ y = T x ≻ y`, and `x ≻^T_⊣ y = x ≻ T y`. -/
def averagingToHomSixDendriform : HomSixDendriform R D :=
  A.adjointAction.toHomSixDendriform T

/-- Twist map of `HomDendriform.averagingToHomSixDendriform`. -/
@[simp, grind =] theorem averagingToHomSixDendriform_twist :
    (A.averagingToHomSixDendriform T).twist = A.twist := rfl
/-- Evaluation of `precPerp` on `HomDendriform.averagingToHomSixDendriform`. -/
@[simp, grind =] theorem averagingToHomSixDendriform_precPerp (x y : D) :
    (A.averagingToHomSixDendriform T).precPerp x y = A.prec x y := rfl
/-- Evaluation of `succPerp` on `HomDendriform.averagingToHomSixDendriform`. -/
@[simp, grind =] theorem averagingToHomSixDendriform_succPerp (x y : D) :
    (A.averagingToHomSixDendriform T).succPerp x y = A.succ x y := rfl
/-- Evaluation of `precVdash` on `HomDendriform.averagingToHomSixDendriform`. -/
@[simp, grind =] theorem averagingToHomSixDendriform_precVdash (x y : D) :
    (A.averagingToHomSixDendriform T).precVdash x y = A.prec (T x) y := rfl
/-- Evaluation of `precDashv` on `HomDendriform.averagingToHomSixDendriform`. -/
@[simp, grind =] theorem averagingToHomSixDendriform_precDashv (x y : D) :
    (A.averagingToHomSixDendriform T).precDashv x y = A.prec x (T y) := rfl
/-- Evaluation of `succVdash` on `HomDendriform.averagingToHomSixDendriform`. -/
@[simp, grind =] theorem averagingToHomSixDendriform_succVdash (x y : D) :
    (A.averagingToHomSixDendriform T).succVdash x y = A.succ (T x) y := rfl
/-- Evaluation of `succDashv` on `HomDendriform.averagingToHomSixDendriform`. -/
@[simp, grind =] theorem averagingToHomSixDendriform_succDashv (x y : D) :
    (A.averagingToHomSixDendriform T).succDashv x y = A.succ x (T y) := rfl

/-- A homomorphic averaging operator `T` on `A` is a Hom-six-dendriform morphism from
`A.averagingToHomSixDendriform T` to `A.toHomSixDendriform`. -/
def averagingToSixHom :
    HomSixDendriformHom (A.averagingToHomSixDendriform T) A.toHomSixDendriform :=
  A.adjointAction.averagingToSixHom T

/-- Evaluation of `HomDendriform.averagingToSixHom`. -/
@[simp, grind =] theorem averagingToSixHom_apply (x : D) :
    A.averagingToSixHom T x = T x := rfl

end HomDendriform

end HomomorphicAveragingToSix

/-! ### 3. Quotient Construction and Action (Theorem 3.10) -/

section QuotientSix

namespace HomSixDendriform

variable {R : Type u} [CommRing R] {D : Type v} [AddCommGroup D] [Module R D]

/-- The `R`-submodule generated by all differences `x ≺_⊥ y - x ≺_⊢ y`,
`x ≺_⊣ y - x ≺_⊢ y`, `x ≻_⊥ y - x ≻_⊢ y`, and `x ≻_⊣ y - x ≻_⊢ y` in a Hom-six-dendriform
algebra `A`. -/
def sixDiffIdeal (A : HomSixDendriform R D) : Submodule R D :=
  Submodule.span R { z | ∃ x y : D,
    z = A.precPerp x y - A.precVdash x y ∨ z = A.precDashv x y - A.precVdash x y ∨
    z = A.succPerp x y - A.succVdash x y ∨ z = A.succDashv x y - A.succVdash x y }

/-- Every difference `x ≺_⊥ y - x ≺_⊢ y` lies in `A.sixDiffIdeal`. -/
theorem precPerp_sub_precVdash_mem_sixDiffIdeal (A : HomSixDendriform R D) (x y : D) :
    A.precPerp x y - A.precVdash x y ∈ A.sixDiffIdeal := Submodule.subset_span ⟨x, y, Or.inl rfl⟩
/-- Every difference `x ≺_⊣ y - x ≺_⊢ y` lies in `A.sixDiffIdeal`. -/
theorem precDashv_sub_precVdash_mem_sixDiffIdeal (A : HomSixDendriform R D) (x y : D) :
    A.precDashv x y - A.precVdash x y ∈ A.sixDiffIdeal :=
  Submodule.subset_span ⟨x, y, Or.inr (Or.inl rfl)⟩
/-- Every difference `x ≻_⊥ y - x ≻_⊢ y` lies in `A.sixDiffIdeal`. -/
theorem succPerp_sub_succVdash_mem_sixDiffIdeal (A : HomSixDendriform R D) (x y : D) :
    A.succPerp x y - A.succVdash x y ∈ A.sixDiffIdeal :=
  Submodule.subset_span ⟨x, y, Or.inr (Or.inr (Or.inl rfl))⟩
/-- Every difference `x ≻_⊣ y - x ≻_⊢ y` lies in `A.sixDiffIdeal`. -/
theorem succDashv_sub_succVdash_mem_sixDiffIdeal (A : HomSixDendriform R D) (x y : D) :
    A.succDashv x y - A.succVdash x y ∈ A.sixDiffIdeal :=
  Submodule.subset_span ⟨x, y, Or.inr (Or.inr (Or.inr rfl))⟩

/-- `A.sixDiffIdeal = ⊥` iff `precPerp = precVdash`, `precDashv = precVdash`,
`succPerp = succVdash`, and `succDashv = succVdash`. -/
theorem sixDiffIdeal_eq_bot_iff (A : HomSixDendriform R D) :
    A.sixDiffIdeal = ⊥ ↔
      A.precPerp = A.precVdash ∧ A.precDashv = A.precVdash ∧
      A.succPerp = A.succVdash ∧ A.succDashv = A.succVdash := by
  rw [sixDiffIdeal, Submodule.span_eq_bot]
  constructor
  · intro h
    refine ⟨LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ sub_eq_zero.mp (h _ ⟨x, y, Or.inl rfl⟩),
      LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ sub_eq_zero.mp (h _ ⟨x, y, Or.inr (Or.inl rfl)⟩),
      LinearMap.ext fun x ↦ LinearMap.ext fun y ↦
        sub_eq_zero.mp (h _ ⟨x, y, Or.inr (Or.inr (Or.inl rfl))⟩),
      LinearMap.ext fun x ↦ LinearMap.ext fun y ↦
        sub_eq_zero.mp (h _ ⟨x, y, Or.inr (Or.inr (Or.inr rfl))⟩)⟩
  · rintro ⟨hp1, hp2, hs1, hs2⟩ z ⟨x, y, rfl | rfl | rfl | rfl⟩ <;> simp [hp1, hp2, hs1, hs2]

/-- `A.toHomQuadriDendriform.diffIdeal` is contained in `A.sixDiffIdeal`. -/
theorem diffIdeal_le_sixDiffIdeal (A : HomSixDendriform R D) :
    A.toHomQuadriDendriform.diffIdeal ≤ A.sixDiffIdeal := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, y, rfl | rfl⟩
  · exact A.precDashv_sub_precVdash_mem_sixDiffIdeal x y
  · exact A.succDashv_sub_succVdash_mem_sixDiffIdeal x y

/-- If `A` is multiplicative, then `A.sixDiffIdeal` is invariant under `A.twist`. -/
theorem isMultiplicative_twist_mem_sixDiffIdeal (A : HomSixDendriform R D)
    [A.IsMultiplicative] : ∀ z ∈ A.sixDiffIdeal, A.twist z ∈ A.sixDiffIdeal := by
  change A.sixDiffIdeal ≤ A.sixDiffIdeal.comap A.twist
  rw [sixDiffIdeal, Submodule.span_le]; rintro _ ⟨x, y, rfl | rfl | rfl | rfl⟩
  · exact (by change A.twist _ ∈ A.sixDiffIdeal; rw [map_sub, IsMultiplicative.map_precPerp,
      IsMultiplicative.map_precVdash]; exact A.precPerp_sub_precVdash_mem_sixDiffIdeal _ _)
  · exact (by change A.twist _ ∈ A.sixDiffIdeal; rw [map_sub, IsMultiplicative.map_precDashv,
      IsMultiplicative.map_precVdash]; exact A.precDashv_sub_precVdash_mem_sixDiffIdeal _ _)
  · exact (by change A.twist _ ∈ A.sixDiffIdeal; rw [map_sub, IsMultiplicative.map_succPerp,
      IsMultiplicative.map_succVdash]; exact A.succPerp_sub_succVdash_mem_sixDiffIdeal _ _)
  · exact (by change A.twist _ ∈ A.sixDiffIdeal; rw [map_sub, IsMultiplicative.map_succDashv,
      IsMultiplicative.map_succVdash]; exact A.succDashv_sub_succVdash_mem_sixDiffIdeal _ _)

private lemma sixDiffIdeal_span_ker (A : HomSixDendriform R D) (f : D →ₗ[R] D)
    (h1 : ∀ x y, f (A.precPerp x y) = f (A.precVdash x y))
    (h2 : ∀ x y, f (A.precDashv x y) = f (A.precVdash x y))
    (h3 : ∀ x y, f (A.succPerp x y) = f (A.succVdash x y))
    (h4 : ∀ x y, f (A.succDashv x y) = f (A.succVdash x y))
    {z : D} (hz : z ∈ A.sixDiffIdeal) : f z = 0 := by
  change z ∈ LinearMap.ker f; refine (Submodule.span_le.mpr ?_) hz
  rintro _ ⟨x, y, rfl | rfl | rfl | rfl⟩ <;> simp [h1, h2, h3, h4]

private lemma sixDiffIdeal_precVdash_twist (A : HomSixDendriform R D) {z : D}
    (hz : z ∈ A.sixDiffIdeal) (u : D) : A.precVdash z (A.twist u) = 0 :=
  sixDiffIdeal_span_ker A (A.precVdash.flip (A.twist u)) (fun x y ↦ A.sq10_left x y u)
    (fun x y ↦ (A.hq1_right x y u).trans (A.hq1_left x y u).symm) (fun x y ↦ A.sq11_left x y u)
    (fun x y ↦ (A.hq2_right x y u).trans (A.hq2_left x y u).symm) hz

private lemma sixDiffIdeal_succVdash_twist (A : HomSixDendriform R D) {z : D}
    (hz : z ∈ A.sixDiffIdeal) (u : D) : A.succVdash z (A.twist u) = 0 :=
  sixDiffIdeal_span_ker A (A.succVdash.flip (A.twist u)) (fun x y ↦ A.sq12_left x y u)
    (fun x y ↦ add_right_cancel <| by
      have h := (A.hq4_left x y u).symm.trans (A.hq3_left x y u)
      simpa only [map_add, LinearMap.add_apply, LinearMap.flip_apply] using h)
    (fun x y ↦ A.sq13_left x y u)
    (fun x y ↦ add_left_cancel <| by
      have h := (A.hq4_right x y u).symm.trans (A.hq3_left x y u)
      simpa only [map_add, LinearMap.add_apply, LinearMap.flip_apply] using h) hz

private lemma twist_precDashv_sixDiffIdeal (A : HomSixDendriform R D) (u : D) {z : D}
    (hz : z ∈ A.sixDiffIdeal) : A.precDashv (A.twist u) z = 0 :=
  sixDiffIdeal_span_ker A (A.precDashv (A.twist u)) (fun x y ↦ A.sq14_left u x y)
    (fun x y ↦ add_right_cancel <| by
      simpa only [map_add] using (A.hq8_right u x y).symm.trans (A.hq9_left u x y))
    (fun x y ↦ A.sq17_left u x y)
    (fun x y ↦ add_left_cancel <| by
      simpa only [map_add] using (A.hq9_left u x y).symm.trans (A.hq8_left u x y)) hz

private lemma twist_succDashv_sixDiffIdeal (A : HomSixDendriform R D) (u : D) {z : D}
    (hz : z ∈ A.sixDiffIdeal) : A.succDashv (A.twist u) z = 0 :=
  sixDiffIdeal_span_ker A (A.succDashv (A.twist u)) (fun x y ↦ A.sq15_left u x y)
    (fun x y ↦ (A.hq10_right u x y).symm.trans (A.hq10_left u x y)) (fun x y ↦ A.sq16_left u x y)
    (fun x y ↦ (A.hq11_right u x y).trans (A.hq11_left u x y).symm) hz

section QuotSection

variable (A : HomSixDendriform R D)
  (htwist : ∀ z ∈ A.sixDiffIdeal, A.twist z ∈ A.sixDiffIdeal)
  (hsurj : Function.Surjective A.twist)
include htwist hsurj

/-- Under `twist`-invariance of `A.sixDiffIdeal` and surjectivity of `A.twist`, `A.sixDiffIdeal`
is a Hom-quadri-dendriform ideal of `A.toHomQuadriDendriform`. -/
theorem isIdeal_sixDiffIdeal : A.toHomQuadriDendriform.IsIdeal A.sixDiffIdeal where
  twist_mem hz := htwist _ hz
  precVdash_mem_left {x} y hx := by
    obtain ⟨u, rfl⟩ := hsurj y; simp [A.sixDiffIdeal_precVdash_twist hx u]
  precVdash_mem_right x {y} hy := by
    obtain ⟨u, rfl⟩ := hsurj x; have hm := A.precDashv_sub_precVdash_mem_sixDiffIdeal (A.twist u) y
    rw [A.twist_precDashv_sixDiffIdeal u hy, zero_sub] at hm; simpa using A.sixDiffIdeal.neg_mem hm
  precDashv_mem_left {x} y hx := by
    obtain ⟨u, rfl⟩ := hsurj y; have hm := A.precDashv_sub_precVdash_mem_sixDiffIdeal x (A.twist u)
    rwa [A.sixDiffIdeal_precVdash_twist hx u, sub_zero] at hm
  precDashv_mem_right x {y} hy := by
    obtain ⟨u, rfl⟩ := hsurj x; simp [A.twist_precDashv_sixDiffIdeal u hy]
  succVdash_mem_left {x} y hx := by
    obtain ⟨u, rfl⟩ := hsurj y; simp [A.sixDiffIdeal_succVdash_twist hx u]
  succVdash_mem_right x {y} hy := by
    obtain ⟨u, rfl⟩ := hsurj x; have hm := A.succDashv_sub_succVdash_mem_sixDiffIdeal (A.twist u) y
    rw [A.twist_succDashv_sixDiffIdeal u hy, zero_sub] at hm; simpa using A.sixDiffIdeal.neg_mem hm
  succDashv_mem_left {x} y hx := by
    obtain ⟨u, rfl⟩ := hsurj y; have hm := A.succDashv_sub_succVdash_mem_sixDiffIdeal x (A.twist u)
    rwa [A.sixDiffIdeal_succVdash_twist hx u, sub_zero] at hm
  succDashv_mem_right x {y} hy := by
    obtain ⟨u, rfl⟩ := hsurj x; simp [A.twist_succDashv_sixDiffIdeal u hy]

/-- Under `twist`-invariance of `A.sixDiffIdeal` and surjectivity of `A.twist`, `A.sixDiffIdeal`
is a full Hom-six-dendriform ideal of `A` (absorbing all six operations). -/
theorem isSixIdeal_sixDiffIdeal : A.IsIdeal A.sixDiffIdeal where
  toIsIdeal := A.isIdeal_sixDiffIdeal htwist hsurj
  precPerp_mem_left {x} y hx := by
    have hq := (A.isIdeal_sixDiffIdeal htwist hsurj).precVdash_mem_left y hx
    simpa [sub_add_cancel] using
      A.sixDiffIdeal.add_mem (A.precPerp_sub_precVdash_mem_sixDiffIdeal x y) hq
  precPerp_mem_right x {y} hy := by
    have hq := (A.isIdeal_sixDiffIdeal htwist hsurj).precVdash_mem_right x hy
    simpa [sub_add_cancel] using
      A.sixDiffIdeal.add_mem (A.precPerp_sub_precVdash_mem_sixDiffIdeal x y) hq
  succPerp_mem_left {x} y hx := by
    have hq := (A.isIdeal_sixDiffIdeal htwist hsurj).succVdash_mem_left y hx
    simpa [sub_add_cancel] using
      A.sixDiffIdeal.add_mem (A.succPerp_sub_succVdash_mem_sixDiffIdeal x y) hq
  succPerp_mem_right x {y} hy := by
    have hq := (A.isIdeal_sixDiffIdeal htwist hsurj).succVdash_mem_right x hy
    simpa [sub_add_cancel] using
      A.sixDiffIdeal.add_mem (A.succPerp_sub_succVdash_mem_sixDiffIdeal x y) hq

/-- Under `twist`-invariance of `A.sixDiffIdeal` and surjectivity of `A.twist`, the quotient
`D ⧸ A.sixDiffIdeal` carries a Hom-dendriform algebra structure. -/
def quotDendriform : HomDendriform R (D ⧸ A.sixDiffIdeal) :=
  let hi := A.isIdeal_sixDiffIdeal htwist hsurj
  let mkOp (B : D →ₗ[R] D →ₗ[R] D)
      (hL : ∀ {x : D} (y : D), x ∈ A.sixDiffIdeal → B x y ∈ A.sixDiffIdeal)
      (hR : ∀ (x : D) {y : D}, y ∈ A.sixDiffIdeal → B x y ∈ A.sixDiffIdeal) :
      (D ⧸ A.sixDiffIdeal) →ₗ[R] (D ⧸ A.sixDiffIdeal) →ₗ[R] (D ⧸ A.sixDiffIdeal) :=
    A.sixDiffIdeal.liftQ
      { toFun := fun x ↦ A.sixDiffIdeal.liftQ (A.sixDiffIdeal.mkQ.comp (B x)) fun y hy ↦ by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]; exact hR x hy
        map_add' _ _ := LinearMap.ext fun y ↦ Quotient.inductionOn y fun _ ↦
          congrArg A.sixDiffIdeal.mkQ (by simp)
        map_smul' _ _ := LinearMap.ext fun y ↦ Quotient.inductionOn y fun _ ↦
          congrArg A.sixDiffIdeal.mkQ (by simp) }
      (fun x hx ↦ LinearMap.ext fun y ↦ Quotient.inductionOn y fun y ↦ by
        change A.sixDiffIdeal.mkQ (B x y) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hL y hx)
  { twist := A.sixDiffIdeal.mapQ A.sixDiffIdeal A.twist (fun _ hz ↦ htwist _ hz)
    prec := mkOp A.precVdash hi.precVdash_mem_left hi.precVdash_mem_right
    succ := mkOp A.succVdash hi.succVdash_mem_left hi.succVdash_mem_right
    prec_prec' := fun x y z ↦ Quotient.inductionOn₃ x y z fun _ _ _ ↦
      congrArg A.sixDiffIdeal.mkQ (A.hq1_left _ _ _).symm
    succ_prec' := fun x y z ↦ Quotient.inductionOn₃ x y z fun _ _ _ ↦
      congrArg A.sixDiffIdeal.mkQ (A.hq2_left _ _ _).symm
    succ_succ' := fun x y z ↦ Quotient.inductionOn₃ x y z fun _ _ _ ↦
      congrArg A.sixDiffIdeal.mkQ (A.hq3_left _ _ _) }

omit htwist hsurj in
private lemma quot_mkQ_eq {a b : D} (h : a - b ∈ A.sixDiffIdeal) :
    A.sixDiffIdeal.mkQ b = A.sixDiffIdeal.mkQ a := by
  rw [eq_comm, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact h

/-- Evaluation of `twist` on `HomSixDendriform.quotDendriform` at quotient classes. -/
@[simp, grind =] theorem quotDendriform_twist_mkQ (x : D) :
    (A.quotDendriform htwist hsurj).twist (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (A.twist x) := rfl
/-- Evaluation of `prec` on `HomSixDendriform.quotDendriform` at quotient classes. -/
@[simp, grind =] theorem quotDendriform_prec_mkQ (x y : D) :
    (A.quotDendriform htwist hsurj).prec (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (A.precVdash x y) := rfl
/-- Compatibility of `quotDendriform.prec` with `A.precDashv` at quotient classes. -/
theorem quotDendriform_prec_mkQ_eq_dashv (x y : D) :
    (A.quotDendriform htwist hsurj).prec (A.sixDiffIdeal.mkQ x) (A.sixDiffIdeal.mkQ y) =
      A.sixDiffIdeal.mkQ (A.precDashv x y) :=
  A.quot_mkQ_eq (A.precDashv_sub_precVdash_mem_sixDiffIdeal x y)
/-- Compatibility of `quotDendriform.prec` with `A.precPerp` at quotient classes. -/
theorem quotDendriform_prec_mkQ_eq_perp (x y : D) :
    (A.quotDendriform htwist hsurj).prec (A.sixDiffIdeal.mkQ x) (A.sixDiffIdeal.mkQ y) =
      A.sixDiffIdeal.mkQ (A.precPerp x y) :=
  A.quot_mkQ_eq (A.precPerp_sub_precVdash_mem_sixDiffIdeal x y)
/-- Evaluation of `succ` on `HomSixDendriform.quotDendriform` at quotient classes. -/
@[simp, grind =] theorem quotDendriform_succ_mkQ (x y : D) :
    (A.quotDendriform htwist hsurj).succ (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (A.succVdash x y) := rfl
/-- Compatibility of `quotDendriform.succ` with `A.succDashv` at quotient classes. -/
theorem quotDendriform_succ_mkQ_eq_dashv (x y : D) :
    (A.quotDendriform htwist hsurj).succ (A.sixDiffIdeal.mkQ x) (A.sixDiffIdeal.mkQ y) =
      A.sixDiffIdeal.mkQ (A.succDashv x y) :=
  A.quot_mkQ_eq (A.succDashv_sub_succVdash_mem_sixDiffIdeal x y)
/-- Compatibility of `quotDendriform.succ` with `A.succPerp` at quotient classes. -/
theorem quotDendriform_succ_mkQ_eq_perp (x y : D) :
    (A.quotDendriform htwist hsurj).succ (A.sixDiffIdeal.mkQ x) (A.sixDiffIdeal.mkQ y) =
      A.sixDiffIdeal.mkQ (A.succPerp x y) :=
  A.quot_mkQ_eq (A.succPerp_sub_succVdash_mem_sixDiffIdeal x y)

/-- Action of `A.quotDendriform htwist hsurj` on `A.toHomDendriformPerp` induced by the
operations of `A`. -/
def quotAction :
    HomDendriformAction (A.quotDendriform htwist hsurj) A.toHomDendriformPerp where
  precL := A.sixDiffIdeal.liftQ A.precVdash fun _ hx ↦ LinearMap.ext fun y ↦ by
    obtain ⟨u, rfl⟩ := hsurj y; exact A.sixDiffIdeal_precVdash_twist hx u
  succL := A.sixDiffIdeal.liftQ A.succVdash fun _ hx ↦ LinearMap.ext fun y ↦ by
    obtain ⟨u, rfl⟩ := hsurj y; exact A.sixDiffIdeal_succVdash_twist hx u
  precR := (A.sixDiffIdeal.liftQ A.precDashv.flip fun _ hx ↦ LinearMap.ext fun y ↦ by
    obtain ⟨u, rfl⟩ := hsurj y; exact A.twist_precDashv_sixDiffIdeal u hx).flip
  succR := (A.sixDiffIdeal.liftQ A.succDashv.flip fun _ hx ↦ LinearMap.ext fun y ↦ by
    obtain ⟨u, rfl⟩ := hsurj y; exact A.twist_succDashv_sixDiffIdeal u hx).flip
  left_prec_prec x y m := Quotient.inductionOn₂ x y fun x y ↦ A.hq1_left x y m
  left_succ_prec x y m := Quotient.inductionOn₂ x y fun x y ↦ A.hq2_left x y m
  left_succ_succ x y m := Quotient.inductionOn₂ x y fun x y ↦ A.hq3_left x y m
  right_prec_prec m x y := Quotient.inductionOn₂ x y fun x y ↦ (A.hq8_left m x y).symm
  right_succ_prec m x y := Quotient.inductionOn₂ x y fun x y ↦ (A.hq10_left m x y).symm
  right_succ_succ m x y := Quotient.inductionOn₂ x y fun x y ↦ (A.hq11_left m x y).symm
  mixed_prec_prec x m y := Quotient.inductionOn₂ x y fun x y ↦ A.hq5 x m y
  mixed_succ_prec x m y := Quotient.inductionOn₂ x y fun x y ↦ A.hq6 x m y
  mixed_succ_succ x m y := Quotient.inductionOn₂ x y fun x y ↦ (A.hq7 x m y).symm
  eqtt x v w := Quotient.inductionOn x fun x ↦ A.sq1 x v w
  rq2 x v w := Quotient.inductionOn x fun x ↦ A.sq2 x v w
  rq3 x v w := Quotient.inductionOn x fun x ↦ A.sq3 x v w
  rq4 u y w := Quotient.inductionOn y fun y ↦ A.sq4 u y w
  rq5 u y w := Quotient.inductionOn y fun y ↦ A.sq5 u y w
  rq6 u y w := Quotient.inductionOn y fun y ↦ A.sq6 u y w
  rq7 u v z := Quotient.inductionOn z fun z ↦ A.sq7 u v z
  rq8 u v z := Quotient.inductionOn z fun z ↦ A.sq8 u v z
  eqttc u v z := Quotient.inductionOn z fun z ↦ A.sq9 u v z

/-- Evaluation of `precL` on `HomSixDendriform.quotAction` at quotient classes. -/
@[simp, grind =] theorem quotAction_precL_mkQ (x y : D) :
    (A.quotAction htwist hsurj).precL (Submodule.Quotient.mk x) y = A.precVdash x y := rfl
/-- Evaluation of `succL` on `HomSixDendriform.quotAction` at quotient classes. -/
@[simp, grind =] theorem quotAction_succL_mkQ (x y : D) :
    (A.quotAction htwist hsurj).succL (Submodule.Quotient.mk x) y = A.succVdash x y := rfl
/-- Evaluation of `precR` on `HomSixDendriform.quotAction` at quotient classes. -/
@[simp, grind =] theorem quotAction_precR_mkQ (y x : D) :
    (A.quotAction htwist hsurj).precR y (Submodule.Quotient.mk x) = A.precDashv y x := rfl
/-- Evaluation of `succR` on `HomSixDendriform.quotAction` at quotient classes. -/
@[simp, grind =] theorem quotAction_succR_mkQ (y x : D) :
    (A.quotAction htwist hsurj).succR y (Submodule.Quotient.mk x) = A.succDashv y x := rfl

/-- The quotient projection `A.sixDiffIdeal.mkQ` is a homomorphic relative averaging operator
on `A.toHomDendriformPerp` for `A.quotAction htwist hsurj`. -/
theorem isHomomorphicRelativeAveragingOp_quotMkQ :
    (A.quotAction htwist hsurj).IsHomomorphicRelativeAveragingOp A.sixDiffIdeal.mkQ where
  comm_twist _ := rfl
  prec_left _ _ := rfl
  prec_right u v := A.quotDendriform_prec_mkQ_eq_dashv htwist hsurj u v
  succ_left _ _ := rfl
  succ_right u v := A.quotDendriform_succ_mkQ_eq_dashv htwist hsurj u v
  map_prec u v := (A.quotDendriform_prec_mkQ_eq_perp htwist hsurj u v).symm
  map_succ u v := (A.quotDendriform_succ_mkQ_eq_perp htwist hsurj u v).symm

/-- Applying `HomDendriformAction.toHomSixDendriform` to `A.quotAction htwist hsurj` and
`A.sixDiffIdeal.mkQ` recovers `A`. -/
theorem quotAction_toHomSixDendriform_eq :
    (A.quotAction htwist hsurj).toHomSixDendriform A.sixDiffIdeal.mkQ
      (havg := A.isHomomorphicRelativeAveragingOp_quotMkQ htwist hsurj) = A := by
  ext <;> rfl

end QuotSection

end HomSixDendriform

end QuotientSix

/-! ### 4. Source Discrepancy Counterexamples -/

section SourceErrata

private def fin4E (k l m : Fin 4) :
    (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y i ↦ if i = m then x k * y l else 0)
    (fun _ _ _ ↦ by ext i; by_cases h : i = m <;> simp [h, add_mul])
    (fun _ _ _ ↦ by ext i; by_cases h : i = m <;> simp [h, mul_assoc])
    (fun _ _ _ ↦ by ext i; by_cases h : i = m <;> simp [h, mul_add])
    (fun _ _ _ ↦ by ext i; by_cases h : i = m <;> simp [h, mul_left_comm])

private lemma fin4E_apply (k l m : Fin 4) (x y : Fin 4 → ℚ) (i : Fin 4) :
    fin4E k l m x y i = if i = m then x k * y l else 0 := rfl

private def errataQ : HomQuadriDendriform ℚ (Fin 4 → ℚ) := by
  refine ⟨⟨LinearMap.id⟩, fin4E 0 0 1, fin4E 0 0 1 + fin4E 3 0 2, 0,
    fin4E 0 1 2 + fin4E 0 0 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩ <;> (intro _ _ _; ext i; fin_cases i <;> simp [fin4E_apply, mul_assoc])

private lemma errataQ_tw (x : Fin 4 → ℚ) : errataQ.twist x = x := rfl
private lemma errataQ_pV (x y : Fin 4 → ℚ) : errataQ.precVdash x y = fin4E 0 0 1 x y := rfl
private lemma errataQ_pD (x y : Fin 4 → ℚ) :
    errataQ.precDashv x y = fin4E 0 0 1 x y + fin4E 3 0 2 x y := rfl
private lemma errataQ_sV (x y : Fin 4 → ℚ) : errataQ.succVdash x y = 0 := rfl
private lemma errataQ_sD (x y : Fin 4 → ℚ) :
    errataQ.succDashv x y = fin4E 0 1 2 x y + fin4E 0 0 3 x y := rfl

/-- Counterexample showing the as-printed `(sq15)` identity is insufficient for Hom-triassociative
splitting: a 4-dimensional `ℚ`-algebra satisfies all Hom-quadri-dendriform axioms, `(sq1)`–`(sq14)`,
`(sq16)`–`(sq17)`, and the as-printed `(sq15)` identity, yet fails `(x ⊣ y) ⊣ α z =
α x ⊣ (y ⊥ z)`. -/
theorem asPrinted_sq15_fails_homTriassoc :
    ∃ (Q : HomQuadriDendriform ℚ (Fin 4 → ℚ))
      (pP sP : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ)),
      (∀ x y z, pP (Q.twist x) (pP y z + sP y z) = pP (pP x y) (Q.twist z)) ∧
      (∀ x y z, sP (Q.twist x) (pP y z) = pP (sP x y) (Q.twist z)) ∧
      (∀ x y z, sP (Q.twist x) (sP y z) = sP (pP x y + sP x y) (Q.twist z)) ∧
      (∀ x y z, pP (Q.precVdash x y) (Q.twist z) = Q.precVdash (Q.twist x) (pP y z + sP y z)) ∧
      (∀ x y z, pP (Q.succVdash x y) (Q.twist z) = Q.succVdash (Q.twist x) (pP y z)) ∧
      (∀ x y z,
        Q.succVdash (Q.twist x) (sP y z) = sP (Q.precVdash x y + Q.succVdash x y) (Q.twist z)) ∧
      (∀ x y z,
        pP (Q.precDashv x y) (Q.twist z) = pP (Q.twist x) (Q.precVdash y z + Q.succVdash y z)) ∧
      (∀ x y z, pP (Q.succDashv x y) (Q.twist z) = sP (Q.twist x) (Q.precVdash y z)) ∧
      (∀ x y z,
        sP (Q.twist x) (Q.succVdash y z) = sP (Q.precDashv x y + Q.succDashv x y) (Q.twist z)) ∧
      (∀ x y z,
        Q.precDashv (pP x y) (Q.twist z) = pP (Q.twist x) (Q.precDashv y z + Q.succDashv y z)) ∧
      (∀ x y z, Q.precDashv (sP x y) (Q.twist z) = sP (Q.twist x) (Q.precDashv y z)) ∧
      (∀ x y z, sP (Q.twist x) (Q.succDashv y z) = Q.succDashv (pP x y + sP x y) (Q.twist z)) ∧
      (∀ x y z, Q.precVdash (pP x y) (Q.twist z) = Q.precVdash (Q.precVdash x y) (Q.twist z)) ∧
      (∀ x y z, Q.precVdash (pP x y) (Q.twist z) = Q.precVdash (Q.precDashv x y) (Q.twist z)) ∧
      (∀ x y z, Q.precVdash (sP x y) (Q.twist z) = Q.precVdash (Q.succVdash x y) (Q.twist z)) ∧
      (∀ x y z, Q.precVdash (sP x y) (Q.twist z) = Q.precVdash (Q.succDashv x y) (Q.twist z)) ∧
      (∀ x y z, Q.succVdash (pP x y) (Q.twist z) = Q.succVdash (Q.precVdash x y) (Q.twist z)) ∧
      (∀ x y z, Q.succVdash (pP x y) (Q.twist z) = Q.succVdash (Q.precDashv x y) (Q.twist z)) ∧
      (∀ x y z, Q.succVdash (sP x y) (Q.twist z) = Q.succVdash (Q.succVdash x y) (Q.twist z)) ∧
      (∀ x y z, Q.succVdash (sP x y) (Q.twist z) = Q.succVdash (Q.succDashv x y) (Q.twist z)) ∧
      (∀ x y z, Q.precDashv (Q.twist x) (pP y z) = Q.precDashv (Q.twist x) (Q.precVdash y z)) ∧
      (∀ x y z, Q.precDashv (Q.twist x) (pP y z) = Q.precDashv (Q.twist x) (Q.precDashv y z)) ∧
      (∀ x y z, Q.succDashv (Q.twist x) (pP y z) = Q.precDashv (Q.twist x) (Q.precVdash y z)) ∧
      (∀ x y z, Q.succDashv (Q.twist x) (pP y z) = Q.precDashv (Q.twist x) (Q.precDashv y z)) ∧
      (∀ x y z, Q.succDashv (Q.twist x) (sP y z) = Q.succDashv (Q.twist x) (Q.succVdash y z)) ∧
      (∀ x y z, Q.succDashv (Q.twist x) (sP y z) = Q.succDashv (Q.twist x) (Q.succDashv y z)) ∧
      (∀ x y z, Q.precDashv (Q.twist x) (sP y z) = Q.precDashv (Q.twist x) (Q.succVdash y z)) ∧
      (∀ x y z, Q.precDashv (Q.twist x) (sP y z) = Q.precDashv (Q.twist x) (Q.succDashv y z)) ∧
      ∃ x y z, (Q.precDashv + Q.succDashv) ((Q.precDashv + Q.succDashv) x y) (Q.twist z) ≠
        (Q.precDashv + Q.succDashv) (Q.twist x) ((pP + sP) y z) := by
  refine ⟨errataQ, 0, 0, ?_⟩
  iterate 28
    refine ⟨fun _ _ _ ↦ by
      ext i; fin_cases i <;>
        simp [errataQ_tw, errataQ_pV, errataQ_pD, errataQ_sV, errataQ_sD, fin4E_apply], ?_⟩
  exact ⟨Pi.single 0 1, Pi.single 0 1, Pi.single 0 1, fun h ↦ by
    have h2 := congrFun h 2
    simp [errataQ_tw, errataQ_pD, errataQ_sD, fin4E_apply] at h2⟩

/-- Counterexample showing the unrepaired quadri-dendriform ideal `diffIdeal` does not identify
`precPerp` with `precVdash` in the quotient: on `ℚ` with `precPerp = mul`, `succPerp = 0`,
`toHomQuadriDendriform = HomQuadriDendriform.zero ℚ ℚ`, and `twist = id`, `A` is multiplicative
with bijective twist, yet `diffIdeal = ⊥` so `mkQ (A.precPerp 1 1) ≠ mkQ (A.precVdash 1 1)`. -/
theorem thm3_10_unrepaired_ideal_fails :
    ∃ (A : HomSixDendriform ℚ ℚ),
      A.IsMultiplicative ∧ Function.Bijective A.twist ∧
      A.toHomQuadriDendriform.diffIdeal = ⊥ ∧
      A.toHomQuadriDendriform.diffIdeal.mkQ (A.precPerp 1 1) ≠
        A.toHomQuadriDendriform.diffIdeal.mkQ (A.precVdash 1 1) := by
  let A : HomSixDendriform ℚ ℚ := by
    refine ⟨HomQuadriDendriform.zero ℚ ℚ, LinearMap.mul ℚ ℚ, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (intro _ _ _; simp [mul_assoc])
  have hm : A.IsMultiplicative := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [A]
  have hd : A.toHomQuadriDendriform.diffIdeal = ⊥ :=
    (HomQuadriDendriform.diffIdeal_eq_bot_iff A.toHomQuadriDendriform).mpr ⟨rfl, rfl⟩
  refine ⟨A, hm, Function.bijective_id, hd, fun h ↦ ?_⟩
  have h1 : A.precPerp 1 1 - A.precVdash 1 1 ∈ A.toHomQuadriDendriform.diffIdeal := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, h, sub_self]
  rw [hd, Submodule.mem_bot] at h1; simp [A] at h1

/-- Non-degenerate positive witness for `AveragingHomDendriform` on `example1_3 2 1` over `ℚ` with
non-identity twist, nonzero `prec` and `succ`, and averaging operator `(3 : ℚ) • id` distinct from
`0` and `id`. -/
theorem nontrivial_averagingHomDendriform :
    ∃ E : AveragingHomDendriform ℚ (Fin 3 → ℚ),
      E.twist ≠ LinearMap.id ∧ E.prec ≠ 0 ∧ E.succ ≠ 0 ∧
      E.op ≠ 0 ∧ E.op ≠ LinearMap.id := by
  let A := example1_3 (K := ℚ) 2 1
  let T : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) := (3 : ℚ) • LinearMap.id
  have havg : A.IsAveragingOp T :=
    { comm_twist := fun x ↦ by simp [T]
      prec_left := fun x y ↦ by simp [T, smul_smul]
      prec_right := fun x y ↦ by simp [T, smul_smul]
      succ_left := fun x y ↦ by simp [T, smul_smul]
      succ_right := fun x y ↦ by simp [T, smul_smul] }
  refine ⟨⟨A, T, havg⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun (LinearMap.congr_fun h (basis3 ℚ 0)) 0
    dsimp [A] at h0; simp at h0
  · intro h
    have h2 := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h (basis3 ℚ 0)) (basis3 ℚ 1)) 2
    dsimp [A] at h2; simp at h2
  · intro h
    have h2 := congrFun (LinearMap.congr_fun (LinearMap.congr_fun h (basis3 ℚ 1)) (basis3 ℚ 0)) 2
    dsimp [A] at h2; simp at h2
  · intro h
    have h0 := congrFun (LinearMap.congr_fun h (basis3 ℚ 0)) 0
    simp [T] at h0
  · intro h
    have h0 := congrFun (LinearMap.congr_fun h (basis3 ℚ 0)) 0
    simp [T] at h0

/-- Jointly non-vacuous positive witness for `HomSixDendriform.quotAction` and `HomTriassociative`:
a Hom-six-dendriform algebra `S` on `ℚ × ℚ` with surjective non-identity twist `2 • id`, proper
nonzero `sixDiffIdeal` (`⊥ < S.sixDiffIdeal` and `S.sixDiffIdeal < ⊤`), and pairwise distinct
induced Hom-triassociative operations `perp`, `vdash`, and `dashv`. -/
theorem nontrivial_quotAction_sixDendriform :
    ∃ (S : HomSixDendriform ℚ (ℚ × ℚ))
      (htwist : ∀ z ∈ S.sixDiffIdeal, S.twist z ∈ S.sixDiffIdeal)
      (hsurj : Function.Surjective S.twist),
      S.twist ≠ LinearMap.id ∧
      ⊥ < S.sixDiffIdeal ∧ S.sixDiffIdeal < ⊤ ∧
      S.toHomTriassociative.perp ≠ S.toHomTriassociative.vdash ∧
      S.toHomTriassociative.vdash ≠ S.toHomTriassociative.dashv ∧
      S.toHomTriassociative.perp ≠ S.toHomTriassociative.dashv ∧
      (S.quotAction htwist hsurj).toHomSixDendriform S.sixDiffIdeal.mkQ
        (havg := S.isHomomorphicRelativeAveragingOp_quotMkQ htwist hsurj) = S := by
  let p : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    LinearMap.mk₂ ℚ (fun x y ↦ (x.1 * y.1, x.2 * y.2))
      (fun _ _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring)
      (fun _ _ _ ↦ by ext <;> dsimp <;> ring) (fun _ _ _ ↦ by ext <;> dsimp <;> ring)
  let B : HomDendriform ℚ (ℚ × ℚ) :=
    { twist := (2 : ℚ) • LinearMap.id
      prec := p
      succ := 0
      prec_prec' := fun _ _ _ ↦ by ext <;> simp [p] <;> ring
      succ_prec' := fun _ _ _ ↦ by simp
      succ_succ' := fun _ _ _ ↦ by simp }
  let T : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun x ↦ (x.1, x.1)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  have hT : B.IsHomomorphicAveragingOp T :=
    { comm_twist := fun _ ↦ by ext <;> simp [B, T]
      prec_left := fun _ _ ↦ by ext <;> simp [B, T, p]
      prec_right := fun _ _ ↦ by ext <;> simp [B, T, p]
      succ_left := fun _ _ ↦ by simp [B]
      succ_right := fun _ _ ↦ by simp [B]
      map_prec := fun _ _ ↦ by ext <;> simp [B, T, p]
      map_succ := fun _ _ ↦ by simp [B] }
  let S : HomSixDendriform ℚ (ℚ × ℚ) := B.averagingToHomSixDendriform T
  have htw : ∀ z ∈ S.sixDiffIdeal, S.twist z ∈ S.sixDiffIdeal :=
    fun z hz ↦ S.sixDiffIdeal.smul_mem 2 hz
  have hsu : Function.Surjective S.twist :=
    fun y ↦ ⟨(1 / 2 : ℚ) • y, by ext <;> simp [S, B]⟩
  refine ⟨S, htw, hsu, ?_, ?_, ?_, ?_, ?_, ?_, S.quotAction_toHomSixDendriform_eq htw hsu⟩
  · intro h
    have h1 := congrArg Prod.fst (LinearMap.congr_fun h (1, 0))
    simp [S, B] at h1
  · rw [bot_lt_iff_ne_bot, ne_eq, Submodule.eq_bot_iff]; push Not
    refine ⟨(0, 1), ?_, by simp⟩
    simpa [S, B, T, p] using S.precPerp_sub_precVdash_mem_sixDiffIdeal (0, 1) (0, 1)
  · rw [lt_top_iff_ne_top, ne_eq, Submodule.eq_top_iff']; push Not
    refine ⟨(1, 0), fun hm ↦ ?_⟩
    have hle : S.sixDiffIdeal ≤ LinearMap.ker (LinearMap.fst ℚ ℚ ℚ) := by
      rw [HomSixDendriform.sixDiffIdeal, Submodule.span_le]
      rintro _ ⟨x, y, rfl | rfl | rfl | rfl⟩ <;> simp [S, B, T, p]
    have h0 : ((1 : ℚ), (0 : ℚ)).1 = 0 := hle hm
    norm_num at h0
  · intro h
    have h2 := congrArg Prod.snd (LinearMap.congr_fun (LinearMap.congr_fun h (0, 1)) (0, 1))
    simp [S, B, T, p] at h2
  · intro h
    have h2 := congrArg Prod.snd (LinearMap.congr_fun (LinearMap.congr_fun h (1, 0)) (0, 1))
    simp [S, B, T, p] at h2
  · intro h
    have h2 := congrArg Prod.snd (LinearMap.congr_fun (LinearMap.congr_fun h (0, 1)) (0, 1))
    simp [S, B, T, p] at h2

end SourceErrata

end Papers.arxiv_2601_00040
