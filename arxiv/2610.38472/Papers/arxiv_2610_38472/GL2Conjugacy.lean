module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiaqi Liao, "EKR Results for Cuspidal
Representations of GL_2(q)" ("EKR Results for Some Cuspidal Representations"),
arXiv:2610.38472 (v3), https://arxiv.org/abs/2610.38472. Original paper copyright (c) 2026
Jiaqi Liao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.RingTheory.Trace.Defs
public import Papers.arxiv_2610_38472.FiniteFieldOrder
public import TauCeti.LinearAlgebra.Dimension.IsQuadraticExtension
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ConjugacyClasses
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ScalarUnipotent

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.RingTheory.Norm.Basic
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Centralizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm
import TauCeti.RepresentationTheory.CharacterTable.ClassFunction
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Concrete `GL₂(𝔽_q)` Conjugacy Representatives and Class-Function Summation

This module formalizes the concrete `2 × 2` conjugacy-class representatives `c₁, c₂, c₃, c₄`,
conjugacy-class sizes, exhaustion, and double-counted class-function summation identity from
Sections 2.1 and 4.4 of `arXiv:2610.38472v3`:

1. **Concrete representatives `c₁(x)`, `c₂(x)`, `c₃(x, y)`, `c₄(x + y√ε)`**:
   `gl2C1`, `gl2C2`, `gl2C3`, and `gl2C4` realize the four matrix representatives `diag(x, x)`,
   `!![x, 1; 0, x]`, `diag(x, y)`, and `!![x, y; yε, x]` of Section 2.1, together with
   compatibility with `TauCeti`'s normal forms and `exists_isConj_gl2ClassRep`.
2. **Class cardinalities and summation**:
   exact conjugacy-class sizes `1`, `q^2 - 1`, `q^2 + q`, `q^2 - q`, and the double-counted
   class-function summation identity `two_mul_sum_gl2_of_isConj_invariant`.

## Main declarations

* `Papers.arxiv_2610_38472.gl2C1`, `Papers.arxiv_2610_38472.gl2C2`,
  `Papers.arxiv_2610_38472.gl2C3`, `Papers.arxiv_2610_38472.gl2C4`.
* `Papers.arxiv_2610_38472.coe_gl2C4_of_eq`, `Papers.arxiv_2610_38472.exists_gl2C4_data`,
  `Papers.arxiv_2610_38472.isConj_gl2C4_gl2NonSplitTorusHom`,
  `Papers.arxiv_2610_38472.exists_isConj_gl2ClassRep`,
  `Papers.arxiv_2610_38472.isConj_gl2C4_iff`.
* `Papers.arxiv_2610_38472.ncard_carrier_mk_gl2C1`,
  `Papers.arxiv_2610_38472.ncard_carrier_mk_gl2C2`,
  `Papers.arxiv_2610_38472.ncard_carrier_mk_gl2C3`,
  `Papers.arxiv_2610_38472.ncard_carrier_mk_gl2C4`,
  `Papers.arxiv_2610_38472.two_mul_sum_gl2_of_isConj_invariant`.

## Source correspondence

Corresponds to `EKR06.tex` (`arXiv:2610.38472v3`):
* Section 2.1: `gl2C1`, `gl2C2`, `gl2C3`, `gl2C4`, class sizes, and exhaustion.
* Section 4.4 (lines 467–512): `two_mul_sum_gl2_of_isConj_invariant`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2610_38472

open _root_.Matrix

/-! ### 1. Split and Unipotent Class Representatives `c₁, c₂, c₃` -/

section SplitClassReps

variable {F : Type*} [Field F]

/-- Scalar class representative `c₁(x) := diag(x, x) ∈ GL₂(F)`. -/
def gl2C1 (x : Fˣ) : GL (Fin 2) F :=
  Matrix.GeneralLinearGroup.scalar (Fin 2) x

/-- Definitional expansion of `gl2C1`. -/
theorem gl2C1_def (x : Fˣ) : gl2C1 x = Matrix.GeneralLinearGroup.scalar (Fin 2) x := by
  rw [gl2C1]

@[simp, grind =]
theorem coe_gl2C1 (x : Fˣ) :
    (gl2C1 x : Matrix (Fin 2) (Fin 2) F) = !![(x : F), 0; 0, (x : F)] :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [gl2C1, Matrix.scalar_apply]

@[simp]
theorem det_gl2C1 (x : Fˣ) : Matrix.GeneralLinearGroup.det (gl2C1 x) = x ^ 2 := by
  ext; simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, sq]

/-- Non-semisimple Jordan representative `c₂(x) := !![x, 1; 0, x] ∈ GL₂(F)`. -/
def gl2C2 (x : Fˣ) : GL (Fin 2) F :=
  TauCeti.jordanGL x (1 : F)

/-- Definitional expansion of `gl2C2`. -/
theorem gl2C2_def (x : Fˣ) : gl2C2 x = TauCeti.jordanGL x (1 : F) := by
  rw [gl2C2]

@[simp, grind =]
theorem coe_gl2C2 (x : Fˣ) :
    (gl2C2 x : Matrix (Fin 2) (Fin 2) F) = !![(x : F), 1; 0, (x : F)] := by
  rw [gl2C2_def]
  exact TauCeti.coe_jordanGL x 1

@[simp]
theorem det_gl2C2 (x : Fˣ) : Matrix.GeneralLinearGroup.det (gl2C2 x) = x ^ 2 := by
  rw [gl2C2_def]
  exact TauCeti.det_jordanGL x 1

/-- Split semisimple representative `c₃(x, y) := diag(x, y) ∈ GL₂(F)`. -/
def gl2C3 (x y : Fˣ) : GL (Fin 2) F :=
  TauCeti.diagGL ![x, y]

/-- Definitional expansion of `gl2C3`. -/
theorem gl2C3_def (x y : Fˣ) : gl2C3 x y = TauCeti.diagGL ![x, y] := by
  rw [gl2C3]

@[simp, grind =]
theorem coe_gl2C3 (x y : Fˣ) :
    (gl2C3 x y : Matrix (Fin 2) (Fin 2) F) = !![(x : F), 0; 0, (y : F)] :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [gl2C3]

@[simp]
theorem det_gl2C3 (x y : Fˣ) : Matrix.GeneralLinearGroup.det (gl2C3 x y) = x * y := by
  ext; simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]

end SplitClassReps

/-! ### 2. Non-Split Torus Representative `c₄(x + y√ε)` -/

section EllipticClassRep

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [Algebra.IsQuadraticExtension F K]

omit [Algebra.IsQuadraticExtension F K] in
private lemma notMem_range_of_sq_eq_of_not_isSquare {ε : Fˣ} {r : K}
    (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F)) :
    r ∉ Set.range (algebraMap F K) := by
  rintro ⟨a, ha⟩
  refine hns ⟨a, (algebraMap F K).injective ?_⟩
  rw [map_mul, ha, ← pow_two, hr_sq]

/-- Given a nonsquare `ε : Fˣ` and `r : K` with `r ^ 2 = algebraMap F K ε`, the basis `(1, r)`
presents `z = x + y * r ∈ Kˣ` as `c₄(x + y √ε) := !![x, y; y * ε, x] ∈ GL₂(F)`. -/
noncomputable def gl2C4 {ε : Fˣ} (r : K) (hr_sq : r ^ 2 = algebraMap F K (ε : F))
    (hns : ¬ IsSquare (ε : F)) : Kˣ →* GL (Fin 2) F :=
  have hr_notMem : r ∉ Set.range (algebraMap F K) := by
    rintro ⟨a, ha⟩
    refine hns ⟨a, (algebraMap F K).injective ?_⟩
    rw [map_mul, ha, ← pow_two, hr_sq]
  let b :=
    TauCeti.quadraticExtensionBasis F K hr_notMem (Algebra.IsQuadraticExtension.finrank_eq_two F K)
  { toFun := fun z ↦
      let x := b.repr (z : K) 0
      let y := b.repr (z : K) 1
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![x, y; y * (ε : F), x] (by
        rw [Matrix.det_fin_two_of]
        have hz_eq : (z : K) = algebraMap F K x + algebraMap F K y * r := by
          conv_lhs => rw [← b.sum_repr (z : K)]
          simp only [Fin.sum_univ_two, Algebra.smul_def, b, TauCeti.quadraticExtensionBasis_zero,
            TauCeti.quadraticExtensionBasis_one, mul_one]
          rfl
        have hnorm : Algebra.norm F (z : K) = x * x - y * (y * (ε : F)) := by
          rw [hz_eq,
            Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul_of_sq_eq hr_notMem
              hr_sq]
          ring
        rw [← hnorm]
        exact Algebra.norm_ne_zero_iff.mpr z.ne_zero)
    map_one' := Units.ext <| Matrix.ext fun i j ↦ by
      have h1 : b.repr (1 : K) 0 = 1 ∧ b.repr (1 : K) 1 = 0 := by
        have hb0 : (1 : K) = b 0 := (TauCeti.quadraticExtensionBasis_zero _ _ _ _).symm
        rw [hb0, b.repr_self]
        simp
      fin_cases i <;> fin_cases j <;> simp [h1]
    map_mul' := fun z₁ z₂ ↦ Units.ext <| by
      have hrepr : ∀ w : K, w = algebraMap F K (b.repr w 0) + algebraMap F K (b.repr w 1) * r :=
        fun w ↦ by
          conv_lhs => rw [← b.sum_repr w]
          simp only [Fin.sum_univ_two, Algebra.smul_def, b, TauCeti.quadraticExtensionBasis_zero,
            TauCeti.quadraticExtensionBasis_one, mul_one]
      have hmul : (z₁ : K) * (z₂ : K) =
          algebraMap F K (b.repr (z₁ : K) 0 * b.repr (z₂ : K) 0 +
            b.repr (z₁ : K) 1 * b.repr (z₂ : K) 1 * (ε : F)) +
          algebraMap F K (b.repr (z₁ : K) 0 * b.repr (z₂ : K) 1 +
            b.repr (z₁ : K) 1 * b.repr (z₂ : K) 0) * r := by
        conv_lhs => rw [hrepr (z₁ : K), hrepr (z₂ : K)]
        simp only [map_add, map_mul]
        calc (algebraMap F K (b.repr (z₁ : K) 0) + algebraMap F K (b.repr (z₁ : K) 1) * r) *
              (algebraMap F K (b.repr (z₂ : K) 0) + algebraMap F K (b.repr (z₂ : K) 1) * r)
            = algebraMap F K (b.repr (z₁ : K) 0) * algebraMap F K (b.repr (z₂ : K) 0) +
              algebraMap F K (b.repr (z₁ : K) 1) * algebraMap F K (b.repr (z₂ : K) 1) * r ^ 2 +
              (algebraMap F K (b.repr (z₁ : K) 0) * algebraMap F K (b.repr (z₂ : K) 1) +
               algebraMap F K (b.repr (z₁ : K) 1) * algebraMap F K (b.repr (z₂ : K) 0)) * r := by
              ring
          _ = _ := by rw [hr_sq]
      have halg0 : ∀ c : F, algebraMap F K c = c • b 0 := fun c ↦ by simp [b, Algebra.smul_def]
      have halg1 : ∀ c : F, algebraMap F K c * r = c • b 1 := fun c ↦ by
        simp [b, Algebra.smul_def]
      have h0 : b.repr ((z₁ : K) * (z₂ : K)) 0 =
          b.repr (z₁ : K) 0 * b.repr (z₂ : K) 0 +
            b.repr (z₁ : K) 1 * b.repr (z₂ : K) 1 * (ε : F) := by
        rw [hmul, halg0, halg1, map_add, map_smul, map_smul, b.repr_self, b.repr_self]
        simp
      have h1 : b.repr ((z₁ : K) * (z₂ : K)) 1 =
          b.repr (z₁ : K) 0 * b.repr (z₂ : K) 1 +
            b.repr (z₁ : K) 1 * b.repr (z₂ : K) 0 := by
        rw [hmul, halg0, halg1, map_add, map_smul, map_smul, b.repr_self, b.repr_self]
        simp
      dsimp only
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, h0, h1] <;> ring }

/-- Explicit `2 × 2` matrix coordinates of `gl2C4`: when `(z : K) = x + y * r`,
`(gl2C4 r hr_sq hns z : Matrix (Fin 2) (Fin 2) F) = !![x, y; y * ε, x]`. -/
theorem coe_gl2C4_of_eq {ε : Fˣ} {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F))
    (hns : ¬ IsSquare (ε : F)) {z : Kˣ} {x y : F}
    (hz : (z : K) = algebraMap F K x + algebraMap F K y * r) :
    (gl2C4 r hr_sq hns z : Matrix (Fin 2) (Fin 2) F) = !![x, y; y * (ε : F), x] := by
  let hr_notMem := notMem_range_of_sq_eq_of_not_isSquare hr_sq hns
  let b :=
    TauCeti.quadraticExtensionBasis F K hr_notMem (Algebra.IsQuadraticExtension.finrank_eq_two F K)
  have hb : (z : K) = x • b 0 + y • b 1 := by
    rw [hz]; simp [b, Algebra.smul_def]
  have h0 : b.repr (z : K) 0 = x := by rw [hb]; simp
  have h1 : b.repr (z : K) 1 = y := by rw [hb]; simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gl2C4, b, h0, h1]

/-- Injectivity of `gl2C4`. -/
theorem gl2C4_injective {ε : Fˣ} (r : K) (hr_sq : r ^ 2 = algebraMap F K (ε : F))
    (hns : ¬ IsSquare (ε : F)) : Function.Injective (gl2C4 r hr_sq hns : Kˣ → GL (Fin 2) F) := by
  let hr_notMem := notMem_range_of_sq_eq_of_not_isSquare hr_sq hns
  let b :=
    TauCeti.quadraticExtensionBasis F K hr_notMem (Algebra.IsQuadraticExtension.finrank_eq_two F K)
  intro z₁ z₂ h
  have hmat := congrArg (fun u : GL (Fin 2) F ↦ (u : Matrix (Fin 2) (Fin 2) F)) h
  have h00 : b.repr (z₁ : K) 0 = b.repr (z₂ : K) 0 := congrFun₂ hmat 0 0
  have h01 : b.repr (z₁ : K) 1 = b.repr (z₂ : K) 1 := congrFun₂ hmat 0 1
  apply Units.ext
  have hz₁ : (z₁ : K) = b.repr (z₁ : K) 0 • b 0 + b.repr (z₁ : K) 1 • b 1 := by
    conv_lhs => rw [← b.sum_repr (z₁ : K)]
    exact Fin.sum_univ_two _
  have hz₂ : (z₂ : K) = b.repr (z₂ : K) 0 • b 0 + b.repr (z₂ : K) 1 • b 1 := by
    conv_lhs => rw [← b.sum_repr (z₂ : K)]
    exact Fin.sum_univ_two _
  rw [hz₁, hz₂, h00, h01]

/-- `gl2C4` sends every base unit `x : Fˣ` to the scalar matrix `gl2C1 x`. -/
@[simp]
theorem gl2C4_map_algebraMap {ε : Fˣ} (r : K) (hr_sq : r ^ 2 = algebraMap F K (ε : F))
    (hns : ¬ IsSquare (ε : F)) (x : Fˣ) :
    gl2C4 r hr_sq hns (Units.map (algebraMap F K : F →* K) x) = gl2C1 x := by
  apply Units.ext
  rw [coe_gl2C4_of_eq hr_sq hns (x := (x : F)) (y := 0) (by simp), zero_mul, coe_gl2C1]

/-- Determinant of `gl2C4 r hr_sq hns z` equals `TauCeti.Algebra.normUnits F z`. -/
@[simp]
theorem det_gl2C4 {ε : Fˣ} (r : K) (hr_sq : r ^ 2 = algebraMap F K (ε : F))
    (hns : ¬ IsSquare (ε : F)) (z : Kˣ) :
    Matrix.GeneralLinearGroup.det (gl2C4 r hr_sq hns z) = TauCeti.Algebra.normUnits F z := by
  let hr_notMem := notMem_range_of_sq_eq_of_not_isSquare hr_sq hns
  let b :=
    TauCeti.quadraticExtensionBasis F K hr_notMem (Algebra.IsQuadraticExtension.finrank_eq_two F K)
  let x := b.repr (z : K) 0
  let y := b.repr (z : K) 1
  have hz_eq : (z : K) = algebraMap F K x + algebraMap F K y * r := by
    conv_lhs => rw [← b.sum_repr (z : K)]
    simp only [Fin.sum_univ_two, Algebra.smul_def, b, TauCeti.quadraticExtensionBasis_zero,
      TauCeti.quadraticExtensionBasis_one, mul_one, x, y]
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_gl2C4_of_eq hr_sq hns hz_eq,
    Matrix.det_fin_two_of, TauCeti.Algebra.coe_normUnits, hz_eq,
    Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul_of_sq_eq hr_notMem hr_sq]
  ring

/-- `gl2C4 r hr_sq hns z` is conjugate to `TauCeti.GL2NonSplitTorusHom F K z` whenever `z ∉ F`. -/
theorem isConj_gl2C4_gl2NonSplitTorusHom {ε : Fˣ} {r : K}
    (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F)) {z : Kˣ}
    (hz : (z : K) ∉ Set.range (algebraMap F K)) :
    IsConj (gl2C4 r hr_sq hns z) (TauCeti.GL2NonSplitTorusHom F K z) := by
  let hr_notMem := notMem_range_of_sq_eq_of_not_isSquare hr_sq hns
  let b :=
    TauCeti.quadraticExtensionBasis F K hr_notMem (Algebra.IsQuadraticExtension.finrank_eq_two F K)
  let x := b.repr (z : K) 0
  let y := b.repr (z : K) 1
  have hz_eq : (z : K) = algebraMap F K x + algebraMap F K y * r := by
    conv_lhs => rw [← b.sum_repr (z : K)]
    simp only [Fin.sum_univ_two, Algebra.smul_def, b, TauCeti.quadraticExtensionBasis_zero,
      TauCeti.quadraticExtensionBasis_one, mul_one, x, y]
  have hy0 : y ≠ 0 := fun h0 ↦ hz ⟨x, by rw [hz_eq, h0, map_zero, zero_mul, add_zero]⟩
  have hns_c4 : (gl2C4 r hr_sq hns z : Matrix (Fin 2) (Fin 2) F) ∉
      Set.range (Matrix.scalar (Fin 2)) := by
    rintro ⟨c, hc⟩
    have h01 := congrFun₂ (hc.trans (coe_gl2C4_of_eq hr_sq hns hz_eq)) 0 1
    simp [Matrix.scalar_apply] at h01
    exact hy0 h01.symm
  refine (TauCeti.isConj_iff_of_notMem_range_scalar hns_c4
    (TauCeti.GL2NonSplitTorus.notMem_range_scalar_gl2NonSplitTorusHom hz)).mpr ⟨?_, ?_⟩
  · rw [TauCeti.GL2NonSplitTorus.trace_gl2NonSplitTorusHom, coe_gl2C4_of_eq hr_sq hns hz_eq, hz_eq,
      Algebra.IsQuadraticExtension.trace_algebraMap_add_algebraMap_mul_of_sq_eq hr_notMem hr_sq]
    simp [Matrix.trace_fin_two_of]
    ring
  · rw [← Matrix.GeneralLinearGroup.val_det_apply, ← Matrix.GeneralLinearGroup.val_det_apply,
      det_gl2C4, TauCeti.GL2NonSplitTorus.det_gl2NonSplitTorusHom]

end EllipticClassRep

/-! ### 3. Exhaustion, Class Sizes, and Class-Function Summation over `GL₂(𝔽_q)` -/

section FiniteClassReps

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

/-- For odd `q = Fintype.card F`, there exist compatible cyclic generators `ω` of `Kˣ` and `ε` of
`Fˣ` together with `r : K` satisfying `r ^ 2 = algebraMap F K ε` and `¬ IsSquare (ε : F)`. -/
theorem exists_gl2C4_data (hodd : Odd (Fintype.card F)) :
    ∃ (ω : Kˣ) (ε : Fˣ) (r : K),
      (∀ z : Kˣ, z ∈ Subgroup.zpowers ω) ∧
      (∀ x : Fˣ, x ∈ Subgroup.zpowers ε) ∧
      Units.map (algebraMap F K : F →* K) ε = ω ^ (Fintype.card F + 1) ∧
      r ^ 2 = algebraMap F K (ε : F) ∧
      ¬ IsSquare (ε : F) := by
  obtain ⟨ω, ε, hω, hε, hωε⟩ := exists_compatible_gens (F := F) (K := K)
  have h2_q1 : 2 ∣ Fintype.card F + 1 := by obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
  obtain ⟨k, hk⟩ := h2_q1
  let r : K := ((ω ^ k : Kˣ) : K)
  have hr_sq : r ^ 2 = algebraMap F K (ε : F) := by
    have hval := congrArg Units.val hωε
    simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_pow_eq_pow_val] at hval
    rw [hval, hk, mul_comm 2 k, pow_mul]
    rfl
  have hns : ¬ IsSquare (ε : F) := by
    rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := by rintro rfl; simp only [mul_zero] at ha; exact ε.ne_zero ha
    let u := Units.mk0 a ha0
    have hεu : ε = u ^ 2 := Units.ext (by simpa [sq, u] using ha)
    have h2_qm1 : 2 ∣ Fintype.card F - 1 := by obtain ⟨m, hm⟩ := hodd; exact ⟨m, by omega⟩
    have hpow1 : ε ^ ((Fintype.card F - 1) / 2) = 1 := by
      rw [hεu, ← pow_mul, mul_comm 2, Nat.div_mul_cancel h2_qm1]
      have hord : orderOf u ∣ Fintype.card F - 1 := by
        have := orderOf_dvd_natCard u
        rwa [Nat.card_units, Nat.card_eq_fintype_card] at this
      exact orderOf_dvd_iff_pow_eq_one.mp hord
    have hord_ε : orderOf ε = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hε, Nat.card_units, Nat.card_eq_fintype_card]
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hpow1
    rw [hord_ε] at hdvd
    have hge2 : 2 ≤ Fintype.card F - 1 := by
      obtain ⟨m, hm⟩ := hodd; have hgt := Fintype.one_lt_card (α := F); omega
    exact absurd (Nat.le_of_dvd (Nat.div_pos hge2 two_pos) hdvd) (by omega)
  exact ⟨ω, ε, r, hω, hε, hωε, hr_sq, hns⟩

/-- Conjugacy within `gl2C4`: for `z ∉ F`, `gl2C4 z` and `gl2C4 z'` are conjugate iff
`z' = z` or `z' = z ^ q`. -/
theorem isConj_gl2C4_iff {ε : Fˣ} {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F))
    (hns : ¬ IsSquare (ε : F)) {z z' : Kˣ} (hz : (z : K) ∉ Set.range (algebraMap F K)) :
    IsConj (gl2C4 r hr_sq hns z) (gl2C4 r hr_sq hns z') ↔ z' = z ∨ z' = z ^ Fintype.card F := by
  have hc4_z := isConj_gl2C4_gl2NonSplitTorusHom hr_sq hns hz
  constructor
  · intro h
    by_cases hz' : (z' : K) ∈ Set.range (algebraMap F K)
    · obtain ⟨a, ha⟩ := (TauCeti.mem_range_iff_exists_units_map_eq (algebraMap F K) z').mp hz'
      have hc1 : gl2C4 r hr_sq hns z' = gl2C1 a := by rw [← ha, gl2C4_map_algebraMap]
      rw [hc1, gl2C1_def] at h
      exact absurd (TauCeti.not_isConj_scalar_gl2NonSplitTorusHom a hz (h.symm.trans hc4_z)) id
    · have hc4_z' := isConj_gl2C4_gl2NonSplitTorusHom hr_sq hns hz'
      have hT : IsConj (TauCeti.GL2NonSplitTorusHom F K z) (TauCeti.GL2NonSplitTorusHom F K z') :=
        (hc4_z.symm.trans h).trans hc4_z'
      rw [TauCeti.GL2NonSplitTorus.isConj_gl2NonSplitTorusHom_iff hz,
        Nat.card_eq_fintype_card] at hT
      exact hT
  · rintro (rfl | rfl)
    · exact IsConj.refl _
    · have hzpow : ((z ^ Fintype.card F : Kˣ) : K) ∉ Set.range (algebraMap F K) := by
        rw [Units.val_pow_eq_pow_val, ← Nat.card_eq_fintype_card]
        exact TauCeti.FiniteField.pow_natCard_notMem_range_algebraMap hz
      have hT : IsConj (TauCeti.GL2NonSplitTorusHom F K z)
          (TauCeti.GL2NonSplitTorusHom F K (z ^ Fintype.card F)) :=
        (TauCeti.GL2NonSplitTorus.isConj_gl2NonSplitTorusHom_iff hz).mpr (Or.inr (by
          rw [Nat.card_eq_fintype_card]))
      exact (hc4_z.trans hT).trans (isConj_gl2C4_gl2NonSplitTorusHom hr_sq hns hzpow).symm

/-- Conjugacy class size of `gl2C2 x` is `q ^ 2 - 1`. -/
theorem ncard_carrier_mk_gl2C2 (x : Fˣ) :
    (ConjClasses.mk (gl2C2 x)).carrier.ncard = Fintype.card F ^ 2 - 1 :=
  TauCeti.ncard_carrier_mk_jordanGL one_ne_zero

/-- Conjugacy class size of `gl2C3 x y` (`x ≠ y`) is `q ^ 2 + q`. -/
theorem ncard_carrier_mk_gl2C3 {x y : Fˣ} (hxy : x ≠ y) :
    (ConjClasses.mk (gl2C3 x y)).carrier.ncard = Fintype.card F ^ 2 + Fintype.card F := by
  have h := TauCeti.ncard_carrier_mk_diagGL (t := ![x, y]) (by simpa using hxy)
  rw [gl2C3_def, h]
  ring

/-- Conjugacy class size of `gl2C4 z` (`z ∉ F`) is `q ^ 2 - q`. -/
theorem ncard_carrier_mk_gl2C4 {ε : Fˣ} {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F))
    (hns : ¬ IsSquare (ε : F)) {z : Kˣ} (hz : (z : K) ∉ Set.range (algebraMap F K)) :
    (ConjClasses.mk (gl2C4 r hr_sq hns z)).carrier.ncard = Fintype.card F ^ 2 - Fintype.card F := by
  rw [ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_gl2C4_gl2NonSplitTorusHom hr_sq hns hz),
    TauCeti.GL2NonSplitTorus.ncard_carrier_mk_gl2NonSplitTorusHom hz]
  have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
  zify [h1, show Fintype.card F ≤ Fintype.card F ^ 2 from Nat.le_self_pow two_ne_zero _]
  ring

end FiniteClassReps

section ScalarClassSize

/-- Every `g : GL (Fin 2) F` is conjugate to one of `gl2C1 x`, `gl2C2 x`, `gl2C3 x y` (`x ≠ y`),
or `gl2C4 r hr_sq hns z` (`z ∉ F`). -/
theorem exists_isConj_gl2ClassRep {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    [Algebra.IsQuadraticExtension F K] {ε : Fˣ} {r : K}
    (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F)) (g : GL (Fin 2) F) :
    (∃ x : Fˣ, g = gl2C1 x) ∨
    (∃ x : Fˣ, IsConj g (gl2C2 x)) ∨
    (∃ x y : Fˣ, x ≠ y ∧ IsConj g (gl2C3 x y)) ∨
    (∃ z : Kˣ, (z : K) ∉ Set.range (algebraMap F K) ∧ IsConj g (gl2C4 r hr_sq hns z)) := by
  rcases TauCeti.exists_isConj_normalForm K g with
      ⟨x, rfl⟩ | ⟨x, y, hxy, h⟩ | ⟨x, h⟩ | ⟨z, hz, h⟩
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨x, y, hxy, h⟩))
  · exact Or.inr (Or.inl ⟨x, h⟩)
  · exact Or.inr (Or.inr (Or.inr
      ⟨z, hz, h.trans (isConj_gl2C4_gl2NonSplitTorusHom hr_sq hns hz).symm⟩))

/-- Conjugacy class size of `gl2C1 x` is `1`. -/
theorem ncard_carrier_mk_gl2C1 {F : Type*} [Field F] (x : Fˣ) :
    (ConjClasses.mk (gl2C1 x)).carrier.ncard = 1 :=
  TauCeti.ncard_carrier_mk_scalar x

end ScalarClassSize

section ClassSumIdentity

variable {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Field K] [Fintype K] [DecidableEq K] [Algebra F K] [Algebra.IsQuadraticExtension F K]

/-- Double-counted class-function summation identity over `GL (Fin 2) F`:
`2 * ∑ g, f g` equals the weighted sum over `gl2C1 x`, `gl2C2 x`, ordered pairs `gl2C3 x y`
(`x ≠ y`), and non-base torus elements `gl2C4 z` (`z ∉ F`). -/
theorem two_mul_sum_gl2_of_isConj_invariant
    {ε : Fˣ} {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F))
    (f : GL (Fin 2) F → ℂ) (hf : ∀ g h : GL (Fin 2) F, IsConj g h → f g = f h) :
    2 * ∑ g : GL (Fin 2) F, f g =
      2 * ∑ x : Fˣ, f (gl2C1 x) +
      2 * ((Fintype.card F : ℂ) ^ 2 - 1) * ∑ x : Fˣ, f (gl2C2 x) +
      ((Fintype.card F : ℂ) ^ 2 + Fintype.card F) *
        ∑ p ∈ (Finset.univ : Finset (Fˣ × Fˣ)).filter (fun p ↦ p.1 ≠ p.2), f (gl2C3 p.1 p.2) +
      ((Fintype.card F : ℂ) ^ 2 - Fintype.card F) *
        ∑ z ∈ Finset.univ.filter (fun z : Kˣ ↦ ¬ (z : K) ^ Fintype.card F = (z : K)),
          f (gl2C4 r hr_sq hns z) := by
  classical
  have hrange_iff : ∀ z : Kˣ,
      (¬ (z : K) ^ Fintype.card F = (z : K)) ↔ (z : K) ∉ Set.range (algebraMap F K) := fun z ↦
    not_congr (TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (z : K))
  let cf : TauCeti.ClassFunction ℂ (GL (Fin 2) F) :=
    ⟨f, TauCeti.ClassFunction.mem_iff.mpr fun s t ↦
      (hf s (t * s * t⁻¹) (isConj_iff.mpr ⟨t, rfl⟩)).symm⟩
  have hsum_cc := TauCeti.ClassFunction.sum_eq_sum_conjClasses cf
  have hcf_mk : ∀ g : GL (Fin 2) F,
      TauCeti.ClassFunction.toConjClasses cf (ConjClasses.mk g) = f g :=
    fun g ↦ TauCeti.ClassFunction.toConjClasses_mk cf g
  let P3 := (Finset.univ : Finset (Fˣ × Fˣ)).filter (fun p ↦ p.1 ≠ p.2)
  let P4 := Finset.univ.filter (fun z : Kˣ ↦ ¬ (z : K) ^ Fintype.card F = (z : K))
  let S1 : Finset (ConjClasses (GL (Fin 2) F)) :=
    Finset.univ.image (fun x : Fˣ ↦ ConjClasses.mk (gl2C1 x))
  let S2 : Finset (ConjClasses (GL (Fin 2) F)) :=
    Finset.univ.image (fun x : Fˣ ↦ ConjClasses.mk (gl2C2 x))
  let S3 : Finset (ConjClasses (GL (Fin 2) F)) :=
    P3.image (fun p ↦ ConjClasses.mk (gl2C3 p.1 p.2))
  let S4 : Finset (ConjClasses (GL (Fin 2) F)) :=
    P4.image (fun z ↦ ConjClasses.mk (gl2C4 r hr_sq hns z))
  have huniv : (Finset.univ : Finset (ConjClasses (GL (Fin 2) F))) = S1 ∪ S2 ∪ S3 ∪ S4 := by
    ext C
    simp only [Finset.mem_univ, Finset.mem_union, true_iff, S1, S2, S3, S4, P3, P4,
      Finset.mem_image, Finset.mem_filter, true_and, hrange_iff]
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    rcases exists_isConj_gl2ClassRep hr_sq hns g with
        ⟨x, rfl⟩ | ⟨x, h⟩ | ⟨x, y, hxy, h⟩ | ⟨z, hz, h⟩
    · exact Or.inl (Or.inl (Or.inl ⟨x, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨x, (ConjClasses.mk_eq_mk_iff_isConj.mpr h).symm⟩))
    · exact Or.inl (Or.inr ⟨(x, y), hxy, (ConjClasses.mk_eq_mk_iff_isConj.mpr h).symm⟩)
    · exact Or.inr ⟨z, hz, (ConjClasses.mk_eq_mk_iff_isConj.mpr h).symm⟩
  have h12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun C hC1 hC2 ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC1
    obtain ⟨y, _, h⟩ := Finset.mem_image.mp hC2
    exact TauCeti.not_isConj_scalar_jordanGL_one x y (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  have h12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun C hC12 hC3 ↦ by
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hC3
    have hab' : a ≠ b := (Finset.mem_filter.mp hab).2
    rcases Finset.mem_union.mp hC12 with hC1 | hC2
    · obtain ⟨x, _, h⟩ := Finset.mem_image.mp hC1
      exact TauCeti.not_isConj_scalar_diagGL x hab' (ConjClasses.mk_eq_mk_iff_isConj.mp h)
    · obtain ⟨x, _, h⟩ := Finset.mem_image.mp hC2
      exact TauCeti.not_isConj_diagGL_jordanGL_one a b x
        (ConjClasses.mk_eq_mk_iff_isConj.mp h).symm
  have h123_4 : Disjoint (S1 ∪ S2 ∪ S3) S4 := Finset.disjoint_left.mpr fun C hC123 hC4 ↦ by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hC4
    have hz' : (z : K) ∉ Set.range (algebraMap F K) := (hrange_iff z).mp (Finset.mem_filter.mp hz).2
    have hconj_c4 := isConj_gl2C4_gl2NonSplitTorusHom hr_sq hns hz'
    rcases Finset.mem_union.mp hC123 with hC12 | hC3
    · rcases Finset.mem_union.mp hC12 with hC1 | hC2
      · obtain ⟨x, _, h⟩ := Finset.mem_image.mp hC1
        exact TauCeti.not_isConj_scalar_gl2NonSplitTorusHom x hz'
          ((ConjClasses.mk_eq_mk_iff_isConj.mp h).trans hconj_c4)
      · obtain ⟨x, _, h⟩ := Finset.mem_image.mp hC2
        exact TauCeti.not_isConj_jordanGL_one_gl2NonSplitTorusHom x z
          ((ConjClasses.mk_eq_mk_iff_isConj.mp h).trans hconj_c4)
    · obtain ⟨⟨a, b⟩, _, h⟩ := Finset.mem_image.mp hC3
      exact TauCeti.not_isConj_diagGL_gl2NonSplitTorusHom a b hz'
        ((ConjClasses.mk_eq_mk_iff_isConj.mp h).trans hconj_c4)
  have hsplit : (∑ C : ConjClasses (GL (Fin 2) F),
        (Nat.card C.carrier : ℂ) * TauCeti.ClassFunction.toConjClasses cf C) =
      (∑ C ∈ S1, (Nat.card C.carrier : ℂ) * TauCeti.ClassFunction.toConjClasses cf C) +
      (∑ C ∈ S2, (Nat.card C.carrier : ℂ) * TauCeti.ClassFunction.toConjClasses cf C) +
      (∑ C ∈ S3, (Nat.card C.carrier : ℂ) * TauCeti.ClassFunction.toConjClasses cf C) +
      (∑ C ∈ S4, (Nat.card C.carrier : ℂ) * TauCeti.ClassFunction.toConjClasses cf C) := by
    rw [huniv, Finset.sum_union h123_4, Finset.sum_union h12_3, Finset.sum_union h12]
  have hS1 : (∑ C ∈ S1, (Nat.card C.carrier : ℂ) * TauCeti.ClassFunction.toConjClasses cf C) =
      ∑ x : Fˣ, f (gl2C1 x) := by
    dsimp only [S1]
    rw [Finset.sum_image (fun x _ y _ h ↦ by
      have hc := ConjClasses.mk_eq_mk_iff_isConj.mp h
      rw [gl2C1_def, gl2C1_def] at hc
      exact (TauCeti.isConj_scalar_iff x y).mp hc)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hnc : (Nat.card (ConjClasses.mk (gl2C1 x)).carrier : ℂ) = 1 := by
      have hc := ncard_carrier_mk_gl2C1 x
      rw [← Nat.card_coe_set_eq] at hc
      exact_mod_cast hc
    rw [hnc, one_mul, hcf_mk]
  have hS2 : (∑ C ∈ S2, (Nat.card C.carrier : ℂ) * TauCeti.ClassFunction.toConjClasses cf C) =
      ((Fintype.card F : ℂ) ^ 2 - 1) * ∑ x : Fˣ, f (gl2C2 x) := by
    dsimp only [S2]
    rw [Finset.sum_image (fun x _ y _ h ↦ by
      have hc := ConjClasses.mk_eq_mk_iff_isConj.mp h
      rw [gl2C2_def, gl2C2_def] at hc
      exact (TauCeti.isConj_jordanGL_one_iff x y).mp hc), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hnc : (Nat.card (ConjClasses.mk (gl2C2 x)).carrier : ℂ) =
        (Fintype.card F : ℂ) ^ 2 - 1 := by
      have h1 : 1 ≤ Fintype.card F ^ 2 := Nat.one_le_pow 2 _ Fintype.card_pos
      have hc := ncard_carrier_mk_gl2C2 x
      rw [← Nat.card_coe_set_eq] at hc
      rw [hc, Nat.cast_sub h1]; push_cast; ring
    rw [hnc, hcf_mk]
  have hS3 : 2 * (∑ C ∈ S3, (Nat.card C.carrier : ℂ) * TauCeti.ClassFunction.toConjClasses cf C) =
      ((Fintype.card F : ℂ) ^ 2 + Fintype.card F) * ∑ p ∈ P3, f (gl2C3 p.1 p.2) := by
    have hfib : ∀ C ∈ S3, (P3.filter (fun p ↦ ConjClasses.mk (gl2C3 p.1 p.2) = C)).card = 2 := by
      intro C hC
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hC
      have hab' : a ≠ b := (Finset.mem_filter.mp hab).2
      have hset : P3.filter (fun p ↦ ConjClasses.mk (gl2C3 p.1 p.2) = ConjClasses.mk (gl2C3 a b)) =
          {(a, b), (b, a)} := by
        ext ⟨u, v⟩
        simp only [P3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, ConjClasses.mk_eq_mk_iff_isConj, gl2C3_def,
          TauCeti.isConj_diagGL_iff]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab', Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hab'.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair (fun h ↦ hab' (congrArg Prod.fst h))]
    have hfibsum := Finset.sum_fiberwise_of_maps_to (s := P3) (t := S3)
      (g := fun p ↦ ConjClasses.mk (gl2C3 p.1 p.2))
      (fun p hp ↦ Finset.mem_image_of_mem _ hp) (fun p ↦ f (gl2C3 p.1 p.2))
    have hS3_lhs : ∑ C ∈ S3, (Nat.card C.carrier : ℂ) * TauCeti.ClassFunction.toConjClasses cf C =
        ((Fintype.card F : ℂ) ^ 2 + Fintype.card F) *
          ∑ C ∈ S3, TauCeti.ClassFunction.toConjClasses cf C := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hC
      have hc := ncard_carrier_mk_gl2C3 (Finset.mem_filter.mp hab).2
      rw [← Nat.card_coe_set_eq] at hc
      have hnc : (Nat.card (ConjClasses.mk (gl2C3 a b)).carrier : ℂ) =
          (Fintype.card F : ℂ) ^ 2 + Fintype.card F := by exact_mod_cast hc
      rw [hnc]
    have hS3_rhs : 2 * ∑ C ∈ S3, TauCeti.ClassFunction.toConjClasses cf C =
        ∑ p ∈ P3, f (gl2C3 p.1 p.2) := by
      rw [← hfibsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      obtain ⟨⟨a, b⟩, _, rfl⟩ := Finset.mem_image.mp hC
      have hconst : ∀ p ∈ P3.filter (fun p ↦ ConjClasses.mk (gl2C3 p.1 p.2) =
          ConjClasses.mk (gl2C3 a b)),
          f (gl2C3 p.1 p.2) = TauCeti.ClassFunction.toConjClasses cf (ConjClasses.mk (gl2C3 a b)) :=
        fun p hp ↦ by
          rw [hcf_mk]
          exact hf _ _ (ConjClasses.mk_eq_mk_iff_isConj.mp (Finset.mem_filter.mp hp).2)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib _ hC, nsmul_eq_mul, Nat.cast_ofNat]
    rw [hS3_lhs, mul_left_comm, hS3_rhs]
  have hS4 : 2 * (∑ C ∈ S4, (Nat.card C.carrier : ℂ) * TauCeti.ClassFunction.toConjClasses cf C) =
      ((Fintype.card F : ℂ) ^ 2 - Fintype.card F) * ∑ z ∈ P4, f (gl2C4 r hr_sq hns z) := by
    have hfib : ∀ C ∈ S4,
        (P4.filter (fun z ↦ ConjClasses.mk (gl2C4 r hr_sq hns z) = C)).card = 2 := by
      intro C hC
      obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hC
      have hz₀' : (z₀ : K) ∉ Set.range (algebraMap F K) :=
        (hrange_iff z₀).mp (Finset.mem_filter.mp hz₀).2
      have hzq : ((z₀ ^ Fintype.card F : Kˣ) : K) ∉ Set.range (algebraMap F K) := by
        rw [Units.val_pow_eq_pow_val, ← Nat.card_eq_fintype_card]
        exact TauCeti.FiniteField.pow_natCard_notMem_range_algebraMap hz₀'
      have hne_z : z₀ ≠ z₀ ^ Fintype.card F := fun heq ↦
        (Finset.mem_filter.mp hz₀).2 (Units.val_pow_eq_pow_val z₀ _ ▸ congrArg Units.val heq.symm)
      have hset : P4.filter (fun z ↦ ConjClasses.mk (gl2C4 r hr_sq hns z) =
          ConjClasses.mk (gl2C4 r hr_sq hns z₀)) = {z₀, z₀ ^ Fintype.card F} := by
        ext z
        simp only [P4, Finset.mem_filter, Finset.mem_univ, true_and, hrange_iff,
          Finset.mem_insert, Finset.mem_singleton, ConjClasses.mk_eq_mk_iff_isConj]
        constructor
        · intro ⟨_, h⟩
          exact (isConj_gl2C4_iff hr_sq hns hz₀').mp h.symm
        · rintro (rfl | rfl)
          · exact ⟨hz₀', IsConj.refl _⟩
          · exact ⟨hzq, ((isConj_gl2C4_iff hr_sq hns hz₀').mpr (Or.inr rfl)).symm⟩
      rw [hset, Finset.card_pair hne_z]
    have hfibsum := Finset.sum_fiberwise_of_maps_to (s := P4) (t := S4)
      (g := fun z ↦ ConjClasses.mk (gl2C4 r hr_sq hns z))
      (fun z hz ↦ Finset.mem_image_of_mem _ hz) (fun z ↦ f (gl2C4 r hr_sq hns z))
    have hS4_lhs : ∑ C ∈ S4, (Nat.card C.carrier : ℂ) * TauCeti.ClassFunction.toConjClasses cf C =
        ((Fintype.card F : ℂ) ^ 2 - Fintype.card F) *
          ∑ C ∈ S4, TauCeti.ClassFunction.toConjClasses cf C := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hC
      have hz₀' : (z₀ : K) ∉ Set.range (algebraMap F K) :=
        (hrange_iff z₀).mp (Finset.mem_filter.mp hz₀).2
      have hle : Fintype.card F ≤ Fintype.card F ^ 2 := Nat.le_self_pow two_ne_zero _
      have hc := ncard_carrier_mk_gl2C4 hr_sq hns hz₀'
      rw [← Nat.card_coe_set_eq] at hc
      have hnc : (Nat.card (ConjClasses.mk (gl2C4 r hr_sq hns z₀)).carrier : ℂ) =
          (Fintype.card F : ℂ) ^ 2 - Fintype.card F := by
        rw [hc, Nat.cast_sub hle]; push_cast; ring
      rw [hnc]
    have hS4_rhs : 2 * ∑ C ∈ S4, TauCeti.ClassFunction.toConjClasses cf C =
        ∑ z ∈ P4, f (gl2C4 r hr_sq hns z) := by
      rw [← hfibsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      obtain ⟨z₀, _, rfl⟩ := Finset.mem_image.mp hC
      have hconst : ∀ z ∈ P4.filter (fun z ↦ ConjClasses.mk (gl2C4 r hr_sq hns z) =
          ConjClasses.mk (gl2C4 r hr_sq hns z₀)),
          f (gl2C4 r hr_sq hns z) =
            TauCeti.ClassFunction.toConjClasses cf (ConjClasses.mk (gl2C4 r hr_sq hns z₀)) :=
        fun z hz ↦ by
          rw [hcf_mk]
          exact hf _ _ (ConjClasses.mk_eq_mk_iff_isConj.mp (Finset.mem_filter.mp hz).2)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, hfib _ hC, nsmul_eq_mul, Nat.cast_ofNat]
    rw [hS4_lhs, mul_left_comm, hS4_rhs]
  change 2 * ∑ g : GL (Fin 2) F, cf.1 g = _
  rw [hsum_cc, hsplit, mul_add, mul_add, mul_add, hS1, hS2, hS3, hS4]
  ring

end ClassSumIdentity

end Papers.arxiv_2610_38472
