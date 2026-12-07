module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fried, "Conjugation invariants
   determine the metacommutation permutation only up to relabelling", arXiv:2608.01610 (v2),
   https://arxiv.org/abs/2608.01610v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.Frame
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Papers.arxiv_2608_01610.HurwitzMeta

import Mathlib.Data.Matrix.Mul
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FieldSimp
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut

/-!
# Matrix Model for Metacommutation on Hurwitz Prime Classes

This module develops the matrix model identifying Conway–Smith metacommutation and unit
conjugation on `LeftAssocClass p` with the right action of `PGL(2, ZMod p)` on the projective
line `ℙ (ZMod p) (Fin 2 → ZMod p)` for an odd prime `p`, under standard Lean axioms.

## Main declarations

* `Frame`, `Frame.toQuatAlgEquiv`, `instNonemptyFrame`: splitting frames
  `HurwitzMod p ≃ₐ[ZMod p] M₂(ZMod p)`, their associated quaternion-algebra splittings, and
  nonemptiness for odd primes `p`.
* `frameEval`, `det_frameEval`, `trace_frameEval`, `frameEval_star`, `frameGL`, `framePGL`,
  `frameUnitGL`, `frameUnitPGL`, `framePGL_star`: determinant, trace, and adjugate preservation via
  Skolem–Noether and induced homomorphisms into `GL(2, ZMod p)` and `PGL(2, ZMod p)`.
* `pglTransposeMulEquiv`, `rightActPGL`, `rightActGL`, `rightActPGL_injective`: the canonical
  transpose anti-automorphism of `PGL(2, ZMod p)` and faithful right action on `ℙ¹(ZMod p)`
  inherited from `Projectivization.instFaithfulSMulMatrixProjGenLinGroup`.
* `rowLineEquiv`, `rowLineEquiv_piQPerm`, `rowLineEquiv_rhoPerm`, `piQPerm_star`: the row-space
  bijection `LeftAssocClass p ≃ ℙ¹(ZMod p)` and Lemma 3.

## Source correspondence

* `metacommutation_note.tex` (`arXiv:2608.01610v2`):
  * Section 2: splitting frames `Frame p`, right action `rightActPGL`, and
    row-space bijection `rowLineEquiv`.
  * Lemma 3: `rowLineEquiv_piQPerm`, `rowLineEquiv_rhoPerm`, and
    `piQPerm_star`.

## Formalization Notes

None.
-/

public section

open scoped Quaternion MatrixGroups LinearAlgebra.Projectivization Papers.arxiv_2608_01610
open HurwitzQuaternion

namespace Papers.arxiv_2608_01610

/-! ### Part 1: Splitting Frames `Frame p`, Determinant, Trace, and Adjugate -/

/-- A frame at prime `p`: a `ZMod p`-algebra isomorphism `HurwitzMod p ≃ₐ[ZMod p] M₂(ZMod p)`. -/
abbrev Frame (p : ℕ) : Type := HurwitzMod p ≃ₐ[ZMod p] Matrix (Fin 2) (Fin 2) (ZMod p)

/-- The `ZMod p`-algebra isomorphism `ℍ[ZMod p] ≃ₐ[ZMod p] M₂(ZMod p)` induced by a frame `φ`
for an odd prime `p`. -/
@[expose] def Frame.toQuatAlgEquiv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p) :
    ℍ[ZMod p] ≃ₐ[ZMod p] Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (modPQuotientAlgEquiv hp2).symm.trans φ

private def refFrame {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {s t : ZMod p}
    (hst : s ^ 2 + t ^ 2 = -1) : ℍ[ZMod p] ≃ₐ[ZMod p] Matrix (Fin 2) (Fin 2) (ZMod p) where
  toFun q :=
    !![q.re + s * q.imI + t * q.imJ, t * q.imI - s * q.imJ + q.imK;
       t * q.imI - s * q.imJ - q.imK, q.re - s * q.imI - t * q.imJ]
  invFun M :=
    let u := (M 0 0 - M 1 1) / 2; let v := (M 0 1 + M 1 0) / 2
    ⟨(M 0 0 + M 1 1) / 2, -(s * u + t * v), -(t * u - s * v), (M 0 1 - M 1 0) / 2⟩
  left_inv q := by
    have h2 := zmod_two_ne_zero hp2
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> dsimp <;> field_simp
    · ring
    · linear_combination -2 * q.imI * hst
    · linear_combination -2 * q.imJ * hst
    · ring
  right_inv M := by
    have h2 := zmod_two_ne_zero hp2; ext i j; fin_cases i <;> fin_cases j <;> dsimp <;> field_simp
    · linear_combination -(M 0 0 - M 1 1) * hst
    · linear_combination -(M 0 1 + M 1 0) * hst
    · linear_combination -(M 0 1 + M 1 0) * hst
    · linear_combination (M 0 0 - M 1 1) * hst
  map_mul' x y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -(x.imI * y.imI + x.imJ * y.imJ) * hst
    · linear_combination (x.imI * y.imJ - x.imJ * y.imI) * hst
    · linear_combination -(x.imI * y.imJ - x.imJ * y.imI) * hst
    · linear_combination -(x.imI * y.imI + x.imJ * y.imJ) * hst
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  commutes' r := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_eq_diagonal]

private lemma det_refFrame {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {s t : ZMod p}
    (hst : s ^ 2 + t ^ 2 = -1) (q : ℍ[ZMod p]) :
    (refFrame hp2 hst q).det = Quaternion.normSq q := by
  simp only [refFrame, AlgEquiv.coe_mk, Equiv.coe_fn_mk, Matrix.det_fin_two_of,
    Quaternion.normSq_def']; linear_combination -(q.imI ^ 2 + q.imJ ^ 2) * hst

private lemma trace_refFrame {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {s t : ZMod p}
    (hst : s ^ 2 + t ^ 2 = -1) (q : ℍ[ZMod p]) : (refFrame hp2 hst q).trace = 2 * q.re := by
  simp only [refFrame, AlgEquiv.coe_mk, Equiv.coe_fn_mk, Matrix.trace_fin_two_of]; ring

/-- Splitting frames `Frame p` exist for every odd prime `p`. -/
theorem instNonemptyFrame {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : Nonempty (Frame p) := by
  obtain ⟨_, _, hst⟩ := ZMod.sq_add_sq p (-1)
  exact ⟨(modPQuotientAlgEquiv hp2).trans (refFrame hp2 hst)⟩

/-- Evaluation of a Hurwitz quaternion in `M₂(ZMod p)` via a frame `φ`. -/
@[expose] def frameEval {p : ℕ} (φ : Frame p) (x : HurwitzQuaternion) :
    Matrix (Fin 2) (Fin 2) (ZMod p) :=
  φ (Ideal.Quotient.mk _ x)

/-- Defining formula for `frameEval`. -/
theorem frameEval_def {p : ℕ} (φ : Frame p) (x : HurwitzQuaternion) :
    frameEval φ x = φ (Ideal.Quotient.mk _ x) := rfl

/-- Compatibility between `frameEval` and `Frame.toQuatAlgEquiv`. -/
theorem frameEval_eq_toQuatAlgEquiv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (x : HurwitzQuaternion) : frameEval φ x = φ.toQuatAlgEquiv hp2 (modPHom hp2 x) := by
  rw [frameEval, Frame.toQuatAlgEquiv, AlgEquiv.trans_apply, ← modPQuotientAlgEquiv_mk hp2 x,
    AlgEquiv.symm_apply_apply]

/-- `frameEval` sends `1` to `1`. -/
@[simp] theorem frameEval_one {p : ℕ} (φ : Frame p) : frameEval φ 1 = 1 := by simp [frameEval]
/-- `frameEval` sends `0` to `0`. -/
@[simp] theorem frameEval_zero {p : ℕ} (φ : Frame p) : frameEval φ 0 = 0 := by simp [frameEval]
/-- `frameEval` preserves addition. -/
@[simp] theorem frameEval_add {p : ℕ} (φ : Frame p) (x y : HurwitzQuaternion) :
    frameEval φ (x + y) = frameEval φ x + frameEval φ y := by simp [frameEval]
/-- `frameEval` preserves multiplication. -/
@[simp] theorem frameEval_mul {p : ℕ} (φ : Frame p) (x y : HurwitzQuaternion) :
    frameEval φ (x * y) = frameEval φ x * frameEval φ y := by simp [frameEval]
/-- `frameEval` preserves subtraction. -/
@[simp] theorem frameEval_sub {p : ℕ} (φ : Frame p) (x y : HurwitzQuaternion) :
    frameEval φ (x - y) = frameEval φ x - frameEval φ y := by simp [frameEval]
/-- `frameEval` preserves negation. -/
@[simp] theorem frameEval_neg {p : ℕ} (φ : Frame p) (x : HurwitzQuaternion) :
    frameEval φ (-x) = -frameEval φ x := by simp [frameEval]
/-- `frameEval` preserves integer casts. -/
@[simp] theorem frameEval_intCast {p : ℕ} (φ : Frame p) (n : ℤ) :
    frameEval φ (n : HurwitzQuaternion) = (n : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  rw [frameEval, map_intCast, map_intCast]

/-- In any frame `φ`, `(frameEval φ x).det = (x.normSq : ZMod p)`. -/
theorem det_frameEval {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (x : HurwitzQuaternion) : (frameEval φ x).det = (x.normSq : ZMod p) := by
  obtain ⟨_, _, hst⟩ := ZMod.sq_add_sq p (-1)
  obtain ⟨g, hg⟩ := AlgEquiv.exists_forall_eq_mul_mul_inv (refFrame hp2 hst) (φ.toQuatAlgEquiv hp2)
  rw [frameEval_eq_toQuatAlgEquiv hp2 φ x, hg, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul, g.mul_inv, Matrix.det_one, one_mul, det_refFrame hp2 hst, normSq_modPHom]

/-- In any frame `φ`, `(frameEval φ x).trace = (tr x : ZMod p)`. -/
theorem trace_frameEval {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (x : HurwitzQuaternion) : (frameEval φ x).trace = (tr x : ZMod p) := by
  obtain ⟨_, _, hst⟩ := ZMod.sq_add_sq p (-1)
  obtain ⟨g, hg⟩ := AlgEquiv.exists_forall_eq_mul_mul_inv (refFrame hp2 hst) (φ.toQuatAlgEquiv hp2)
  have h2 := zmod_two_ne_zero hp2
  rw [frameEval_eq_toQuatAlgEquiv hp2 φ x, hg, Matrix.trace_mul_cycle, g.inv_mul, Matrix.one_mul,
    trace_refFrame hp2 hst, modPHom_apply, tr_def]
  push_cast; field_simp

private lemma adjugate_fin_two_eq_trace_smul_sub {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) :
    M.adjugate = M.trace • (1 : Matrix (Fin 2) (Fin 2) R) - M := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two]

/-- In any frame `φ`, `frameEval φ (star x) = (frameEval φ x).adjugate`. -/
theorem frameEval_star {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (x : HurwitzQuaternion) : frameEval φ (star x) = (frameEval φ x).adjugate := by
  have hstar : star x = (tr x : HurwitzQuaternion) - x := eq_sub_iff_add_eq'.mpr (add_star_self x)
  rw [hstar, frameEval_sub, frameEval_intCast, adjugate_fin_two_eq_trace_smul_sub,
    trace_frameEval hp2 φ x]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.intCast_apply]

/-- Image of `Q` in `GL(2, ZMod p)` when `¬ ((p : ℤ) ∣ Q.normSq)`. -/
@[expose] def frameGL {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p) (Q : HurwitzQuaternion)
    (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) : GL (Fin 2) (ZMod p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (frameEval φ Q)
    (by rw [det_frameEval hp2 φ Q, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hQ)

/-- Underlying matrix of `frameGL hp2 φ Q hQ` is `frameEval φ Q`. -/
@[simp] theorem coe_frameGL {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (Q : HurwitzQuaternion) (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) :
    (frameGL hp2 φ Q hQ : Matrix (Fin 2) (Fin 2) (ZMod p)) = frameEval φ Q := rfl

/-- Image of `Q` in `PGL(2, ZMod p)` when `¬ ((p : ℤ) ∣ Q.normSq)`. -/
@[expose] def framePGL {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p) (Q : HurwitzQuaternion)
    (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) : PGL(2, ZMod p) :=
  Matrix.ProjGenLinGroup.mk (frameGL hp2 φ Q hQ)

/-- Group homomorphism `HurwitzQuaternionˣ →* GL(2, ZMod p)` induced by a frame `φ`. -/
@[expose] def frameUnitGL {p : ℕ} (φ : Frame p) :
    HurwitzQuaternionˣ →* GL (Fin 2) (ZMod p) :=
  Units.map ((φ : HurwitzMod p →* Matrix (Fin 2) (Fin 2) (ZMod p)).comp
    (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : HurwitzQuaternion)}) :
      HurwitzQuaternion →+* HurwitzMod p).toMonoidHom)

/-- Underlying matrix of `frameUnitGL φ u` is `frameEval φ u`. -/
@[simp] theorem coe_frameUnitGL {p : ℕ} (φ : Frame p) (u : HurwitzQuaternionˣ) :
    (frameUnitGL φ u : Matrix (Fin 2) (Fin 2) (ZMod p)) = frameEval φ u := rfl

/-- Group homomorphism `HurwitzQuaternionˣ →* PGL(2, ZMod p)` induced by a frame `φ`. -/
@[expose] def frameUnitPGL {p : ℕ} (φ : Frame p) : HurwitzQuaternionˣ →* PGL(2, ZMod p) :=
  Matrix.ProjGenLinGroup.mk.comp (frameUnitGL φ)

/-- Application formula for `frameUnitPGL`. -/
@[simp] theorem frameUnitPGL_apply {p : ℕ} (φ : Frame p) (u : HurwitzQuaternionˣ) :
    frameUnitPGL φ u = Matrix.ProjGenLinGroup.mk (frameUnitGL φ u) := rfl

/-- Projective image of `star Q` is the inverse of `framePGL hp2 φ Q hQ`. -/
theorem framePGL_star {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    {Q : HurwitzQuaternion} (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) :
    framePGL hp2 φ (star Q) (by simpa [normSq_star] using hQ) = (framePGL hp2 φ Q hQ)⁻¹ := by
  have hQ_zmod : (Q.normSq : ZMod p) ≠ 0 := by rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hQ
  have hprod : frameGL hp2 φ Q hQ * frameGL hp2 φ (star Q) (by simpa [normSq_star] using hQ) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (Q.normSq : ZMod p) hQ_zmod) := by
    ext i j; rw [Matrix.GeneralLinearGroup.coe_mul, coe_frameGL, coe_frameGL, ← frameEval_mul,
      mul_star_self, frameEval_intCast, Matrix.GeneralLinearGroup.coe_scalar]; simp
  have hmk := congrArg Matrix.ProjGenLinGroup.mk hprod
  rw [map_mul, Matrix.ProjGenLinGroup.mk_scalar] at hmk; exact eq_inv_of_mul_eq_one_right hmk

/-! ### Part 2: Canonical Transpose Descent and Faithful Right Action on `ℙ¹(ZMod p)` -/

private def glTransposeOpp (p : ℕ) : GL (Fin 2) (ZMod p) →* (PGL(2, ZMod p))ᵐᵒᵖ where
  toFun X := MulOpposite.op (Matrix.ProjGenLinGroup.mk
    (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2) X).unop)
  map_one' := by simp
  map_mul' X Y := by simp [← MulOpposite.op_mul]

private lemma glTransposeOpp_scalar (p : ℕ) :
    (glTransposeOpp p).comp (Matrix.GeneralLinearGroup.scalar (Fin 2)) = 1 := by
  ext c; simp only [MonoidHom.comp_apply, MonoidHom.one_apply, glTransposeOpp, MonoidHom.coe_mk,
    OneHom.coe_mk]
  have hsc : (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2)
      (Matrix.GeneralLinearGroup.scalar (Fin 2) c)).unop =
      Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv,
      Matrix.GeneralLinearGroup.coe_scalar]
    ext i j
    simp [Matrix.scalar_apply, Matrix.diagonal_apply, eq_comm]
  rw [hsc, Matrix.ProjGenLinGroup.mk_scalar, MulOpposite.op_one]

private def pglTransposeHom (p : ℕ) : PGL(2, ZMod p) →* (PGL(2, ZMod p))ᵐᵒᵖ :=
  Matrix.ProjGenLinGroup.lift (glTransposeOpp p) (glTransposeOpp_scalar p)

private lemma pglTransposeHom_comp (p : ℕ) (g : PGL(2, ZMod p)) :
    pglTransposeHom p (pglTransposeHom p g).unop = MulOpposite.op g := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk X =>
  simp only [pglTransposeHom, Matrix.ProjGenLinGroup.lift_mk, glTransposeOpp, MonoidHom.coe_mk,
    OneHom.coe_mk, MulOpposite.unop_op]
  congr 1

/-- Canonical transpose anti-automorphism `PGL(2, ZMod p) ≃* (PGL(2, ZMod p))ᵐᵒᵖ`. -/
def pglTransposeMulEquiv (p : ℕ) : PGL(2, ZMod p) ≃* (PGL(2, ZMod p))ᵐᵒᵖ where
  toFun := pglTransposeHom p
  invFun x := (pglTransposeHom p x.unop).unop
  left_inv g := congrArg MulOpposite.unop (pglTransposeHom_comp p g)
  right_inv x := by
    induction x using MulOpposite.rec' with | h g =>
    exact congrArg MulOpposite.op (congrArg MulOpposite.unop (pglTransposeHom_comp p g))
  map_mul' := (pglTransposeHom p).map_mul

/-- Evaluation of `pglTransposeMulEquiv` on `Matrix.ProjGenLinGroup.mk X`. -/
@[simp] theorem pglTransposeMulEquiv_mk (p : ℕ) (X : GL (Fin 2) (ZMod p)) :
    (pglTransposeMulEquiv p (Matrix.ProjGenLinGroup.mk X)).unop =
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2) X).unop := by
  change (pglTransposeHom p (Matrix.ProjGenLinGroup.mk X)).unop = _
  rw [pglTransposeHom, Matrix.ProjGenLinGroup.lift_mk]
  rfl

/-- Right multiplication permutation on `ℙ¹(ZMod p)` induced by `g : PGL(2, ZMod p)`. -/
def rightActPGL {p : ℕ} [Fact p.Prime] (g : PGL(2, ZMod p)) :
    Equiv.Perm (ℙ (ZMod p) (Fin 2 → ZMod p)) :=
  MulAction.toPerm (pglTransposeMulEquiv p g).unop

/-- Right multiplication permutation on `ℙ¹(ZMod p)` induced by `X : GL(2, ZMod p)`. -/
def rightActGL {p : ℕ} [Fact p.Prime] (X : GL (Fin 2) (ZMod p)) :
    Equiv.Perm (ℙ (ZMod p) (Fin 2 → ZMod p)) :=
  rightActPGL (Matrix.ProjGenLinGroup.mk X)

/-- `rightActPGL (Matrix.ProjGenLinGroup.mk X)` equals `rightActGL X`. -/
@[simp] theorem rightActPGL_mk {p : ℕ} [Fact p.Prime] (X : GL (Fin 2) (ZMod p)) :
    rightActPGL (Matrix.ProjGenLinGroup.mk X) = rightActGL X := by
  rfl

/-- Action of `rightActGL X` on `Projectivization.mk (ZMod p) v hv`. -/
@[simp] theorem rightActGL_mk {p : ℕ} [Fact p.Prime] (X : GL (Fin 2) (ZMod p))
    {v : Fin 2 → ZMod p} (hv : v ≠ 0) :
    rightActGL X (Projectivization.mk (ZMod p) v hv) =
      Projectivization.mk (ZMod p) (Matrix.vecMul v X.1)
        (map_zero (Matrix.vecMulLinear X.1) ▸
          (Matrix.vecMul_injective_of_isUnit X.isUnit).ne hv) := by
  have hsmul : (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2) X).unop • v =
      Matrix.vecMul v X.1 := by
    change Matrix.mulVec ((Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2) X).unop :
      Matrix (Fin 2) (Fin 2) (ZMod p)) v = Matrix.vecMul v X.1
    rw [Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv, Matrix.mulVec_transpose]
  simp only [rightActGL, rightActPGL, MulAction.toPerm_apply, pglTransposeMulEquiv_mk,
    Projectivization.PGL.mk_smul_mk]
  rw [Projectivization.mk_eq_mk_iff]
  exact ⟨1, by simpa [one_smul] using hsmul.symm⟩

/-- `rightActPGL 1 = 1`. -/
@[simp] theorem rightActPGL_one {p : ℕ} [Fact p.Prime] :
    rightActPGL (1 : PGL(2, ZMod p)) = 1 := by
  ext ℓ
  simp [rightActPGL]

/-- Right multiplication anti-homomorphism property
`rightActPGL (g₁ * g₂) = rightActPGL g₂ * rightActPGL g₁`. -/
theorem rightActPGL_mul {p : ℕ} [Fact p.Prime] (g₁ g₂ : PGL(2, ZMod p)) :
    rightActPGL (g₁ * g₂) = rightActPGL g₂ * rightActPGL g₁ := by
  ext ℓ
  simp [rightActPGL, MulOpposite.unop_mul, mul_smul]

/-- `rightActPGL g⁻¹ = (rightActPGL g)⁻¹`. -/
theorem rightActPGL_inv {p : ℕ} [Fact p.Prime] (g : PGL(2, ZMod p)) :
    rightActPGL g⁻¹ = (rightActPGL g)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← rightActPGL_mul, mul_inv_cancel, rightActPGL_one]

/-- Faithfulness of the right `PGL(2, ZMod p)`-action on `ℙ¹(ZMod p)`, via
`Projectivization.instFaithfulSMulMatrixProjGenLinGroup`. -/
theorem rightActPGL_injective {p : ℕ} [Fact p.Prime] :
    Function.Injective (rightActPGL (p := p)) := by
  intro g₁ g₂ h
  apply (pglTransposeMulEquiv p).injective
  apply MulOpposite.unop_injective
  apply eq_of_smul_eq_smul (α := ℙ (ZMod p) (Fin 2 → ZMod p))
  intro ℓ
  exact DFunLike.congr_fun h ℓ

/-- `rightActPGL g = 1` if and only if `g = 1`. -/
@[simp] theorem rightActPGL_eq_one_iff {p : ℕ} [Fact p.Prime] {g : PGL(2, ZMod p)} :
    rightActPGL g = 1 ↔ g = 1 :=
  ⟨fun h ↦ rightActPGL_injective (h.trans rightActPGL_one.symm), fun h ↦ h ▸ rightActPGL_one⟩

/-! ### Part 3: Row-Space Bijection and Matrix Model Lemma (Lemma 3) -/

private lemma vecMul_single_one {R : Type*} [CommRing R]
    (M : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    Matrix.vecMul (Pi.single i 1) M j = M i j := by
  fin_cases i <;> fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private lemma finrank_range_vecMulLinear_eq_one {p : ℕ} [Fact p.Prime]
    {B : Matrix (Fin 2) (Fin 2) (ZMod p)} (hB : B ≠ 0) (hdet : B.det = 0) :
    Module.finrank (ZMod p) (LinearMap.range (Matrix.vecMulLinear B)) = 1 := by
  have hpos_of_ne : ∀ M : Matrix (Fin 2) (Fin 2) (ZMod p), M ≠ 0 →
      0 < Module.finrank (ZMod p) (LinearMap.range (Matrix.vecMulLinear M)) := by
    intro M hM; by_contra hle
    have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos hle)
    apply hM; ext i j
    have hrow : Matrix.vecMul (Pi.single i 1) M ∈
        LinearMap.range (Matrix.vecMulLinear M) := ⟨Pi.single i 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hrow; simpa [vecMul_single_one] using congrFun hrow j
  have hpos := hpos_of_ne B hB
  have hmul_adj : B * B.adjugate = 0 := by rw [Matrix.mul_adjugate, hdet, zero_smul]
  have hle_ker : LinearMap.range (Matrix.vecMulLinear B) ≤
      LinearMap.ker (Matrix.vecMulLinear B.adjugate) := fun v ⟨w, hw⟩ ↦ by
    subst hw; rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
      Matrix.vecMul_vecMul, hmul_adj, Matrix.vecMul_zero]
  have hadj_ne : B.adjugate ≠ 0 := by
    intro h0; apply hB; ext i j; fin_cases i <;> fin_cases j
    · simpa [Matrix.adjugate_fin_two] using congrFun (congrFun h0 1) 1
    · simpa [Matrix.adjugate_fin_two] using neg_eq_zero.mp
        (by simpa [Matrix.adjugate_fin_two] using congrFun (congrFun h0 0) 1)
    · simpa [Matrix.adjugate_fin_two] using neg_eq_zero.mp
        (by simpa [Matrix.adjugate_fin_two] using congrFun (congrFun h0 1) 0)
    · simpa [Matrix.adjugate_fin_two] using congrFun (congrFun h0 0) 0
  have hker_pos := hpos_of_ne B.adjugate hadj_ne
  have hadd := (Matrix.vecMulLinear B.adjugate).finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at hadd; have hfin_le := Submodule.finrank_mono hle_ker; omega

private lemma coordDvd_of_frameEval_eq_zero {p : ℕ} (φ : Frame p) {x : HurwitzQuaternion}
    (hx : frameEval φ x = 0) : CoordDvd (p : ℤ) x := by
  have hmem : x - 0 ∈ Ideal.span {((p : ℤ) : HurwitzQuaternion)} := by
    rw [sub_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp (φ.injective (hx.trans (map_zero φ).symm))
  rw [← modPEq_iff_sub_mem_idealSpan, modPEq_def, sub_zero] at hmem
  exact hmem

private lemma frameEval_prime_ne_zero {p : ℕ} [Fact p.Prime] (φ : Frame p)
    {P : HurwitzQuaternion} (hP : P.normSq = (p : ℤ)) : frameEval φ P ≠ 0 := by
  intro h0
  obtain ⟨q, hq⟩ := coordDvd_iff_exists_mul.mp (coordDvd_of_frameEval_eq_zero φ h0)
  have hn := congrArg normSq hq; rw [hP, normSq_mul, normSq_intCast] at hn
  have hp_ge2 := (Fact.out : p.Prime).two_le; have hq_nn := normSq_nonneg q
  by_cases hq0 : q.normSq = 0
  · rw [hq0, mul_zero] at hn; omega
  · have hq1 : 1 ≤ q.normSq := by omega
    nlinarith

private lemma rowSpace_finrank_eq_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    {P : HurwitzQuaternion} (hP : P.normSq = (p : ℤ)) :
    Module.finrank (ZMod p) (LinearMap.range (Matrix.vecMulLinear (frameEval φ P))) = 1 :=
  finrank_range_vecMulLinear_eq_one (frameEval_prime_ne_zero φ hP)
    (by rw [det_frameEval hp2, hP]; simp)

private lemma rowSpace_eq_of_leftAssoc {p : ℕ} (φ : Frame p)
    {P₁ P₂ : HurwitzQuaternion} (h : LeftAssoc P₁ P₂) :
    LinearMap.range (Matrix.vecMulLinear (frameEval φ P₁)) =
      LinearMap.range (Matrix.vecMulLinear (frameEval φ P₂)) := by
  obtain ⟨u, rfl⟩ := h; ext v
  simp only [LinearMap.mem_range, Matrix.vecMulLinear_apply, frameEval_mul]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨Matrix.vecMul w (frameEval φ u), by rwa [Matrix.vecMul_vecMul]⟩,
    fun ⟨w, hw⟩ ↦ ⟨Matrix.vecMul w (frameEval φ (↑u⁻¹ : HurwitzQuaternion)), by
      rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← frameEval_mul, Units.inv_mul, frameEval_one,
        Matrix.one_mul, hw]⟩⟩

private noncomputable def rowLineMap {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p) :
    LeftAssocClass p → ℙ (ZMod p) (Fin 2 → ZMod p) :=
  Quotient.lift
    (fun P : HurwitzPrime p ↦
      Projectivization.mk'' (LinearMap.range (Matrix.vecMulLinear (frameEval φ P.1)))
        (rowSpace_finrank_eq_one hp2 φ (mem_normShell_iff.mp P.2)))
    (fun _ _ h ↦ by
      apply Projectivization.submodule_injective
      rw [Projectivization.submodule_mk'', Projectivization.submodule_mk'']
      exact rowSpace_eq_of_leftAssoc φ h)

/-- Membership in the row space of `frameEval φ P` is equivalent to right-annihilation by
`frameEval φ (star P)`. -/
theorem mem_range_vecMulLinear_frameEval_iff_vecMul_star_eq_zero
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p) {P : HurwitzQuaternion}
    (hP : P.normSq = (p : ℤ)) (v : Fin 2 → ZMod p) :
    v ∈ LinearMap.range (Matrix.vecMulLinear (frameEval φ P)) ↔
      Matrix.vecMul v (frameEval φ (star P)) = 0 := by
  let R := LinearMap.range (Matrix.vecMulLinear (frameEval φ P))
  let K := LinearMap.ker (Matrix.vecMulLinear (frameEval φ (star P)))
  have hmul_star : frameEval φ P * frameEval φ (star P) = 0 := by
    have hmk0 : (Ideal.Quotient.mk (Ideal.span {((p : ℤ) : HurwitzQuaternion)})
        ((p : ℤ) : HurwitzQuaternion) : HurwitzMod p) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [← frameEval_mul, mul_star_self, hP, frameEval, hmk0, map_zero]
  have hle : R ≤ K := fun w ⟨u, hu⟩ ↦ by
    subst hu; rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply,
      Matrix.vecMul_vecMul, hmul_star, Matrix.vecMul_zero]
  have hstar_ne : frameEval φ (star P) ≠ 0 :=
    frameEval_prime_ne_zero φ (by simpa [normSq_star] using hP)
  have hrange_pos : 0 < Module.finrank (ZMod p)
      (LinearMap.range (Matrix.vecMulLinear (frameEval φ (star P)))) := by
    by_contra hle0; have hbot := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_not_pos hle0)
    apply hstar_ne; ext i j
    have hrow : Matrix.vecMul (Pi.single i 1) (frameEval φ (star P)) ∈
        LinearMap.range (Matrix.vecMulLinear (frameEval φ (star P))) := ⟨Pi.single i 1, rfl⟩
    rw [hbot, Submodule.mem_bot] at hrow; simpa [vecMul_single_one] using congrFun hrow j
  have hadd := (Matrix.vecMulLinear (frameEval φ (star P))).finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at hadd
  have hfin_K : Module.finrank (ZMod p) K ≤ 1 := by dsimp only [K]; omega
  have hfin_R : Module.finrank (ZMod p) R = 1 := rowSpace_finrank_eq_one hp2 φ hP
  have hEq : R = K := Submodule.eq_of_le_of_finrank_le hle (by omega)
  change v ∈ R ↔ _; rw [hEq, LinearMap.mem_ker, Matrix.vecMulLinear_apply]

private lemma rowLineMap_mkLeftAssocClass {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    {P : HurwitzQuaternion} (hP : P.normSq = (p : ℤ)) :
    rowLineMap hp2 φ (mkLeftAssocClass P hP) =
      Projectivization.mk'' (LinearMap.range (Matrix.vecMulLinear (frameEval φ P)))
        (rowSpace_finrank_eq_one hp2 φ hP) :=
  rfl

private lemma rowLineMap_injective {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p) :
    Function.Injective (rowLineMap hp2 φ) := by
  intro C₁ C₂ h; induction C₁ with | h P₁ hP₁ => induction C₂ with | h P₂ hP₂ =>
  have hsub : LinearMap.range (Matrix.vecMulLinear (frameEval φ P₁)) =
      LinearMap.range (Matrix.vecMulLinear (frameEval φ P₂)) := by
    have hs := congrArg Projectivization.submodule h
    rw [rowLineMap_mkLeftAssocClass, rowLineMap_mkLeftAssocClass,
      Projectivization.submodule_mk'', Projectivization.submodule_mk''] at hs
    exact hs
  have hmul0 : frameEval φ (P₁ * star P₂) = 0 := by
    rw [frameEval_mul]; ext i j
    have hrow : Matrix.vecMul (Pi.single i 1) (frameEval φ P₁) ∈
        LinearMap.range (Matrix.vecMulLinear (frameEval φ P₂)) := by
      rw [← hsub]; exact ⟨Pi.single i 1, rfl⟩
    rw [mem_range_vecMulLinear_frameEval_iff_vecMul_star_eq_zero hp2 φ hP₂,
      Matrix.vecMul_vecMul] at hrow
    simpa [vecMul_single_one] using congrFun hrow j
  exact (mkLeftAssocClass_eq_iff hP₁ hP₂).mpr
    ((leftAssoc_iff_coordDvd_mul_star Fact.out hP₁ hP₂).mpr
      (coordDvd_of_frameEval_eq_zero φ hmul0))

/-- Row-space bijection `r_{[P]} : \mathcal{C}_p \xrightarrow{\sim} \mathbb{P}^1(\mathbb{F}_p)`
in a frame `φ`. -/
noncomputable def rowLineEquiv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p) :
    LeftAssocClass p ≃ ℙ (ZMod p) (Fin 2 → ZMod p) :=
  let _ : Fintype (ℙ (ZMod p) (Fin 2 → ZMod p)) := Fintype.ofFinite _
  have hcard : Fintype.card (LeftAssocClass p) =
      Fintype.card (ℙ (ZMod p) (Fin 2 → ZMod p)) := by
    rw [card_leftAssocClass Fact.out hp2, Fintype.card_eq_nat_card,
      Projectivization.card_of_finrank_two (ZMod p) (Fin 2 → ZMod p)
        (Module.finrank_fin_fun (ZMod p)), Nat.card_zmod]
  Equiv.ofBijective (rowLineMap hp2 φ)
    ((Fintype.bijective_iff_injective_and_card (rowLineMap hp2 φ)).mpr
      ⟨rowLineMap_injective hp2 φ, hcard⟩)

/-- Characterization of `rowLineEquiv` via row-space membership. -/
theorem rowLineEquiv_mkLeftAssocClass_eq_mk_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (φ : Frame p) {P : HurwitzQuaternion} (hP : P.normSq = (p : ℤ))
    {v : Fin 2 → ZMod p} (hv : v ≠ 0) :
    rowLineEquiv hp2 φ (mkLeftAssocClass P hP) = Projectivization.mk (ZMod p) v hv ↔
      v ∈ LinearMap.range (Matrix.vecMulLinear (frameEval φ P)) := by
  change rowLineMap hp2 φ (mkLeftAssocClass P hP) = Projectivization.mk (ZMod p) v hv ↔ _
  rw [← Projectivization.submodule_injective.eq_iff, rowLineMap_mkLeftAssocClass,
    Projectivization.submodule_mk'', Projectivization.submodule_mk]
  refine ⟨fun h ↦ by rw [h]; exact Submodule.mem_span_singleton_self v, fun h ↦ ?_⟩
  have hle := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)
  have hfin1 : Module.finrank (ZMod p) (Submodule.span (ZMod p) {v}) = 1 :=
    finrank_span_singleton hv
  have hfin2 := rowSpace_finrank_eq_one hp2 φ hP
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

/-- Characterization of `rowLineEquiv` via right-annihilation by `frameEval φ (star P)`. -/
theorem rowLineEquiv_mkLeftAssocClass_eq_mk_iff_star {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (φ : Frame p) {P : HurwitzQuaternion} (hP : P.normSq = (p : ℤ))
    {v : Fin 2 → ZMod p} (hv : v ≠ 0) :
    rowLineEquiv hp2 φ (mkLeftAssocClass P hP) = Projectivization.mk (ZMod p) v hv ↔
      Matrix.vecMul v (frameEval φ (star P)) = 0 :=
  (rowLineEquiv_mkLeftAssocClass_eq_mk_iff hp2 φ hP hv).trans
    (mem_range_vecMulLinear_frameEval_iff_vecMul_star_eq_zero hp2 φ hP v)

/-- In any frame `φ`, the row-space bijection conjugates `\pi_Q` to right multiplication by
`framePGL hp2 φ Q hQ`. -/
theorem rowLineEquiv_piQPerm {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    {Q : HurwitzQuaternion} (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) (C : LeftAssocClass p) :
    rowLineEquiv hp2 φ (piQPerm p Q C) =
      rightActPGL (framePGL hp2 φ Q hQ) (rowLineEquiv hp2 φ C) := by
  induction C with | h P hP =>
  obtain ⟨Q', P', hQ', hP', hmul, _⟩ := exists_metacommutation Fact.out hP hQ
  rw [piQPerm_mkLeftAssocClass_of_mul_eq Fact.out hQ hP hP' hQ' hmul]
  set ℓ := rowLineEquiv hp2 φ (mkLeftAssocClass P hP)
  set v := ℓ.rep; have hv : v ≠ 0 := Projectivization.rep_ne_zero ℓ
  have hℓ : Projectivization.mk (ZMod p) v hv = ℓ := Projectivization.mk_rep ℓ
  obtain ⟨w, hw⟩ := (rowLineEquiv_mkLeftAssocClass_eq_mk_iff hp2 φ hP hv).mp hℓ.symm
  rw [Matrix.vecMulLinear_apply] at hw
  rw [← hℓ, framePGL, rightActPGL_mk, rightActGL_mk,
    rowLineEquiv_mkLeftAssocClass_eq_mk_iff hp2 φ hP']
  refine ⟨Matrix.vecMul w (frameEval φ Q'), ?_⟩; rw [Matrix.vecMulLinear_apply]
  calc Matrix.vecMul (Matrix.vecMul w (frameEval φ Q')) (frameEval φ P')
      = Matrix.vecMul w (frameEval φ (Q' * P')) := by rw [Matrix.vecMul_vecMul, ← frameEval_mul]
    _ = Matrix.vecMul w (frameEval φ (P * Q)) := by rw [hmul]
    _ = Matrix.vecMul v (frameEval φ Q) := by rw [frameEval_mul, ← Matrix.vecMul_vecMul, hw]

/-- In any frame `φ`, the row-space bijection conjugates unit conjugation `\rho_u` to right
multiplication by `(frameUnitPGL φ u)⁻¹`. -/
theorem rowLineEquiv_rhoPerm {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (u : HurwitzQuaternionˣ) (C : LeftAssocClass p) :
    rowLineEquiv hp2 φ (rhoPerm p u C) =
      rightActPGL (frameUnitPGL φ u)⁻¹ (rowLineEquiv hp2 φ C) := by
  induction C with | h P hP =>
  rw [rhoPerm_mkLeftAssocClass]
  set ℓ := rowLineEquiv hp2 φ (mkLeftAssocClass P hP)
  set v := ℓ.rep; have hv : v ≠ 0 := Projectivization.rep_ne_zero ℓ
  have hℓ : Projectivization.mk (ZMod p) v hv = ℓ := Projectivization.mk_rep ℓ
  obtain ⟨w, hw⟩ := (rowLineEquiv_mkLeftAssocClass_eq_mk_iff hp2 φ hP hv).mp hℓ.symm
  rw [Matrix.vecMulLinear_apply] at hw
  have hinv_mk : (frameUnitPGL φ u)⁻¹ = Matrix.ProjGenLinGroup.mk (frameUnitGL φ u)⁻¹ := by
    rw [frameUnitPGL_apply, map_inv]
  rw [← hℓ, hinv_mk, rightActPGL_mk, rightActGL_mk,
    rowLineEquiv_mkLeftAssocClass_eq_mk_iff hp2 φ (by rw [normSq_conj_unit, hP])]
  have hu_inv : ((frameUnitGL φ u)⁻¹ : GL (Fin 2) (ZMod p)).1 =
      frameEval φ (↑u⁻¹ : HurwitzQuaternion) := by rw [← map_inv (frameUnitGL φ) u]; rfl
  refine ⟨Matrix.vecMul w (frameEval φ (↑u⁻¹ : HurwitzQuaternion)), ?_⟩
  rw [Matrix.vecMulLinear_apply]
  calc Matrix.vecMul (Matrix.vecMul w (frameEval φ (↑u⁻¹ : HurwitzQuaternion)))
        (frameEval φ ((u : HurwitzQuaternion) * P * ↑u⁻¹))
      = Matrix.vecMul w (frameEval φ (↑u⁻¹ * ((u : HurwitzQuaternion) * P * ↑u⁻¹))) := by
          rw [Matrix.vecMul_vecMul, ← frameEval_mul]
    _ = Matrix.vecMul w (frameEval φ (P * ↑u⁻¹)) := by
          simp only [← mul_assoc, Units.inv_mul, one_mul]
    _ = Matrix.vecMul v ((frameUnitGL φ u)⁻¹ : GL (Fin 2) (ZMod p)).1 := by
          rw [frameEval_mul, ← Matrix.vecMul_vecMul, hw, hu_inv]

/-- Metacommutation by `star Q` is the inverse of metacommutation by `Q`:
`\pi_{\bar Q} = \pi_Q⁻¹`. -/
theorem piQPerm_star {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {Q : HurwitzQuaternion}
    (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) : piQPerm p (star Q) = (piQPerm p Q)⁻¹ := by
  let _ : Fact p.Prime := ⟨hp⟩; obtain ⟨φ⟩ := instNonemptyFrame hp2
  ext C; apply (rowLineEquiv hp2 φ).injective
  have hQs : ¬ ((p : ℤ) ∣ (star Q).normSq) := by simpa [normSq_star] using hQ
  rw [rowLineEquiv_piQPerm hp2 φ hQs C, framePGL_star hp2 φ hQ, rightActPGL_inv]
  symm
  calc rowLineEquiv hp2 φ ((piQPerm p Q)⁻¹ C)
      = (rightActPGL (framePGL hp2 φ Q hQ))⁻¹
          (rowLineEquiv hp2 φ (piQPerm p Q ((piQPerm p Q)⁻¹ C))) := by
          rw [rowLineEquiv_piQPerm hp2 φ hQ]; simp
    _ = (rightActPGL (framePGL hp2 φ Q hQ))⁻¹ (rowLineEquiv hp2 φ C) := by simp

end Papers.arxiv_2608_01610
