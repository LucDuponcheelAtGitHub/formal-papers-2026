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

public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.Index
public import Papers.arxiv_2608_01610.MainTheorem
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut

import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.Card

/-!
# Frame Torsor, Sharp 3-Transitivity, and Stabilizer-Coset Cost

This module formalizes Section 4 of `arXiv:2608.01610v2`: Proposition 9 (splitting frames form
a `PGL(2, ZMod p)`-torsor and sharp `3`-transitivity via `Projectivization.IsProjectiveFrame`),
Proposition 10 (identifying one value `piQPerm p Q C` costs one right coset of the point
stabilizer `classStabilizer`), and Example 11 (exact index and stabilizer cardinality at `p = 3`),
under standard Lean axioms.

## Main declarations

* `frameAct`, `instMulActionPGLFrame`, `instTorsorPGLFrame`, `frameEquivPGL`,
  `existsUnique_pgl_frameAct_eq`, `frameAct_bijective`, `rowLineEquiv_frameAct`:
  left `PGL(2, ZMod p)`-action and `Torsor` structure on `Frame p`.
* `existsUnique_rightActPGL_triple_eq`, `existsUnique_frame_rowLineEquiv_triple_eq`:
  sharp `3`-transitivity of `rightActPGL` on `ℙ¹(ZMod p)` derived from
  `Projectivization.existsUnique_projGenLinGroup_smul_eq_of_isProjectiveFrame`, and the induced
  sharp `3`-transitivity of splitting frames.
* `classRightAct`, `classStabilizer`, `classRightAct_eq_iff_rightCoset_eq`,
  `piQPerm_apply_eq_iff_rightCoset_eq`, `rightRelStabilizerEquivProjLine`, `index_classStabilizer`,
  `card_pgl2_zmod3`, `index_classStabilizer_zmod3`, `card_classStabilizer_zmod3`:
  right coset equivalence using Mathlib's `MulOpposite.op g • (classStabilizer hp2 φ C : Set _)`,
  orbit–stabilizer bijection `Quotient (QuotientGroup.rightRel _) ≃ ℙ¹(ZMod p)`, index `p + 1`,
  and the `(24, 4, 6)` cardinality specialization at `p = 3`.

## Source correspondence

* `metacommutation_note.tex` (`arXiv:2608.01610v2`):
  * Section 4:
    * Proposition 9: `frameAct`, `instTorsorPGLFrame`,
      `existsUnique_pgl_frameAct_eq`, `frameAct_bijective`, `rowLineEquiv_frameAct`,
      `existsUnique_rightActPGL_triple_eq`, `existsUnique_frame_rowLineEquiv_triple_eq`.
    * Proposition 10: `classRightAct`, `classStabilizer`,
      `classRightAct_eq_iff_rightCoset_eq`, `piQPerm_apply_eq_iff_rightCoset_eq`,
      `rightRelStabilizerEquivProjLine`, `index_classStabilizer`.
    * Example 11: `card_pgl2_zmod3`, `index_classStabilizer_zmod3`, `card_classStabilizer_zmod3`.

## Formalization Notes

None.
-/

public section

open scoped Quaternion MatrixGroups LinearAlgebra.Projectivization Pointwise
  Papers.arxiv_2608_01610
open HurwitzQuaternion

namespace Papers.arxiv_2608_01610

/-! ### Part 1: Frames Form a `PGL(2, ZMod p)`-Torsor (Proposition 9, Part 1) -/

/-- Left action of `PGL(2, ZMod p)` on `Frame p` by post-composition with inner automorphisms of
`M₂(ZMod p)`. -/
noncomputable def frameAct {p : ℕ} (g : PGL(2, ZMod p)) (φ : Frame p) : Frame p :=
  φ.trans (Matrix.ProjGenLinGroup.innerAut g)

/-- Defining formula for `frameAct`. -/
@[simp] theorem frameAct_def {p : ℕ} (g : PGL(2, ZMod p)) (φ : Frame p) :
    frameAct g φ = φ.trans (Matrix.ProjGenLinGroup.innerAut g) := by
  unfold frameAct; rfl

/-- Scoped `MulAction` of `PGL(2, ZMod p)` on `Frame p` via `frameAct`. -/
noncomputable scoped instance instMulActionPGLFrame {p : ℕ} :
    MulAction (PGL(2, ZMod p)) (Frame p) where
  smul := frameAct
  one_smul φ := by
    change frameAct 1 φ = φ
    ext q
    simp [frameAct]
  mul_smul g₁ g₂ φ := by
    change frameAct (g₁ * g₂) φ = frameAct g₁ (frameAct g₂ φ)
    ext q
    simp [frameAct]

/-- Scalar multiplication of `PGL(2, ZMod p)` on `Frame p` is `frameAct`. -/
@[simp] theorem pgl_smul_frame_def {p : ℕ} (g : PGL(2, ZMod p)) (φ : Frame p) :
    g • φ = frameAct g φ := rfl

/-- Any two frames differ by a unique element of `PGL(2, ZMod p)`. -/
theorem existsUnique_pgl_frameAct_eq {p : ℕ} [Fact p.Prime] (φ φ' : Frame p) :
    ∃! g : PGL(2, ZMod p), frameAct g φ = φ' := by
  obtain ⟨g, hg⟩ :=
    (Matrix.ProjGenLinGroup.innerAut_bijective (ZMod p)).surjective (φ.symm.trans φ')
  have hφg : frameAct g φ = φ' := by ext q; simp [frameAct, hg]
  refine ⟨g, hφg, fun g' hg' ↦ ?_⟩
  apply (Matrix.ProjGenLinGroup.innerAut_bijective (ZMod p)).injective
  apply AlgEquiv.ext; intro M
  simpa [frameAct] using congrArg (fun ψ : Frame p ↦ ψ (φ.symm M)) (hg'.trans hφg.symm)

/-- Scoped `Torsor` structure of `PGL(2, ZMod p)` on `Frame p`. -/
noncomputable scoped instance instTorsorPGLFrame {p : ℕ} [Fact p.Prime] [Nonempty (Frame p)] :
    Torsor (PGL(2, ZMod p)) (Frame p) where
  sdiv φ₁ φ₂ := Classical.choose (existsUnique_pgl_frameAct_eq φ₂ φ₁).exists
  sdiv_smul' φ₁ φ₂ := Classical.choose_spec (existsUnique_pgl_frameAct_eq φ₂ φ₁).exists
  smul_sdiv' g φ := by
    have h := Classical.choose_spec (existsUnique_pgl_frameAct_eq φ (g • φ)).exists
    exact (existsUnique_pgl_frameAct_eq φ (g • φ)).unique h rfl

/-- Fixing a base frame `φ`, the torsor action yields a bijection `PGL(2, ZMod p) ≃ Frame p`. -/
noncomputable def frameEquivPGL {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p) :
    PGL(2, ZMod p) ≃ Frame p :=
  let _ : Nonempty (Frame p) := instNonemptyFrame hp2
  Equiv.smulConst φ

/-- Evaluation of `frameEquivPGL hp2 φ` at `g` is `frameAct g φ`. -/
@[simp] theorem frameEquivPGL_apply {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (g : PGL(2, ZMod p)) : frameEquivPGL hp2 φ g = frameAct g φ := by
  unfold frameEquivPGL; rfl

/-- Fixing a base frame `φ`, the map `g ↦ frameAct g φ` is bijective (`Frame p` is a
`PGL(2, ZMod p)`-torsor). -/
theorem frameAct_bijective {p : ℕ} [Fact p.Prime] (φ : Frame p) :
    Function.Bijective (fun g : PGL(2, ZMod p) ↦ frameAct g φ) :=
  ⟨fun _ _ h ↦ (existsUnique_pgl_frameAct_eq φ _).unique h rfl,
   fun φ' ↦ (existsUnique_pgl_frameAct_eq φ φ').exists⟩

/-- Changing frame by `g` transforms the row-space bijection `rowLineEquiv` by `rightActPGL g⁻¹`. -/
theorem rowLineEquiv_frameAct {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (g : PGL(2, ZMod p))
    (φ : Frame p) (C : LeftAssocClass p) :
    rowLineEquiv hp2 (frameAct g φ) C = rightActPGL g⁻¹ (rowLineEquiv hp2 φ C) := by
  obtain ⟨G, rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  induction C with | h P hP =>
  set ℓ := rowLineEquiv hp2 φ (mkLeftAssocClass P hP)
  set v := ℓ.rep; have hv : v ≠ 0 := Projectivization.rep_ne_zero ℓ
  have hℓ : Projectivization.mk (ZMod p) v hv = ℓ := Projectivization.mk_rep ℓ
  obtain ⟨w, hw⟩ := (rowLineEquiv_mkLeftAssocClass_eq_mk_iff hp2 φ hP hv).mp hℓ.symm
  rw [Matrix.vecMulLinear_apply] at hw
  have hinv_mk : (Matrix.ProjGenLinGroup.mk G)⁻¹ = Matrix.ProjGenLinGroup.mk G⁻¹ :=
    (map_inv _ _).symm
  rw [← hℓ, hinv_mk, rightActPGL_mk, rightActGL_mk,
    rowLineEquiv_mkLeftAssocClass_eq_mk_iff hp2 (frameAct (Matrix.ProjGenLinGroup.mk G) φ) hP]
  refine ⟨Matrix.vecMul w (G⁻¹).1, ?_⟩
  rw [Matrix.vecMulLinear_apply, frameEval_def, frameAct_def, AlgEquiv.trans_apply,
    Matrix.ProjGenLinGroup.innerAut_mk, Matrix.GeneralLinearGroup.innerAut_apply, ← frameEval_def]
  have hmul : (G⁻¹).1 * (G.1 * frameEval φ P * (G⁻¹).1) = frameEval φ P * (G⁻¹).1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (G⁻¹).1 G.1, ← Matrix.GeneralLinearGroup.coe_mul,
      inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul]
  rw [Matrix.vecMul_vecMul, hmul, ← Matrix.vecMul_vecMul, hw]

/-! ### Part 2: Sharp 3-Transitivity via `Projectivization.IsProjectiveFrame` (Proposition 9) -/

private lemma linearIndependent_pair_of_mk_ne {p : ℕ} [Fact p.Prime]
    {v₀ v₁ : Fin 2 → ZMod p} (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0)
    (hne : Projectivization.mk (ZMod p) v₀ hv₀ ≠ Projectivization.mk (ZMod p) v₁ hv₁) :
    LinearIndependent (ZMod p) ![v₀, v₁] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
  have hc0 : c 0 = 0 := by
    by_contra h0
    apply hne
    rw [Projectivization.mk_eq_mk_iff]
    have hmul_eq : c 0 • v₀ = -(c 1 • v₁) := eq_neg_of_add_eq_zero_left hc
    have hv0_eq : v₀ = (-(c 1 / c 0)) • v₁ := by
      calc v₀ = (c 0)⁻¹ • (c 0 • v₀) := (inv_smul_smul₀ h0 v₀).symm
        _ = (c 0)⁻¹ • -(c 1 • v₁) := by rw [hmul_eq]
        _ = (-(c 1 / c 0)) • v₁ := by
            ext j; simp [div_eq_mul_inv, mul_comm, mul_left_comm]
    have hcoeff : -(c 1 / c 0) ≠ 0 := by
      intro hneg
      rw [hneg, zero_smul] at hv0_eq
      exact hv₀ hv0_eq
    exact ⟨Units.mk0 (-(c 1 / c 0)) hcoeff, by simpa using hv0_eq.symm⟩
  have hc1 : c 1 = 0 := by
    rw [hc0, zero_smul, zero_add] at hc
    exact (smul_eq_zero.mp hc).resolve_right hv₁
  intro i; fin_cases i <;> assumption

private def fin3NeTwoEquivFin2 : {j : Fin 3 // j ≠ 2} ≃ Fin 2 where
  toFun j := if j.1 = 0 then 0 else 1
  invFun := ![⟨0, by decide⟩, ⟨1, by decide⟩]
  left_inv j := by
    rcases j with ⟨j, hj⟩
    fin_cases j
    · rfl
    · rfl
    · exact absurd rfl hj
  right_inv i := by fin_cases i <;> rfl

private lemma isProjectiveFrame_triple {p : ℕ} [Fact p.Prime]
    {ℓ₀ ℓ₁ ℓ₂ : ℙ (ZMod p) (Fin 2 → ZMod p)}
    (h01 : ℓ₀ ≠ ℓ₁) (h02 : ℓ₀ ≠ ℓ₂) (h12 : ℓ₁ ≠ ℓ₂) :
    Projectivization.IsProjectiveFrame ![ℓ₀, ℓ₁, ℓ₂] := by
  set v₀ := ℓ₀.rep; have hv₀ : v₀ ≠ 0 := Projectivization.rep_ne_zero ℓ₀
  set v₁ := ℓ₁.rep; have hv₁ : v₁ ≠ 0 := Projectivization.rep_ne_zero ℓ₁
  set v₂ := ℓ₂.rep; have hv₂ : v₂ ≠ 0 := Projectivization.rep_ne_zero ℓ₂
  have hℓ₀ : Projectivization.mk (ZMod p) v₀ hv₀ = ℓ₀ := Projectivization.mk_rep ℓ₀
  have hℓ₁ : Projectivization.mk (ZMod p) v₁ hv₁ = ℓ₁ := Projectivization.mk_rep ℓ₁
  have hℓ₂ : Projectivization.mk (ZMod p) v₂ hv₂ = ℓ₂ := Projectivization.mk_rep ℓ₂
  have hli : LinearIndependent (ZMod p) ![v₀, v₁] :=
    linearIndependent_pair_of_mk_ne hv₀ hv₁ (by rw [hℓ₀, hℓ₁]; exact h01)
  set b01 : Module.Basis (Fin 2) (ZMod p) (Fin 2 → ZMod p) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb0 : b01 0 = v₀ := by
    simp [b01, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hb1 : b01 1 = v₁ := by
    simp [b01, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hv₂_sum : v₂ = b01.repr v₂ 0 • v₀ + b01.repr v₂ 1 • v₁ := by
    have hsum := b01.sum_repr v₂
    rw [Fin.sum_univ_two, hb0, hb1] at hsum
    exact hsum.symm
  have hc0 : b01.repr v₂ 0 ≠ 0 := by
    intro h0; apply h12; rw [← hℓ₁, ← hℓ₂, Projectivization.mk_eq_mk_iff]
    rw [h0, zero_smul, zero_add] at hv₂_sum
    have hc1 : b01.repr v₂ 1 ≠ 0 := fun h1 ↦ hv₂ (by rw [hv₂_sum, h1, zero_smul])
    refine ⟨(Units.mk0 (b01.repr v₂ 1) hc1)⁻¹, ?_⟩
    conv_lhs => arg 2; rw [hv₂_sum]
    rw [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, inv_smul_smul₀ hc1]
  have hc1 : b01.repr v₂ 1 ≠ 0 := by
    intro h1; apply h02; rw [← hℓ₀, ← hℓ₂, Projectivization.mk_eq_mk_iff]
    rw [h1, zero_smul, add_zero] at hv₂_sum
    refine ⟨(Units.mk0 (b01.repr v₂ 0) hc0)⁻¹, ?_⟩
    conv_lhs => arg 2; rw [hv₂_sum]
    rw [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, inv_smul_smul₀ hc0]
  let u : Fin 2 → (ZMod p)ˣ :=
    ![Units.mk0 (-(b01.repr v₂ 0)) (neg_ne_zero.mpr hc0),
      Units.mk0 (-(b01.repr v₂ 1)) (neg_ne_zero.mpr hc1)]
  let b : Module.Basis {j : Fin 3 // j ≠ 2} (ZMod p) (Fin 2 → ZMod p) :=
    (b01.unitsSMul u).reindex fin3NeTwoEquivFin2.symm
  have hb_del0 : b ⟨0, by decide⟩ = (-(b01.repr v₂ 0)) • v₀ := by
    simp [b, fin3NeTwoEquivFin2, u, Module.Basis.unitsSMul_apply, hb0]
  have hb_del1 : b ⟨1, by decide⟩ = (-(b01.repr v₂ 1)) • v₁ := by
    simp [b, fin3NeTwoEquivFin2, u, Module.Basis.unitsSMul_apply, hb1]
  have hframe := Projectivization.isProjectiveFrame_of_deletedBasis
    (by decide : 2 ≤ Fintype.card (Fin 3)) (2 : Fin 3) b
  have h0 : Projectivization.mk (ZMod p) (Projectivization.frameVecOfDeletedBasis 2 b 0)
      (Projectivization.frameVecOfDeletedBasis_ne_zero (by decide) 2 b 0) = ℓ₀ := by
    have hvec : Projectivization.frameVecOfDeletedBasis 2 b 0 = (-(b01.repr v₂ 0)) • v₀ := by
      rw [Projectivization.frameVecOfDeletedBasis_apply_of_ne b (by decide : (0 : Fin 3) ≠ 2),
        hb_del0]
    rw [← hℓ₀, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (-(b01.repr v₂ 0)) (neg_ne_zero.mpr hc0), by simpa using hvec.symm⟩
  have h1 : Projectivization.mk (ZMod p) (Projectivization.frameVecOfDeletedBasis 2 b 1)
      (Projectivization.frameVecOfDeletedBasis_ne_zero (by decide) 2 b 1) = ℓ₁ := by
    have hvec : Projectivization.frameVecOfDeletedBasis 2 b 1 = (-(b01.repr v₂ 1)) • v₁ := by
      rw [Projectivization.frameVecOfDeletedBasis_apply_of_ne b (by decide : (1 : Fin 3) ≠ 2),
        hb_del1]
    rw [← hℓ₁, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (-(b01.repr v₂ 1)) (neg_ne_zero.mpr hc1), by simpa using hvec.symm⟩
  have h2 : Projectivization.mk (ZMod p) (Projectivization.frameVecOfDeletedBasis 2 b 2)
      (Projectivization.frameVecOfDeletedBasis_ne_zero (by decide) 2 b 2) = ℓ₂ := by
    have hvec : Projectivization.frameVecOfDeletedBasis 2 b 2 = v₂ := by
      have hsum0 := (Projectivization.isFrameLift_frameVecOfDeletedBasis
        (by decide : 2 ≤ Fintype.card (Fin 3)) (2 : Fin 3) b).sum_eq_zero
      rw [Fin.sum_univ_three,
        Projectivization.frameVecOfDeletedBasis_apply_of_ne b (by decide : (0 : Fin 3) ≠ 2),
        Projectivization.frameVecOfDeletedBasis_apply_of_ne b (by decide : (1 : Fin 3) ≠ 2),
        hb_del0, hb_del1] at hsum0
      have h2_eq : Projectivization.frameVecOfDeletedBasis 2 b 2 =
          -(-(b01.repr v₂ 0) • v₀ + -(b01.repr v₂ 1) • v₁) := eq_neg_of_add_eq_zero_right hsum0
      rw [h2_eq, neg_add, ← neg_smul, ← neg_smul, neg_neg, neg_neg]
      exact hv₂_sum.symm
    rw [← hℓ₂, Projectivization.mk_eq_mk_iff]
    exact ⟨1, by simpa using hvec.symm⟩
  have heq : (fun i : Fin 3 ↦ Projectivization.mk (ZMod p)
      (Projectivization.frameVecOfDeletedBasis 2 b i)
      (Projectivization.frameVecOfDeletedBasis_ne_zero (by decide) 2 b i)) = ![ℓ₀, ℓ₁, ℓ₂] := by
    ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  rwa [heq] at hframe

private lemma toLin'_pi_basisFun_apply {p : ℕ} (M : GL (Fin 2) (ZMod p))
    (v : Fin 2 → ZMod p) :
    ((Matrix.GeneralLinearGroup.toLin' (Pi.basisFun (ZMod p) (Fin 2)) M).toLinearEquiv v) =
      Matrix.mulVec M.1 v := by
  rw [Matrix.GeneralLinearGroup.toLin'_apply]
  ext j
  simp only [Fintype.linearCombination_apply, Fin.sum_univ_two, Matrix.mulVec, dotProduct,
    Fin.isValue, Pi.basisFun_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  fin_cases j <;> simp [mul_comm]

private lemma equivMatrixPGL_smul {p : ℕ} [Fact p.Prime]
    (k : LinearMap.ProjGenLinGroup (ZMod p) (Fin 2 → ZMod p))
    (ℓ : ℙ (ZMod p) (Fin 2 → ZMod p)) :
    LinearMap.ProjGenLinGroup.equivMatrixPGL (Pi.basisFun (ZMod p) (Fin 2)) k • ℓ = k • ℓ := by
  induction k using LinearMap.ProjGenLinGroup.induction_on with | hmk L =>
  induction ℓ using Projectivization.ind with | h v hv =>
  rw [LinearMap.ProjGenLinGroup.equivMatrixPGL_mk, Projectivization.PGL.mk_smul_mk,
    Projectivization.projGenLinGroup_mk_smul, Projectivization.smul_mk,
    Projectivization.mk_eq_mk_iff]
  refine ⟨1, ?_⟩
  have hL : Matrix.GeneralLinearGroup.toLin' (Pi.basisFun (ZMod p) (Fin 2))
      ((Matrix.GeneralLinearGroup.toLin' (Pi.basisFun (ZMod p) (Fin 2))).symm L) = L :=
    (Matrix.GeneralLinearGroup.toLin' (Pi.basisFun (ZMod p) (Fin 2))).apply_symm_apply L
  have hv_eq : L • v =
      ((Matrix.GeneralLinearGroup.toLin' (Pi.basisFun (ZMod p) (Fin 2))).symm L) • v := by
    calc L • v
        = (Matrix.GeneralLinearGroup.toLin' (Pi.basisFun (ZMod p) (Fin 2))
            ((Matrix.GeneralLinearGroup.toLin' (Pi.basisFun (ZMod p) (Fin 2))).symm L)) • v := by
            rw [hL]
      _ = (Matrix.GeneralLinearGroup.toLin' (Pi.basisFun (ZMod p) (Fin 2))
            ((Matrix.GeneralLinearGroup.toLin'
              (Pi.basisFun (ZMod p) (Fin 2))).symm L)).toLinearEquiv v := rfl
      _ = Matrix.mulVec
          ((Matrix.GeneralLinearGroup.toLin' (Pi.basisFun (ZMod p) (Fin 2))).symm L).1 v :=
          toLin'_pi_basisFun_apply _ v
      _ = ((Matrix.GeneralLinearGroup.toLin' (Pi.basisFun (ZMod p) (Fin 2))).symm L) • v := rfl
  simpa only [one_smul] using hv_eq

private noncomputable def pglRightActEquivLinearPGL (p : ℕ) :
    PGL(2, ZMod p) ≃ LinearMap.ProjGenLinGroup (ZMod p) (Fin 2 → ZMod p) :=
  let eMat : PGL(2, ZMod p) ≃ PGL(2, ZMod p) :=
    (pglTransposeMulEquiv p).toEquiv.trans MulOpposite.opEquiv.symm
  eMat.trans (LinearMap.ProjGenLinGroup.equivMatrixPGL (Pi.basisFun (ZMod p) (Fin 2))).symm

private lemma rightActPGL_eq_pglRightActEquivLinearPGL_smul {p : ℕ} [Fact p.Prime]
    (g : PGL(2, ZMod p)) (ℓ : ℙ (ZMod p) (Fin 2 → ZMod p)) :
    rightActPGL g ℓ = pglRightActEquivLinearPGL p g • ℓ := by
  have heq : (LinearMap.ProjGenLinGroup.equivMatrixPGL (Pi.basisFun (ZMod p) (Fin 2)))
      (pglRightActEquivLinearPGL p g) = (pglTransposeMulEquiv p g).unop := by
    simp [pglRightActEquivLinearPGL]
  rw [← equivMatrixPGL_smul, heq]
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk X =>
  induction ℓ using Projectivization.ind with | h v hv =>
  rw [rightActPGL_mk, rightActGL_mk, pglTransposeMulEquiv_mk, Projectivization.PGL.mk_smul_mk,
    Projectivization.mk_eq_mk_iff]
  refine ⟨1, ?_⟩
  change 1 • Matrix.mulVec
      ((Matrix.GeneralLinearGroup.transposeMulEquiv (Fin 2) X).unop :
        Matrix (Fin 2) (Fin 2) (ZMod p)) v =
    Matrix.vecMul v X.1
  rw [one_smul, Matrix.GeneralLinearGroup.coe_unop_transposeMulEquiv, Matrix.mulVec_transpose]

/-- Sharp `3`-transitivity of `rightActPGL` on `ℙ (ZMod p) (Fin 2 → ZMod p)`, derived from
`Projectivization.existsUnique_projGenLinGroup_smul_eq_of_isProjectiveFrame`. -/
theorem existsUnique_rightActPGL_triple_eq {p : ℕ} [Fact p.Prime]
    {ℓ₀ ℓ₁ ℓ₂ m₀ m₁ m₂ : ℙ (ZMod p) (Fin 2 → ZMod p)}
    (hℓ01 : ℓ₀ ≠ ℓ₁) (hℓ02 : ℓ₀ ≠ ℓ₂) (hℓ12 : ℓ₁ ≠ ℓ₂)
    (hm01 : m₀ ≠ m₁) (hm02 : m₀ ≠ m₂) (hm12 : m₁ ≠ m₂) :
    ∃! g : PGL(2, ZMod p),
      rightActPGL g ℓ₀ = m₀ ∧ rightActPGL g ℓ₁ = m₁ ∧ rightActPGL g ℓ₂ = m₂ := by
  have hf := isProjectiveFrame_triple hℓ01 hℓ02 hℓ12
  have hf' := isProjectiveFrame_triple hm01 hm02 hm12
  obtain ⟨k, hk, huniq_k⟩ :=
    Projectivization.existsUnique_projGenLinGroup_smul_eq_of_isProjectiveFrame hf hf'
  refine ⟨(pglRightActEquivLinearPGL p).symm k, ?_, ?_⟩
  · simp only [rightActPGL_eq_pglRightActEquivLinearPGL_smul, Equiv.apply_symm_apply]
    exact ⟨hk 0, hk 1, hk 2⟩
  · intro g ⟨hg0, hg1, hg2⟩
    simp only [rightActPGL_eq_pglRightActEquivLinearPGL_smul] at hg0 hg1 hg2
    have hkeq : pglRightActEquivLinearPGL p g = k := huniq_k _ fun i ↦ by
      fin_cases i
      · exact hg0
      · exact hg1
      · exact hg2
    exact (pglRightActEquivLinearPGL p).eq_symm_apply.mpr hkeq

/-- Given any three distinct prime classes `C₀, C₁, C₂` and any three distinct points
`ℓ₀, ℓ₁, ℓ₂` on `ℙ¹(ZMod p)`, there is a unique frame mapping `(C₀, C₁, C₂)` to `(ℓ₀, ℓ₁, ℓ₂)`. -/
theorem existsUnique_frame_rowLineEquiv_triple_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {C₀ C₁ C₂ : LeftAssocClass p} (h01 : C₀ ≠ C₁) (h02 : C₀ ≠ C₂) (h12 : C₁ ≠ C₂)
    {ℓ₀ ℓ₁ ℓ₂ : ℙ (ZMod p) (Fin 2 → ZMod p)}
    (hℓ01 : ℓ₀ ≠ ℓ₁) (hℓ02 : ℓ₀ ≠ ℓ₂) (hℓ12 : ℓ₁ ≠ ℓ₂) :
    ∃! φ : Frame p,
      rowLineEquiv hp2 φ C₀ = ℓ₀ ∧ rowLineEquiv hp2 φ C₁ = ℓ₁ ∧ rowLineEquiv hp2 φ C₂ = ℓ₂ := by
  obtain ⟨φ₀⟩ := instNonemptyFrame hp2
  have hm01 : rowLineEquiv hp2 φ₀ C₀ ≠ rowLineEquiv hp2 φ₀ C₁ :=
    (rowLineEquiv hp2 φ₀).injective.ne h01
  have hm02 : rowLineEquiv hp2 φ₀ C₀ ≠ rowLineEquiv hp2 φ₀ C₂ :=
    (rowLineEquiv hp2 φ₀).injective.ne h02
  have hm12 : rowLineEquiv hp2 φ₀ C₁ ≠ rowLineEquiv hp2 φ₀ C₂ :=
    (rowLineEquiv hp2 φ₀).injective.ne h12
  obtain ⟨h, ⟨hh0, hh1, hh2⟩, huniq⟩ :=
    existsUnique_rightActPGL_triple_eq hm01 hm02 hm12 hℓ01 hℓ02 hℓ12
  refine ⟨frameAct h⁻¹ φ₀, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [rowLineEquiv_frameAct, inv_inv, hh0]
  · rw [rowLineEquiv_frameAct, inv_inv, hh1]
  · rw [rowLineEquiv_frameAct, inv_inv, hh2]
  · intro φ' ⟨hφ0, hφ1, hφ2⟩
    obtain ⟨g', hg', _⟩ := existsUnique_pgl_frameAct_eq φ₀ φ'
    rw [← hg'] at hφ0 hφ1 hφ2 ⊢
    rw [rowLineEquiv_frameAct] at hφ0 hφ1 hφ2
    have hg_inv : g'⁻¹ = h := huniq g'⁻¹ ⟨hφ0, hφ1, hφ2⟩
    rw [← inv_inv g', hg_inv]

/-! ### Part 3: Point Stabilizer and Right Cosets (Proposition 10 and Example 11) -/

/-- Right action of `PGL(2, ZMod p)` on `LeftAssocClass p` induced by a frame `φ`. -/
noncomputable def classRightAct {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (g : PGL(2, ZMod p)) (C : LeftAssocClass p) : LeftAssocClass p :=
  (rowLineEquiv hp2 φ).symm (rightActPGL g (rowLineEquiv hp2 φ C))

/-- Defining formula for `classRightAct`. -/
theorem classRightAct_def {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (g : PGL(2, ZMod p)) (C : LeftAssocClass p) :
    classRightAct hp2 φ g C = (rowLineEquiv hp2 φ).symm (rightActPGL g (rowLineEquiv hp2 φ C)) := by
  unfold classRightAct; rfl

/-- Applying `rowLineEquiv hp2 φ` to `classRightAct hp2 φ g C` gives `rightActPGL g`. -/
@[simp] theorem rowLineEquiv_classRightAct {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (g : PGL(2, ZMod p)) (C : LeftAssocClass p) :
    rowLineEquiv hp2 φ (classRightAct hp2 φ g C) = rightActPGL g (rowLineEquiv hp2 φ C) :=
  (rowLineEquiv hp2 φ).apply_symm_apply _

/-- `1 : PGL(2, ZMod p)` acts trivially via `classRightAct`. -/
@[simp] theorem classRightAct_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (C : LeftAssocClass p) : classRightAct hp2 φ 1 C = C := by
  apply (rowLineEquiv hp2 φ).injective; simp [classRightAct]

/-- Composition law for the right action `classRightAct`. -/
theorem classRightAct_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (g₁ g₂ : PGL(2, ZMod p)) (C : LeftAssocClass p) :
    classRightAct hp2 φ (g₁ * g₂) C = classRightAct hp2 φ g₂ (classRightAct hp2 φ g₁ C) := by
  apply (rowLineEquiv hp2 φ).injective
  simp [rightActPGL_mul, Equiv.Perm.mul_apply]

/-- Cancellation of `g` and `g⁻¹` under `classRightAct`. -/
@[simp] theorem classRightAct_inv_cancel {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (g : PGL(2, ZMod p)) (C : LeftAssocClass p) :
    classRightAct hp2 φ g⁻¹ (classRightAct hp2 φ g C) = C := by
  rw [← classRightAct_mul, mul_inv_cancel, classRightAct_one]

/-- Cancellation of `g⁻¹` and `g` under `classRightAct`. -/
@[simp] theorem classRightAct_cancel_inv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (g : PGL(2, ZMod p)) (C : LeftAssocClass p) :
    classRightAct hp2 φ g (classRightAct hp2 φ g⁻¹ C) = C := by
  rw [← classRightAct_mul, inv_mul_cancel, classRightAct_one]

/-- Right action by `framePGL hp2 φ Q hQ` on `C` is `piQPerm p Q C`. -/
theorem classRightAct_framePGL {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    {Q : HurwitzQuaternion} (hQ : ¬ ((p : ℤ) ∣ Q.normSq)) (C : LeftAssocClass p) :
    classRightAct hp2 φ (framePGL hp2 φ Q hQ) C = piQPerm p Q C := by
  apply (rowLineEquiv hp2 φ).injective
  rw [rowLineEquiv_classRightAct, rowLineEquiv_piQPerm hp2 φ hQ C]

/-- Stabilizer subgroup of `C : LeftAssocClass p` under `classRightAct hp2 φ`. -/
noncomputable def classStabilizer {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (C : LeftAssocClass p) : Subgroup (PGL(2, ZMod p)) where
  carrier := {h : PGL(2, ZMod p) | classRightAct hp2 φ h C = C}
  one_mem' := classRightAct_one hp2 φ C
  mul_mem' {a b} ha hb := by
    change classRightAct hp2 φ (a * b) C = C
    rw [classRightAct_mul, ha, hb]
  inv_mem' {a} ha := by
    change classRightAct hp2 φ a⁻¹ C = C
    calc classRightAct hp2 φ a⁻¹ C
        = classRightAct hp2 φ a⁻¹ (classRightAct hp2 φ a C) := by
          rw [show classRightAct hp2 φ a C = C from ha]
      _ = C := classRightAct_inv_cancel hp2 φ a C

/-- Membership in `classStabilizer hp2 φ C`. -/
@[simp] theorem mem_classStabilizer_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (C : LeftAssocClass p) (h : PGL(2, ZMod p)) :
    h ∈ classStabilizer hp2 φ C ↔ classRightAct hp2 φ h C = C := Iff.rfl

/-- Two group elements move `C` to the same class iff `g₁ * g₂⁻¹ ∈ classStabilizer hp2 φ C`. -/
theorem classRightAct_eq_iff_mul_inv_mem_classStabilizer {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (φ : Frame p) (C : LeftAssocClass p) (g₁ g₂ : PGL(2, ZMod p)) :
    classRightAct hp2 φ g₁ C = classRightAct hp2 φ g₂ C ↔
      g₁ * g₂⁻¹ ∈ classStabilizer hp2 φ C := by
  rw [mem_classStabilizer_iff, classRightAct_mul]
  constructor
  · intro h; rw [h, classRightAct_inv_cancel]
  · intro h
    calc classRightAct hp2 φ g₁ C
        = classRightAct hp2 φ g₂ (classRightAct hp2 φ g₂⁻¹ (classRightAct hp2 φ g₁ C)) := by
            rw [classRightAct_cancel_inv]
      _ = classRightAct hp2 φ g₂ C := by rw [h]

/-- One value of `classRightAct` corresponds to one right coset of `classStabilizer hp2 φ C`. -/
theorem classRightAct_eq_iff_rightCoset_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (C : LeftAssocClass p) (g₁ g₂ : PGL(2, ZMod p)) :
    classRightAct hp2 φ g₁ C = classRightAct hp2 φ g₂ C ↔
      MulOpposite.op g₁ • (classStabilizer hp2 φ C : Set (PGL(2, ZMod p))) =
        MulOpposite.op g₂ • (classStabilizer hp2 φ C : Set (PGL(2, ZMod p))) := by
  rw [classRightAct_eq_iff_mul_inv_mem_classStabilizer, rightCoset_eq_iff, ← Subgroup.inv_mem_iff,
    mul_inv_rev, inv_inv]

/-- A single value `piQPerm p Q C` determines and is determined by the right coset of
`framePGL hp2 φ Q hQ` modulo `classStabilizer hp2 φ C`. -/
theorem piQPerm_apply_eq_iff_rightCoset_eq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (C : LeftAssocClass p) {Q₁ Q₂ : HurwitzQuaternion}
    (hQ₁ : ¬ ((p : ℤ) ∣ Q₁.normSq)) (hQ₂ : ¬ ((p : ℤ) ∣ Q₂.normSq)) :
    piQPerm p Q₁ C = piQPerm p Q₂ C ↔
      MulOpposite.op (framePGL hp2 φ Q₁ hQ₁) •
          (classStabilizer hp2 φ C : Set (PGL(2, ZMod p))) =
        MulOpposite.op (framePGL hp2 φ Q₂ hQ₂) •
          (classStabilizer hp2 φ C : Set (PGL(2, ZMod p))) := by
  rw [← classRightAct_framePGL hp2 φ hQ₁ C, ← classRightAct_framePGL hp2 φ hQ₂ C,
    classRightAct_eq_iff_rightCoset_eq]

private lemma rightActPGL_transitive {p : ℕ} [Fact p.Prime]
    (ℓ₁ ℓ₂ : ℙ (ZMod p) (Fin 2 → ZMod p)) :
    ∃ g : PGL(2, ZMod p), rightActPGL g ℓ₁ = ℓ₂ := by
  have std_to : ∀ ℓ : ℙ (ZMod p) (Fin 2 → ZMod p), ∃ g : PGL(2, ZMod p),
      rightActPGL g (Projectivization.mk (ZMod p) ![1, 0]
        (fun h ↦ one_ne_zero (congrFun h 0))) = ℓ := by
    intro ℓ
    set v := ℓ.rep; have hv : v ≠ 0 := Projectivization.rep_ne_zero ℓ
    have hℓ : Projectivization.mk (ZMod p) v hv = ℓ := Projectivization.mk_rep ℓ
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext k; fin_cases k <;> simp [h0, h1])
      set M : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.of ![v, ![1, 0]]
      have hdet : M.det ≠ 0 := by simp [M, Matrix.det_fin_two, h0, h1]
      refine ⟨Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet), ?_⟩
      rw [rightActPGL_mk, rightActGL_mk, ← hℓ, Projectivization.mk_eq_mk_iff]
      exact ⟨1, by ext j; simp [M, Matrix.vecMul, dotProduct, Fin.sum_univ_two]⟩
    · set M : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.of ![v, ![0, 1]]
      have hdet : M.det ≠ 0 := by simp [M, Matrix.det_fin_two, h0]
      refine ⟨Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet), ?_⟩
      rw [rightActPGL_mk, rightActGL_mk, ← hℓ, Projectivization.mk_eq_mk_iff]
      exact ⟨1, by ext j; simp [M, Matrix.vecMul, dotProduct, Fin.sum_univ_two]⟩
  obtain ⟨g₁, hg₁⟩ := std_to ℓ₁
  obtain ⟨g₂, hg₂⟩ := std_to ℓ₂
  refine ⟨g₁⁻¹ * g₂, ?_⟩
  rw [← hg₁, ← Equiv.Perm.mul_apply, ← rightActPGL_mul, mul_inv_cancel_left, hg₂]

/-- Orbit–stabilizer bijection between the right-coset space of `classStabilizer hp2 φ C` and
the projective line `ℙ (ZMod p) (Fin 2 → ZMod p)`. -/
noncomputable def rightRelStabilizerEquivProjLine {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (φ : Frame p) (C : LeftAssocClass p) :
    Quotient (QuotientGroup.rightRel (classStabilizer hp2 φ C)) ≃ ℙ (ZMod p) (Fin 2 → ZMod p) :=
  Equiv.ofBijective
    (Quotient.lift (fun g : PGL(2, ZMod p) ↦ rightActPGL g (rowLineEquiv hp2 φ C))
      (fun g₁ g₂ h ↦ by
        change (QuotientGroup.rightRel (classStabilizer hp2 φ C)).r g₁ g₂ at h
        rw [QuotientGroup.rightRel_apply] at h
        have hact : classRightAct hp2 φ g₂ C = classRightAct hp2 φ g₁ C :=
          (classRightAct_eq_iff_mul_inv_mem_classStabilizer hp2 φ C g₂ g₁).mpr h
        have hline := congrArg (rowLineEquiv hp2 φ) hact.symm
        simpa [rowLineEquiv_classRightAct] using hline))
    (⟨fun x y hxy ↦ by
      induction x using Quotient.ind with | _ g₁ =>
      induction y using Quotient.ind with | _ g₂ =>
      apply Quotient.sound
      change (QuotientGroup.rightRel (classStabilizer hp2 φ C)).r g₁ g₂
      rw [QuotientGroup.rightRel_apply, ← classRightAct_eq_iff_mul_inv_mem_classStabilizer]
      apply (rowLineEquiv hp2 φ).injective
      rw [rowLineEquiv_classRightAct, rowLineEquiv_classRightAct]
      exact hxy.symm,
     fun ℓ ↦ by
      obtain ⟨g, hg⟩ := rightActPGL_transitive (rowLineEquiv hp2 φ C) ℓ
      exact ⟨Quotient.mk _ g, hg⟩⟩ : Function.Bijective _)

/-- Evaluation of `rightRelStabilizerEquivProjLine` on a right coset representative `g`. -/
@[simp] theorem rightRelStabilizerEquivProjLine_mk {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (φ : Frame p) (C : LeftAssocClass p) (g : PGL(2, ZMod p)) :
    rightRelStabilizerEquivProjLine hp2 φ C (Quotient.mk _ g) =
      rightActPGL g (rowLineEquiv hp2 φ C) := by
  unfold rightRelStabilizerEquivProjLine
  rfl

/-- The stabilizer `classStabilizer hp2 φ C` has index `p + 1` in `PGL(2, ZMod p)`. -/
theorem index_classStabilizer {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (φ : Frame p)
    (C : LeftAssocClass p) : (classStabilizer hp2 φ C).index = p + 1 := by
  let e := (QuotientGroup.quotientRightRelEquivQuotientLeftRel (classStabilizer hp2 φ C)).symm.trans
    ((rightRelStabilizerEquivProjLine hp2 φ C).trans (rowLineEquiv hp2 φ).symm)
  rw [Subgroup.index, Nat.card_congr e, Nat.card_eq_fintype_card,
    card_leftAssocClass Fact.out hp2]

/-- `PGL(2, ZMod 3)` has cardinality `24`. -/
theorem card_pgl2_zmod3 : Nat.card (PGL(2, ZMod 3)) = 24 := by
  rw [TauCeti.natCard_PGL_fin_two (ZMod 3), ZMod.card]
  norm_num

/-- For `p = 3`, the stabilizer of any prime class has index `4` in `PGL(2, ZMod 3)`. -/
theorem index_classStabilizer_zmod3 (φ : Frame 3) (C : LeftAssocClass 3) :
    (classStabilizer (by decide) φ C).index = 4 :=
  index_classStabilizer (by decide) φ C

/-- For `p = 3`, the stabilizer of any prime class has cardinality `6`. -/
theorem card_classStabilizer_zmod3 (φ : Frame 3) (C : LeftAssocClass 3) :
    Nat.card (classStabilizer (by decide) φ C) = 6 := by
  have h := (classStabilizer (by decide) φ C).index_mul_card
  rw [index_classStabilizer_zmod3, card_pgl2_zmod3] at h
  omega

end Papers.arxiv_2608_01610
