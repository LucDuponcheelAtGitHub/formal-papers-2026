module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Humpherys, "Riccati Stability
   Without Auxiliary Matrices", arXiv:2609.06275, https://arxiv.org/abs/2609.06275v2. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.RobustControl.BoundedReal
public import Papers.arxiv_2609_06275.DelayStability

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Conic.SProcedure
import PaperLib.Optimization.Control.Controllability.Basic
import PaperLib.Optimization.Control.Riccati.ContinuousExistence
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Riccati Stability, Schur Complement, and Strict Bounded Real Reduction

This module formalizes the Schur-complement equivalence, Riccati stability, `B = 0` Lyapunov
reduction, resolvent family `G_{A,B}(ω)`, and Lemma 1.1 from Section 1
(lines 61–95) of Jeffrey Humpherys, *Riccati Stability Without Auxiliary Matrices*
(`arXiv:2609.06275v2`), building on `Papers.arxiv_2609_06275.DelayStability`:

1. **Schur complement & Riccati stability (`\eqref{eq:lmi}`, `\eqref{eq:ric}`)**: `riccatiOp`,
   `riccatiLMI_neg_iff_riccatiOp_neg`, `IsRiccatiStable`, `isRiccatiStable_iff_exists_lmi`, and
   `isRiccatiStable_zero_right_iff` (`IsRiccatiStable A 0 ↔ A.IsHurwitzStable`).
2. **Resolvent family & Lemma 1.1 (`\eqref{eq:G}`)**: `resolventFamily`
   (`(iω I - A)⁻¹ B = Matrix.freqResponseMatrix A B 1 0 ω`), symmetries, continuity, cocompact
   decay, `map_ofReal_cfcSqrt_of_posDef`, and the uniform/supremum equivalences
   `isRiccatiStable_iff_isHurwitzStable_and_exists_real_posDef_norm_lt` / `..._sSup_lt`.

## Main declarations

- `riccatiOp`, `riccatiOp_def`, `riccatiOp_apply`, `riccatiOp_zero_right`,
  `riccatiLMI_neg_iff_riccatiOp_neg`, `IsRiccatiStable`, `isRiccatiStable_def`,
  `isRiccatiStable_iff`, `isRiccatiStable_iff_exists_lmi`, `IsRiccatiStable.isHurwitzStable`,
  `IsRiccatiStable.tendsto_zero`, `isRiccatiStable_zero_right_iff`,
  `exists_isRiccatiStable_fin_two_witness`.
- `map_ofReal_cfcSqrt_of_posSemidef`, `map_ofReal_cfcSqrt_of_posDef`.
- `isUnit_I_smul_sub_ofReal_of_isHurwitzStable`, `resolventFamily`, `resolventFamily_def`,
  `resolventFamily_apply`, `resolventFamily_eq`, `resolventFamily_zero_right`,
  `resolventFamily_zero_freq`, `resolventFamily_neg_freq`, `resolventFamily_smul_right`,
  `resolventFamily_joint_smul`, `resolventFamily_joint_smul_div`, `resolventFamily_conj_units`,
  `continuous_resolventFamily_of_isHurwitzStable`, `norm_resolventFamily_le_of_isHurwitzStable`,
  `tendsto_resolventFamily_zero_cocompact`,
  `isRiccatiStable_iff_isHurwitzStable_and_exists_real_posDef_norm_lt`,
  `isRiccatiStable_iff_isHurwitzStable_and_exists_real_posDef_sSup_lt`.

## Source correspondence & errata

`arXiv:2609.06275v2`, Section 1 (lines 61–95 of `Riccati_final.tex`): `\label{eq:ric}` and `B = 0`
reduction (lines 61–68); `\label{eq:G}` and `\label{lem:brl}` (lines 70–95). Source
discrepancies: none.
-/

public section

noncomputable section

open Filter Matrix Set Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_06275

/-! ### 1. Schur Complement, Riccati Stability, and `B = 0` Reduction -/

section SchurAndRiccatiStability

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The continuous algebraic Riccati operator `Aᵀ P + P A + Q + P B Q⁻¹ Bᵀ P` (`\eqref{eq:ric}`). -/
def riccatiOp (A B P Q : Matrix n n ℝ) : Matrix n n ℝ :=
  Aᵀ * P + P * A + Q + P * B * Q⁻¹ * Bᵀ * P

/-- Definitional expansion of `riccatiOp`. -/
theorem riccatiOp_def (A B P Q : Matrix n n ℝ) :
    riccatiOp A B P Q = Aᵀ * P + P * A + Q + P * B * Q⁻¹ * Bᵀ * P := by
  rfl

/-- Entrywise evaluation of `riccatiOp`. -/
@[simp, grind =]
theorem riccatiOp_apply (A B P Q : Matrix n n ℝ) (i j : n) :
    riccatiOp A B P Q i j = (Aᵀ * P + P * A + Q + P * B * Q⁻¹ * Bᵀ * P) i j := by
  rfl

/-- When `B = 0`, `riccatiOp A 0 P Q` reduces to `Aᵀ * P + P * A + Q`. -/
@[simp]
theorem riccatiOp_zero_right (A P Q : Matrix n n ℝ) :
    riccatiOp A 0 P Q = Aᵀ * P + P * A + Q := by
  rw [riccatiOp_def]
  simp

/-- **Schur-complement equivalence (`\eqref{eq:lmi}` ↔ `\eqref{eq:ric}`, lines 61–64)**: for
symmetric `P` and positive-definite `Q`, `-riccatiLMI A B P Q ≻ 0` holds if and only if
`-riccatiOp A B P Q ≻ 0`. -/
theorem riccatiLMI_neg_iff_riccatiOp_neg (A B : Matrix n n ℝ) {P Q : Matrix n n ℝ}
    (hP : P.IsSymm) (hQ : Q.PosDef) :
    (-riccatiLMI A B P Q).PosDef ↔ (-riccatiOp A B P Q).PosDef := by
  have hPB : (P * B)ᵀ = Bᵀ * P := by rw [Matrix.transpose_mul, hP.eq]
  rw [riccatiLMI_def, riccatiOp_def, ← hPB,
    Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ hQ, hPB]
  simp only [Matrix.mul_assoc]

/-- Verriest's **Riccati stability** (`\eqref{eq:ric}`, line 65): the pair `(A, B)` is
Riccati-stable if there exist real positive-definite matrices `P ≻ 0` and `Q ≻ 0` satisfying
`-(Aᵀ P + P A + Q + P B Q⁻¹ Bᵀ P) ≻ 0`. -/
def IsRiccatiStable (A B : Matrix n n ℝ) : Prop :=
  ∃ P Q : Matrix n n ℝ, P.PosDef ∧ Q.PosDef ∧ (-riccatiOp A B P Q).PosDef

/-- Definitional expansion of `IsRiccatiStable`. -/
theorem isRiccatiStable_def (A B : Matrix n n ℝ) :
    IsRiccatiStable A B =
      ∃ P Q : Matrix n n ℝ, P.PosDef ∧ Q.PosDef ∧ (-riccatiOp A B P Q).PosDef := by
  rfl

/-- Characterization of `IsRiccatiStable`. -/
@[simp, grind =]
theorem isRiccatiStable_iff (A B : Matrix n n ℝ) :
    IsRiccatiStable A B ↔
      ∃ P Q : Matrix n n ℝ, P.PosDef ∧ Q.PosDef ∧ (-riccatiOp A B P Q).PosDef := by
  rfl

/-- Equivalent block-LMI characterization of `IsRiccatiStable` via `riccatiLMI`. -/
theorem isRiccatiStable_iff_exists_lmi (A B : Matrix n n ℝ) :
    IsRiccatiStable A B ↔
      ∃ P Q : Matrix n n ℝ, P.PosDef ∧ Q.PosDef ∧ (-riccatiLMI A B P Q).PosDef :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun hP ↦ and_congr_right fun hQ ↦
    (riccatiLMI_neg_iff_riccatiOp_neg A B hP.isHermitian.isSymm hQ).symm

/-- If `(A, B)` is Riccati-stable, then `A` is Hurwitz stable. -/
theorem IsRiccatiStable.isHurwitzStable {A B : Matrix n n ℝ} (h : IsRiccatiStable A B) :
    A.IsHurwitzStable := by
  obtain ⟨P, Q, hP, hQ, hRic⟩ := h
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  have hQinv_psd : Q⁻¹.PosSemidef := hQ.inv.posSemidef
  have hB_psd : (P * B * Q⁻¹ * Bᵀ * P).PosSemidef := by
    have heq : P * B * Q⁻¹ * Bᵀ * P = (Bᵀ * P)ᴴ * Q⁻¹ * (Bᵀ * P) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, hPsymm.eq,
        Matrix.transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [heq]
    exact hQinv_psd.conjTranspose_mul_mul_same (Bᵀ * P)
  have hL : (-(Aᵀ * P + P * A)).PosDef := by
    have hsplit : -(Aᵀ * P + P * A) =
        (-riccatiOp A B P Q) + (Q + P * B * Q⁻¹ * Bᵀ * P) := by
      rw [riccatiOp_def]; abel
    rw [hsplit]
    exact hRic.add_posSemidef (hQ.posSemidef.add hB_psd)
  exact Matrix.isHurwitzStable_of_posDef_lyapunov hP hL

/-- Every Riccati-stable pair `(A, B)` yields delay-independent asymptotic stability `x(t) → 0`
as `t → ∞` for all delays `τ ≥ 0`. -/
theorem IsRiccatiStable.tendsto_zero {A B : Matrix n n ℝ} (h : IsRiccatiStable A B)
    {τ : ℝ} (hτ : 0 ≤ τ) {x : ℝ → n → ℝ} (hx : IsDelaySol A B τ x) :
    Tendsto x atTop (nhds 0) := by
  obtain ⟨P, Q, hP, hQ, hLMI⟩ := (isRiccatiStable_iff_exists_lmi A B).mp h
  exact tendsto_zero_of_riccatiLMI_neg hP hQ hLMI hτ hx

private lemma exists_posDef_lyapunov_neg_of_isHurwitzStable {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) :
    ∃ P : Matrix n n ℝ, P.PosDef ∧ (-(Aᵀ * P + P * A)).PosDef := by
  have hctrl : Aᵀ.IsControllable (1 : Matrix n n ℝ) := by
    rw [Matrix.isControllable_iff_forall_exists_control_zero]
    intro x
    exact ⟨1, fun _ ↦ x, by simp [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero]⟩
  refine ⟨Matrix.infiniteControllabilityGramian Aᵀ 1,
    hA.transpose.posDef_infiniteControllabilityGramian hctrl, ?_⟩
  have hlyap : Aᵀ * Matrix.infiniteControllabilityGramian Aᵀ (1 : Matrix n n ℝ) +
      Matrix.infiniteControllabilityGramian Aᵀ (1 : Matrix n n ℝ) * A = -1 := by
    simpa [Matrix.transpose_transpose] using
      hA.transpose.mul_infiniteControllabilityGramian_add_mul_transpose (1 : Matrix n n ℝ)
  rw [hlyap, neg_neg]
  exact Matrix.PosDef.one

/-- **`B = 0` Lyapunov reduction (lines 67–68)**: the pair `(A, 0)` is Riccati-stable if and only
if `A` is Hurwitz stable. -/
theorem isRiccatiStable_zero_right_iff (A : Matrix n n ℝ) :
    IsRiccatiStable A 0 ↔ A.IsHurwitzStable := by
  refine ⟨fun h ↦ h.isHurwitzStable, fun hA ↦ ?_⟩
  obtain ⟨P, hP, hL⟩ := exists_posDef_lyapunov_neg_of_isHurwitzStable hA
  refine ⟨P, (1 / 2 : ℝ) • (-(Aᵀ * P + P * A)), hP, hL.smul (by norm_num), ?_⟩
  have hneg : -riccatiOp A 0 P ((1 / 2 : ℝ) • (-(Aᵀ * P + P * A))) =
      (1 / 2 : ℝ) • (-(Aᵀ * P + P * A)) := by
    rw [riccatiOp_zero_right]; ext i j
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hneg]
  exact hL.smul (by norm_num)

/-- Non-vacuity witness on `Fin 2`: `A = (-2 : ℝ) • 1` and `B = 1` are Riccati-stable with
`P = 1` and `Q = 1`. -/
theorem exists_isRiccatiStable_fin_two_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, IsRiccatiStable A B := by
  refine ⟨(-2 : ℝ) • 1, 1, 1, 1, Matrix.PosDef.one, Matrix.PosDef.one, ?_⟩
  have hneg : -riccatiOp ((-2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 1 1 =
      (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [riccatiOp_def]; ext i j
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.mul_one, Matrix.one_mul,
      Matrix.transpose_smul, Matrix.transpose_one, inv_one, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hneg]
  exact Matrix.PosDef.one.smul zero_lt_two

end SchurAndRiccatiStability

/-! ### 2. Compatibility of `CFC.sqrt` with `Complex.ofReal` -/

section CfcSqrtOfReal

variable {n : Type*} [Fintype n]

/-- Compatibility of `CFC.sqrt` with entrywise real-to-complex embedding `Complex.ofReal` for
positive-semidefinite real matrices. -/
theorem map_ofReal_cfcSqrt_of_posSemidef {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) :
    let _ : DecidableEq n := Classical.decEq n
    (CFC.sqrt Q).map Complex.ofReal = CFC.sqrt (Q.map Complex.ofReal) := by
  classical
  dsimp only
  set S : Matrix n n ℝ := CFC.sqrt Q
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)
  have hSS : S * S = Q := CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  set Sc : Matrix n n ℂ := S.map Complex.ofReal
  have hSc_herm : Sc.IsHermitian := by
    ext i j
    simp [Sc, Matrix.conjTranspose_apply, Complex.conj_ofReal, hS_psd.isHermitian.isSymm.apply]
  have hSc_psd : Sc.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hSc_herm fun v ↦ ?_
    let x : n → ℝ := fun i ↦ (v i).re
    let y : n → ℝ := fun i ↦ (v i).im
    have hre : (star v ⬝ᵥ (Sc *ᵥ v)).re = x ⬝ᵥ (S *ᵥ x) + y ⬝ᵥ (S *ᵥ y) := by
      simp only [Sc, dotProduct, mulVec, Pi.star_apply, Complex.star_def, Matrix.map_apply,
        Complex.re_sum, Finset.mul_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, neg_mul, sub_neg_eq_add,
        ← Finset.sum_add_distrib, Complex.im_ofReal_mul, x, y]
    have him : (star v ⬝ᵥ (Sc *ᵥ v)).im = 0 := by
      rw [← Complex.conj_eq_iff_im]
      calc star (star v ⬝ᵥ (Sc *ᵥ v))
          = star (Sc *ᵥ v) ⬝ᵥ v := by rw [Matrix.star_dotProduct, star_star]
        _ = (star v ᵥ* Scᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
        _ = star v ⬝ᵥ (Sc *ᵥ v) := by rw [hSc_herm.eq, ← Matrix.dotProduct_mulVec]
    rw [RCLike.nonneg_iff, RCLike.re_to_complex, RCLike.im_to_complex]
    refine ⟨?_, him⟩
    have hnn (z : n → ℝ) : 0 ≤ z ⬝ᵥ (S *ᵥ z) := by
      simpa only [star_trivial] using hS_psd.dotProduct_mulVec_nonneg z
    rw [hre]
    exact add_nonneg (hnn x) (hnn y)
  have hSc_sq : Sc ^ 2 = Q.map Complex.ofReal := by
    rw [sq]
    ext i j
    simpa [Sc, Matrix.mul_apply] using congrArg (fun M : Matrix n n ℝ ↦ (M i j : ℂ)) hSS
  rw [← hSc_sq, CFC.sqrt_sq Sc hSc_psd.nonneg]

/-- Compatibility of `CFC.sqrt` with `Complex.ofReal` for positive-definite real matrices. -/
theorem map_ofReal_cfcSqrt_of_posDef {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    let _ : DecidableEq n := Classical.decEq n
    (CFC.sqrt Q).map Complex.ofReal = CFC.sqrt (Q.map Complex.ofReal) :=
  map_ofReal_cfcSqrt_of_posSemidef hQ.posSemidef

end CfcSqrtOfReal

/-! ### 3. Resolvent Family `G_{A,B}(ω)` and Lemma 1.1 -/

section ResolventFamilyAndLemma11

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a Hurwitz-stable matrix `A : Matrix n n ℝ`, `i ω • 1 - A` is invertible in `Matrix n n ℂ`
at every real frequency `ω : ℝ`. -/
theorem isUnit_I_smul_sub_ofReal_of_isHurwitzStable {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (ω : ℝ) :
    IsUnit ((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - A.map Complex.ofReal) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  by_contra hne
  have hv : x - y ≠ 0 := sub_ne_zero.mpr hne
  have h0 : ((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - A.map Complex.ofReal) *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at h0
  have hlt := (Matrix.isHurwitzStable_iff_forall_eigenvector A).mp hA
    (Complex.I * (ω : ℂ)) (x - y) hv h0.symm
  simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, lt_self_iff_false] at hlt

/-- The imaginary-axis resolvent family `G_{A,B}(ω) = (iω I - A)⁻¹ B` (`\eqref{eq:G}`). -/
def resolventFamily (A B : Matrix n n ℝ) (ω : ℝ) : Matrix n n ℂ :=
  Matrix.freqResponseMatrix A B (1 : Matrix n n ℝ) 0 ω

/-- Definitional expansion of `resolventFamily`. -/
theorem resolventFamily_def (A B : Matrix n n ℝ) :
    resolventFamily A B = fun ω ↦ Matrix.freqResponseMatrix A B (1 : Matrix n n ℝ) 0 ω := by
  rfl

/-- Entrywise evaluation of `resolventFamily`. -/
@[simp, grind =]
theorem resolventFamily_apply (A B : Matrix n n ℝ) (ω : ℝ) (i j : n) :
    resolventFamily A B ω i j =
      (((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ *
        (B.map Complex.ofReal)) i j := by
  rw [resolventFamily_def]
  dsimp only
  rw [Matrix.freqResponseMatrix_def, Matrix.transferMatrix_def]
  have h1 : (1 : Matrix n n ℝ).map (algebraMap ℝ ℂ) = 1 :=
    Matrix.map_one (algebraMap ℝ ℂ) (map_zero _) (map_one _)
  have h0 : (0 : Matrix n n ℝ).map (algebraMap ℝ ℂ) = 0 := Matrix.map_zero _ (map_zero _)
  rw [h1, h0, Matrix.one_mul, add_zero]
  rfl

/-- Matrix identity `G_{A,B}(ω) = (iω I - A)⁻¹ B`. -/
theorem resolventFamily_eq (A B : Matrix n n ℝ) (ω : ℝ) :
    resolventFamily A B ω =
      ((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ *
        (B.map Complex.ofReal) := by
  ext i j; simp

/-- When `B = 0`, `G_{A,0}(ω) = 0`. -/
@[simp]
theorem resolventFamily_zero_right (A : Matrix n n ℝ) (ω : ℝ) :
    resolventFamily A 0 ω = 0 := by
  simp [resolventFamily_eq]

/-- At zero frequency `ω = 0`, `G_{A,B}(0) = (-A)⁻¹ B`. -/
theorem resolventFamily_zero_freq (A B : Matrix n n ℝ) :
    resolventFamily A B 0 = (-A.map Complex.ofReal)⁻¹ * (B.map Complex.ofReal) := by
  simp [resolventFamily_eq]

/-- Conjugate symmetry `G_{A,B}(-ω) = conj G_{A,B}(ω)` for real matrices `A, B`. -/
theorem resolventFamily_neg_freq (A B : Matrix n n ℝ) (ω : ℝ) :
    resolventFamily A B (-ω) = (resolventFamily A B ω).map star := by
  set R : Matrix n n ℂ := (Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - A.map Complex.ofReal
  have hRneg : (Complex.I * ((-ω : ℝ) : ℂ)) • (1 : Matrix n n ℂ) - A.map Complex.ofReal =
      R.map (starRingEnd ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [R, hij, Complex.conj_ofReal]
  have hBmap : B.map Complex.ofReal = (B.map Complex.ofReal).map (starRingEnd ℂ) := by
    ext i j; simp [Complex.conj_ofReal]
  have hinv : (R.map (starRingEnd ℂ))⁻¹ = (R⁻¹).map (starRingEnd ℂ) := by
    rw [Matrix.inv_def, Matrix.inv_def]
    simp only [Ring.inverse_eq_inv, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      ← RingHom.map_adjugate]
    ext i j; simp [RingHom.mapMatrix_apply]
  rw [resolventFamily_eq, resolventFamily_eq, hRneg, hBmap, hinv]
  ext i j; simp [R, Matrix.mul_apply]

/-- Right-scaling linearity `G_{A, c B}(ω) = c G_{A,B}(ω)`. -/
theorem resolventFamily_smul_right (A B : Matrix n n ℝ) (c : ℝ) (ω : ℝ) :
    resolventFamily A (c • B) ω = (c : ℂ) • resolventFamily A B ω := by
  have hB : (c • B).map Complex.ofReal = (c : ℂ) • B.map Complex.ofReal := by
    ext i j; simp
  rw [resolventFamily_eq, resolventFamily_eq, hB, Matrix.mul_smul]

private lemma matrix_inv_smul_ne_zero (M : Matrix n n ℂ) {c : ℂ} (hc : c ≠ 0) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hM : IsUnit M.det
  · let _ : Invertible c := invertibleOfNonzero hc
    simpa [invOf_eq_inv] using Matrix.inv_smul M c hM
  · have hnot : ¬ IsUnit (c • M).det := by
      rw [Matrix.det_smul]
      intro hprod
      have hpow : IsUnit (c ^ Fintype.card n) := (pow_ne_zero (Fintype.card n) hc).isUnit
      exact hM (IsUnit.mul_iff.mp hprod).2
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hnot, Matrix.nonsing_inv_apply_not_isUnit _ hM,
      smul_zero]

/-- Joint scaling invariance `G_{c A, c B}(c ω) = G_{A,B}(ω)` for `c ≠ 0`. -/
theorem resolventFamily_joint_smul (A B : Matrix n n ℝ) {c : ℝ} (hc : c ≠ 0) (ω : ℝ) :
    resolventFamily (c • A) (c • B) (c * ω) = resolventFamily A B ω := by
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hA : (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by ext i j; simp
  have hB : (c • B).map Complex.ofReal = (c : ℂ) • B.map Complex.ofReal := by ext i j; simp
  set R : Matrix n n ℂ := (Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - A.map Complex.ofReal
  have hR : (Complex.I * ((c * ω : ℝ) : ℂ)) • (1 : Matrix n n ℂ) - (c • A).map Complex.ofReal =
      (c : ℂ) • R := by
    rw [hA]
    ext i j
    by_cases hij : i = j <;> simp [R, hij]
    ring
  rw [resolventFamily_eq, resolventFamily_eq, hR, hB, matrix_inv_smul_ne_zero R hcC,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hcC, one_smul]

/-- **Remark 3.4 (`Riccati_final.tex`:308)**: `G_{α A, α B}(ω) = G_{A, B}(ω / α)` for `α ≠ 0`. -/
theorem resolventFamily_joint_smul_div (A B : Matrix n n ℝ) {α : ℝ} (hα : α ≠ 0) (ω : ℝ) :
    resolventFamily (α • A) (α • B) ω = resolventFamily A B (ω / α) := by
  simpa [mul_div_cancel₀ ω hα] using resolventFamily_joint_smul A B hα (ω / α)

/-- Basis-change equivariance `G_{U A U⁻¹, U B U⁻¹}(ω) = U G_{A,B}(ω) U⁻¹` for
`U : Matrix.GeneralLinearGroup n ℝ`. -/
theorem resolventFamily_conj_units (A B : Matrix n n ℝ) (U : Matrix.GeneralLinearGroup n ℝ)
    (ω : ℝ) :
    resolventFamily ((U : Matrix n n ℝ) * A * (U⁻¹ : Matrix n n ℝ))
        ((U : Matrix n n ℝ) * B * (U⁻¹ : Matrix n n ℝ)) ω =
      ((U : Matrix n n ℝ).map Complex.ofReal) * resolventFamily A B ω *
        ((U⁻¹ : Matrix n n ℝ).map Complex.ofReal) := by
  set Uc : Matrix n n ℂ := (U : Matrix n n ℝ).map Complex.ofReal
  set Uic : Matrix n n ℂ := (U⁻¹ : Matrix n n ℝ).map Complex.ofReal
  have hmapMul : ∀ X Y : Matrix n n ℝ,
      (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := fun X Y ↦ by
    ext i j; simp [Matrix.mul_apply]
  have hmapOne : (1 : Matrix n n ℝ).map Complex.ofReal = 1 :=
    Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one
  have hUU : Uc * Uic = 1 := by
    rw [← hmapMul, show (U : Matrix n n ℝ) * (U⁻¹ : Matrix n n ℝ) = 1 from by
      exact_mod_cast Units.mul_inv U, hmapOne]
  have hUU' : Uic * Uc = 1 := by
    rw [← hmapMul, show (U⁻¹ : Matrix n n ℝ) * (U : Matrix n n ℝ) = 1 from by
      exact_mod_cast Units.inv_mul U, hmapOne]
  have hA : ((U : Matrix n n ℝ) * A * (U⁻¹ : Matrix n n ℝ)).map Complex.ofReal =
      Uc * A.map Complex.ofReal * Uic := by rw [hmapMul, hmapMul]
  have hB : ((U : Matrix n n ℝ) * B * (U⁻¹ : Matrix n n ℝ)).map Complex.ofReal =
      Uc * B.map Complex.ofReal * Uic := by rw [hmapMul, hmapMul]
  set R : Matrix n n ℂ := (Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - A.map Complex.ofReal
  have hR : (Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) -
      ((U : Matrix n n ℝ) * A * (U⁻¹ : Matrix n n ℝ)).map Complex.ofReal = Uc * R * Uic := by
    rw [hA]
    calc (Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - Uc * A.map Complex.ofReal * Uic
        = (Complex.I * (ω : ℂ)) • (Uc * 1 * Uic) - Uc * A.map Complex.ofReal * Uic := by
          rw [Matrix.mul_one, hUU]
      _ = Uc * R * Uic := by
          simp only [R, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul]
  have hRinv : (Uc * R * Uic)⁻¹ = Uc * R⁻¹ * Uic := by
    by_cases hRdet : IsUnit R.det
    · refine Matrix.inv_eq_left_inv ?_
      calc (Uc * R⁻¹ * Uic) * (Uc * R * Uic)
          = Uc * R⁻¹ * (Uic * Uc) * R * Uic := by simp only [Matrix.mul_assoc]
        _ = Uc * (R⁻¹ * R) * Uic := by rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.nonsing_inv_mul R hRdet, Matrix.mul_one, hUU]
    · have hconj_not_det : ¬ IsUnit (Uc * R * Uic).det := by
        rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUU,
          Matrix.det_one, one_mul]
        exact hRdet
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hconj_not_det,
        Matrix.nonsing_inv_apply_not_isUnit _ hRdet, Matrix.mul_zero, Matrix.zero_mul]
  rw [resolventFamily_eq, resolventFamily_eq, hR, hRinv, hB]
  calc (Uc * R⁻¹ * Uic) * (Uc * B.map Complex.ofReal * Uic)
      = Uc * R⁻¹ * (Uic * Uc) * B.map Complex.ofReal * Uic := by simp only [Matrix.mul_assoc]
    _ = Uc * (R⁻¹ * B.map Complex.ofReal) * Uic := by
        rw [hUU', Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Continuity of the resolvent family `ω ↦ G_{A,B}(ω)` on `ℝ` when `A` is Hurwitz stable. -/
theorem continuous_resolventFamily_of_isHurwitzStable {A B : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) : Continuous (resolventFamily A B) := by
  let R : ℝ → Matrix n n ℂ :=
    fun ω ↦ (Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - A.map Complex.ofReal
  have hR_cont : Continuous R :=
    ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const).sub continuous_const
  have hdet_ne : ∀ ω : ℝ, (R ω).det ≠ 0 := fun ω ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (isUnit_I_smul_sub_ofReal_of_isHurwitzStable hA ω)).ne_zero
  have hinv_cont : Continuous fun ω : ℝ ↦ (R ω)⁻¹ := by
    have heq : (fun ω : ℝ ↦ (R ω)⁻¹) = fun ω ↦ ((R ω).det)⁻¹ • (R ω).adjugate := by
      funext ω; rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    exact (hR_cont.matrix_det.inv₀ hdet_ne).smul hR_cont.matrix_adjugate
  have heqG : resolventFamily A B = fun ω : ℝ ↦ (R ω)⁻¹ * B.map Complex.ofReal :=
    funext fun ω ↦ resolventFamily_eq A B ω
  rw [heqG]
  exact hinv_cont.mul continuous_const

/-- High-frequency decay bound for the resolvent family when `A` is Hurwitz stable:
for `|ω| > ‖A‖₂`, `‖G_{A,B}(ω)‖₂ ≤ ‖I‖₂ ‖B‖₂ / (|ω| - ‖A‖₂)`. -/
theorem norm_resolventFamily_le_of_isHurwitzStable {A B : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) {ω : ℝ} (hω : ‖A.map Complex.ofReal‖ < |ω|) :
    ‖resolventFamily A B ω‖ ≤
      ‖(1 : Matrix n n ℂ)‖ * ‖B.map Complex.ofReal‖ / (|ω| - ‖A.map Complex.ofReal‖) := by
  set M : Matrix n n ℂ := A.map Complex.ofReal
  set R : Matrix n n ℂ := (Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - M
  have hRdet : IsUnit R.det :=
    (Matrix.isUnit_iff_isUnit_det R).mp (isUnit_I_smul_sub_ofReal_of_isHurwitzStable hA ω)
  have hRRinv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hRdet
  have hId : (Complex.I * (ω : ℂ)) • R⁻¹ = 1 + M * R⁻¹ := by
    calc (Complex.I * (ω : ℂ)) • R⁻¹
        = ((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ)) * R⁻¹ := by
          rw [Matrix.smul_mul, Matrix.one_mul]
      _ = (R + M) * R⁻¹ := by simp [R]
      _ = 1 + M * R⁻¹ := by rw [Matrix.add_mul, hRRinv]
  have hnorm_lhs : ‖(Complex.I * (ω : ℂ)) • R⁻¹‖ = |ω| * ‖R⁻¹‖ := by
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_rhs : ‖1 + M * R⁻¹‖ ≤ ‖(1 : Matrix n n ℂ)‖ + ‖M‖ * ‖R⁻¹‖ :=
    (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le M R⁻¹))
  rw [hId] at hnorm_lhs
  have hRinv : ‖R⁻¹‖ ≤ ‖(1 : Matrix n n ℂ)‖ / (|ω| - ‖M‖) :=
    (le_div_iff₀ (sub_pos.mpr hω)).mpr (by linarith)
  have hG : ‖resolventFamily A B ω‖ ≤ ‖R⁻¹‖ * ‖B.map Complex.ofReal‖ := by
    rw [resolventFamily_eq]; exact norm_mul_le _ _
  calc ‖resolventFamily A B ω‖
      ≤ ‖R⁻¹‖ * ‖B.map Complex.ofReal‖ := hG
    _ ≤ (‖(1 : Matrix n n ℂ)‖ / (|ω| - ‖M‖)) * ‖B.map Complex.ofReal‖ :=
        mul_le_mul_of_nonneg_right hRinv (norm_nonneg _)
    _ = ‖(1 : Matrix n n ℂ)‖ * ‖B.map Complex.ofReal‖ / (|ω| - ‖M‖) := by ring

/-- Vanishing of the resolvent family at infinity (`G_{A,B}(ω) → 0` as `|ω| → ∞`) whenever `A` is
Hurwitz stable. -/
theorem tendsto_resolventFamily_zero_cocompact {A B : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) :
    Tendsto (resolventFamily A B) (cocompact ℝ) (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h_abs : Tendsto (fun ω : ℝ ↦ |ω|) (cocompact ℝ) atTop :=
    (tendsto_norm_cocompact_atTop : Tendsto norm (cocompact ℝ) atTop).congr
      fun ω ↦ Real.norm_eq_abs ω
  have h_den : Tendsto (fun ω : ℝ ↦ |ω| - ‖A.map Complex.ofReal‖) (cocompact ℝ) atTop :=
    Filter.tendsto_atTop.mpr fun b ↦
      (h_abs.eventually_ge_atTop (b + ‖A.map Complex.ofReal‖)).mono fun ω hω ↦ by linarith
  have h_bound_lim : Tendsto (fun ω : ℝ ↦
      ‖(1 : Matrix n n ℂ)‖ * ‖B.map Complex.ofReal‖ / (|ω| - ‖A.map Complex.ofReal‖))
      (cocompact ℝ) (nhds 0) :=
    tendsto_const_nhds.div_atTop h_den
  refine squeeze_zero' (Eventually.of_forall fun ω ↦ norm_nonneg _) ?_ h_bound_lim
  filter_upwards [h_abs.eventually_gt_atTop ‖A.map Complex.ofReal‖] with ω hω
  exact norm_resolventFamily_le_of_isHurwitzStable hA hω

private lemma map_ofReal_inv_cfcSqrt_of_posDef {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ((CFC.sqrt Q)⁻¹).map Complex.ofReal = (CFC.sqrt (Q.map Complex.ofReal))⁻¹ := by
  set S : Matrix n n ℝ := CFC.sqrt Q
  have hSS : S * S = Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  have hS_det : IsUnit S.det := by
    have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
    have hmul : S.det * S.det = Q.det := by rw [← Matrix.det_mul, hSS]
    rw [← hmul] at hQ_det
    exact isUnit_of_mul_isUnit_left hQ_det
  rw [← map_ofReal_cfcSqrt_of_posDef hQ]
  refine (Matrix.inv_eq_left_inv ?_).symm
  have hmul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det
  ext i j
  by_cases hij : i = j <;>
    simpa [S, Matrix.mul_apply, Matrix.one_apply, hij] using
      congrArg (fun M : Matrix n n ℝ ↦ (M i j : ℂ)) hmul

private lemma cfcSqrt_mul_resolventFamily_mul_inv_eq (A B : Matrix n n ℝ)
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) (ω : ℝ) :
    CFC.sqrt (Q.map Complex.ofReal) * resolventFamily A B ω *
        (CFC.sqrt (Q.map Complex.ofReal))⁻¹ =
      Matrix.freqResponseMatrix A (B * (CFC.sqrt Q)⁻¹) (CFC.sqrt Q) 0 ω := by
  rw [← map_ofReal_inv_cfcSqrt_of_posDef hQ, ← map_ofReal_cfcSqrt_of_posDef hQ,
    resolventFamily_eq, Matrix.freqResponseMatrix_def, Matrix.transferMatrix_def]
  have hB : (B * (CFC.sqrt Q)⁻¹).map (algebraMap ℝ ℂ) =
      B.map Complex.ofReal * ((CFC.sqrt Q)⁻¹).map Complex.ofReal := by
    ext i j; simp [Matrix.mul_apply]
  have h0 : (0 : Matrix n n ℝ).map (algebraMap ℝ ℂ) = 0 := Matrix.map_zero _ (map_zero _)
  rw [hB, h0, add_zero]
  simp only [Matrix.mul_assoc]
  rfl

private lemma neg_brlMatrix_weighted_posDef_iff (A B : Matrix n n ℝ)
    {P Q : Matrix n n ℝ} (hP : P.IsSymm) (hQ : Q.PosDef) :
    (-Matrix.brlMatrix A (B * (CFC.sqrt Q)⁻¹) (CFC.sqrt Q) 0 1 P).PosDef ↔
      (-riccatiOp A B P Q).PosDef := by
  set S : Matrix n n ℝ := CFC.sqrt Q
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)
  have hS_symm : S.IsSymm := hS_psd.isHermitian.isSymm
  have hSS : S * S = Q := CFC.sqrt_mul_sqrt_self Q hQ.posSemidef.nonneg
  have hS_det : IsUnit S.det := by
    have hQ_det : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
    have hmul : S.det * S.det = Q.det := by rw [← Matrix.det_mul, hSS]
    rw [← hmul] at hQ_det
    exact isUnit_of_mul_isUnit_left hQ_det
  have hSinv_symm : S⁻¹.IsSymm := hS_symm.inv
  have hSTS : Sᵀ * S = Q := by rw [hS_symm.eq, hSS]
  have hSinv_sq : S⁻¹ * S⁻¹ = Q⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_ |>.symm
    calc (S⁻¹ * S⁻¹) * Q = S⁻¹ * (S⁻¹ * S) * S := by rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul S hS_det, Matrix.mul_one,
          Matrix.nonsing_inv_mul S hS_det]
  have hPB_tr : (P * (B * S⁻¹))ᵀ = (B * S⁻¹)ᵀ * P := by rw [Matrix.transpose_mul, hP.eq]
  have hbrl_eq : Matrix.brlMatrix A (B * S⁻¹) S 0 1 P =
      Matrix.fromBlocks (P * A + Aᵀ * P + Q) (P * (B * S⁻¹)) (P * (B * S⁻¹))ᵀ (-1) := by
    rw [Matrix.brlMatrix_def, hSTS, hPB_tr]
    simp
  rw [hbrl_eq, Matrix.neg_fromBlocks_posDef_iff_of_posDef₂₂ _ _ Matrix.PosDef.one,
    inv_one, Matrix.mul_one, hPB_tr, Matrix.transpose_mul, hSinv_symm.eq, riccatiOp_def]
  have hschur : P * A + Aᵀ * P + Q + P * (B * S⁻¹) * (S⁻¹ * Bᵀ * P) =
      Aᵀ * P + P * A + Q + P * B * Q⁻¹ * Bᵀ * P := by
    calc P * A + Aᵀ * P + Q + P * (B * S⁻¹) * (S⁻¹ * Bᵀ * P)
        = (Aᵀ * P + P * A + Q) + P * B * (S⁻¹ * S⁻¹) * Bᵀ * P := by
          rw [add_comm (P * A) (Aᵀ * P)]; simp only [Matrix.mul_assoc]
      _ = Aᵀ * P + P * A + Q + P * B * Q⁻¹ * Bᵀ * P := by rw [hSinv_sq]
  rw [hschur]

private lemma exists_compact_lt_of_tendsto_conj_cocompact {A B : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (S₁ S₂ : Matrix n n ℂ) {c : ℝ} (hc : 0 < c) :
    ∃ K : Set ℝ, IsCompact K ∧ ∀ ω ∉ K, ‖S₁ * resolventFamily A B ω * S₂‖ < c := by
  have hcont : Continuous fun M : Matrix n n ℂ ↦ ‖S₁ * M * S₂‖ :=
    ((continuous_const.mul continuous_id).mul continuous_const).norm
  have h0 : Tendsto (fun M : Matrix n n ℂ ↦ ‖S₁ * M * S₂‖) (nhds 0) (nhds 0) := by
    simpa only [Matrix.mul_zero, Matrix.zero_mul, norm_zero] using
      (hcont.continuousAt (x := (0 : Matrix n n ℂ))).tendsto
  have hev : ∀ᶠ ω in cocompact ℝ, ‖S₁ * resolventFamily A B ω * S₂‖ < c :=
    (tendsto_nhds.mp (h0.comp (tendsto_resolventFamily_zero_cocompact hA)))
      (Set.Iio c) isOpen_Iio hc
  obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact'.mp hev
  exact ⟨K, hK_comp, fun ω hω ↦ by by_contra hge; exact hω (hK_sub hge)⟩

/-- **Lemma 1.1 (`\label{lem:brl}`, lines 79–95, uniform bound form)**: the pair `(A, B)` is
Riccati-stable if and only if `A` is Hurwitz stable and there exists a real positive-definite
matrix `Q ≻ 0` such that `‖Q^{1/2} G_{A,B}(ω) Q^{-1/2}‖₂ ≤ γ < 1` uniformly in `ω ∈ ℝ`. -/
theorem isRiccatiStable_iff_isHurwitzStable_and_exists_real_posDef_norm_lt
    (A B : Matrix n n ℝ) :
    IsRiccatiStable A B ↔
      A.IsHurwitzStable ∧
        ∃ Q : Matrix n n ℝ, Q.PosDef ∧ ∃ γ : ℝ, γ < 1 ∧
          ∀ ω : ℝ, ‖CFC.sqrt (Q.map Complex.ofReal) * resolventFamily A B ω *
            (CFC.sqrt (Q.map Complex.ofReal))⁻¹‖ ≤ γ := by
  refine ⟨?_, ?_⟩
  · intro hRic
    obtain ⟨P, Q, hP, hQ, hRicOp⟩ := hRic
    have hBRL : (-Matrix.brlMatrix A (B * (CFC.sqrt Q)⁻¹) (CFC.sqrt Q) 0 1 P).PosDef :=
      (neg_brlMatrix_weighted_posDef_iff A B hP.isHermitian.isSymm hQ).mpr hRicOp
    obtain ⟨hA, δ, hδ_mem, hPoint⟩ :=
      (Matrix.boundedReal_iff_exists_posDef_brlMatrix (γ := 1) zero_lt_one).mpr ⟨P, hP, hBRL⟩
    refine ⟨hA, Q, hQ, 1 - δ, by linarith [hδ_mem.1], fun ω ↦ ?_⟩
    rw [cfcSqrt_mul_resolventFamily_mul_inv_eq A B hQ ω]
    exact hPoint ω
  · rintro ⟨hA, Q, hQ, γ, hγ, hbound⟩
    have hγ_nn : 0 ≤ γ := (norm_nonneg _).trans (hbound 0)
    have hδ_mem : (1 - γ) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    obtain ⟨P, hP, hBRL⟩ :=
      (Matrix.boundedReal_iff_exists_posDef_brlMatrix (γ := 1) zero_lt_one).mp
        ⟨hA, (1 - γ) / 2, hδ_mem, fun ω ↦ by
          rw [← cfcSqrt_mul_resolventFamily_mul_inv_eq A B hQ ω]
          exact (hbound ω).trans (by linarith)⟩
    exact ⟨P, Q, hP, hQ,
      (neg_brlMatrix_weighted_posDef_iff A B hP.isHermitian.isSymm hQ).mp hBRL⟩

/-- **Lemma 1.1 (`\label{lem:brl}`, lines 79–95, supremum form `\eqref{eq:metric}`)**: the pair
`(A, B)` is Riccati-stable if and only if `A` is Hurwitz stable and there exists a real
positive-definite matrix `Q ≻ 0` such that
`sup_{ω ∈ ℝ} ‖Q^{1/2} G_{A,B}(ω) Q^{-1/2}‖₂ < 1`. -/
theorem isRiccatiStable_iff_isHurwitzStable_and_exists_real_posDef_sSup_lt
    (A B : Matrix n n ℝ) :
    IsRiccatiStable A B ↔
      A.IsHurwitzStable ∧
        ∃ Q : Matrix n n ℝ, Q.PosDef ∧
          sSup (Set.range fun ω : ℝ ↦
            ‖CFC.sqrt (Q.map Complex.ofReal) * resolventFamily A B ω *
              (CFC.sqrt (Q.map Complex.ofReal))⁻¹‖) < 1 := by
  rw [isRiccatiStable_iff_isHurwitzStable_and_exists_real_posDef_norm_lt]
  refine and_congr_right fun hA ↦ exists_congr fun Q ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨γ, hγ, hbound⟩
    exact (csSup_le (Set.range_nonempty _) (by rintro _ ⟨ω, rfl⟩; exact hbound ω)).trans_lt hγ
  · intro hsup
    set S₁ : Matrix n n ℂ := CFC.sqrt (Q.map Complex.ofReal)
    set S₂ : Matrix n n ℂ := (CFC.sqrt (Q.map Complex.ofReal))⁻¹
    set H : ℝ → Matrix n n ℂ := fun ω ↦ S₁ * resolventFamily A B ω * S₂
    set S : Set ℝ := Set.range fun ω : ℝ ↦ ‖H ω‖
    have hH_cont : Continuous fun ω : ℝ ↦ ‖H ω‖ :=
      ((continuous_const.mul (continuous_resolventFamily_of_isHurwitzStable hA)).mul
        continuous_const).norm
    obtain ⟨K, hK_comp, hK_out⟩ :=
      exists_compact_lt_of_tendsto_conj_cocompact (B := B) hA S₁ S₂ zero_lt_one
    obtain ⟨M₀, hM₀⟩ := hK_comp.bddAbove_image hH_cont.continuousOn
    have hbdd : BddAbove S := by
      refine ⟨max M₀ 1, ?_⟩
      rintro _ ⟨ω, rfl⟩
      by_cases hmem : ω ∈ K
      · exact (hM₀ ⟨ω, hmem, rfl⟩).trans (le_max_left _ _)
      · exact (hK_out ω hmem).le.trans (le_max_right _ _)
    exact ⟨sSup S, hsup, fun ω ↦ le_csSup hbdd ⟨ω, rfl⟩⟩

end ResolventFamilyAndLemma11

end Papers.arxiv_2609_06275
