module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Dietz, Sebastian Albrecht,
   Gianluca Frison, Moritz Diehl, Armin Nurkanović, "Robust Rigid Body Assembly via
   Contact-Implicit Optimal Control with Exact Second-Order Derivatives", arXiv:2601.22849 (v1),
   https://arxiv.org/abs/2601.22849. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_22849.CollisionBarrier
public import Papers.arxiv_2601_22849.CollisionDetection
public import Papers.arxiv_2601_22849.ContactDerivatives

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity

/-!
# Box Polytope Gap Bounds and `x`-Axis Contact Normal Symmetry

Supporting geometry and symmetry lemmas for the Section 6 non-degenerate assembly witnesses of
Dietz, Albrecht, Frison, Diehl, and Nurkanović (`arXiv:2601.22849v1`, CC BY 4.0) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `box_x_gap_le_exactSDF`: `x`-axis separation lower bound for axis-aligned boxes.
- `sum_pairDualCentral_eq_two` & `abs_boxContactNormal_zero_le_two`: uniform dual multiplier sum
  and `x`-normal bound `|n_τ(q)_0| ≤ 2`.
- `altSmoothSDF_box_reflect` & `boxContactNormal_xAxis_eq_zero`: `y`/`z` reflection symmetry of
  `altSmoothSDF` killing transverse and rotational contact normal components along the `x`-axis.
-/

public section

namespace Papers.arxiv_2601_22849

open Matrix
open scoped Matrix

lemma quatInv_idQuat : quatInv idQuat = idQuat := by
  rw [quatInv_eq_quatConj isUnitQuat_idQuat]
  apply quatOfVec.injective
  simp [quatOfVec_quatConj, quatOfVec_idQuat]

private def boxHalfspaceMat : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun r c ↦
    if r.1 < 3 then (if r.1 = c.1 then 1 else 0) else (if r.1 - 3 = c.1 then -1 else 0)

private lemma boxHalfspaceMat_apply (r : Fin 6) (c : Fin 3) :
    boxHalfspaceMat r c =
      if r.1 < 3 then (if r.1 = c.1 then 1 else 0) else (if r.1 - 3 = c.1 then -1 else 0) := rfl

private def boxHalfspaceVec (a : Fin 3 → ℝ) (r : Fin 6) : ℝ :=
  if h : r.1 < 3 then a ⟨r.1, h⟩ else a ⟨r.1 - 3, by omega⟩

private lemma boxHalfspaceVec_apply (a : Fin 3 → ℝ) (r : Fin 6) :
    boxHalfspaceVec a r = if h : r.1 < 3 then a ⟨r.1, h⟩ else a ⟨r.1 - 3, by omega⟩ := rfl

lemma box_x_gap_le_exactSDF (a₁ a₂ : Fin 3 → ℝ) (x₁ x₂ : ℝ)
    (ha₁ : ∀ d, 0 < a₁ d) (ha₂ : ∀ d, 0 < a₂ d) (ρ : Fin 3 → ℝ) :
    (x₂ - x₁ - a₁ 0 - a₂ 0) - ρ 0 ≤
      exactSDF (mkBoxPolytope a₁ (![x₁, 0, 0], idQuat))
        (mkBoxPolytope a₂ (![x₂, 0, 0], idQuat)) (ρ, idQuat) := by
  let P₁ := mkBoxPolytope a₁ (![x₁, 0, 0], idQuat)
  let P₂ := mkBoxPolytope a₂ (![x₂, 0, 0], idQuat)
  have hP₁ : P₁.IsRegular := isRegular_mkBoxPolytope ha₁ isUnitQuat_idQuat
  have hP₂ : P₂.IsRegular := isRegular_mkBoxPolytope ha₂ isUnitQuat_idQuat
  obtain ⟨z₀, hz₀, -⟩ := exists_strictPrimalFeasible_pairLP P₁ P₂ (ρ, idQuat)
  have hne : ((fun z : Fin 4 → ℝ ↦ pairObjCost ⬝ᵥ z) ''
      {z | ∀ r, (pairLPMatrix P₁ P₂ (ρ, idQuat) *ᵥ z) r ≤
        pairLPRHS P₁ P₂ (ρ, idQuat) r}).Nonempty :=
    ⟨pairObjCost ⬝ᵥ z₀, z₀, fun r ↦ (hz₀ r).le, rfl⟩
  rw [exactSDF_def]
  refine le_csInf hne ?_
  rintro _ ⟨z, hz, rfl⟩
  have h1 := hz (Sum.inl ((0 : Fin 6).cast (mkBoxPolytope_numHalfspaces _ _).symm))
  have h2 := hz (Sum.inr ((3 : Fin 6).cast (mkBoxPolytope_numHalfspaces _ _).symm))
  rw [pairLPMatrix_mulVec_inl, pairLPRHS_inl, polytopeLPBlock_mulVec, polytopeLPRHS_apply,
    Pi.sub_apply, PlacedPolytope.actuatedWorldPose_def, PlacedPolytope.actuatedWorldPos_def,
    PlacedPolytope.actuatedWorldQuat_def] at h1
  rw [pairLPMatrix_mulVec_inr, pairLPRHS_inr, polytopeLPBlock_mulVec, polytopeLPRHS_apply,
    Pi.sub_apply] at h2
  simp only [mkBoxPolytope_offset, quatMul_idQuat, quatRot_idQuat, Matrix.transpose_one,
    Matrix.mul_one, Matrix.one_mulVec] at h1 h2
  have h1m : P₁.halfspaceMat = boxHalfspaceMat := rfl
  have h1v : P₁.halfspaceVec = boxHalfspaceVec a₁ := rfl
  have h2m : P₂.halfspaceMat = boxHalfspaceMat := rfl
  have h2v : P₂.halfspaceVec = boxHalfspaceVec a₂ := rfl
  have h1' : (boxHalfspaceMat *ᵥ fun k ↦ z k.castSucc) 0 - z 3 ≤
      boxHalfspaceVec a₁ 0 + (boxHalfspaceMat *ᵥ (ρ + ![x₁, 0, 0])) 0 := h1
  have h2' : (boxHalfspaceMat *ᵥ fun k ↦ z k.castSucc) 3 - z 3 ≤
      boxHalfspaceVec a₂ 3 + (boxHalfspaceMat *ᵥ ![x₂, 0, 0]) 3 := h2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, boxHalfspaceMat_apply,
    boxHalfspaceVec_apply] at h1' h2'
  norm_num at h1' h2'
  dsimp only
  rw [pairObjCost_dotProduct]
  linarith

lemma sum_pairDualCentral_eq_two {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) (q : Pose) :
    ∑ i, pairDualCentral P₁ P₂ τ q i = 2 := by
  have hst := congrFun (isIneqCentralPathPoint_pair hP₁ hP₂ hτ q).stat 3
  simp only [Pi.add_apply, Pi.zero_apply, pairObjCost_apply, Matrix.cons_val, Matrix.mulVec,
    Matrix.transpose_apply, dotProduct] at hst
  have hrow : ∀ x, pairLPMatrix P₁ P₂ q x 3 = -1 := by
    rintro (r | r)
    · exact polytopeLPBlock_apply_last P₁ (P₁.actuatedWorldPose q) r
    · exact polytopeLPBlock_apply_last P₂ P₂.offset r
  simp_rw [hrow, neg_one_mul, Finset.sum_neg_distrib] at hst
  linarith

lemma pairGradQ_mulVec_single_eq {P₁ P₂ : PlacedPolytope} (z : Fin 4 → ℝ) (q : Pose)
    (k : Fin 7) (r : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) {D : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ pairConstraintResidual P₁ P₂ z
      (poseEquiv.symm (poseEquiv q + t • Pi.single k 1)) r) D 0) :
    (pairGradQ P₁ P₂ z q *ᵥ Pi.single k 1) r = D := by
  let f : (Fin 7 → ℝ) → (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ) :=
    fun q' ↦ pairConstraintResidual P₁ P₂ z (poseEquiv.symm q')
  have hf_diff : DifferentiableAt ℝ f (poseEquiv q) :=
    ((contDiff_pairConstraintResidual P₁ P₂ z (k := 1)).differentiable
      one_ne_zero).differentiableAt
  rw [pairGradQ_def, AdjointSensitivity.coordJacobian_mulVec hf_diff,
    fderiv_pi (fun r' ↦ (differentiableAt_pi.mp hf_diff) r'), ContinuousLinearMap.pi_apply]
  have hline : HasDerivAt (fun t : ℝ ↦ poseEquiv q + t • Pi.single k 1) (Pi.single k 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k 1)).const_add (poseEquiv q)
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (poseEquiv q + t • Pi.single k 1) r)
      (fderiv ℝ (fun q' ↦ f q' r) (poseEquiv q) (Pi.single k 1)) 0 := by
    have hfd : HasFDerivAt (fun q' ↦ f q' r) (fderiv ℝ (fun q' ↦ f q' r) (poseEquiv q))
        (poseEquiv q + (0 : ℝ) • Pi.single k 1) := by
      simpa using (differentiableAt_pi.mp hf_diff r).hasFDerivAt
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hfd.comp (0 : ℝ) hline.hasFDerivAt).hasDerivAt
  exact hcomp.unique hd

lemma contactNormalApprox_apply {P₁ P₂ : PlacedPolytope} (τ : ℝ) (q : Pose) (k : Fin 7) :
    contactNormalApprox P₁ P₂ τ q k =
      pairDualCentral P₁ P₂ τ q ⬝ᵥ
        (pairGradQ P₁ P₂ (pairPrimalCentral P₁ P₂ τ q) q *ᵥ Pi.single k 1) := by
  rw [contactNormalApprox_def, contactNormalVec_def, pairCentralSol_def]
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, Pi.single_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (fun hk ↦ (hk (Finset.mem_univ k)).elim)]
  simp [mul_comm]

private lemma abs_contactNormal_zero_le_two_of {P₁ P₂ : PlacedPolytope} (hP₁ : P₁.IsRegular)
    (hP₂ : P₂.IsRegular) (hquat : P₁.offset.2 = idQuat)
    (hmat : ∀ r₁ : Fin P₁.numHalfspaces, |P₁.halfspaceMat r₁ 0| ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (ρ : Fin 3 → ℝ) :
    |contactNormalApprox P₁ P₂ τ (ρ, idQuat) 0| ≤ 2 := by
  let q : Pose := (ρ, idQuat)
  let z := pairPrimalCentral P₁ P₂ τ q
  let lam := pairDualCentral P₁ P₂ τ q
  have hcp := isIneqCentralPathPoint_pair hP₁ hP₂ hτ q
  have hsum : ∑ i, lam i = 2 := sum_pairDualCentral_eq_two hP₁ hP₂ hτ q
  have hgrad_inl : ∀ r₁ : Fin P₁.numHalfspaces,
      (pairGradQ P₁ P₂ z q *ᵥ Pi.single 0 1) (Sum.inl r₁) = -P₁.halfspaceMat r₁ 0 := by
    intro r₁
    refine pairGradQ_mulVec_single_eq z q 0 (Sum.inl r₁) ?_
    have hfun : (fun t : ℝ ↦ pairConstraintResidual P₁ P₂ z
        (poseEquiv.symm (poseEquiv q + t • Pi.single 0 1)) (Sum.inl r₁)) =
        fun t : ℝ ↦ pairConstraintResidual P₁ P₂ z q (Sum.inl r₁) +
          (-P₁.halfspaceMat r₁ 0) * t := by
      ext t
      have hp : poseEquiv.symm (poseEquiv q + t • Pi.single 0 (1 : ℝ)) =
          (ρ + t • Pi.single 0 1, idQuat) := by
        ext i
        · rw [poseEquiv_symm_fst, Pi.add_apply, poseEquiv_castAdd, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply]
          fin_cases i <;> simp [q]
        · have hj : (Fin.natAdd 3 i : Fin 7) ≠ 0 := Fin.ne_of_val_ne (by simp)
          simp [q, hj]
      have hmat_eq : pairLPMatrix P₁ P₂ (ρ + t • Pi.single 0 1, idQuat) (Sum.inl r₁) =
          pairLPMatrix P₁ P₂ q (Sum.inl r₁) := by
        ext c
        rw [pairLPMatrix_inl, pairLPMatrix_inl, polytopeLPBlock_def, polytopeLPBlock_def,
          PlacedPolytope.actuatedWorldPose_def, PlacedPolytope.actuatedWorldPose_def,
          PlacedPolytope.actuatedWorldQuat_def, PlacedPolytope.actuatedWorldQuat_def]
      have hcol :
          (P₁.halfspaceMat *ᵥ Pi.single (0 : Fin 3) (1 : ℝ)) r₁ = P₁.halfspaceMat r₁ 0 := by
        simp [Matrix.mulVec_single]
      have hrhs : pairLPRHS P₁ P₂ (ρ + t • Pi.single 0 1, idQuat) (Sum.inl r₁) =
          pairLPRHS P₁ P₂ q (Sum.inl r₁) + P₁.halfspaceMat r₁ 0 * t := by
        rw [pairLPRHS_inl, pairLPRHS_inl, polytopeLPRHS_apply, polytopeLPRHS_apply,
          PlacedPolytope.actuatedWorldPose_def, PlacedPolytope.actuatedWorldPose_def,
          PlacedPolytope.actuatedWorldPos_def, PlacedPolytope.actuatedWorldPos_def,
          PlacedPolytope.actuatedWorldQuat_def, PlacedPolytope.actuatedWorldQuat_def]
        dsimp only [q]
        rw [hquat, quatMul_idQuat, quatRot_idQuat, Matrix.transpose_one, Matrix.mul_one,
          add_right_comm, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, hcol]
        ring
      rw [hp, pairConstraintResidual_apply, pairConstraintResidual_apply]
      have hmul_eq : (pairLPMatrix P₁ P₂ (ρ + t • Pi.single 0 1, idQuat) *ᵥ z) (Sum.inl r₁) =
          (pairLPMatrix P₁ P₂ q *ᵥ z) (Sum.inl r₁) := by
        simp only [Matrix.mulVec, dotProduct, hmat_eq]
      rw [hmul_eq, hrhs]; ring
    rw [hfun]
    simpa only [id_eq, mul_one, zero_add] using
      (hasDerivAt_const (0 : ℝ) (pairConstraintResidual P₁ P₂ z q (Sum.inl r₁))).fun_add
        ((hasDerivAt_id (0 : ℝ)).const_mul (-P₁.halfspaceMat r₁ 0))
  have hgrad_inr : ∀ r₂ : Fin P₂.numHalfspaces,
      (pairGradQ P₁ P₂ z q *ᵥ Pi.single 0 1) (Sum.inr r₂) = 0 := fun r₂ ↦ by
    refine pairGradQ_mulVec_single_eq z q 0 (Sum.inr r₂) ?_
    simp only [pairConstraintResidual_apply, pairLPMatrix_mulVec_inr, pairLPRHS_inr]
    exact hasDerivAt_const (0 : ℝ)
      ((polytopeLPBlock P₂ P₂.offset *ᵥ z) r₂ - polytopeLPRHS P₂ P₂.offset r₂)
  rw [contactNormalApprox_apply, dotProduct, Fintype.sum_sum_type]
  simp only [z, q] at hgrad_inl hgrad_inr
  simp_rw [hgrad_inl, hgrad_inr, mul_zero, Finset.sum_const_zero, add_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ r₁ : Fin P₁.numHalfspaces,
      |lam (Sum.inl r₁) * -P₁.halfspaceMat r₁ 0| ≤ lam (Sum.inl r₁) := by
    intro r₁
    rw [abs_mul, abs_neg, abs_of_pos (hcp.lam_pos _)]
    nlinarith [hmat r₁, hcp.lam_pos (Sum.inl r₁)]
  refine (Finset.sum_le_sum fun r₁ _ ↦ hterm r₁).trans ?_
  have hle : ∑ r₁ : Fin P₁.numHalfspaces, lam (Sum.inl r₁) ≤ ∑ i, lam i := by
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun r₂ _ ↦ (hcp.lam_pos (Sum.inr r₂)).le)
  linarith

lemma abs_boxContactNormal_zero_le_two (a₁ : Fin 3 → ℝ) (x₁ : ℝ)
    (ha₁ : ∀ d, 0 < a₁ d) {P₂ : PlacedPolytope} (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ)
    (ρ : Fin 3 → ℝ) :
    |contactNormalApprox (mkBoxPolytope a₁ (![x₁, 0, 0], idQuat)) P₂ τ (ρ, idQuat) 0| ≤ 2 :=
  abs_contactNormal_zero_le_two_of (isRegular_mkBoxPolytope ha₁ isUnitQuat_idQuat) hP₂ rfl
    (fun r₁ ↦ by
      rw [show (mkBoxPolytope a₁ (![x₁, 0, 0], idQuat)).halfspaceMat = boxHalfspaceMat from rfl]
      fin_cases r₁ <;> simp [boxHalfspaceMat]) hτ ρ

private lemma altSmoothSDF_box_reflect {a₁ a₂ : Fin 3 → ℝ} (ha₁ : ∀ d, 0 < a₁ d)
    (ha₂ : ∀ d, 0 < a₂ d) (x₁ x₂ : ℝ) {τ : ℝ} (hτ : 0 < τ) (s : Fin 3 → ℝ)
    (hs0 : s 0 = 1) (hs1 : s 1 ^ 2 = 1) (hs2 : s 2 ^ 2 = 1)
    (flip : Equiv.Perm (Fin 6))
    (hflip_mat : ∀ (a : Fin 3 → ℝ) (x : ℝ) (r : Fin 6) (p : Fin 3 → ℝ),
      ((mkBoxPolytope a (![x, 0, 0], idQuat)).halfspaceMat *ᵥ (fun d ↦ s d * p d)) (flip r) =
        ((mkBoxPolytope a (![x, 0, 0], idQuat)).halfspaceMat *ᵥ p) r)
    (hflip_vec : ∀ (a : Fin 3 → ℝ) (r : Fin 6),
      (mkBoxPolytope a (0, idQuat)).halfspaceVec (flip r) =
        (mkBoxPolytope a (0, idQuat)).halfspaceVec r)
    (ρ : Fin 3 → ℝ) (ξ : Fin 4 → ℝ) :
    let P₁ := mkBoxPolytope a₁ (![x₁, 0, 0], idQuat)
    let P₂ := mkBoxPolytope a₂ (![x₂, 0, 0], idQuat)
    altSmoothSDF P₁ P₂ τ (fun d ↦ s d * ρ d, ![ξ 0, (s 1 * s 2) * ξ 1, s 2 * ξ 2, s 1 * ξ 3]) =
      altSmoothSDF P₁ P₂ τ (ρ, ξ) := by
  intro P₁ P₂
  have hP₁ : P₁.IsRegular := isRegular_mkBoxPolytope ha₁ isUnitQuat_idQuat
  have hP₂ : P₂.IsRegular := isRegular_mkBoxPolytope ha₂ isUnitQuat_idQuat
  let S : (Fin 3 → ℝ) → Fin 3 → ℝ := fun p d ↦ s d * p d
  let σq : Fin 4 → ℝ := ![ξ 0, (s 1 * s 2) * ξ 1, s 2 * ξ 2, s 1 * ξ 3]
  let Sz : (Fin 4 → ℝ) → Fin 4 → ℝ := fun z ↦ ![s 0 * z 0, s 1 * z 1, s 2 * z 2, z 3]
  let f₁ : Equiv.Perm (Fin P₁.numHalfspaces) := flip
  let f₂ : Equiv.Perm (Fin P₂.numHalfspaces) := flip
  let e : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces ≃
      Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces := Equiv.sumCongr f₁ f₂
  rcases sq_eq_one_iff.mp hs1 with h1 | h1 <;> rcases sq_eq_one_iff.mp hs2 with h2 | h2
  all_goals
    have hrot : quatRot σq = Matrix.diagonal s * quatRot ξ * Matrix.diagonal s := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [σq, quatRot_def, Quaternion.rotMatrix_zero_zero, Quaternion.rotMatrix_zero_one,
          Quaternion.rotMatrix_zero_two, Quaternion.rotMatrix_one_zero,
          Quaternion.rotMatrix_one_one, Quaternion.rotMatrix_one_two,
          Quaternion.rotMatrix_two_zero, Quaternion.rotMatrix_two_one,
          Quaternion.rotMatrix_two_two, quatOfVec_apply, hs0, h1, h2] <;> ring
    have hSz_sq : ∀ z, Sz (Sz z) = z := fun z ↦ by
      ext i; fin_cases i <;> simp [Sz, hs0, h1, h2]
    have hres : ∀ z r,
        pairConstraintResidual P₁ P₂ (Sz z) (S ρ, σq) (e r) =
          pairConstraintResidual P₁ P₂ z (ρ, ξ) r := fun z r ↦ by
      have hSd : Matrix.diagonal s * Matrix.diagonal s = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [hs0, h1, h2]
      have hSx : ∀ v : Fin 3 → ℝ, (Matrix.diagonal s *ᵥ v) = S v := fun v ↦ by
        ext d; simp [S, Matrix.mulVec_diagonal]
      have hz3 : Sz z 3 = z 3 := rfl
      have hzp : (fun k : Fin 3 ↦ Sz z k.castSucc) = S (fun k : Fin 3 ↦ z k.castSucc) := by
        ext d; fin_cases d <;> rfl
      have hconj : ∀ v : Fin 3 → ℝ,
          (Matrix.diagonal s * (quatRot ξ)ᵀ * Matrix.diagonal s) *ᵥ S v =
            S ((quatRot ξ)ᵀ *ᵥ v) := fun v ↦ by
        rw [← hSx, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hSd, Matrix.mul_one,
          ← Matrix.mulVec_mulVec, hSx]
      rw [pairConstraintResidual_apply, pairConstraintResidual_apply]
      rcases r with r₁ | r₂
      · have hx1 : S ![x₁, 0, 0] = ![x₁, 0, 0] := by ext d; fin_cases d <;> simp [S, hs0]
        have hpos : P₁.actuatedWorldPos (S ρ, σq) = S (P₁.actuatedWorldPos (ρ, ξ)) := by
          simp only [PlacedPolytope.actuatedWorldPos_def, P₁, mkBoxPolytope_offset, hrot,
            ← Matrix.mulVec_mulVec, hSx, hx1]
          ext d; fin_cases d <;> simp [S, hs0, h1, h2] <;> ring
        have hrot_T : (quatRot σq)ᵀ = Matrix.diagonal s * (quatRot ξ)ᵀ * Matrix.diagonal s := by
          rw [hrot, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
          simp [mul_assoc]
        change (pairLPMatrix P₁ P₂ (S ρ, σq) *ᵥ Sz z) (Sum.inl (f₁ r₁)) -
            pairLPRHS P₁ P₂ (S ρ, σq) (Sum.inl (f₁ r₁)) =
          (pairLPMatrix P₁ P₂ (ρ, ξ) *ᵥ z) (Sum.inl r₁) - pairLPRHS P₁ P₂ (ρ, ξ) (Sum.inl r₁)
        rw [pairLPMatrix_mulVec_inl, pairLPMatrix_mulVec_inl, pairLPRHS_inl, pairLPRHS_inl,
          polytopeLPBlock_mulVec, polytopeLPBlock_mulVec, polytopeLPRHS_apply, polytopeLPRHS_apply,
          Pi.sub_apply, Pi.sub_apply, PlacedPolytope.actuatedWorldPose_def,
          PlacedPolytope.actuatedWorldPose_def, PlacedPolytope.actuatedWorldQuat_def,
          PlacedPolytope.actuatedWorldQuat_def]
        have hm1 : ∀ p : Fin 3 → ℝ,
            (P₁.halfspaceMat * (Matrix.diagonal s * (quatRot ξ)ᵀ * Matrix.diagonal s)) *ᵥ S p =
              P₁.halfspaceMat *ᵥ S ((quatRot ξ)ᵀ *ᵥ p) := fun p ↦ by
          rw [← Matrix.mulVec_mulVec, hconj]
        rw [show P₁.offset.2 = idQuat from rfl, quatMul_idQuat, quatMul_idQuat, hpos, hzp, hz3,
          hrot_T, hm1, hm1]
        have hfm₁ : ∀ p, (P₁.halfspaceMat *ᵥ S p) (f₁ r₁) = (P₁.halfspaceMat *ᵥ p) r₁ :=
          hflip_mat a₁ x₁ r₁
        have hfv₁ : P₁.halfspaceVec (f₁ r₁) = P₁.halfspaceVec r₁ := hflip_vec a₁ r₁
        rw [hfm₁, hfm₁, hfv₁, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      · change (pairLPMatrix P₁ P₂ (S ρ, σq) *ᵥ Sz z) (Sum.inr (f₂ r₂)) -
            pairLPRHS P₁ P₂ (S ρ, σq) (Sum.inr (f₂ r₂)) =
          (pairLPMatrix P₁ P₂ (ρ, ξ) *ᵥ z) (Sum.inr r₂) - pairLPRHS P₁ P₂ (ρ, ξ) (Sum.inr r₂)
        rw [pairLPMatrix_mulVec_inr, pairLPMatrix_mulVec_inr, pairLPRHS_inr, pairLPRHS_inr,
          polytopeLPBlock_mulVec, polytopeLPBlock_mulVec, polytopeLPRHS_apply, polytopeLPRHS_apply,
          Pi.sub_apply, Pi.sub_apply, show P₂.offset = (![x₂, 0, 0], idQuat) from rfl,
          quatRot_idQuat, Matrix.transpose_one, Matrix.mul_one, hzp, hz3]
        have hx2 : S ![x₂, 0, 0] = ![x₂, 0, 0] := by ext d; fin_cases d <;> simp [S, hs0]
        have hfm₂ : ∀ p, (P₂.halfspaceMat *ᵥ S p) (f₂ r₂) = (P₂.halfspaceMat *ᵥ p) r₂ :=
          hflip_mat a₂ x₂ r₂
        have hfm2x : (P₂.halfspaceMat *ᵥ ![x₂, 0, 0]) (f₂ r₂) =
            (P₂.halfspaceMat *ᵥ ![x₂, 0, 0]) r₂ := by
          rw [← hx2, hfm₂, hx2]
        have hfv₂ : P₂.halfspaceVec (f₂ r₂) = P₂.halfspaceVec r₂ := hflip_vec a₂ r₂
        rw [hfm₂, hfm2x, hfv₂]
    have hbar : ∀ z, barrierObj P₁ P₂ τ (Sz z) (S ρ, σq) = barrierObj P₁ P₂ τ z (ρ, ξ) :=
      fun z ↦ by
        simp only [barrierObj_eq_constraintResidual, pairObjCost_dotProduct]
        have hcost : Sz z 3 = z 3 := rfl
        rw [hcost, ← Equiv.sum_comp e
          (fun i ↦ Real.log (-pairConstraintResidual P₁ P₂ (Sz z) (S ρ, σq) i))]
        simp_rw [hres]
    have hmem : ∀ z, z ∈ LinearProgramming.IneqPrimalStrictSet
        (pairLPMatrix P₁ P₂ (ρ, ξ)) (pairLPRHS P₁ P₂ (ρ, ξ)) ↔
        Sz z ∈ LinearProgramming.IneqPrimalStrictSet
          (pairLPMatrix P₁ P₂ (S ρ, σq)) (pairLPRHS P₁ P₂ (S ρ, σq)) := fun z ↦ by
      simp only [LinearProgramming.mem_ineqPrimalStrictSet_iff]
      constructor <;> intro hz i
      · have h := hres z (e.symm i)
        simp only [pairConstraintResidual_apply, Equiv.apply_symm_apply] at h
        linarith [hz (e.symm i)]
      · have h := hres z i
        simp only [pairConstraintResidual_apply] at h
        linarith [hz (e i)]
    rw [altSmoothSDF_eq_sInf hP₁ hP₂ hτ, altSmoothSDF_eq_sInf hP₁ hP₂ hτ]
    congr 1; ext y; constructor
    · rintro ⟨z', hz', rfl⟩
      refine ⟨Sz z', (hmem (Sz z')).mpr (by simpa [hSz_sq] using hz'), ?_⟩
      simpa [hSz_sq] using (hbar (Sz z')).symm
    · rintro ⟨z, hz, rfl⟩
      exact ⟨Sz z, (hmem z).mp hz, hbar z⟩

private lemma differentiableAt_altSmoothSDF {P₁ P₂ : PlacedPolytope} (hP₁ : P₁.IsRegular)
    (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) (q : Pose) :
    DifferentiableAt ℝ (fun q' : Fin 7 → ℝ ↦ altSmoothSDF P₁ P₂ τ (poseEquiv.symm q'))
      (poseEquiv q) := by
  have hz : DifferentiableAt ℝ (fun q' ↦ pairPrimalCentral P₁ P₂ τ (poseEquiv.symm q'))
      (poseEquiv q) :=
    (((contDiff_fst (𝕜 := ℝ)).comp
      (contDiff_pairPrimalDualCentral hP₁ hP₂ hτ le_rfl)).differentiable
      one_ne_zero).differentiableAt
  have hcp := isIneqCentralPathPoint_pair hP₁ hP₂ hτ q
  have hlog : ∀ i, DifferentiableAt ℝ (fun q' ↦ Real.log (pairLPRHS P₁ P₂ (poseEquiv.symm q') i -
      (pairLPMatrix P₁ P₂ (poseEquiv.symm q') *ᵥ pairPrimalCentral P₁ P₂ τ (poseEquiv.symm q')) i))
      (poseEquiv q) := fun i ↦ by
    have hb : DifferentiableAt ℝ (fun q' ↦ pairLPRHS P₁ P₂ (poseEquiv.symm q') i)
        (poseEquiv q) :=
      ((contDiff_pairLPRHS P₁ P₂ (k := 1) i).differentiable one_ne_zero).differentiableAt
    have hAz : DifferentiableAt ℝ (fun q' ↦ (pairLPMatrix P₁ P₂ (poseEquiv.symm q') *ᵥ
        pairPrimalCentral P₁ P₂ τ (poseEquiv.symm q')) i) (poseEquiv q) := by
      simp only [Matrix.mulVec, dotProduct]
      exact DifferentiableAt.fun_sum fun c _ ↦
        (((contDiff_pairLPMatrix P₁ P₂ (k := 1) i c).differentiable
          one_ne_zero).differentiableAt).mul ((differentiableAt_pi.mp hz) c)
    exact (hb.sub hAz).log (by simpa using (sub_pos.mpr (hcp.mulVec_lt i)).ne')
  have heq : (fun q' : Fin 7 → ℝ ↦ altSmoothSDF P₁ P₂ τ (poseEquiv.symm q')) =
      fun q' ↦ 2 * pairPrimalCentral P₁ P₂ τ (poseEquiv.symm q') 3 -
        τ * ∑ i, Real.log (pairLPRHS P₁ P₂ (poseEquiv.symm q') i -
          (pairLPMatrix P₁ P₂ (poseEquiv.symm q') *ᵥ
            pairPrimalCentral P₁ P₂ τ (poseEquiv.symm q')) i) := by
    ext q'
    simp [altSmoothSDF_def, barrierObj_def, LinearProgramming.logBarrierObj_def,
      pairObjCost_dotProduct]
  rw [heq]
  exact (((differentiableAt_pi.mp hz) 3).const_mul 2).sub
    ((DifferentiableAt.fun_sum fun i _ ↦ hlog i).const_mul τ)

lemma boxContactNormal_xAxis_eq_zero {a₁ a₂ : Fin 3 → ℝ} (ha₁ : ∀ d, 0 < a₁ d)
    (ha₂ : ∀ d, 0 < a₂ d) (x₁ x₂ ρ₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) {k : Fin 7}
    (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 6) :
    contactNormalApprox (mkBoxPolytope a₁ (![x₁, 0, 0], idQuat))
      (mkBoxPolytope a₂ (![x₂, 0, 0], idQuat)) τ (![ρ₀, 0, 0], idQuat) k = 0 := by
  let P₁ := mkBoxPolytope a₁ (![x₁, 0, 0], idQuat)
  let P₂ := mkBoxPolytope a₂ (![x₂, 0, 0], idQuat)
  have hP₁ : P₁.IsRegular := isRegular_mkBoxPolytope ha₁ isUnitQuat_idQuat
  have hP₂ : P₂.IsRegular := isRegular_mkBoxPolytope ha₂ isUnitQuat_idQuat
  let q : Pose := (![ρ₀, 0, 0], idQuat)
  let f : (Fin 7 → ℝ) → ℝ := fun q' ↦ altSmoothSDF P₁ P₂ τ (poseEquiv.symm q')
  have hf_diff : DifferentiableAt ℝ f (poseEquiv q) :=
    differentiableAt_altSmoothSDF hP₁ hP₂ hτ q
  have hgrad := coordGrad_altSmoothSDF_eq_contactNormalApprox hP₁ hP₂ hτ q
  have hkill : ∀ (s : Fin 3 → ℝ) (hs0 : s 0 = 1) (hs1 : s 1 ^ 2 = 1) (hs2 : s 2 ^ 2 = 1)
      (flip : Equiv.Perm (Fin 6))
      (hfm : ∀ a x r p, ((mkBoxPolytope a (![x, 0, 0], idQuat)).halfspaceMat *ᵥ
        (fun d ↦ s d * p d)) (flip r) =
        ((mkBoxPolytope a (![x, 0, 0], idQuat)).halfspaceMat *ᵥ p) r)
      (hfv : ∀ a r, (mkBoxPolytope a (0, idQuat)).halfspaceVec (flip r) =
        (mkBoxPolytope a (0, idQuat)).halfspaceVec r)
      (m : Fin 7) (hm : (fun i : Fin 7 ↦
        ![s 0, s 1, s 2, 1, s 1 * s 2, s 2, s 1] i * (Pi.single m (1 : ℝ) : Fin 7 → ℝ) i) =
          -Pi.single m (1 : ℝ)),
      contactNormalApprox P₁ P₂ τ q m = 0 := by
    intro s hs0 hs1 hs2 flip hfm hfv m hm
    let T : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 7 → ℝ) :=
      { toFun := fun q' i ↦ ![s 0, s 1, s 2, 1, s 1 * s 2, s 2, s 1] i * q' i
        map_add' := fun x y ↦ by ext i; simp [mul_add]
        map_smul' := fun c x ↦ by ext i; simp; ring }
    have hTq : T (poseEquiv q) = poseEquiv q := by
      have h1 : poseEquiv q 1 = 0 := by
        rw [show (1 : Fin 7) = Fin.castAdd 4 (1 : Fin 3) from rfl, poseEquiv_castAdd]; rfl
      have h2 : poseEquiv q 2 = 0 := by
        rw [show (2 : Fin 7) = Fin.castAdd 4 (2 : Fin 3) from rfl, poseEquiv_castAdd]; rfl
      have h4 : poseEquiv q 4 = 0 := by
        rw [show (4 : Fin 7) = Fin.natAdd 3 (1 : Fin 4) from rfl, poseEquiv_natAdd]
        simp [q, idQuat_def]
      have h5 : poseEquiv q 5 = 0 := by
        rw [show (5 : Fin 7) = Fin.natAdd 3 (2 : Fin 4) from rfl, poseEquiv_natAdd]
        simp [q, idQuat_def]
      have h6 : poseEquiv q 6 = 0 := by
        rw [show (6 : Fin 7) = Fin.natAdd 3 (3 : Fin 4) from rfl, poseEquiv_natAdd]
        simp [q, idQuat_def]
      ext i
      fin_cases i
      · simp [T, hs0]
      · simp [T, h1]
      · simp [T, h2]
      · simp [T]
      · simp [T, h4]
      · simp [T, h5]
      · simp [T, h6]
    have hfT : f ∘ T = f := by
      ext q'
      have hTq' : poseEquiv.symm (T q') = (fun d ↦ s d * (poseEquiv.symm q').1 d,
          ![(poseEquiv.symm q').2 0, s 1 * s 2 * (poseEquiv.symm q').2 1,
            s 2 * (poseEquiv.symm q').2 2, s 1 * (poseEquiv.symm q').2 3]) := by
        ext d
        · rw [poseEquiv_symm_fst]; fin_cases d <;> simp [T, poseEquiv_symm_fst]
        · rw [poseEquiv_symm_snd]; fin_cases d <;> simp [T, poseEquiv_symm_snd]
      dsimp only [Function.comp_def, f]
      rw [hTq']
      exact altSmoothSDF_box_reflect ha₁ ha₂ x₁ x₂ hτ s hs0 hs1 hs2 flip hfm hfv
        (poseEquiv.symm q').1 (poseEquiv.symm q').2
    have hf_at_T : HasFDerivAt f (fderiv ℝ f (poseEquiv q)) (T (poseEquiv q)) := by
      rw [hTq]; exact hf_diff.hasFDerivAt
    have hcomp := (hf_at_T.comp (poseEquiv q) T.toContinuousLinearMap.hasFDerivAt).unique
      (by rw [hfT]; exact hf_diff.hasFDerivAt)
    have hval := congrArg (fun L : (Fin 7 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single m (1 : ℝ))) hcomp
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap'] at hval
    have hTsingle : T (Pi.single m (1 : ℝ)) = -Pi.single m (1 : ℝ) := hm
    rw [hTsingle, map_neg] at hval
    have hm_eq : contactNormalApprox P₁ P₂ τ q m =
        fderiv ℝ f (poseEquiv q) (Pi.single m (1 : ℝ)) := by
      rw [← hgrad, AdjointSensitivity.coordGrad_apply]
    linarith
  have hy_kill := hkill ![1, -1, 1] rfl (by norm_num) (by norm_num) (Equiv.swap 1 4)
    (fun a x r p ↦ by
      rw [show (mkBoxPolytope a (![x, 0, 0], idQuat)).halfspaceMat = boxHalfspaceMat from rfl]
      fin_cases r <;> simp [boxHalfspaceMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Equiv.swap_apply_def])
    (fun a r ↦ by
      rw [show (mkBoxPolytope a (0, idQuat)).halfspaceVec = boxHalfspaceVec a from rfl]
      fin_cases r <;> simp [boxHalfspaceVec, Equiv.swap_apply_def])
  have hz_kill := hkill ![1, 1, -1] rfl (by norm_num) (by norm_num) (Equiv.swap 2 5)
    (fun a x r p ↦ by
      rw [show (mkBoxPolytope a (![x, 0, 0], idQuat)).halfspaceMat = boxHalfspaceMat from rfl]
      fin_cases r <;> simp [boxHalfspaceMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Equiv.swap_apply_def])
    (fun a r ↦ by
      rw [show (mkBoxPolytope a (0, idQuat)).halfspaceVec = boxHalfspaceVec a from rfl]
      fin_cases r <;> simp [boxHalfspaceVec, Equiv.swap_apply_def])
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · exact hy_kill 1 (by ext i; fin_cases i <;> simp)
  · exact hz_kill 2 (by ext i; fin_cases i <;> simp)
  · exact hy_kill 4 (by ext i; fin_cases i <;> simp)
  · exact hz_kill 5 (by ext i; fin_cases i <;> simp)
  · exact hy_kill 6 (by ext i; fin_cases i <;> simp)

lemma exists_smooth_x_step {uPrev F0x : ℝ} (huPrev : |uPrev| ≤ 1) (hF : |F0x| ≤ 1 / 25)
    {g n : Fin 2 → ℝ} (hg : ∀ r, 1 ≤ g r) (hn : ∀ r, |n r| ≤ 2) :
    ∃ u ∈ Set.Icc (-1 : ℝ) 1,
      (∀ r, 0 < g r + (1 / 100) * u * n r) ∧
      u - uPrev = (1 / 100) * ((F0x - (uPrev + u) / 2) +
        ∑ r : Fin 2, ((1 / 100) / (g r + (1 / 100) * u * n r)) * n r) := by
  let gap : Fin 2 → ℝ → ℝ := fun r u ↦ g r + (1 / 100) * u * n r
  let φ : ℝ → ℝ := fun u ↦ (u - uPrev) - (1 / 100) * ((F0x - (uPrev + u) / 2) +
    ∑ r : Fin 2, ((1 / 100) / gap r u) * n r)
  have hgap_ge : ∀ r, ∀ u ∈ Set.Icc (-1 : ℝ) 1, 49 / 50 ≤ gap r u := fun r u hu ↦ by
    have h1 : |(1 / 100 : ℝ) * u * n r| ≤ 1 / 50 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
      have hu' : |u| ≤ 1 := abs_le.mpr ⟨hu.1, hu.2⟩
      nlinarith [hn r, abs_nonneg u, abs_nonneg (n r)]
    dsimp [gap]
    linarith [hg r, (abs_le.mp h1).1]
  have hlam_bound : ∀ u ∈ Set.Icc (-1 : ℝ) 1,
      |∑ r : Fin 2, ((1 / 100) / gap r u) * n r| ≤ 1 / 24 := fun u hu ↦ by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ r : Fin 2, |((1 / 100) / gap r u) * n r| ≤ 1 / 49 := fun r ↦ by
      have hg0 : (49 / 50 : ℝ) ≤ gap r u := hgap_ge r u hu
      have hgpos : 0 < gap r u := by linarith
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100), abs_of_pos hgpos]
      have hdiv : (1 / 100 : ℝ) / gap r u ≤ 1 / 98 := by rw [div_le_iff₀ hgpos]; linarith
      nlinarith [hn r, abs_nonneg (n r)]
    have hs := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hterm r
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have hcont : ContinuousOn φ (Set.Icc (-1) 1) := by
    dsimp [φ]
    simp_rw [Fin.sum_univ_two]
    refine (continuousOn_id.sub continuousOn_const).sub (continuousOn_const.mul
      ((continuousOn_const.sub ((continuousOn_const.add continuousOn_id).div_const 2)).add
        ((ContinuousOn.mul (continuousOn_const.div
          (continuousOn_const.add ((continuousOn_const.mul continuousOn_id).mul continuousOn_const))
          fun u hu ↦ by have := hgap_ge 0 u hu; dsimp [gap] at *; linarith)
          continuousOn_const).add
        (ContinuousOn.mul (continuousOn_const.div
          (continuousOn_const.add ((continuousOn_const.mul continuousOn_id).mul continuousOn_const))
          fun u hu ↦ by have := hgap_ge 1 u hu; dsimp [gap] at *; linarith)
          continuousOn_const))))
  have huPrev' := abs_le.mp huPrev
  have hF' := abs_le.mp hF
  have hneg : φ (-1) ≤ 0 := by
    have hlb := (abs_le.mp (hlam_bound (-1) ⟨by norm_num, by norm_num⟩)).1
    dsimp [φ]; linarith [huPrev'.1, hF'.1]
  have hpos : 0 ≤ φ 1 := by
    have hub := (abs_le.mp (hlam_bound 1 ⟨by norm_num, by norm_num⟩)).2
    dsimp [φ]; linarith [huPrev'.2, hF'.2]
  obtain ⟨u, hu, hφ⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hcont ⟨hneg, hpos⟩
  exact ⟨u, hu, fun r ↦ by have := hgap_ge r u hu; dsimp [gap] at this; linarith,
    sub_eq_zero.mp hφ⟩

lemma xAxis_pose_step (x₀ x₁ xr vx dt : ℝ) (h : x₁ = x₀ + dt * vx) :
    poseEquiv (![x₁, 0, 0], idQuat) =
      poseEquiv (![x₀, 0, 0], idQuat) +
        dt • (kinematicMap (![xr, 0, 0], idQuat) *ᵥ velEquiv (![vx, 0, 0], 0)) := by
  apply poseEquiv.symm.injective
  rw [poseEquiv.symm_apply_apply, map_add, map_smul, poseEquiv.symm_apply_apply,
    poseEquiv_symm_kinematicMap_mulVec]
  ext i
  · fin_cases i <;> simp [h]
  · simp [Matrix.mulVec_zero]

lemma velEquiv_xAxis_dot (vx : ℝ) (f : Fin 6 → ℝ) :
    f ⬝ᵥ velEquiv (![vx, 0, 0], 0) = f 0 * vx := by
  simp only [dotProduct, Fin.sum_univ_six, Fin.isValue]
  have h0 : velEquiv (![vx, 0, 0], 0) 0 = vx := by
    rw [show (0 : Fin 6) = Fin.castAdd 3 (0 : Fin 3) from rfl, velEquiv_castAdd]; rfl
  have h1 : velEquiv (![vx, 0, 0], 0) 1 = 0 := by
    rw [show (1 : Fin 6) = Fin.castAdd 3 (1 : Fin 3) from rfl, velEquiv_castAdd]; rfl
  have h2 : velEquiv (![vx, 0, 0], 0) 2 = 0 := by
    rw [show (2 : Fin 6) = Fin.castAdd 3 (2 : Fin 3) from rfl, velEquiv_castAdd]; rfl
  have h3 : velEquiv (![vx, 0, 0], 0) 3 = 0 := by
    rw [show (3 : Fin 6) = Fin.natAdd 3 (0 : Fin 3) from rfl, velEquiv_natAdd]; rfl
  have h4 : velEquiv (![vx, 0, 0], 0) 4 = 0 := by
    rw [show (4 : Fin 6) = Fin.natAdd 3 (1 : Fin 3) from rfl, velEquiv_natAdd]; rfl
  have h5 : velEquiv (![vx, 0, 0], 0) 5 = 0 := by
    rw [show (5 : Fin 6) = Fin.natAdd 3 (2 : Fin 3) from rfl, velEquiv_natAdd]; rfl
  rw [h0, h1, h2, h3, h4, h5]
  ring

lemma velEquiv_xAxis_apply (vx : ℝ) (j : Fin 6) :
    velEquiv (![vx, 0, 0], 0) j = if j = 0 then vx else 0 := by
  fin_cases j
  · change velEquiv (![vx, 0, 0], 0) (Fin.castAdd 3 (0 : Fin 3)) = vx
    rw [velEquiv_castAdd]; rfl
  · change velEquiv (![vx, 0, 0], 0) (Fin.castAdd 3 (1 : Fin 3)) = 0
    rw [velEquiv_castAdd]; rfl
  · change velEquiv (![vx, 0, 0], 0) (Fin.castAdd 3 (2 : Fin 3)) = 0
    rw [velEquiv_castAdd]; rfl
  · change velEquiv (![vx, 0, 0], 0) (Fin.natAdd 3 (0 : Fin 3)) = 0
    rw [velEquiv_natAdd]; rfl
  · change velEquiv (![vx, 0, 0], 0) (Fin.natAdd 3 (1 : Fin 3)) = 0
    rw [velEquiv_natAdd]; rfl
  · change velEquiv (![vx, 0, 0], 0) (Fin.natAdd 3 (2 : Fin 3)) = 0
    rw [velEquiv_natAdd]; rfl

lemma box_xAxis_normal_castAdd (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose) (d : Fin 3) :
    ((kinematicMap q)ᵀ *ᵥ contactNormalApprox P₁ P₂ τ q) (Fin.castAdd 3 d) =
      contactNormalApprox P₁ P₂ τ q (Fin.castAdd 4 d) := by
  have heq : ((kinematicMap q)ᵀ *ᵥ contactNormalApprox P₁ P₂ τ q) (Fin.castAdd 3 d) =
      (contactNormalApprox P₁ P₂ τ q) ⬝ᵥ
        (kinematicMap q *ᵥ Pi.single (Fin.castAdd 3 d) 1) := by
    simp [Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_comm, Pi.single_apply,
      Finset.sum_ite_eq', Finset.mem_univ]
  have hv : Pi.single (Fin.castAdd 3 d) (1 : ℝ) = velEquiv (Pi.single d 1, 0) := by
    ext i
    by_cases hi : i.1 < 3
    · rw [show i = Fin.castAdd 3 ⟨i.1, hi⟩ from Fin.ext rfl, velEquiv_castAdd]
      simp [Pi.single_apply, Fin.ext_iff]
    · rw [show i = Fin.natAdd 3 ⟨i.1 - 3, by omega⟩ from Fin.ext (by dsimp; omega),
        velEquiv_natAdd]
      simp [Pi.single_apply, Fin.ext_iff]; omega
  have hQ : kinematicMap q *ᵥ Pi.single (Fin.castAdd 3 d) (1 : ℝ) =
      Pi.single (Fin.castAdd 4 d) 1 := by
    rw [hv]
    apply poseEquiv.symm.injective
    rw [poseEquiv_symm_kinematicMap_mulVec, Matrix.mulVec_zero, smul_zero]
    ext i
    · simp [Pi.single_apply, Fin.ext_iff]
    · simp [Pi.single_apply, Fin.ext_iff]; omega
  rw [heq, hQ, dotProduct_single, mul_one]

lemma box_xAxis_normal_natAdd_idQuat (P₁ P₂ : PlacedPolytope) (τ : ℝ) (ρ : Fin 3 → ℝ)
    (d : Fin 3) :
    ((kinematicMap (ρ, idQuat))ᵀ *ᵥ contactNormalApprox P₁ P₂ τ (ρ, idQuat)) (Fin.natAdd 3 d) =
      (1 / 2 : ℝ) * contactNormalApprox P₁ P₂ τ (ρ, idQuat) (Fin.natAdd 3 d.succ) := by
  have heq : ((kinematicMap (ρ, idQuat))ᵀ *ᵥ contactNormalApprox P₁ P₂ τ (ρ, idQuat))
        (Fin.natAdd 3 d) =
      (contactNormalApprox P₁ P₂ τ (ρ, idQuat)) ⬝ᵥ
        (kinematicMap (ρ, idQuat) *ᵥ Pi.single (Fin.natAdd 3 d) 1) := by
    simp [Matrix.mulVec, Matrix.transpose_apply, dotProduct, mul_comm, Pi.single_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  have hv : Pi.single (Fin.natAdd 3 d) (1 : ℝ) = velEquiv (0, Pi.single d 1) := by
    ext i
    by_cases hi : i.1 < 3
    · rw [show i = Fin.castAdd 3 ⟨i.1, hi⟩ from Fin.ext rfl, velEquiv_castAdd]
      simp [Pi.single_apply, Fin.ext_iff]; omega
    · rw [show i = Fin.natAdd 3 ⟨i.1 - 3, by omega⟩ from Fin.ext (by dsimp; omega),
        velEquiv_natAdd]
      simp [Pi.single_apply, Fin.ext_iff]
  have hQ : kinematicMap (ρ, idQuat) *ᵥ Pi.single (Fin.natAdd 3 d) (1 : ℝ) =
      (1 / 2 : ℝ) • Pi.single (Fin.natAdd 3 d.succ) 1 := by
    rw [hv]
    apply poseEquiv.symm.injective
    rw [poseEquiv_symm_kinematicMap_mulVec, map_smul]
    ext j
    · simp [Pi.single_apply, Fin.ext_iff]; omega
    · simp only [Pi.smul_apply, smul_eq_mul]
      fin_cases d <;> fin_cases j <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, quatOfVec_idQuat,
          Quaternion.kinematicMatrix_zero_zero, Quaternion.kinematicMatrix_zero_one,
          Quaternion.kinematicMatrix_zero_two, Quaternion.kinematicMatrix_one_zero,
          Quaternion.kinematicMatrix_one_one, Quaternion.kinematicMatrix_one_two,
          Quaternion.kinematicMatrix_two_zero, Quaternion.kinematicMatrix_two_one,
          Quaternion.kinematicMatrix_two_two, Quaternion.kinematicMatrix_three_zero,
          Quaternion.kinematicMatrix_three_one, Quaternion.kinematicMatrix_three_two]
  rw [heq, hQ, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]

lemma box_xAxis_normal_eq_zero {a₁ a₂ : Fin 3 → ℝ} (ha₁ : ∀ d, 0 < a₁ d)
    (ha₂ : ∀ d, 0 < a₂ d) (x₁ x₂ ρ₀ : ℝ) {τ : ℝ} (hτ : 0 < τ) {j : Fin 6} (hj : j ≠ 0) :
    ((kinematicMap (![ρ₀, 0, 0], idQuat))ᵀ *ᵥ contactNormalApprox
      (mkBoxPolytope a₁ (![x₁, 0, 0], idQuat)) (mkBoxPolytope a₂ (![x₂, 0, 0], idQuat)) τ
      (![ρ₀, 0, 0], idQuat)) j = 0 := by
  fin_cases j
  · exact (hj rfl).elim
  · change ((kinematicMap (![ρ₀, 0, 0], idQuat))ᵀ *ᵥ contactNormalApprox
      (mkBoxPolytope a₁ (![x₁, 0, 0], idQuat)) (mkBoxPolytope a₂ (![x₂, 0, 0], idQuat)) τ
      (![ρ₀, 0, 0], idQuat)) (Fin.castAdd 3 (1 : Fin 3)) = 0
    rw [box_xAxis_normal_castAdd]
    exact boxContactNormal_xAxis_eq_zero ha₁ ha₂ x₁ x₂ ρ₀ hτ (Or.inl rfl)
  · change ((kinematicMap (![ρ₀, 0, 0], idQuat))ᵀ *ᵥ contactNormalApprox
      (mkBoxPolytope a₁ (![x₁, 0, 0], idQuat)) (mkBoxPolytope a₂ (![x₂, 0, 0], idQuat)) τ
      (![ρ₀, 0, 0], idQuat)) (Fin.castAdd 3 (2 : Fin 3)) = 0
    rw [box_xAxis_normal_castAdd]
    exact boxContactNormal_xAxis_eq_zero ha₁ ha₂ x₁ x₂ ρ₀ hτ (Or.inr (Or.inl rfl))
  · change ((kinematicMap (![ρ₀, 0, 0], idQuat))ᵀ *ᵥ contactNormalApprox
      (mkBoxPolytope a₁ (![x₁, 0, 0], idQuat)) (mkBoxPolytope a₂ (![x₂, 0, 0], idQuat)) τ
      (![ρ₀, 0, 0], idQuat)) (Fin.natAdd 3 (0 : Fin 3)) = 0
    rw [box_xAxis_normal_natAdd_idQuat, show Fin.natAdd 3 (0 : Fin 3).succ = 4 from rfl,
      boxContactNormal_xAxis_eq_zero ha₁ ha₂ x₁ x₂ ρ₀ hτ (Or.inr (Or.inr (Or.inl rfl))), mul_zero]
  · change ((kinematicMap (![ρ₀, 0, 0], idQuat))ᵀ *ᵥ contactNormalApprox
      (mkBoxPolytope a₁ (![x₁, 0, 0], idQuat)) (mkBoxPolytope a₂ (![x₂, 0, 0], idQuat)) τ
      (![ρ₀, 0, 0], idQuat)) (Fin.natAdd 3 (1 : Fin 3)) = 0
    rw [box_xAxis_normal_natAdd_idQuat, show Fin.natAdd 3 (1 : Fin 3).succ = 5 from rfl,
      boxContactNormal_xAxis_eq_zero ha₁ ha₂ x₁ x₂ ρ₀ hτ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      mul_zero]
  · change ((kinematicMap (![ρ₀, 0, 0], idQuat))ᵀ *ᵥ contactNormalApprox
      (mkBoxPolytope a₁ (![x₁, 0, 0], idQuat)) (mkBoxPolytope a₂ (![x₂, 0, 0], idQuat)) τ
      (![ρ₀, 0, 0], idQuat)) (Fin.natAdd 3 (2 : Fin 3)) = 0
    rw [box_xAxis_normal_natAdd_idQuat, show Fin.natAdd 3 (2 : Fin 3).succ = 6 from rfl,
      boxContactNormal_xAxis_eq_zero ha₁ ha₂ x₁ x₂ ρ₀ hτ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
      mul_zero]

end Papers.arxiv_2601_22849
