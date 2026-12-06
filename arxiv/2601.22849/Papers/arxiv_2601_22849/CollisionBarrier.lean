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

public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2601_22849.CollisionDetection

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid

/-!
# Barrier Interpretation, Compactness, Saddle Bounds, and Row-Rescaling

Formalizes Sections 3.B (barrier interpretation, primal/dual compactness, saddle bounds) and 3.D
(row-rescaling) of Dietz, Albrecht, Frison, Diehl, and Nurkanović (arXiv:2601.22849v1, CC BY 4.0)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `barrierObj`, `altSmoothSDF`, `coordGrad_altSmoothSDF_eq_contactNormalApprox`,
  `tendsto_altSmoothSDF` (`\eqref{barrierprob}`).
- `primalOptSet`, `dualOptSet`, `exists_nhds_compact_primal_dual`, `continuous_pairGradQ`,
  `comap_inf_neBot_of_clusterPt`, `saddle_lower_bound`, `saddle_upper_bound`.
- `rescaledPairLPMatrix`, `rescaledPairLPRHS`, `rescaledPairKKTMap`,
  `isIneqCentralPathPoint_rescaled_iff`, `rescaledPairKKTMap_eq_zero_iff` (`\eqref{sdfopt:scaled}`,
  `\eqref{KKTsystem:scaled}`).

See `Papers/arxiv_2601_22849/README.md` (`## Formalization Notes`) and
`HoganDerivative.lean` (`erratum_rescaled_multiplier_inv`) for Section 3 notes.
-/

public section

namespace Papers.arxiv_2601_22849

open Filter Topology
open scoped ContDiff Matrix

/-! ### 1. Section 3.B Logarithmic-Barrier Interpretation -/

section BarrierInterpretation

theorem isIneqCentralPathPoint_pair {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) (q : Pose) :
    LinearProgramming.IsIneqCentralPathPoint
      (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q) pairObjCost τ
      (pairPrimalCentral P₁ P₂ τ q) (pairDualCentral P₁ P₂ τ q) := by
  obtain ⟨z₀, hz₀, -⟩ := exists_strictPrimalFeasible_pairLP P₁ P₂ q
  obtain ⟨lam₀, hlam₀_pos, hlam₀_st⟩ := exists_strictDualFeasible_pairLP hP₁ hP₂
  exact LinearProgramming.isIneqCentralPathPoint_centralPath
    (pairLPMatrix_mulVec_injective hP₂ q) ⟨z₀, hz₀⟩ ⟨lam₀, hlam₀_pos, hlam₀_st q⟩ hτ

theorem dotProduct_pairObjCost_of_stationarity {P₁ P₂ : PlacedPolytope} (q : Pose)
    {lam : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ}
    (hst : pairObjCost + (pairLPMatrix P₁ P₂ q)ᵀ *ᵥ lam = 0) (z : Fin 4 → ℝ) :
    pairObjCost ⬝ᵥ z = -(lam ⬝ᵥ (pairLPMatrix P₁ P₂ q *ᵥ z)) := by
  have hc : pairObjCost = -((pairLPMatrix P₁ P₂ q)ᵀ *ᵥ lam) := eq_neg_of_add_eq_zero_left hst
  rw [hc, neg_dotProduct, dotProduct_comm _ z, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, dotProduct_comm]

theorem stationarity_of_neg_transpose_mulVec {P₁ P₂ : PlacedPolytope} {q : Pose}
    {lam : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ}
    (h : (-pairLPMatrix P₁ P₂ q)ᵀ *ᵥ lam = pairObjCost) :
    pairObjCost + (pairLPMatrix P₁ P₂ q)ᵀ *ᵥ lam = 0 := by
  rw [Matrix.transpose_neg, Matrix.neg_mulVec] at h
  exact add_eq_zero_iff_eq_neg.mpr h.symm

private lemma sum_lam_mul_slack_eq {P₁ P₂ : PlacedPolytope} (q : Pose)
    {lam : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ}
    (hst : pairObjCost + (pairLPMatrix P₁ P₂ q)ᵀ *ᵥ lam = 0) (z : Fin 4 → ℝ) :
    ∑ i, lam i * (pairLPRHS P₁ P₂ q i - (pairLPMatrix P₁ P₂ q *ᵥ z) i) =
      pairLPRHS P₁ P₂ q ⬝ᵥ lam + pairObjCost ⬝ᵥ z := by
  rw [dotProduct_pairObjCost_of_stationarity q hst]
  simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun k _ ↦ mul_comm (lam k) (pairLPRHS P₁ P₂ q k)]; ring

/-- Logarithmic barrier objective `B_τ(z, q)` (`main.tex:341`). -/
@[expose] noncomputable def barrierObj (P₁ P₂ : PlacedPolytope) (τ : ℝ)
    (z : Fin 4 → ℝ) (q : Pose) : ℝ :=
  LinearProgramming.logBarrierObj (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q) pairObjCost τ z

lemma barrierObj_def (P₁ P₂ : PlacedPolytope) (τ : ℝ) (z : Fin 4 → ℝ) (q : Pose) :
    barrierObj P₁ P₂ τ z q =
      LinearProgramming.logBarrierObj
        (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q) pairObjCost τ z := rfl

theorem barrierObj_eq_constraintResidual (P₁ P₂ : PlacedPolytope) (τ : ℝ)
    (z : Fin 4 → ℝ) (q : Pose) :
    barrierObj P₁ P₂ τ z q =
      pairObjCost ⬝ᵥ z - τ * ∑ i, Real.log (-pairConstraintResidual P₁ P₂ z q i) := by
  simp only [barrierObj_def, LinearProgramming.logBarrierObj_def, pairConstraintResidual_apply,
    neg_sub]

/-- Alternative smooth SDF `\tilde{Φ}_τ(q) = min_z B_τ(z, q)` (`\eqref{barrierprob}`). -/
@[expose] noncomputable def altSmoothSDF (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose) : ℝ :=
  barrierObj P₁ P₂ τ (pairPrimalCentral P₁ P₂ τ q) q

lemma altSmoothSDF_def (P₁ P₂ : PlacedPolytope) (τ : ℝ) (q : Pose) :
    altSmoothSDF P₁ P₂ τ q = barrierObj P₁ P₂ τ (pairPrimalCentral P₁ P₂ τ q) q := rfl

theorem isMinOn_barrierObj_pairPrimalCentral {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) (q : Pose) :
    pairPrimalCentral P₁ P₂ τ q ∈
      LinearProgramming.IneqPrimalStrictSet (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q) ∧
    IsMinOn (fun z ↦ barrierObj P₁ P₂ τ z q)
      (LinearProgramming.IneqPrimalStrictSet (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q))
      (pairPrimalCentral P₁ P₂ τ q) := by
  have hcp := isIneqCentralPathPoint_pair hP₁ hP₂ hτ q
  exact ⟨hcp.mulVec_lt, (LinearProgramming.isMinOn_logBarrierObj_iff_exists_isIneqCentralPathPoint
    hτ hcp.mulVec_lt).mpr ⟨pairDualCentral P₁ P₂ τ q, hcp⟩⟩

theorem eq_pairPrimalCentral_of_isMinOn_barrierObj {P₁ P₂ : PlacedPolytope}
    (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) {q : Pose} {z : Fin 4 → ℝ}
    (hz : z ∈ LinearProgramming.IneqPrimalStrictSet (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q))
    (hmin : IsMinOn (fun z' ↦ barrierObj P₁ P₂ τ z' q)
      (LinearProgramming.IneqPrimalStrictSet (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q)) z) :
    z = pairPrimalCentral P₁ P₂ τ q := by
  obtain ⟨lam, hcp⟩ :=
    (LinearProgramming.isMinOn_logBarrierObj_iff_exists_isIneqCentralPathPoint hτ hz).mp hmin
  exact (LinearProgramming.eq_centralPath_of_isIneqCentralPathPoint
    (pairLPMatrix_mulVec_injective hP₂ q) hτ hcp).1

theorem altSmoothSDF_eq_sInf {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) (q : Pose) :
    altSmoothSDF P₁ P₂ τ q =
      sInf ((fun z ↦ barrierObj P₁ P₂ τ z q) ''
        LinearProgramming.IneqPrimalStrictSet (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q)) := by
  obtain ⟨hmem, hmin⟩ := isMinOn_barrierObj_pairPrimalCentral hP₁ hP₂ hτ q
  have hleast : IsLeast ((fun z ↦ barrierObj P₁ P₂ τ z q) ''
      LinearProgramming.IneqPrimalStrictSet (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q))
      (altSmoothSDF P₁ P₂ τ q) :=
    ⟨⟨pairPrimalCentral P₁ P₂ τ q, hmem, rfl⟩, Set.forall_mem_image.mpr hmin⟩
  exact hleast.csInf_eq.symm

theorem coordGrad_altSmoothSDF_eq_contactNormalApprox {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) {τ : ℝ} (hτ : 0 < τ) (q : Pose) :
    AdjointSensitivity.coordGrad
      (fun q' : Fin 7 → ℝ ↦ altSmoothSDF P₁ P₂ τ (poseEquiv.symm q')) (poseEquiv q) =
        contactNormalApprox P₁ P₂ τ q := by
  let φ : (Fin 4 → ℝ) → (Fin 7 → ℝ) → ℝ := fun z q' ↦ barrierObj P₁ P₂ τ z (poseEquiv.symm q')
  let xMap : (Fin 7 → ℝ) → (Fin 4 → ℝ) := fun q' ↦ pairPrimalCentral P₁ P₂ τ (poseEquiv.symm q')
  let u : Fin 7 → ℝ := poseEquiv q
  have hcp := isIneqCentralPathPoint_pair hP₁ hP₂ hτ q
  have hxMap_u : xMap u = pairPrimalCentral P₁ P₂ τ q := by simp [xMap, u]
  have hx_diff : DifferentiableAt ℝ xMap u :=
    ((contDiff_fst.comp (contDiff_pairPrimalDualCentral hP₁ hP₂ hτ le_rfl)).differentiable
      one_ne_zero).differentiableAt
  have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (xMap u, u) := by
    have heq : Function.uncurry φ = fun p : (Fin 4 → ℝ) × (Fin 7 → ℝ) ↦
        (∑ j : Fin 4, pairObjCost j * p.1 j) - τ * ∑ i, Real.log
          (pairLPRHS P₁ P₂ (poseEquiv.symm p.2) i -
            ∑ c : Fin 4, pairLPMatrix P₁ P₂ (poseEquiv.symm p.2) i c * p.1 c) := by
      ext ⟨z, q'⟩
      simp [φ, barrierObj_def, LinearProgramming.logBarrierObj_def, Matrix.mulVec, dotProduct]
    rw [heq]
    have hp1 : ∀ c : Fin 4, DifferentiableAt ℝ (fun p : (Fin 4 → ℝ) × (Fin 7 → ℝ) ↦ p.1 c)
        (xMap u, u) := fun c ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) c).comp
        (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 7 → ℝ))).differentiableAt
    refine (DifferentiableAt.fun_sum fun j _ ↦ (hp1 j).const_mul _).sub
      ((DifferentiableAt.fun_sum fun i _ ↦ ?_).const_mul τ)
    have hA : ∀ c : Fin 4, DifferentiableAt ℝ (fun p : (Fin 4 → ℝ) × (Fin 7 → ℝ) ↦
        pairLPMatrix P₁ P₂ (poseEquiv.symm p.2) i c) (xMap u, u) := fun c ↦
      (((contDiff_pairLPMatrix P₁ P₂ (k := 1) i c).differentiable one_ne_zero).comp
        differentiable_snd).differentiableAt
    have hb := (((contDiff_pairLPRHS P₁ P₂ (k := 1) i).differentiable one_ne_zero).comp
      differentiable_snd).differentiableAt (x := (xMap u, u))
    refine (hb.sub (DifferentiableAt.fun_sum fun c _ ↦ (hA c).mul (hp1 c))).log ?_
    have hlt := hcp.mulVec_lt i
    rw [← hxMap_u] at hlt
    simpa [u, Matrix.mulVec, dotProduct] using (sub_pos.mpr hlt).ne'
  have hcomp := AdjointSensitivity.coordGrad_comp_stateMap hφ_diff hx_diff
  have hgradX : AdjointSensitivity.partialGradX φ (xMap u) u = 0 := by
    rw [AdjointSensitivity.partialGradX_def]
    have hslice : (fun z ↦ φ z u) =
        LinearProgramming.logBarrierObj (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q) pairObjCost τ :=
      funext fun z ↦ by simp [φ, u, barrierObj_def]
    have hz_mem : xMap u ∈
        LinearProgramming.IneqPrimalStrictSet (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q) :=
      (LinearProgramming.mem_ineqPrimalStrictSet_iff).mpr fun i ↦ hxMap_u ▸ hcp.mulVec_lt i
    have hfd := LinearProgramming.hasFDerivAt_logBarrierObj pairObjCost τ hz_mem
    have hlam : (fun i ↦ τ / (pairLPRHS P₁ P₂ q i - (pairLPMatrix P₁ P₂ q *ᵥ xMap u) i)) =
        pairDualCentral P₁ P₂ τ q := funext fun i ↦ by
      rw [hxMap_u]
      exact (eq_div_of_mul_eq (sub_pos.mpr (hcp.mulVec_lt i)).ne' (hcp.compSlack i)).symm
    rw [hlam, hcp.stat] at hfd
    have hf0 : fderiv ℝ (fun z ↦ φ z u) (xMap u) = 0 := by
      rw [hslice, hfd.fderiv]; ext dx; simp
    ext j; simp [AdjointSensitivity.coordGrad_apply, hf0]
  have hgradU : AdjointSensitivity.partialGradU φ (xMap u) u = contactNormalApprox P₁ P₂ τ q := by
    let z₀ := xMap u
    let lam₀ := pairDualCentral P₁ P₂ τ q
    let g : (Fin 7 → ℝ) → _ → ℝ := fun q' r ↦ pairConstraintResidual P₁ P₂ z₀ (poseEquiv.symm q') r
    have hg_diff : DifferentiableAt ℝ g u :=
      ((contDiff_pairConstraintResidual P₁ P₂ z₀ (k := 1)).differentiable
        one_ne_zero).differentiableAt
    have hgi : ∀ i, DifferentiableAt ℝ (fun q' ↦ g q' i) u :=
      fun i ↦ (differentiableAt_pi.mp hg_diff) i
    let L : (Fin 7 → ℝ) →L[ℝ] ℝ := ∑ i, lam₀ i • fderiv ℝ (fun q' ↦ g q' i) u
    have hpos : ∀ i, 0 < -g u i := fun i ↦ by
      simpa [g, u, z₀, hxMap_u, pairConstraintResidual_apply, neg_sub] using
        sub_pos.mpr (hcp.mulVec_lt i)
    have hfd_φ : HasFDerivAt (fun q' ↦ φ z₀ q') L u := by
      have heq : (fun q' ↦ φ z₀ q') =
          fun q' ↦ pairObjCost ⬝ᵥ z₀ - τ * ∑ i, Real.log (-g q' i) :=
        funext fun q' ↦ barrierObj_eq_constraintResidual P₁ P₂ τ z₀ (poseEquiv.symm q')
      have hterm : ∀ i, HasFDerivAt (fun q' ↦ Real.log (-g q' i))
          ((-g u i)⁻¹ • (-fderiv ℝ (fun q' ↦ g q' i) u)) u := fun i ↦ by
        have hng : HasFDerivAt (fun q' ↦ -g q' i) (-fderiv ℝ (fun q' ↦ g q' i) u) u :=
          (hgi i).hasFDerivAt.neg
        exact (Real.hasDerivAt_log (hpos i).ne').comp_hasFDerivAt u hng
      rw [heq]
      refine ((hasFDerivAt_const (𝕜 := ℝ) (pairObjCost ⬝ᵥ z₀) u).fun_sub
        ((HasFDerivAt.fun_sum fun i _ ↦ hterm i).const_mul τ)).congr_fderiv ?_
      ext dq
      simp only [L, smul_apply, FunLike.coe_sum, Finset.sum_apply, neg_apply, smul_eq_mul, zero_sub]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcomp_i : lam₀ i * (-g u i) = τ := by
        simpa [lam₀, g, u, z₀, hxMap_u, pairConstraintResidual_apply, neg_sub] using hcp.compSlack i
      rw [← hcomp_i]; field_simp [neg_ne_zero.mp (hpos i).ne']
    have hfd_g : HasFDerivAt (fun q' ↦ g q' ⬝ᵥ lam₀) L u := by
      rw [show (fun q' ↦ g q' ⬝ᵥ lam₀) = fun q' ↦ ∑ i, lam₀ i • g q' i from
        funext fun q' ↦ by simp [dotProduct, mul_comm]]
      exact HasFDerivAt.fun_sum fun i _ ↦ (hgi i).hasFDerivAt.const_smul (lam₀ i)
    have hfd_eq := hfd_φ.fderiv.trans hfd_g.fderiv.symm
    have hcn : contactNormalApprox P₁ P₂ τ q = (AdjointSensitivity.coordJacobian g u)ᵀ *ᵥ lam₀ := by
      simp only [contactNormalApprox_def, contactNormalVec_def, pairCentralSol_inl,
        pairCentralSol_inr, pairGradQ_def]
      change (AdjointSensitivity.coordJacobian (fun q' ↦ pairConstraintResidual P₁ P₂
        (pairPrimalCentral P₁ P₂ τ q) (poseEquiv.symm q')) (poseEquiv q))ᵀ *ᵥ lam₀ = _
      rw [← hxMap_u]
    rw [AdjointSensitivity.partialGradU_def, AdjointSensitivity.coordGrad_def, hfd_eq,
      ← AdjointSensitivity.coordGrad_def, hcn]
    exact AdjointSensitivity.coordGrad_dotProduct_const hg_diff lam₀
  rw [show (fun q' ↦ altSmoothSDF P₁ P₂ τ (poseEquiv.symm q')) = fun q' ↦ φ (xMap q') q' from rfl,
    hcomp, hgradX, Matrix.mulVec_zero, add_zero, hgradU]

theorem tendsto_altSmoothSDF {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) (q : Pose) :
    Tendsto (fun τ ↦ altSmoothSDF P₁ P₂ τ q) (𝓝[>] 0) (𝓝 (exactSDF P₁ P₂ q)) := by
  let _ : Nonempty (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) :=
    ⟨Sum.inl ⟨0, PlacedPolytope.numHalfspaces_pos_of_bounded hP₁.1⟩⟩
  obtain ⟨zStar, _, hzStar, _, _⟩ := pairLP_exists_optimal hP₁ hP₂ q
  obtain ⟨z₀, hz₀, hz₀_gap⟩ := exists_strictPrimalFeasible_pairLP P₁ P₂ q
  obtain ⟨lam₀, hlam₀_pos, hlam₀_st⟩ := exists_strictDualFeasible_pairLP hP₁ hP₂
  let m : ℝ := Fintype.card (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces)
  let c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty lam₀
  have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hlam₀_pos i
  let Chi : ℝ := max ((lam₀ ⬝ᵥ pairLPRHS P₁ P₂ q + exactSDF P₁ P₂ q + m) / c₀) 1
  let Clo : ℝ := max (m + pairObjCost ⬝ᵥ z₀ - exactSDF P₁ P₂ q) 1
  have hClo : 0 < Clo := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlog : ∀ i, Tendsto (fun τ : ℝ ↦ τ * Real.log
      (pairLPRHS P₁ P₂ q i - (pairLPMatrix P₁ P₂ q *ᵥ pairPrimalCentral P₁ P₂ τ q) i))
      (𝓝[>] 0) (𝓝 0) := by
    intro i
    have hid : Tendsto (fun τ : ℝ ↦ τ) (𝓝 (0 : ℝ)) (𝓝 0) := tendsto_id
    have hup : Tendsto (fun τ : ℝ ↦ τ * Real.log Chi) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hid.mul_const (Real.log Chi)).mono_left nhdsWithin_le_nhds
    have hlo : Tendsto (fun τ : ℝ ↦ τ * Real.log (τ / Clo)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun τ : ℝ ↦ τ * Real.log τ - τ * Real.log Clo) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((Real.continuous_mul_log.tendsto 0).sub
          (hid.mul_const (Real.log Clo))).mono_left nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
      rw [Real.log_div hτ.ne' hClo.ne', mul_sub]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_ <;>
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ hτ
    · have hcp := isIneqCentralPathPoint_pair hP₁ hP₂ hτ.1 q
      have hs_pos : 0 < pairLPRHS P₁ P₂ q i -
          (pairLPMatrix P₁ P₂ q *ᵥ pairPrimalCentral P₁ P₂ τ q) i := sub_pos.mpr (hcp.mulVec_lt i)
      have hsum_lam := LinearProgramming.sum_centralPathDual_le
        (pairLPMatrix_mulVec_injective hP₂ q) zero_lt_one hz₀_gap
        ⟨lam₀, hlam₀_pos, hlam₀_st q⟩ hτ.1 hzStar
      have hlam_le : pairDualCentral P₁ P₂ τ q i ≤ Clo := by
        have h1 := Finset.single_le_sum (fun j _ ↦ (hcp.lam_pos j).le) (Finset.mem_univ i)
        rw [pairDualCentral_def] at h1
        refine ((h1.trans hsum_lam).trans ?_).trans (le_max_left _ _)
        rw [div_one, ← exactSDF_eq_dotProduct_of_isOptimal hzStar]
        have hm : m * τ ≤ m * 1 := mul_le_mul_of_nonneg_left hτ.2.le (Nat.cast_nonneg _)
        linarith
      have hdiv : τ / Clo ≤ pairLPRHS P₁ P₂ q i -
          (pairLPMatrix P₁ P₂ q *ᵥ pairPrimalCentral P₁ P₂ τ q) i := by
        rw [div_le_iff₀ hClo, mul_comm _ Clo]
        calc τ = pairDualCentral P₁ P₂ τ q i * (pairLPRHS P₁ P₂ q i -
              (pairLPMatrix P₁ P₂ q *ᵥ pairPrimalCentral P₁ P₂ τ q) i) := (hcp.compSlack i).symm
          _ ≤ Clo * (pairLPRHS P₁ P₂ q i -
              (pairLPMatrix P₁ P₂ q *ᵥ pairPrimalCentral P₁ P₂ τ q) i) :=
            mul_le_mul_of_nonneg_right hlam_le hs_pos.le
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hτ.1 hClo) hdiv) hτ.1.le
    · have hcp := isIneqCentralPathPoint_pair hP₁ hP₂ hτ.1 q
      have hs_pos : ∀ j, 0 < pairLPRHS P₁ P₂ q j -
          (pairLPMatrix P₁ P₂ q *ᵥ pairPrimalCentral P₁ P₂ τ q) j :=
        fun j ↦ sub_pos.mpr (hcp.mulVec_lt j)
      have hsub := LinearProgramming.dotProduct_centralPathPrimal_sub_le
        (pairLPMatrix_mulVec_injective hP₂ q) ⟨z₀, hz₀⟩ ⟨lam₀, hlam₀_pos, hlam₀_st q⟩ hτ.1 hzStar
      have hdot : ∑ j, lam₀ j * (pairLPRHS P₁ P₂ q j -
            (pairLPMatrix P₁ P₂ q *ᵥ pairPrimalCentral P₁ P₂ τ q) j) =
          lam₀ ⬝ᵥ pairLPRHS P₁ P₂ q + pairObjCost ⬝ᵥ pairPrimalCentral P₁ P₂ τ q :=
        (sum_lam_mul_slack_eq q (hlam₀_st q) _).trans (by rw [dotProduct_comm])
      have hterm := Finset.single_le_sum (fun j _ ↦ mul_nonneg (hlam₀_pos j).le (hs_pos j).le)
        (Finset.mem_univ i)
      have hs_le : pairLPRHS P₁ P₂ q i -
          (pairLPMatrix P₁ P₂ q *ᵥ pairPrimalCentral P₁ P₂ τ q) i ≤ Chi := by
        have hc0i : c₀ ≤ lam₀ i := Finset.inf'_le _ (Finset.mem_univ i)
        have h1 := mul_le_mul_of_nonneg_right hc0i (hs_pos i).le
        have hm : m * τ ≤ m * 1 := mul_le_mul_of_nonneg_left hτ.2.le (Nat.cast_nonneg _)
        rw [← exactSDF_eq_dotProduct_of_isOptimal hzStar, ← pairPrimalCentral_def] at hsub
        exact ((le_div_iff₀ hc₀).mpr (by linarith)).trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (hs_pos i) hs_le) hτ.1.le
  have heq : (fun τ ↦ altSmoothSDF P₁ P₂ τ q) = fun τ ↦ smoothSDF P₁ P₂ τ q -
      ∑ i, τ * Real.log (pairLPRHS P₁ P₂ q i -
        (pairLPMatrix P₁ P₂ q *ᵥ pairPrimalCentral P₁ P₂ τ q) i) := by
    ext τ; rw [altSmoothSDF_def, barrierObj_def, LinearProgramming.logBarrierObj_def,
      smoothSDF_def, Finset.mul_sum]
  rw [heq, show exactSDF P₁ P₂ q =
    exactSDF P₁ P₂ q - ∑ _ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces, (0 : ℝ) by simp]
  exact (tendsto_smoothSDF hP₁ hP₂ q).sub (tendsto_finsetSum Finset.univ fun i _ ↦ hlog i)

end BarrierInterpretation

/-! ### 2. Optimal Solution Sets, Compactness, and Saddle Bounds -/

section OptimalSetsAndSaddle

/-- Primal optimal solution set `\bar{Z}_0(q)` of `\eqref{sdfopt}` (`main.tex:323`). -/
@[expose] def primalOptSet (P₁ P₂ : PlacedPolytope) (q : Pose) : Set (Fin 4 → ℝ) :=
  {z | LinearProgramming.IsUnrestrictedIneqPrimalOptimal
    (-pairLPMatrix P₁ P₂ q) (-pairLPRHS P₁ P₂ q) pairObjCost z}

/-- Dual optimal solution set `\bar{Λ}_0(q)` of `\eqref{sdfopt}` (`main.tex:323`). -/
@[expose] def dualOptSet (P₁ P₂ : PlacedPolytope) (q : Pose) :
    Set (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ) :=
  {lam | LinearProgramming.IsUnrestrictedIneqDualOptimal
    (-pairLPMatrix P₁ P₂ q) (-pairLPRHS P₁ P₂ q) pairObjCost lam}

theorem primalOptSet_nonempty {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) (q : Pose) :
    (primalOptSet P₁ P₂ q).Nonempty :=
  let ⟨z, _, hz, _, _⟩ := pairLP_exists_optimal hP₁ hP₂ q
  ⟨z, hz⟩

theorem dualOptSet_nonempty {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) (q : Pose) :
    (dualOptSet P₁ P₂ q).Nonempty :=
  let ⟨_, lam, _, hlam, _⟩ := pairLP_exists_optimal hP₁ hP₂ q
  ⟨lam, hlam⟩

theorem dualOpt_dotProduct_eq_exactSDF {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) {q : Pose}
    {lam : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ} (hlam : lam ∈ dualOptSet P₁ P₂ q) :
    (-pairLPRHS P₁ P₂ q) ⬝ᵥ lam = exactSDF P₁ P₂ q := by
  obtain ⟨zStar, lamStar, hzStar, hlamStar, hval⟩ := pairLP_exists_optimal hP₁ hP₂ q
  have h1 : (-pairLPRHS P₁ P₂ q) ⬝ᵥ lam = (-pairLPRHS P₁ P₂ q) ⬝ᵥ lamStar :=
    le_antisymm (hlamStar.dotProduct_le hlam.1) (hlam.dotProduct_le hlamStar.1)
  exact h1.trans (hval.symm.trans (exactSDF_eq_dotProduct_of_isOptimal hzStar).symm)

theorem exists_norm_le_of_polytopeLPBlock {P₂ : PlacedPolytope} (hP₂ : P₂.IsRegular)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin 4 → ℝ,
      (∀ r₂, |(polytopeLPBlock P₂ P₂.offset *ᵥ z) r₂| ≤ M) → ‖z‖ ≤ C := by
  let f := (polytopeLPBlock P₂ P₂.offset).mulVecLin
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (polytopeLPBlock_mulVec_injective hP₂))
  let L : (Fin P₂.numHalfspaces → ℝ) →L[ℝ] (Fin 4 → ℝ) := ⟨g, g.continuous_of_finiteDimensional⟩
  refine ⟨‖L‖ * M, mul_nonneg (norm_nonneg L) hM, fun z hz ↦ ?_⟩
  calc ‖z‖ = ‖L (polytopeLPBlock P₂ P₂.offset *ᵥ z)‖ :=
      by rw [show L (polytopeLPBlock P₂ P₂.offset *ᵥ z) = z from DFunLike.congr_fun hg z]
    _ ≤ ‖L‖ * ‖polytopeLPBlock P₂ P₂.offset *ᵥ z‖ := L.le_opNorm _
    _ ≤ ‖L‖ * M := mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hM).mpr hz) (norm_nonneg L)

theorem exists_nhds_compact_primal_dual {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) (q : Pose) :
    ∃ U ∈ 𝓝 (poseEquiv q), ∃ (Kz : Set (Fin 4 → ℝ))
      (Kl : Set (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ)),
      IsCompact Kz ∧ IsCompact Kl ∧
      ∀ q' ∈ U, primalOptSet P₁ P₂ (poseEquiv.symm q') ⊆ Kz ∧
        dualOptSet P₁ P₂ (poseEquiv.symm q') ⊆ Kl := by
  let _ : Nonempty (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) :=
    ⟨Sum.inl ⟨0, PlacedPolytope.numHalfspaces_pos_of_bounded hP₁.1⟩⟩
  obtain ⟨z₀, -, hz₀_gap⟩ := exists_strictPrimalFeasible_pairLP P₁ P₂ q
  obtain ⟨lam₀, hlam₀_pos, hlam₀_st⟩ := exists_strictDualFeasible_pairLP hP₁ hP₂
  let U : Set (Fin 7 → ℝ) := {q' |
    (∀ i, 1 / 2 < pairLPRHS P₁ P₂ (poseEquiv.symm q') i -
      (pairLPMatrix P₁ P₂ (poseEquiv.symm q') *ᵥ z₀) i) ∧
    (∀ i, |pairLPRHS P₁ P₂ (poseEquiv.symm q') i| < |pairLPRHS P₁ P₂ q i| + 1)}
  have hU_mem : U ∈ 𝓝 (poseEquiv q) := by
    have h1 : ∀ i, ∀ᶠ q' in 𝓝 (poseEquiv q),
        1 / 2 < pairLPRHS P₁ P₂ (poseEquiv.symm q') i -
          (pairLPMatrix P₁ P₂ (poseEquiv.symm q') *ᵥ z₀) i := fun i ↦ by
      have hcont : Continuous fun q' ↦ pairLPRHS P₁ P₂ (poseEquiv.symm q') i -
          (pairLPMatrix P₁ P₂ (poseEquiv.symm q') *ᵥ z₀) i := by
        simp only [Matrix.mulVec, dotProduct]
        exact (contDiff_pairLPRHS P₁ P₂ (k := 1) i).continuous.sub (continuous_finsetSum Finset.univ
          fun c _ ↦ (contDiff_pairLPMatrix P₁ P₂ (k := 1) i c).continuous.mul continuous_const)
      exact continuousAt_const.eventually_lt hcont.continuousAt
        (by simpa using lt_of_lt_of_le (by norm_num) (hz₀_gap i))
    have h2 : ∀ i, ∀ᶠ q' in 𝓝 (poseEquiv q),
        |pairLPRHS P₁ P₂ (poseEquiv.symm q') i| < |pairLPRHS P₁ P₂ q i| + 1 := fun i ↦
      ((contDiff_pairLPRHS P₁ P₂ (k := 1) i).continuous.abs).continuousAt.eventually_lt
        continuousAt_const (by simp)
    exact (Filter.eventually_all.mpr h1).and (Filter.eventually_all.mpr h2)
  let B₁ : ℝ := ∑ i, (|pairLPRHS P₁ P₂ q i| + 1) * lam₀ i
  let Ml : ℝ := max (2 * (pairObjCost ⬝ᵥ z₀ + B₁)) 0
  let c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty lam₀
  have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hlam₀_pos i
  let Cs : ℝ := max ((B₁ + pairObjCost ⬝ᵥ z₀) / c₀) 0
  let M₂ : ℝ := (Finset.univ.sup' ⟨⟨0, PlacedPolytope.numHalfspaces_pos_of_bounded hP₂.1⟩,
    Finset.mem_univ _⟩ fun r₂ : Fin P₂.numHalfspaces ↦ |polytopeLPRHS P₂ P₂.offset r₂|) + Cs
  have hM₂ : 0 ≤ M₂ := add_nonneg (le_trans (abs_nonneg _) (Finset.le_sup'
    (fun r₂ : Fin P₂.numHalfspaces ↦ |polytopeLPRHS P₂ P₂.offset r₂|)
    (Finset.mem_univ ⟨0, PlacedPolytope.numHalfspaces_pos_of_bounded hP₂.1⟩))) (le_max_right _ _)
  obtain ⟨Cz, _, hbound⟩ := exists_norm_le_of_polytopeLPBlock hP₂ hM₂
  refine ⟨U, hU_mem, Set.pi Set.univ fun _ ↦ Set.Icc (-Cz) Cz,
    Set.pi Set.univ fun _ ↦ Set.Icc 0 Ml, isCompact_univ_pi fun _ ↦ isCompact_Icc,
    isCompact_univ_pi fun _ ↦ isCompact_Icc, fun q' hq' ↦ ?_⟩
  let qp := poseEquiv.symm q'
  have hlam₀_bd : |pairLPRHS P₁ P₂ qp ⬝ᵥ lam₀| ≤ B₁ :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul, abs_of_pos (hlam₀_pos i)]
      exact mul_le_mul_of_nonneg_right (hq'.2 i).le (hlam₀_pos i).le
  have hlam₀_feas : LinearProgramming.IsUnrestrictedIneqDualFeasible
      (-pairLPMatrix P₁ P₂ qp) pairObjCost lam₀ :=
    ⟨by rw [Matrix.transpose_neg, Matrix.neg_mulVec, neg_eq_iff_add_eq_zero, add_comm]
        exact hlam₀_st qp, fun i ↦ (hlam₀_pos i).le⟩
  have hz₀_feas : LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (-pairLPMatrix P₁ P₂ qp) (-pairLPRHS P₁ P₂ qp) z₀ := fun i ↦ by
    simpa [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using by linarith [(hq'.1 i).le]
  constructor
  · intro z hz j _
    change z ∈ primalOptSet P₁ P₂ qp at hz
    have hfeas : ∀ i, (pairLPMatrix P₁ P₂ qp *ᵥ z) i ≤ pairLPRHS P₁ P₂ qp i := fun i ↦ by
      simpa [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hz.1 i
    have hdot := sum_lam_mul_slack_eq qp (hlam₀_st qp) z
    have hval_le : pairObjCost ⬝ᵥ z ≤ pairObjCost ⬝ᵥ z₀ := hz.le_dotProduct hz₀_feas
    have hs_le : ∀ i, pairLPRHS P₁ P₂ qp i - (pairLPMatrix P₁ P₂ qp *ᵥ z) i ≤ Cs := fun i ↦ by
      have h1 := Finset.single_le_sum
        (fun k _ ↦ mul_nonneg (hlam₀_pos k).le (sub_nonneg.mpr (hfeas k))) (Finset.mem_univ i)
      have hc0i : c₀ ≤ lam₀ i := Finset.inf'_le _ (Finset.mem_univ i)
      have h1' := mul_le_mul_of_nonneg_right hc0i (sub_nonneg.mpr (hfeas i))
      have h2 : c₀ * (pairLPRHS P₁ P₂ qp i - (pairLPMatrix P₁ P₂ qp *ᵥ z) i) ≤
          B₁ + pairObjCost ⬝ᵥ z₀ := by linarith [(abs_le.mp hlam₀_bd).2]
      exact ((le_div_iff₀ hc₀).mpr (by linarith)).trans (le_max_left _ _)
    have hnorm : ‖z‖ ≤ Cz := hbound z fun r₂ ↦ by
      have hsub := hs_le (Sum.inr r₂); have hnn := sub_nonneg.mpr (hfeas (Sum.inr r₂))
      simp only [pairLPMatrix_mulVec_inr, pairLPRHS_inr] at hsub hnn
      have hr2 : |polytopeLPRHS P₂ P₂.offset r₂| ≤ M₂ - Cs := by
        dsimp only [M₂]; linarith [Finset.le_sup' (fun s : Fin P₂.numHalfspaces ↦
          |polytopeLPRHS P₂ P₂.offset s|) (Finset.mem_univ r₂)]
      exact abs_le.mpr ⟨by linarith [neg_abs_le (polytopeLPRHS P₂ P₂.offset r₂)],
        by linarith [le_abs_self (polytopeLPRHS P₂ P₂.offset r₂)]⟩
    exact abs_le.mp ((norm_le_pi_norm z j).trans hnorm)
  · intro lam hlam i _
    change lam ∈ dualOptSet P₁ P₂ qp at hlam
    have hnn := hlam.1.2
    have hle_sum := Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)
    have hdot := sum_lam_mul_slack_eq qp (stationarity_of_neg_transpose_mulVec hlam.1.1) z₀
    have hlam_le : pairLPRHS P₁ P₂ qp ⬝ᵥ lam ≤ B₁ :=
      (neg_le_neg_iff.mp (by simpa [neg_dotProduct] using hlam.dotProduct_le hlam₀_feas)).trans
        (abs_le.mp hlam₀_bd).2
    have hsum_le : (1 / 2 : ℝ) * ∑ j, lam j ≤ pairObjCost ⬝ᵥ z₀ + B₁ := by
      rw [Finset.mul_sum]
      calc ∑ j, (1 / 2 : ℝ) * lam j
          ≤ ∑ j, lam j * (pairLPRHS P₁ P₂ qp j - (pairLPMatrix P₁ P₂ qp *ᵥ z₀) j) :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [mul_comm (1 / 2 : ℝ)]; exact mul_le_mul_of_nonneg_left (hq'.1 j).le (hnn j)
        _ = pairLPRHS P₁ P₂ qp ⬝ᵥ lam + pairObjCost ⬝ᵥ z₀ := hdot
        _ ≤ pairObjCost ⬝ᵥ z₀ + B₁ := by linarith
    exact ⟨hnn i, hle_sum.trans ((by linarith : ∑ j, lam j ≤ 2 * (pairObjCost ⬝ᵥ z₀ + B₁)).trans
      (le_max_left _ _))⟩

theorem isCompact_primalOptSet {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) (q : Pose) :
    IsCompact (primalOptSet P₁ P₂ q) := by
  obtain ⟨U, hU, Kz, _, hKz, _, hsub⟩ := exists_nhds_compact_primal_dual hP₁ hP₂ q
  have hcl : IsClosed (primalOptSet P₁ P₂ q) := by
    have heq : primalOptSet P₁ P₂ q =
        (⋂ i, (fun z ↦ (pairLPMatrix P₁ P₂ q *ᵥ z) i) ⁻¹' Set.Iic (pairLPRHS P₁ P₂ q i)) ∩
        ((fun z ↦ pairObjCost ⬝ᵥ z) ⁻¹' Set.Iic (exactSDF P₁ P₂ q)) := by
      ext z
      refine ⟨fun hz ↦ ⟨Set.mem_iInter.mpr fun i ↦ by
          simpa [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using hz.1 i,
        (exactSDF_eq_dotProduct_of_isOptimal hz).symm.le⟩, ?_⟩
      rintro ⟨hf, hle⟩
      have hfeas : LinearProgramming.IsUnrestrictedIneqPrimalFeasible
          (-pairLPMatrix P₁ P₂ q) (-pairLPRHS P₁ P₂ q) z := fun i ↦ by
        simpa [Matrix.neg_mulVec, Pi.neg_apply, neg_le_neg_iff] using Set.mem_iInter.mp hf i
      obtain ⟨zStar, _, hzStar, _, _⟩ := pairLP_exists_optimal hP₁ hP₂ q
      exact ⟨hfeas, fun z' hz' ↦ le_trans hle
        ((exactSDF_eq_dotProduct_of_isOptimal hzStar) ▸ hzStar.le_dotProduct hz')⟩
    rw [heq]
    refine (isClosed_iInter fun i ↦ isClosed_Iic.preimage ?_).inter (isClosed_Iic.preimage ?_) <;>
      · simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum Finset.univ fun c _ ↦ continuous_const.mul (continuous_apply c)
  exact hKz.of_isClosed_subset hcl (by simpa using (hsub _ (mem_of_mem_nhds hU)).1)

theorem isCompact_dualOptSet {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) (q : Pose) :
    IsCompact (dualOptSet P₁ P₂ q) := by
  obtain ⟨U, hU, _, Kl, _, hKl, hsub⟩ := exists_nhds_compact_primal_dual hP₁ hP₂ q
  have hcl : IsClosed (dualOptSet P₁ P₂ q) := by
    have heq : dualOptSet P₁ P₂ q =
        ((fun lam ↦ (-pairLPMatrix P₁ P₂ q)ᵀ *ᵥ lam) ⁻¹' {pairObjCost}) ∩
        (⋂ i, (fun lam : _ → ℝ ↦ lam i) ⁻¹' Set.Ici 0) ∩
        ((fun lam ↦ (-pairLPRHS P₁ P₂ q) ⬝ᵥ lam) ⁻¹' Set.Ici (exactSDF P₁ P₂ q)) := by
      ext lam
      refine ⟨fun hlam ↦ ⟨⟨hlam.1.1, Set.mem_iInter.mpr fun i ↦ hlam.1.2 i⟩,
        (dualOpt_dotProduct_eq_exactSDF hP₁ hP₂ hlam).ge⟩, ?_⟩
      rintro ⟨⟨hst, hnn⟩, hge⟩
      obtain ⟨_, lamStar, _, hlamStar, _⟩ := pairLP_exists_optimal hP₁ hP₂ q
      exact ⟨⟨hst, fun i ↦ Set.mem_iInter.mp hnn i⟩, fun lam' hlam' ↦
        (hlamStar.dotProduct_le hlam').trans
          ((dualOpt_dotProduct_eq_exactSDF hP₁ hP₂ hlamStar).symm ▸ hge)⟩
    rw [heq]
    refine ((isClosed_singleton.preimage (continuous_pi fun j ↦ ?_)).inter
      (isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i))).inter
      (isClosed_Ici.preimage ?_) <;>
      · simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)
  exact hKl.of_isClosed_subset hcl (by simpa using (hsub _ (mem_of_mem_nhds hU)).2)

theorem pairGradQ_mulVec_apply (P₁ P₂ : PlacedPolytope) (z : Fin 4 → ℝ) (q : Pose)
    (d : Fin 7 → ℝ) (r : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) :
    (pairGradQ P₁ P₂ z q *ᵥ d) r =
      (∑ c : Fin 4, fderiv ℝ (fun q' ↦ pairLPMatrix P₁ P₂ (poseEquiv.symm q') r c)
        (poseEquiv q) d * z c) -
      fderiv ℝ (fun q' ↦ pairLPRHS P₁ P₂ (poseEquiv.symm q') r) (poseEquiv q) d := by
  have hg_diff : DifferentiableAt ℝ
      (fun q' ↦ pairConstraintResidual P₁ P₂ z (poseEquiv.symm q')) (poseEquiv q) :=
    ((contDiff_pairConstraintResidual P₁ P₂ z (k := 1)).differentiable
      one_ne_zero).differentiableAt
  have hsum : HasFDerivAt (fun q' ↦ pairConstraintResidual P₁ P₂ z (poseEquiv.symm q') r)
      ((∑ c : Fin 4, z c • fderiv ℝ (fun q' ↦ pairLPMatrix P₁ P₂ (poseEquiv.symm q') r c)
        (poseEquiv q)) - fderiv ℝ (fun q' ↦ pairLPRHS P₁ P₂ (poseEquiv.symm q') r)
          (poseEquiv q)) (poseEquiv q) := by
    rw [show (fun q' ↦ pairConstraintResidual P₁ P₂ z (poseEquiv.symm q') r) = fun q' ↦
        (∑ c : Fin 4, z c • pairLPMatrix P₁ P₂ (poseEquiv.symm q') r c) -
          pairLPRHS P₁ P₂ (poseEquiv.symm q') r from
      funext fun q' ↦ by simp [pairConstraintResidual_apply, Matrix.mulVec, dotProduct, mul_comm]]
    exact (HasFDerivAt.fun_sum fun c _ ↦ (((contDiff_pairLPMatrix P₁ P₂ (k := 1) r c).differentiable
      one_ne_zero).differentiableAt).hasFDerivAt.const_smul (z c)).fun_sub
      (((contDiff_pairLPRHS P₁ P₂ (k := 1) r).differentiable
        one_ne_zero).differentiableAt).hasFDerivAt
  rw [pairGradQ_def, AdjointSensitivity.coordJacobian_mulVec hg_diff,
    fderiv_pi (fun r' ↦ (differentiableAt_pi.mp hg_diff) r'), ContinuousLinearMap.pi_apply,
    hsum.fderiv]
  simp [mul_comm]

theorem continuous_pairGradQ (P₁ P₂ : PlacedPolytope) (q : Pose) :
    Continuous (fun z : Fin 4 → ℝ ↦ pairGradQ P₁ P₂ z q) := by
  refine continuous_pi fun r ↦ continuous_pi fun j ↦ ?_
  simp_rw [show (fun z : Fin 4 → ℝ ↦ pairGradQ P₁ P₂ z q r j) = fun z ↦
      (pairGradQ P₁ P₂ z q *ᵥ Pi.single j 1) r from
    funext fun z ↦ by simp [Matrix.mulVec, dotProduct, Pi.single_apply], pairGradQ_mulVec_apply]
  exact (continuous_finsetSum Finset.univ fun c _ ↦ continuous_const.mul (continuous_apply c)).sub
    continuous_const

theorem comap_inf_neBot_of_clusterPt {α β : Type*} [TopologicalSpace β]
    {F : Filter α} {f : α → β} {y : β} (h : ClusterPt y (Filter.map f F)) :
    (F ⊓ Filter.comap f (𝓝 y)).NeBot := by
  refine ⟨fun hbot ↦ ?_⟩
  obtain ⟨s, hs, t, ht, hst⟩ := Filter.mem_inf_iff.mp (hbot ▸ Filter.mem_bot)
  obtain ⟨u, hu, hut⟩ := Filter.mem_comap.mp ht
  have hst' : (∅ : Set α) = s ∩ t := hst
  have huc : uᶜ ∈ Filter.map f F := Filter.mem_map.mpr <| Filter.mem_of_superset hs fun x hx hxu ↦
    (Set.mem_empty_iff_false x).mp (hst'.symm ▸ ⟨hx, hut hxu⟩)
  exact h.neBot.ne <| Filter.empty_mem_iff_bot.mp <|
    Filter.mem_inf_iff.mpr ⟨u, hu, uᶜ, huc, (Set.inter_compl_self u).symm⟩

private lemma dotProduct_residual_nonpos_of_primalFeas {P₁ P₂ : PlacedPolytope} {q : Pose}
    {z : Fin 4 → ℝ} (hz : z ∈ primalOptSet P₁ P₂ q)
    {lam : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ} (hnn : ∀ i, 0 ≤ lam i) :
    lam ⬝ᵥ pairConstraintResidual P₁ P₂ z q ≤ 0 := by
  refine Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hnn i) ?_
  simpa [pairConstraintResidual_apply, sub_nonpos, Matrix.neg_mulVec, Pi.neg_apply,
    neg_le_neg_iff] using hz.1 i

theorem saddle_lower_bound {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) {q qh : Pose}
    {zh : Fin 4 → ℝ} (hzh : zh ∈ primalOptSet P₁ P₂ qh)
    {lam : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ} (hlam : lam ∈ dualOptSet P₁ P₂ q) :
    lam ⬝ᵥ (pairConstraintResidual P₁ P₂ zh qh - pairConstraintResidual P₁ P₂ zh q) ≤
      exactSDF P₁ P₂ qh - exactSDF P₁ P₂ q := by
  have hcz := dotProduct_pairObjCost_of_stationarity q
    (stationarity_of_neg_transpose_mulVec hlam.1.1) zh
  have hdiff : exactSDF P₁ P₂ qh - exactSDF P₁ P₂ q =
      -(lam ⬝ᵥ pairConstraintResidual P₁ P₂ zh q) := by
    rw [exactSDF_eq_dotProduct_of_isOptimal hzh, ← dualOpt_dotProduct_eq_exactSDF hP₁ hP₂ hlam,
      hcz, neg_dotProduct, dotProduct_comm (pairLPRHS P₁ P₂ q) lam]
    simp only [pairConstraintResidual_def, dotProduct_sub]; ring
  have hle0 := dotProduct_residual_nonpos_of_primalFeas hzh hlam.1.2
  rw [hdiff, dotProduct_sub]; linarith

theorem saddle_upper_bound {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) {q qh : Pose}
    {z : Fin 4 → ℝ} (hz : z ∈ primalOptSet P₁ P₂ q)
    {lamh : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ} (hlamh : lamh ∈ dualOptSet P₁ P₂ qh) :
    exactSDF P₁ P₂ qh - exactSDF P₁ P₂ q ≤
      lamh ⬝ᵥ (pairConstraintResidual P₁ P₂ z qh - pairConstraintResidual P₁ P₂ z q) := by
  have hcz := dotProduct_pairObjCost_of_stationarity qh
    (stationarity_of_neg_transpose_mulVec hlamh.1.1) z
  have hdiff : exactSDF P₁ P₂ qh - exactSDF P₁ P₂ q =
      lamh ⬝ᵥ pairConstraintResidual P₁ P₂ z qh := by
    rw [← dualOpt_dotProduct_eq_exactSDF hP₁ hP₂ hlamh, exactSDF_eq_dotProduct_of_isOptimal hz,
      hcz, neg_dotProduct, dotProduct_comm (pairLPRHS P₁ P₂ qh) lamh]
    simp only [pairConstraintResidual_def, dotProduct_sub]; ring
  have hle0 := dotProduct_residual_nonpos_of_primalFeas hz hlamh.1.2
  rw [hdiff, dotProduct_sub]; linarith

end OptimalSetsAndSaddle

/-! ### 3. Section 3.D Row-Rescaling -/

section RowRescaling

/-- Row-rescaled pair-LP constraint matrix `\tilde{A}(q) = \mathrm{diag}(\zeta) A(q)`
(`\eqref{sdfopt:scaled}`, `main.tex:441`). -/
@[expose] def rescaledPairLPMatrix (P₁ P₂ : PlacedPolytope) (q : Pose)
    (ζ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ) :
    Matrix (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) (Fin 4) ℝ :=
  Matrix.diagonal ζ * pairLPMatrix P₁ P₂ q

lemma rescaledPairLPMatrix_def (P₁ P₂ : PlacedPolytope) (q : Pose)
    (ζ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ) :
    rescaledPairLPMatrix P₁ P₂ q ζ = Matrix.diagonal ζ * pairLPMatrix P₁ P₂ q := rfl

@[simp, grind =] lemma rescaledPairLPMatrix_apply (P₁ P₂ : PlacedPolytope) (q : Pose)
    (ζ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ) (r) (c : Fin 4) :
    rescaledPairLPMatrix P₁ P₂ q ζ r c = ζ r * pairLPMatrix P₁ P₂ q r c := by
  rw [rescaledPairLPMatrix_def, Matrix.diagonal_mul]

/-- Row-rescaled pair-LP right-hand side `\tilde{b}(q) = \mathrm{diag}(\zeta) b(q)`
(`\eqref{sdfopt:scaled}`, `main.tex:441`). -/
@[expose] def rescaledPairLPRHS (P₁ P₂ : PlacedPolytope) (q : Pose)
    (ζ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ) :
    Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ :=
  Matrix.diagonal ζ *ᵥ pairLPRHS P₁ P₂ q

lemma rescaledPairLPRHS_def (P₁ P₂ : PlacedPolytope) (q : Pose)
    (ζ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ) :
    rescaledPairLPRHS P₁ P₂ q ζ = Matrix.diagonal ζ *ᵥ pairLPRHS P₁ P₂ q := rfl

@[simp, grind =] lemma rescaledPairLPRHS_apply (P₁ P₂ : PlacedPolytope) (q : Pose)
    (ζ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ) (r) :
    rescaledPairLPRHS P₁ P₂ q ζ r = ζ r * pairLPRHS P₁ P₂ q r := by
  rw [rescaledPairLPRHS_def, Matrix.mulVec_diagonal]

/-- Row-rescaled central-path KKT residual map `\tilde{F}_τ(\tilde{\gamma}, q)`
(`\eqref{KKTsystem:scaled}`, `main.tex:446–454`). -/
@[expose] def rescaledPairKKTMap (P₁ P₂ : PlacedPolytope) (τ : ℝ)
    (ζ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ)
    (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose) :
    Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ :=
  LinearProgramming.centralPathKKTMap
    (rescaledPairLPMatrix P₁ P₂ q ζ) (rescaledPairLPRHS P₁ P₂ q ζ) pairObjCost τ γ

lemma rescaledPairKKTMap_def (P₁ P₂ : PlacedPolytope) (τ : ℝ)
    (ζ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ)
    (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose) :
    rescaledPairKKTMap P₁ P₂ τ ζ γ q = LinearProgramming.centralPathKKTMap
      (rescaledPairLPMatrix P₁ P₂ q ζ) (rescaledPairLPRHS P₁ P₂ q ζ) pairObjCost τ γ := rfl

@[simp, grind =] lemma rescaledPairKKTMap_inl (P₁ P₂ : PlacedPolytope) (τ : ℝ)
    (ζ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ)
    (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose) (j : Fin 4) :
    rescaledPairKKTMap P₁ P₂ τ ζ γ q (Sum.inl j) =
      pairObjCost j + ((rescaledPairLPMatrix P₁ P₂ q ζ)ᵀ *ᵥ fun i ↦ γ (Sum.inr i)) j :=
  LinearProgramming.centralPathKKTMap_inl _ _ _ _ _ _

@[simp, grind =] lemma rescaledPairKKTMap_inr (P₁ P₂ : PlacedPolytope) (τ : ℝ)
    (ζ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ)
    (γ : Fin 4 ⊕ (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) → ℝ) (q : Pose) (i) :
    rescaledPairKKTMap P₁ P₂ τ ζ γ q (Sum.inr i) =
      γ (Sum.inr i) * (rescaledPairLPRHS P₁ P₂ q ζ i -
        (rescaledPairLPMatrix P₁ P₂ q ζ *ᵥ fun j ↦ γ (Sum.inl j)) i) - τ :=
  LinearProgramming.centralPathKKTMap_inr _ _ _ _ _ _

theorem isIneqCentralPathPoint_rescaled_iff {P₁ P₂ : PlacedPolytope} {q : Pose}
    {ζ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ} (hζ : ∀ i, 0 < ζ i)
    {τ : ℝ} {z : Fin 4 → ℝ}
    {lamTilde : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ} :
    LinearProgramming.IsIneqCentralPathPoint
      (rescaledPairLPMatrix P₁ P₂ q ζ) (rescaledPairLPRHS P₁ P₂ q ζ)
      pairObjCost τ z lamTilde ↔
    LinearProgramming.IsIneqCentralPathPoint
      (pairLPMatrix P₁ P₂ q) (pairLPRHS P₁ P₂ q)
      pairObjCost τ z (Matrix.diagonal ζ *ᵥ lamTilde) := by
  have hb : rescaledPairLPRHS P₁ P₂ q ζ = fun i ↦ ζ i * pairLPRHS P₁ P₂ q i :=
    funext fun i ↦ rescaledPairLPRHS_apply P₁ P₂ q ζ i
  have hlam : Matrix.diagonal ζ *ᵥ lamTilde = fun i ↦ ζ i * lamTilde i :=
    funext (Matrix.mulVec_diagonal ζ lamTilde)
  rw [rescaledPairLPMatrix_def, hb, hlam]
  exact LinearProgramming.isIneqCentralPathPoint_diagonal_mul_iff hζ

private lemma centralPathKKTMap_eq_zero_iff_isIneqCentralPathPoint
    {m : Type*} [Fintype m] (A : Matrix m (Fin 4) ℝ) (b : m → ℝ)
    {τ : ℝ} (hτ : 0 < τ) (z : Fin 4 → ℝ) (lam : m → ℝ) :
    (LinearProgramming.centralPathKKTMap A b pairObjCost τ (Sum.elim z lam) = 0 ∧
      ∀ i, 0 ≤ lam i) ↔
    LinearProgramming.IsIneqCentralPathPoint A b pairObjCost τ z lam := by
  constructor
  · rintro ⟨hmap, hnn⟩
    have hstat : pairObjCost + Aᵀ *ᵥ lam = 0 := by
      ext j; simpa [LinearProgramming.centralPathKKTMap_inl] using congr_fun hmap (Sum.inl j)
    have hcomp : ∀ i, lam i * (b i - (A *ᵥ z) i) = τ := fun i ↦ by
      simpa [LinearProgramming.centralPathKKTMap_inr, sub_eq_zero] using congr_fun hmap (Sum.inr i)
    have hpos : ∀ i, 0 < lam i := fun i ↦ lt_of_le_of_ne (hnn i) fun hz ↦ by
      have := hcomp i; rw [← hz, zero_mul] at this; linarith
    have hlt : ∀ i, (A *ᵥ z) i < b i := fun i ↦
      sub_pos.mp (pos_of_mul_pos_right (by rw [hcomp i]; exact hτ) (hnn i))
    exact ⟨hstat, hpos, hlt, hcomp⟩
  · intro hcp
    refine ⟨?_, fun i ↦ (hcp.lam_pos i).le⟩
    ext (j | i)
    · simpa [LinearProgramming.centralPathKKTMap_inl] using congr_fun hcp.stat j
    · simpa [LinearProgramming.centralPathKKTMap_inr, sub_eq_zero] using hcp.compSlack i

theorem rescaledPairKKTMap_eq_zero_iff {P₁ P₂ : PlacedPolytope} {q : Pose}
    {τ : ℝ} (hτ : 0 < τ)
    {ζ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ} (hζ : ∀ i, 0 < ζ i)
    (z : Fin 4 → ℝ) (lamTilde : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ) :
    (rescaledPairKKTMap P₁ P₂ τ ζ (Sum.elim z lamTilde) q = 0 ∧ ∀ i, 0 ≤ lamTilde i) ↔
    (pairKKTMap P₁ P₂ τ (Sum.elim z (Matrix.diagonal ζ *ᵥ lamTilde)) q = 0 ∧
      ∀ i, 0 ≤ (Matrix.diagonal ζ *ᵥ lamTilde) i) := by
  rw [rescaledPairKKTMap_def, pairKKTMap_def,
    centralPathKKTMap_eq_zero_iff_isIneqCentralPathPoint _ _ hτ,
    centralPathKKTMap_eq_zero_iff_isIneqCentralPathPoint _ _ hτ]
  exact isIneqCentralPathPoint_rescaled_iff hζ

end RowRescaling

end Papers.arxiv_2601_22849
