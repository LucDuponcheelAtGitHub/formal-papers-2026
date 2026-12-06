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

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Monoid

/-!
# Hogan Directional Derivative, Contact Normal Convergence, and Section 3 Notes

Formalizes Section 3.B (Hogan directional derivative `\eqref{dirderv}` and convergence of
`n_τ(q)` as `τ → 0⁺`) and regular `mkBoxPolytope` witnesses for `Papers/arxiv_2601_22849/README.md`
(`## Formalization Notes`) of Dietz, Albrecht, Frison, Diehl, and Nurkanović
(arXiv:2601.22849v1, CC BY 4.0) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2601_22849

open Filter Topology
open scoped ContDiff Matrix

/-! ### 1. Hogan Directional Derivative and Contact Normal Convergence -/

section HoganAndConvergence

/-- Hogan (1973) directional derivative
`min_{z ∈ \bar{Z}_0(q)} max_{λ ∈ \bar{Λ}_0(q)} dᵀ ∂_q g(z, q)ᵀ λ` of `Φ₀` in direction `d`
(repaired right-sided unnormalized `\eqref{dirderv}`). -/
@[expose] noncomputable def exactDirDeriv (P₁ P₂ : PlacedPolytope) (q : Pose) (d : Fin 7 → ℝ) :
    ℝ :=
  sInf ((fun z ↦ sSup ((fun lam ↦ d ⬝ᵥ ((pairGradQ P₁ P₂ z q)ᵀ *ᵥ lam)) ''
    dualOptSet P₁ P₂ q)) '' primalOptSet P₁ P₂ q)

lemma exactDirDeriv_def (P₁ P₂ : PlacedPolytope) (q : Pose) (d : Fin 7 → ℝ) :
    exactDirDeriv P₁ P₂ q d =
      sInf ((fun z ↦ sSup ((fun lam ↦ d ⬝ᵥ ((pairGradQ P₁ P₂ z q)ᵀ *ᵥ lam)) ''
        dualOptSet P₁ P₂ q)) '' primalOptSet P₁ P₂ q) := rfl

private lemma tendsto_pose_dirSlope {f : Pose → ℝ}
    (hf : ContDiff ℝ 1 (fun q' : Fin 7 → ℝ ↦ f (poseEquiv.symm q'))) (q : Pose) (d : Fin 7 → ℝ)
    {α : Type*} {F : Filter α} {h : α → ℝ} (hh : Tendsto h F (𝓝[>] (0 : ℝ))) :
    Tendsto (fun a ↦ (f (poseEquiv.symm (poseEquiv q + h a • d)) - f q) / h a) F
      (𝓝 (fderiv ℝ (fun q' : Fin 7 → ℝ ↦ f (poseEquiv.symm q')) (poseEquiv q) d)) := by
  have hfd := ((hf.differentiable one_ne_zero).differentiableAt (x := poseEquiv q)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ ↦ poseEquiv q + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add (poseEquiv q)
  have hder : HasDerivAt (fun t : ℝ ↦ f (poseEquiv.symm (poseEquiv q + t • d)))
      (fderiv ℝ (fun q' : Fin 7 → ℝ ↦ f (poseEquiv.symm q')) (poseEquiv q) d) 0 := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, zero_smul, add_zero,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      ((by simpa using hfd : HasFDerivAt _ _ (poseEquiv q + (0 : ℝ) • d)).comp
        (0 : ℝ) hline.hasFDerivAt).hasDerivAt
  refine (hder.tendsto_slope_zero_right.comp hh).congr' ?_
  filter_upwards [hh self_mem_nhdsWithin] with a _; simp [smul_eq_mul, inv_mul_eq_div]

private lemma tendsto_quotient_residual {P₁ P₂ : PlacedPolytope} (hP₁ : P₁.IsRegular)
    (q : Pose) (d : Fin 7 → ℝ) {α : Type*} {F : Filter α} {h : α → ℝ} {z : α → Fin 4 → ℝ}
    {zStar : Fin 4 → ℝ} (hh : Tendsto h F (𝓝[>] (0 : ℝ))) (hz : Tendsto z F (𝓝 zStar)) :
    Tendsto (fun a ↦ (h a)⁻¹ • (pairConstraintResidual P₁ P₂ (z a)
        (poseEquiv.symm (poseEquiv q + h a • d)) - pairConstraintResidual P₁ P₂ (z a) q))
      F (𝓝 (pairGradQ P₁ P₂ zStar q *ᵥ d)) := by
  have : Nonempty (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) :=
    ⟨Sum.inl ⟨0, PlacedPolytope.numHalfspaces_pos_of_bounded hP₁.1⟩⟩
  let qh : α → Pose := fun a ↦ poseEquiv.symm (poseEquiv q + h a • d)
  rw [tendsto_pi_nhds]; intro r
  have heq : (fun a ↦ ((h a)⁻¹ • (pairConstraintResidual P₁ P₂ (z a) (qh a) -
      pairConstraintResidual P₁ P₂ (z a) q)) r) = fun a ↦
      (∑ c : Fin 4, ((pairLPMatrix P₁ P₂ (qh a) r c - pairLPMatrix P₁ P₂ q r c) / h a) *
        z a c) - (pairLPRHS P₁ P₂ (qh a) r - pairLPRHS P₁ P₂ q r) / h a := by
    ext a
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, pairConstraintResidual_apply,
      Matrix.mulVec, dotProduct, sub_sub_sub_comm, ← Finset.sum_sub_distrib, mul_sub,
      Finset.mul_sum, ← sub_mul, inv_mul_eq_div, div_mul_eq_mul_div, ← sub_div]
  rw [heq, pairGradQ_mulVec_apply]
  exact (tendsto_finsetSum Finset.univ fun c _ ↦
    (tendsto_pose_dirSlope (f := fun q'' ↦ pairLPMatrix P₁ P₂ q'' r c)
      (contDiff_pairLPMatrix P₁ P₂ (k := 1) r c) q d hh).mul
      ((continuous_apply c).continuousAt.tendsto.comp hz)).sub
    (tendsto_pose_dirSlope (f := fun q'' ↦ pairLPRHS P₁ P₂ q'' r)
      (contDiff_pairLPRHS P₁ P₂ (k := 1) r) q d hh)

private lemma tendsto_pairGradQ_dot {P₁ P₂ : PlacedPolytope} (hP₁ : P₁.IsRegular)
    (q : Pose) (d : Fin 7 → ℝ) {α : Type*} {F : Filter α} {h : α → ℝ}
    {z : α → Fin 4 → ℝ} {zStar : Fin 4 → ℝ}
    {lamMap : α → Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ}
    {lamStar : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ}
    (hh : Tendsto h F (𝓝[>] (0 : ℝ))) (hz : Tendsto z F (𝓝 zStar))
    (hlam : Tendsto lamMap F (𝓝 lamStar)) :
    Tendsto (fun a ↦ lamMap a ⬝ᵥ ((h a)⁻¹ • (pairConstraintResidual P₁ P₂ (z a)
        (poseEquiv.symm (poseEquiv q + h a • d)) - pairConstraintResidual P₁ P₂ (z a) q)))
      F (𝓝 (d ⬝ᵥ ((pairGradQ P₁ P₂ zStar q)ᵀ *ᵥ lamStar))) := by
  have hres := tendsto_quotient_residual (P₂ := P₂) hP₁ q d hh hz
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]; simp only [dotProduct]
  exact tendsto_finsetSum Finset.univ fun r _ ↦
    ((continuous_apply r).continuousAt.tendsto.comp hlam).mul
      ((continuous_apply r).continuousAt.tendsto.comp hres)

private lemma exists_closedBall_bound_dirQuot {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) (q : Pose) (d : Fin 7 → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      |(exactSDF P₁ P₂ (poseEquiv.symm (poseEquiv q + h • d)) - exactSDF P₁ P₂ q) / h| ≤ M := by
  have : Nonempty (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) :=
    ⟨Sum.inl ⟨0, PlacedPolytope.numHalfspaces_pos_of_bounded hP₁.1⟩⟩
  obtain ⟨U, hU, Kz, Kl, hKz, hKl, hsub⟩ := exists_nhds_compact_primal_dual hP₁ hP₂ q
  obtain ⟨δ, hδ, hball_sub⟩ := Metric.mem_nhds_iff.mp hU
  let B : Set (Fin 7 → ℝ) := Metric.closedBall (poseEquiv q) (δ / 2)
  have hB_comp : IsCompact B := isCompact_closedBall _ _
  have hB_ne : B.Nonempty := ⟨poseEquiv q, Metric.mem_closedBall_self (half_pos hδ).le⟩
  obtain ⟨Cz, hCz⟩ := hKz.isBounded.subset_closedBall (0 : Fin 4 → ℝ)
  obtain ⟨Cl, hCl⟩ := hKl.isBounded.subset_closedBall
    (0 : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ)
  obtain ⟨zInit, hzInit⟩ := primalOptSet_nonempty hP₁ hP₂ q
  obtain ⟨lamInit, hlamInit⟩ := dualOptSet_nonempty hP₁ hP₂ q
  have hCz_nn : 0 ≤ Cz := (norm_nonneg zInit).trans (by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hCz ((hsub _ (mem_of_mem_nhds hU)).1 (by simpa using hzInit)))
  have hCl_nn : 0 ≤ Cl := (norm_nonneg lamInit).trans (by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hCl ((hsub _ (mem_of_mem_nhds hU)).2 (by simpa using hlamInit)))
  have hA_bd : ∀ r c, ∃ CA : ℝ, 0 ≤ CA ∧ ∀ q' ∈ B,
      ‖fderiv ℝ (fun q'' ↦ pairLPMatrix P₁ P₂ (poseEquiv.symm q'') r c) q'‖ ≤ CA := fun r c ↦ by
    obtain ⟨_, -, hm⟩ := hB_comp.exists_isMaxOn hB_ne
      ((contDiff_pairLPMatrix P₁ P₂ (k := 1) r c).continuous_fderiv one_ne_zero).norm.continuousOn
    exact ⟨_, norm_nonneg _, fun q' hq' ↦ hm hq'⟩
  have hb_bd : ∀ r, ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ q' ∈ B,
      ‖fderiv ℝ (fun q'' ↦ pairLPRHS P₁ P₂ (poseEquiv.symm q'') r) q'‖ ≤ Cb := fun r ↦ by
    obtain ⟨_, -, hm⟩ := hB_comp.exists_isMaxOn hB_ne
      ((contDiff_pairLPRHS P₁ P₂ (k := 1) r).continuous_fderiv one_ne_zero).norm.continuousOn
    exact ⟨_, norm_nonneg _, fun q' hq' ↦ hm hq'⟩
  choose CA hCA_nn hCA using hA_bd; choose Cb hCb_nn hCb using hb_bd
  let CA_max : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun p : (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) × Fin 4 ↦ CA p.1 p.2
  let Cb_max : ℝ := Finset.univ.sup' Finset.univ_nonempty Cb
  let Cg : ℝ := (4 * Cz * CA_max + Cb_max) * ‖d‖
  let m : ℝ := Fintype.card (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces); let M : ℝ := m * Cl * Cg
  refine ⟨M, mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCl_nn) (mul_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hCz_nn) ((hCA_nn _ 0).trans (Finset.le_sup'
      (fun p : _ × Fin 4 ↦ CA p.1 p.2) (Finset.mem_univ ⟨Classical.arbitrary _, 0⟩))))
    ((hCb_nn _).trans (Finset.le_sup' Cb (Finset.mem_univ (Classical.arbitrary _)))))
    (norm_nonneg d)), ?_⟩
  have hev : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ poseEquiv q + h • d ∈ B := by
    have hc : ContinuousAt (fun h : ℝ ↦ poseEquiv q + h • d) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    rw [ContinuousAt, zero_smul, add_zero] at hc; exact Filter.Eventually.and self_mem_nhdsWithin
      (nhdsWithin_le_nhds (hc.eventually (Metric.closedBall_mem_nhds (poseEquiv q) (half_pos hδ))))
  refine hev.mono fun h ⟨hh_pos, hq_B⟩ ↦ ?_
  let qh := poseEquiv.symm (poseEquiv q + h • d)
  have hres_bd : ∀ z ∈ Kz, ∀ r,
      |pairConstraintResidual P₁ P₂ z qh r - pairConstraintResidual P₁ P₂ z q r| ≤ Cg * h := by
    intro z hz r
    have hz_ball : ‖z‖ ≤ Cz := by simpa [Metric.mem_closedBall, dist_zero_right] using hCz hz
    have hfd_bd : ∀ q' ∈ B,
        ‖fderiv ℝ (fun q'' ↦ pairConstraintResidual P₁ P₂ z (poseEquiv.symm q'') r) q'‖ ≤
          4 * Cz * CA_max + Cb_max := fun q' hq' ↦ by
      have hsum : HasFDerivAt (fun q'' ↦ pairConstraintResidual P₁ P₂ z (poseEquiv.symm q'') r)
          ((∑ c : Fin 4, z c • fderiv ℝ (fun q'' ↦ pairLPMatrix P₁ P₂ (poseEquiv.symm q'') r c)
            q') - fderiv ℝ (fun q'' ↦ pairLPRHS P₁ P₂ (poseEquiv.symm q'') r) q') q' := by
        rw [show (fun q'' ↦ pairConstraintResidual P₁ P₂ z (poseEquiv.symm q'') r) = fun q'' ↦
            (∑ c : Fin 4, z c • pairLPMatrix P₁ P₂ (poseEquiv.symm q'') r c) -
              pairLPRHS P₁ P₂ (poseEquiv.symm q'') r from
          funext fun q'' ↦ by
            simp [pairConstraintResidual_apply, Matrix.mulVec, dotProduct, mul_comm]]
        exact (HasFDerivAt.fun_sum fun c _ ↦ (((contDiff_pairLPMatrix P₁ P₂ (k := 1)
          r c).differentiable one_ne_zero).differentiableAt (x := q')).hasFDerivAt.const_smul
          (z c)).fun_sub (((contDiff_pairLPRHS P₁ P₂ (k := 1) r).differentiable
          one_ne_zero).differentiableAt (x := q')).hasFDerivAt
      rw [hsum.fderiv]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le Finset.univ _).trans ?_)
        ((hCb r q' hq').trans (Finset.le_sup' Cb (Finset.mem_univ r))))
      calc ∑ c : Fin 4, ‖z c • fderiv ℝ (fun q'' ↦ pairLPMatrix P₁ P₂ (poseEquiv.symm q'') r c) q'‖
          ≤ ∑ _ : Fin 4, Cz * CA_max := Finset.sum_le_sum fun c _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul ((norm_le_pi_norm z c).trans hz_ball) ((hCA r c q' hq').trans
              (Finset.le_sup' (fun p : _ × Fin 4 ↦ CA p.1 p.2) (Finset.mem_univ (r, c))))
              (norm_nonneg _) hCz_nn
        _ = 4 * Cz * CA_max := by simp [Finset.sum_const]; ring
    have hmvt := (convex_closedBall (poseEquiv q) (δ / 2)).norm_image_sub_le_of_norm_fderiv_le
      (fun q' _ ↦ (differentiableAt_pi.mp (((contDiff_pairConstraintResidual P₁ P₂ z
        (k := 1)).differentiable one_ne_zero).differentiableAt (x := q'))) r)
      hfd_bd (Metric.mem_closedBall_self (half_pos hδ).le) hq_B
    rw [Real.norm_eq_abs, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh_pos.le,
      poseEquiv.symm_apply_apply] at hmvt; exact hmvt.trans_eq (by dsimp [Cg]; ring)
  have hdot_bd : ∀ z ∈ Kz, ∀ lam ∈ Kl,
      |lam ⬝ᵥ (pairConstraintResidual P₁ P₂ z qh - pairConstraintResidual P₁ P₂ z q)| ≤ M * h := by
    intro z hz lam hlam
    have hlam_ball : ‖lam‖ ≤ Cl := by simpa [Metric.mem_closedBall, dist_zero_right] using hCl hlam
    calc |lam ⬝ᵥ (pairConstraintResidual P₁ P₂ z qh - pairConstraintResidual P₁ P₂ z q)|
        ≤ ∑ r, |lam r * (pairConstraintResidual P₁ P₂ z qh r -
            pairConstraintResidual P₁ P₂ z q r)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces, Cl * (Cg * h) :=
          Finset.sum_le_sum fun r _ ↦ by
            rw [abs_mul]; exact mul_le_mul ((norm_le_pi_norm lam r).trans hlam_ball)
              (hres_bd z hz r) (abs_nonneg _) hCl_nn
      _ = M * h := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [M, m]; ring
  obtain ⟨zh, hzh⟩ := primalOptSet_nonempty hP₁ hP₂ qh
  obtain ⟨lamh, hlamh⟩ := dualOptSet_nonempty hP₁ hP₂ qh
  have hq_B' : poseEquiv q + h • d ∈ U := hball_sub (lt_of_le_of_lt hq_B (half_lt_self hδ))
  have hb_lo := (abs_le.mp (hdot_bd zh ((hsub _ hq_B').1 (by simpa [qh] using hzh))
    lamInit ((hsub _ (mem_of_mem_nhds hU)).2 (by simpa using hlamInit)))).1
  have hb_hi := (abs_le.mp (hdot_bd zInit ((hsub _ (mem_of_mem_nhds hU)).1 (by simpa using hzInit))
    lamh ((hsub _ hq_B').2 (by simpa [qh] using hlamh)))).2
  rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]; exact abs_le.mpr
    ⟨by linarith [saddle_lower_bound hP₁ hP₂ hzh hlamInit],
     by linarith [saddle_upper_bound hP₁ hP₂ hzInit hlamh]⟩

private lemma tendsto_pairLPMatrix_entry {P₁ P₂ : PlacedPolytope} {α : Type*} {F : Filter α}
    {qMap : α → Pose} {q : Pose} (hq : Tendsto (fun a ↦ poseEquiv (qMap a)) F (𝓝 (poseEquiv q)))
    (r : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) (c : Fin 4) :
    Tendsto (fun a ↦ pairLPMatrix P₁ P₂ (qMap a) r c) F (𝓝 (pairLPMatrix P₁ P₂ q r c)) := by
  simpa only [Function.comp_def, poseEquiv.symm_apply_apply] using
    (contDiff_pairLPMatrix P₁ P₂ (k := 1) r c).continuous.continuousAt.tendsto.comp hq

private lemma tendsto_pairLPRHS_entry {P₁ P₂ : PlacedPolytope} {α : Type*} {F : Filter α}
    {qMap : α → Pose} {q : Pose} (hq : Tendsto (fun a ↦ poseEquiv (qMap a)) F (𝓝 (poseEquiv q)))
    (r : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) :
    Tendsto (fun a ↦ pairLPRHS P₁ P₂ (qMap a) r) F (𝓝 (pairLPRHS P₁ P₂ q r)) := by
  simpa only [Function.comp_def, poseEquiv.symm_apply_apply] using
    (contDiff_pairLPRHS P₁ P₂ (k := 1) r).continuous.continuousAt.tendsto.comp hq

private lemma primalOpt_mem_of_tendsto {P₁ P₂ : PlacedPolytope} (hP₁ : P₁.IsRegular)
    (hP₂ : P₂.IsRegular) {α : Type*} {F : Filter α} [F.NeBot] {qMap : α → Pose} {q : Pose}
    {zMap : α → Fin 4 → ℝ} {zStar : Fin 4 → ℝ}
    (hq : Tendsto (fun a ↦ poseEquiv (qMap a)) F (𝓝 (poseEquiv q))) (hz : Tendsto zMap F (𝓝 zStar))
    (hsdf : Tendsto (fun a ↦ exactSDF P₁ P₂ (qMap a)) F (𝓝 (exactSDF P₁ P₂ q)))
    (hopt : ∀ a, zMap a ∈ primalOptSet P₁ P₂ (qMap a)) : zStar ∈ primalOptSet P₁ P₂ q := by
  obtain ⟨zOpt, _, hzOpt, _, _⟩ := pairLP_exists_optimal hP₁ hP₂ q
  have hfeas : ∀ r, (pairLPMatrix P₁ P₂ q *ᵥ zStar) r ≤ pairLPRHS P₁ P₂ q r := fun r ↦ by
    have hlim : Tendsto (fun a ↦ (pairLPMatrix P₁ P₂ (qMap a) *ᵥ zMap a) r) F
        (𝓝 ((pairLPMatrix P₁ P₂ q *ᵥ zStar) r)) := by
      simp only [Matrix.mulVec, dotProduct]; exact tendsto_finsetSum Finset.univ fun c _ ↦
        (tendsto_pairLPMatrix_entry hq r c).mul ((continuous_apply c).continuousAt.tendsto.comp hz)
    refine le_of_tendsto_of_tendsto hlim (tendsto_pairLPRHS_entry hq r)
      (Filter.Eventually.of_forall fun a ↦ ?_)
    have ha := (hopt a).1 r
    rwa [Matrix.neg_mulVec, Pi.neg_apply, Pi.neg_apply, neg_le_neg_iff] at ha
  have hlim2 : Tendsto (fun a ↦ pairObjCost ⬝ᵥ zMap a) F (𝓝 (pairObjCost ⬝ᵥ zStar)) := by
    simp only [dotProduct]; exact tendsto_finsetSum Finset.univ fun c _ ↦
      tendsto_const_nhds.mul ((continuous_apply c).continuousAt.tendsto.comp hz)
  have hval : pairObjCost ⬝ᵥ zStar = exactSDF P₁ P₂ q :=
    tendsto_nhds_unique hlim2 (hsdf.congr fun a ↦ exactSDF_eq_dotProduct_of_isOptimal (hopt a))
  exact ⟨fun r ↦ by rw [Matrix.neg_mulVec, Pi.neg_apply, Pi.neg_apply,
    neg_le_neg_iff]; exact hfeas r,
    fun z' hz' ↦ hval ▸ (exactSDF_eq_dotProduct_of_isOptimal hzOpt ▸ hzOpt.le_dotProduct hz')⟩

private lemma dualOpt_mem_of_tendsto {P₁ P₂ : PlacedPolytope} (hP₁ : P₁.IsRegular)
    (hP₂ : P₂.IsRegular) {α : Type*} {F : Filter α} [F.NeBot] {qMap : α → Pose} {q : Pose}
    {lamMap : α → Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ}
    {lamStar : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ}
    (hq : Tendsto (fun a ↦ poseEquiv (qMap a)) F (𝓝 (poseEquiv q)))
    (hlam : Tendsto lamMap F (𝓝 lamStar))
    (hsdf : Tendsto (fun a ↦ exactSDF P₁ P₂ (qMap a)) F (𝓝 (exactSDF P₁ P₂ q)))
    (hopt : ∀ a, lamMap a ∈ dualOptSet P₁ P₂ (qMap a)) : lamStar ∈ dualOptSet P₁ P₂ q := by
  obtain ⟨_, lamOpt, _, hlamOpt, _⟩ := pairLP_exists_optimal hP₁ hP₂ q
  have hst : (-pairLPMatrix P₁ P₂ q)ᵀ *ᵥ lamStar = pairObjCost := by
    ext j
    have hlim : Tendsto (fun a ↦ ((-pairLPMatrix P₁ P₂ (qMap a))ᵀ *ᵥ lamMap a) j) F
        (𝓝 (((-pairLPMatrix P₁ P₂ q)ᵀ *ᵥ lamStar) j)) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.neg_apply]
      exact tendsto_finsetSum Finset.univ fun i _ ↦ (tendsto_pairLPMatrix_entry hq i j).neg.mul
        ((continuous_apply i).continuousAt.tendsto.comp hlam)
    exact tendsto_nhds_unique hlim
      (tendsto_const_nhds.congr fun a ↦ (congr_fun (hopt a).1.1 j).symm)
  have hlim2 : Tendsto (fun a ↦ (-pairLPRHS P₁ P₂ (qMap a)) ⬝ᵥ lamMap a) F
      (𝓝 ((-pairLPRHS P₁ P₂ q) ⬝ᵥ lamStar)) := by
    simp only [dotProduct, Pi.neg_apply]; exact tendsto_finsetSum Finset.univ fun i _ ↦
      (tendsto_pairLPRHS_entry hq i).neg.mul ((continuous_apply i).continuousAt.tendsto.comp hlam)
  have hval : (-pairLPRHS P₁ P₂ q) ⬝ᵥ lamStar = exactSDF P₁ P₂ q :=
    tendsto_nhds_unique hlim2
      (hsdf.congr fun a ↦ (dualOpt_dotProduct_eq_exactSDF hP₁ hP₂ (hopt a)).symm)
  exact ⟨⟨hst, fun i ↦ ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hlam)
    (Filter.Eventually.of_forall fun a ↦ (hopt a).1.2 i)⟩, fun lam' hlam' ↦
    (hlamOpt.dotProduct_le hlam').trans
      ((dualOpt_dotProduct_eq_exactSDF hP₁ hP₂ hlamOpt).symm ▸ hval.ge)⟩

private lemma tendsto_of_compact_clusterPt {α : Type*} {K : Set α} [TopologicalSpace α]
    {f : ℝ → α} {a : α} (hK : IsCompact K) (hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ K)
    (huniq : ∀ y, ClusterPt y (Filter.map f (𝓝[>] 0)) → y = a) : Tendsto f (𝓝[>] 0) (𝓝 a) := by
  by_contra hnot
  rw [(nhds_basis_opens a).tendsto_right_iff] at hnot; push Not at hnot
  obtain ⟨V, ⟨hV_mem, hV_open⟩, hnot_ev⟩ := hnot
  have hmemK : K ∩ Vᶜ ∈ Filter.map f ((𝓝[>] 0) ⊓ 𝓟 (f ⁻¹' Vᶜ)) := by
    rw [Filter.mem_map]; exact Filter.mem_inf_iff.mpr ⟨f ⁻¹' K, hev, f ⁻¹' Vᶜ,
      Filter.mem_principal_self _, by ext t; simp [Set.mem_inter_iff]⟩
  have hne : ((𝓝[>] (0 : ℝ)) ⊓ 𝓟 (f ⁻¹' Vᶜ)).NeBot :=
    Filter.inf_principal_neBot_iff.mpr fun s hs ↦ by
      obtain ⟨t, ht, hns⟩ := ((Filter.not_eventually.mp hnot_ev).and_eventually hs).exists
      exact ⟨t, hns, by simpa using ht⟩
  obtain ⟨y, ⟨_, hyV⟩, hy_cl⟩ := (hK.inter_right hV_open.isClosed_compl).exists_clusterPt
    (Filter.le_principal_iff.mpr hmemK)
  exact hyV ((huniq y (hy_cl.mono (Filter.map_mono inf_le_left))).symm ▸ hV_mem)

theorem tendsto_exactSDF_dirDeriv {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) (q : Pose) (d : Fin 7 → ℝ) :
    Tendsto (fun h : ℝ ↦
      (exactSDF P₁ P₂ (poseEquiv.symm (poseEquiv q + h • d)) - exactSDF P₁ P₂ q) / h)
      (𝓝[>] 0) (𝓝 (exactDirDeriv P₁ P₂ q d)) := by
  have : Nonempty (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) :=
    ⟨Sum.inl ⟨0, PlacedPolytope.numHalfspaces_pos_of_bounded hP₁.1⟩⟩
  let qh : ℝ → Pose := fun h ↦ poseEquiv.symm (poseEquiv q + h • d)
  let Q : ℝ → ℝ := fun h ↦ (exactSDF P₁ P₂ (qh h) - exactSDF P₁ P₂ q) / h
  let ψ : (Fin 4 → ℝ) → (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ) → ℝ :=
    fun z lam ↦ d ⬝ᵥ ((pairGradQ P₁ P₂ z q)ᵀ *ᵥ lam)
  have hψ_eq : ∀ z lam, ψ z lam = lam ⬝ᵥ (pairGradQ P₁ P₂ z q *ᵥ d) := fun z lam ↦ by
    dsimp only [ψ]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  have hBdd_sup : ∀ z, BddAbove ((fun lam ↦ ψ z lam) '' dualOptSet P₁ P₂ q) := fun z ↦ by
    have hcont : Continuous fun lam ↦ ψ z lam := by
      simp only [hψ_eq, dotProduct]
      exact continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).mul continuous_const
    exact ((isCompact_dualOptSet hP₁ hP₂ q).image hcont).bddAbove
  have hBdd_inf : BddBelow ((fun z ↦ sSup ((fun lam ↦ ψ z lam) '' dualOptSet P₁ P₂ q)) ''
      primalOptSet P₁ P₂ q) := by
    obtain ⟨lam₀, hlam₀⟩ := dualOptSet_nonempty hP₁ hP₂ q
    have hcont : Continuous fun z : Fin 4 → ℝ ↦ ψ z lam₀ := by
      simp only [hψ_eq, dotProduct, pairGradQ_mulVec_apply]
      exact continuous_finsetSum Finset.univ fun r _ ↦ continuous_const.mul
        ((continuous_finsetSum Finset.univ fun c _ ↦ continuous_const.mul (continuous_apply c)).sub
          continuous_const)
    obtain ⟨m, hm⟩ := ((isCompact_primalOptSet hP₁ hP₂ q).image hcont).bddBelow
    refine ⟨m, ?_⟩; rintro y ⟨z, hz, rfl⟩
    exact (hm ⟨z, hz, rfl⟩ : m ≤ ψ z lam₀).trans (le_csSup (hBdd_sup z) ⟨lam₀, hlam₀, rfl⟩)
  obtain ⟨M, _, hQ_bd⟩ := exists_closedBall_bound_dirQuot hP₁ hP₂ q d
  obtain ⟨U, hU, Kz, Kl, hKz, hKl, hsub⟩ := exists_nhds_compact_primal_dual hP₁ hP₂ q
  refine tendsto_of_compact_clusterPt isCompact_Icc (hQ_bd.mono fun h hh ↦ abs_le.mp hh)
    fun L hL ↦ ?_
  let F : Filter ℝ := (𝓝[>] (0 : ℝ)) ⊓ Filter.comap Q (𝓝 L)
  have hF_ne := comap_inf_neBot_of_clusterPt hL
  have hF_nhds : Tendsto (fun h ↦ h) F (𝓝[>] (0 : ℝ)) := tendsto_inf_left tendsto_id
  have hF_Q : Tendsto Q F (𝓝 L) := tendsto_inf_right tendsto_comap
  have hF_sdf : Tendsto (fun h ↦ exactSDF P₁ P₂ (qh h)) F (𝓝 (exactSDF P₁ P₂ q)) := by
    have heq : (fun h ↦ exactSDF P₁ P₂ (qh h)) =ᶠ[F] fun h ↦ exactSDF P₁ P₂ q + h * Q h := by
      filter_upwards [hF_nhds self_mem_nhdsWithin] with h (hh : 0 < h)
      dsimp only [Q]; field_simp [hh.ne']; ring
    have hmul : Tendsto (fun h ↦ exactSDF P₁ P₂ q + h * Q h) F (𝓝 (exactSDF P₁ P₂ q + 0 * L)) :=
      tendsto_const_nhds.add ((hF_nhds.mono_right nhdsWithin_le_nhds).mul hF_Q)
    rw [zero_mul, add_zero] at hmul; exact hmul.congr' heq.symm
  have hqh_U : ∀ᶠ h in F, poseEquiv q + h • d ∈ U := by
    have hc : ContinuousAt (fun h : ℝ ↦ poseEquiv q + h • d) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    rw [ContinuousAt, zero_smul, add_zero] at hc
    exact (hF_nhds.mono_right nhdsWithin_le_nhds).eventually (hc.eventually hU)
  have hlo : exactDirDeriv P₁ P₂ q d ≤ L := by
    choose z_h hz_h using fun h ↦ primalOptSet_nonempty hP₁ hP₂ (qh h)
    obtain ⟨zStar, _, hzStar_cl⟩ := hKz.exists_clusterPt (Filter.le_principal_iff.mpr
      (Filter.mem_map.mpr <| hqh_U.mono fun h hqU ↦ (hsub _ hqU).1 (by simpa [qh] using hz_h h)))
    let F' : Filter ℝ := F ⊓ Filter.comap z_h (𝓝 zStar)
    have hF'_ne := comap_inf_neBot_of_clusterPt hzStar_cl
    have hF'_h : Tendsto (fun h ↦ h) F' (𝓝[>] (0 : ℝ)) := tendsto_inf_left hF_nhds
    have hF'_z : Tendsto z_h F' (𝓝 zStar) := tendsto_inf_right tendsto_comap
    have hF'_qh : Tendsto (fun h ↦ poseEquiv (qh h)) F' (𝓝 (poseEquiv q)) := by
      simpa [qh] using tendsto_const_nhds.add ((hF'_h.mono_right nhdsWithin_le_nhds).smul_const d)
    have hzStar_opt : zStar ∈ primalOptSet P₁ P₂ q :=
      primalOpt_mem_of_tendsto hP₁ hP₂ hF'_qh hF'_z (hF_sdf.mono_left inf_le_left) hz_h
    refine (csInf_le hBdd_inf ⟨zStar, hzStar_opt, rfl⟩).trans (csSup_le
      ((dualOptSet_nonempty hP₁ hP₂ q).image _) (Set.forall_mem_image.mpr fun lam hlam ↦
        le_of_tendsto_of_tendsto (tendsto_pairGradQ_dot (P₂ := P₂) hP₁ q d (lamMap := fun _ ↦ lam)
          hF'_h hF'_z tendsto_const_nhds) (hF_Q.mono_left inf_le_left) ?_))
    filter_upwards [hF'_h self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [dotProduct_smul, smul_eq_mul, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (saddle_lower_bound hP₁ hP₂ (hz_h h) hlam) hh.le
  have hhi : L ≤ exactDirDeriv P₁ P₂ q d := by
    refine le_csInf ((primalOptSet_nonempty hP₁ hP₂ q).image _) ?_
    rintro y ⟨z, hz, rfl⟩
    choose lam_h hlam_h using fun h ↦ dualOptSet_nonempty hP₁ hP₂ (qh h)
    obtain ⟨lamStar, _, hlamStar_cl⟩ := hKl.exists_clusterPt (Filter.le_principal_iff.mpr
      (Filter.mem_map.mpr <| hqh_U.mono fun h hqU ↦ (hsub _ hqU).2 (by simpa [qh] using hlam_h h)))
    let F'' : Filter ℝ := F ⊓ Filter.comap lam_h (𝓝 lamStar)
    have hF''_ne := comap_inf_neBot_of_clusterPt hlamStar_cl
    have hF''_h : Tendsto (fun h ↦ h) F'' (𝓝[>] (0 : ℝ)) := tendsto_inf_left hF_nhds
    have hF''_lam : Tendsto lam_h F'' (𝓝 lamStar) := tendsto_inf_right tendsto_comap
    have hF''_qh : Tendsto (fun h ↦ poseEquiv (qh h)) F'' (𝓝 (poseEquiv q)) := by
      simpa [qh] using tendsto_const_nhds.add ((hF''_h.mono_right nhdsWithin_le_nhds).smul_const d)
    have hlamStar_opt : lamStar ∈ dualOptSet P₁ P₂ q :=
      dualOpt_mem_of_tendsto hP₁ hP₂ hF''_qh hF''_lam (hF_sdf.mono_left inf_le_left) hlam_h
    refine le_trans (le_of_tendsto_of_tendsto (hF_Q.mono_left inf_le_left)
      (tendsto_pairGradQ_dot hP₁ q d hF''_h tendsto_const_nhds hF''_lam) ?_)
      (le_csSup (hBdd_sup z) ⟨lamStar, hlamStar_opt, rfl⟩)
    filter_upwards [hF''_h self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [dotProduct_smul, smul_eq_mul, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (saddle_upper_bound hP₁ hP₂ hz (hlam_h h)) hh.le
  exact le_antisymm hhi hlo

private lemma tendsto_pairPrimalCentral_of_unique_primalOptimal {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) {q : Pose} {zStar : Fin 4 → ℝ}
    (hzStar_uniq : primalOptSet P₁ P₂ q = {zStar}) :
    Tendsto (fun τ ↦ pairPrimalCentral P₁ P₂ τ q) (𝓝[>] 0) (𝓝 zStar) := by
  have : Nonempty (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) :=
    ⟨Sum.inl ⟨0, PlacedPolytope.numHalfspaces_pos_of_bounded hP₁.1⟩⟩
  obtain ⟨zOpt, _, hzOpt, _, _⟩ := pairLP_exists_optimal hP₁ hP₂ q
  obtain ⟨z₀, hz₀, -⟩ := exists_strictPrimalFeasible_pairLP P₁ P₂ q
  obtain ⟨lam₀, hlam₀_pos, hlam₀_st⟩ := exists_strictDualFeasible_pairLP hP₁ hP₂
  let r₂₀ : Fin P₂.numHalfspaces := ⟨0, PlacedPolytope.numHalfspaces_pos_of_bounded hP₂.1⟩
  let m : ℝ := Fintype.card (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces)
  let c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty lam₀
  have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hlam₀_pos i
  let Cs : ℝ := max ((lam₀ ⬝ᵥ pairLPRHS P₁ P₂ q + exactSDF P₁ P₂ q + m) / c₀) 0
  let s₂ : ℝ := Finset.univ.sup' ⟨r₂₀, Finset.mem_univ r₂₀⟩
    fun r₂ : Fin P₂.numHalfspaces ↦ |polytopeLPRHS P₂ P₂.offset r₂|
  obtain ⟨Cz, _, hbound⟩ := exists_norm_le_of_polytopeLPBlock hP₂ (add_nonneg ((abs_nonneg _).trans
    (Finset.le_sup' (fun r₂ : Fin P₂.numHalfspaces ↦ |polytopeLPRHS P₂ P₂.offset r₂|)
      (Finset.mem_univ r₂₀))) (le_max_right _ _))
  have hev_Kz : ∀ᶠ τ : ℝ in 𝓝[>] 0,
      pairPrimalCentral P₁ P₂ τ q ∈ Set.pi Set.univ fun _ : Fin 4 ↦ Set.Icc (-Cz) Cz := by
    refine Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun τ ⟨hτ0, hτ1⟩ j _ ↦ ?_
    have hcp := isIneqCentralPathPoint_pair hP₁ hP₂ hτ0 q
    have hsub := LinearProgramming.dotProduct_centralPathPrimal_sub_le
      (pairLPMatrix_mulVec_injective hP₂ q) ⟨z₀, hz₀⟩ ⟨lam₀, hlam₀_pos, hlam₀_st q⟩ hτ0 hzOpt
    rw [← exactSDF_eq_dotProduct_of_isOptimal hzOpt, ← pairPrimalCentral_def] at hsub
    have hdot : ∑ i, lam₀ i * (pairLPRHS P₁ P₂ q i -
          (pairLPMatrix P₁ P₂ q *ᵥ pairPrimalCentral P₁ P₂ τ q) i) =
        lam₀ ⬝ᵥ pairLPRHS P₁ P₂ q + pairObjCost ⬝ᵥ pairPrimalCentral P₁ P₂ τ q := by
      rw [dotProduct_pairObjCost_of_stationarity q (hlam₀_st q)]
      simp only [dotProduct, mul_sub, Finset.sum_sub_distrib]
      rw [Finset.sum_congr rfl fun k _ ↦ mul_comm (lam₀ k) (pairLPRHS P₁ P₂ q k)]; ring
    have hs_pos : ∀ i, 0 < pairLPRHS P₁ P₂ q i -
        (pairLPMatrix P₁ P₂ q *ᵥ pairPrimalCentral P₁ P₂ τ q) i :=
          fun i ↦ sub_pos.mpr (hcp.mulVec_lt i)
    have hs_le : ∀ i, pairLPRHS P₁ P₂ q i -
        (pairLPMatrix P₁ P₂ q *ᵥ pairPrimalCentral P₁ P₂ τ q) i ≤ Cs := fun i ↦ by
      have h1 := Finset.single_le_sum (fun k _ ↦ mul_nonneg (hlam₀_pos k).le (hs_pos k).le)
        (Finset.mem_univ i)
      have h1' := mul_le_mul_of_nonneg_right (Finset.inf'_le lam₀ (Finset.mem_univ i)) (hs_pos i).le
      have hm : m * τ ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg _) hτ1.le
      exact ((le_div_iff₀ hc₀).mpr (by linarith)).trans (le_max_left _ _)
    refine abs_le.mp ((norm_le_pi_norm _ j).trans (hbound _ fun r₂ ↦ ?_))
    have hsub2 := hs_le (Sum.inr r₂); have hnn2 := (hs_pos (Sum.inr r₂)).le
    simp only [pairLPMatrix_mulVec_inr, pairLPRHS_inr] at hsub2 hnn2
    have hr2 : |polytopeLPRHS P₂ P₂.offset r₂| ≤ s₂ :=
      Finset.le_sup' (fun s ↦ |polytopeLPRHS P₂ P₂.offset s|) (Finset.mem_univ r₂)
    exact abs_le.mpr ⟨by linarith [neg_abs_le (polytopeLPRHS P₂ P₂.offset r₂)],
      by linarith [le_abs_self (polytopeLPRHS P₂ P₂.offset r₂)]⟩
  refine tendsto_of_compact_clusterPt (isCompact_univ_pi fun _ ↦ isCompact_Icc) hev_Kz
    fun zLim hzLim ↦ ?_
  let F : Filter ℝ := (𝓝[>] (0 : ℝ)) ⊓ Filter.comap (fun τ ↦ pairPrimalCentral P₁ P₂ τ q) (𝓝 zLim)
  have hF_ne := comap_inf_neBot_of_clusterPt hzLim
  have hF_tau : Tendsto (fun τ ↦ τ) F (𝓝[>] (0 : ℝ)) := tendsto_inf_left tendsto_id
  have hF_z : Tendsto (fun τ ↦ pairPrimalCentral P₁ P₂ τ q) F (𝓝 zLim) :=
    tendsto_inf_right tendsto_comap
  have hfeas : ∀ i, (pairLPMatrix P₁ P₂ q *ᵥ zLim) i ≤ pairLPRHS P₁ P₂ q i := fun i ↦ by
    have hlim : Tendsto (fun τ ↦ (pairLPMatrix P₁ P₂ q *ᵥ pairPrimalCentral P₁ P₂ τ q) i) F
        (𝓝 ((pairLPMatrix P₁ P₂ q *ᵥ zLim) i)) := by
      simp only [Matrix.mulVec, dotProduct]; exact tendsto_finsetSum Finset.univ fun c _ ↦
        tendsto_const_nhds.mul ((continuous_apply c).continuousAt.tendsto.comp hF_z)
    refine le_of_tendsto hlim ?_
    filter_upwards [hF_tau self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    exact (isIneqCentralPathPoint_pair hP₁ hP₂ hτ q).mulVec_lt i |>.le
  have hlim2 : Tendsto (fun τ ↦ pairObjCost ⬝ᵥ pairPrimalCentral P₁ P₂ τ q) F
      (𝓝 (pairObjCost ⬝ᵥ zLim)) := by
    simp only [dotProduct]; exact tendsto_finsetSum Finset.univ fun c _ ↦
      tendsto_const_nhds.mul ((continuous_apply c).continuousAt.tendsto.comp hF_z)
  have hval : pairObjCost ⬝ᵥ zLim = exactSDF P₁ P₂ q :=
    tendsto_nhds_unique hlim2 ((tendsto_smoothSDF hP₁ hP₂ q).mono_left inf_le_left)
  have hzLim_opt : zLim ∈ primalOptSet P₁ P₂ q :=
    ⟨fun r ↦ by rw [Matrix.neg_mulVec, Pi.neg_apply, Pi.neg_apply, neg_le_neg_iff]; exact hfeas r,
      fun z' hz' ↦ hval ▸ (exactSDF_eq_dotProduct_of_isOptimal hzOpt ▸ hzOpt.le_dotProduct hz')⟩
  rw [hzStar_uniq] at hzLim_opt; exact hzLim_opt

theorem tendsto_contactNormalApprox_of_unique_optimal {P₁ P₂ : PlacedPolytope}
    (hP₁ : P₁.IsRegular) (hP₂ : P₂.IsRegular) {q : Pose} {zStar : Fin 4 → ℝ}
    {lamStar : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ}
    (hzStar_uniq : primalOptSet P₁ P₂ q = {zStar})
    (hlamStar_uniq : dualOptSet P₁ P₂ q = {lamStar}) :
    Tendsto (fun τ ↦ contactNormalApprox P₁ P₂ τ q) (𝓝[>] 0)
      (𝓝 ((pairGradQ P₁ P₂ zStar q)ᵀ *ᵥ lamStar)) := by
  have hz := tendsto_pairPrimalCentral_of_unique_primalOptimal hP₁ hP₂ hzStar_uniq
  obtain ⟨z₀, hz₀, -⟩ := exists_strictPrimalFeasible_pairLP P₁ P₂ q
  obtain ⟨lam₀, hlam₀_pos, hlam₀_st⟩ := exists_strictDualFeasible_pairLP (P₂ := P₂) hP₁ hP₂
  have hlamStar_mem : lamStar ∈ dualOptSet P₁ P₂ q := by rw [hlamStar_uniq]; rfl
  have hlam := LinearProgramming.tendsto_centralPathDual_of_unique_dualOptimal
    (pairLPMatrix_mulVec_injective hP₂ q) ⟨z₀, hz₀⟩ ⟨lam₀, hlam₀_pos, hlam₀_st q⟩ hlamStar_mem
    fun lam' hlam' ↦ by
      have hmem : lam' ∈ dualOptSet P₁ P₂ q := hlam'
      rw [hlamStar_uniq] at hmem; exact hmem
  have hcont : Continuous fun p : (Fin 4 → ℝ) × (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ) ↦
      (pairGradQ P₁ P₂ p.1 q)ᵀ *ᵥ p.2 := by
    refine continuous_pi fun j ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact continuous_finsetSum Finset.univ fun r _ ↦
      (((continuous_apply j).comp (continuous_apply r)).comp
        ((continuous_pairGradQ P₁ P₂ q).comp continuous_fst)).mul
        ((continuous_apply r).comp continuous_snd)
  refine (hcont.continuousAt.tendsto.comp (hz.prodMk_nhds hlam)).congr fun τ ↦ ?_
  simp only [Function.comp_apply, contactNormalApprox_def, contactNormalVec_def,
    pairCentralSol_inl, pairCentralSol_inr, pairDualCentral_def]

end HoganAndConvergence

/-! ### 2. Regular Box Polytope Witnesses and Section 3 Notes -/

section Section3Witnesses

private lemma isRegular_unitBox (ρ : Fin 3 → ℝ) :
    (mkBoxPolytope (fun _ ↦ 1) (ρ, idQuat)).IsRegular :=
  isRegular_mkBoxPolytope (fun _ ↦ zero_lt_one) isUnitQuat_idQuat

private lemma box_halfspace_le_iff (z : Fin 4 → ℝ) (ρ : Fin 3 → ℝ) (qBox : Pose) :
    (∀ r : Fin (mkBoxPolytope (fun _ ↦ 1) qBox).numHalfspaces,
        ((mkBoxPolytope (fun _ ↦ 1) qBox).halfspaceMat *ᵥ fun k : Fin 3 ↦ z k.castSucc) r ≤
        (mkBoxPolytope (fun _ ↦ 1) qBox).halfspaceVec r +
          ((mkBoxPolytope (fun _ ↦ 1) qBox).halfspaceMat *ᵥ ρ) r + z 3) ↔
      ∀ d : Fin 3, |z d.castSucc - ρ d| ≤ 1 + z 3 := by
  have hrow : ∀ r : Fin 6, (((mkBoxPolytope (fun _ ↦ 1) qBox).halfspaceMat *ᵥ
      fun k : Fin 3 ↦ z k.castSucc) r ≤ (mkBoxPolytope (fun _ ↦ 1) qBox).halfspaceVec r +
      ((mkBoxPolytope (fun _ ↦ 1) qBox).halfspaceMat *ᵥ ρ) r + z 3) ↔
      (if r.1 < 3 then z (Fin.castSucc ⟨r.1 % 3, by omega⟩) - ρ ⟨r.1 % 3, by omega⟩ ≤ 1 + z 3
        else -(1 + z 3) ≤ z (Fin.castSucc ⟨r.1 % 3, by omega⟩) - ρ ⟨r.1 % 3, by omega⟩) := by
    have hmat (r : Fin 6) (c : Fin 3) : (mkBoxPolytope (fun _ ↦ 1) qBox).halfspaceMat r c =
        if r.1 < 3 then (if r.1 = c.1 then 1 else 0) else (if r.1 - 3 = c.1 then -1 else 0) :=
      rfl
    have hvec (r : Fin 6) : (mkBoxPolytope (fun _ ↦ 1) qBox).halfspaceVec r = 1 := by
      fin_cases r <;> rfl
    intro r; fin_cases r <;>
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hmat, hvec]
        norm_num; constructor <;> intro h <;> linarith
  change (∀ r : Fin 6, _) ↔ _; simp_rw [hrow]; refine ⟨fun h d ↦ abs_le.mpr ⟨?_, ?_⟩, fun h r ↦ ?_⟩
  · have h1 := h ⟨d.1 + 3, by omega⟩
    rw [ite_eq_right_iff.mpr (fun hlt ↦ by dsimp at hlt; omega)] at h1
    convert h1 using 3 <;> simp [Nat.add_mod_right, Nat.mod_eq_of_lt d.2]
  · have h1 := h ⟨d.1, by omega⟩
    rw [ite_eq_left_iff.mpr (fun hlt ↦ by dsimp at hlt; omega)] at h1
    convert h1 using 3 <;> simp [Nat.mod_eq_of_lt d.2]
  · split_ifs <;> [exact (abs_le.mp (h ⟨r.1 % 3, by omega⟩)).2;
      exact (abs_le.mp (h ⟨r.1 % 3, by omega⟩)).1]

theorem exactSDF_unitBoxes (ρ₁ ρ₂ : Fin 3 → ℝ) :
    let P₁ := mkBoxPolytope (fun _ ↦ 1) idPose; let P₂ := mkBoxPolytope (fun _ ↦ 1) (ρ₂, idQuat)
    exactSDF P₁ P₂ (ρ₁, idQuat) =
      max (|ρ₁ 0 - ρ₂ 0| - 2) (max (|ρ₁ 1 - ρ₂ 1| - 2) (|ρ₁ 2 - ρ₂ 2| - 2)) := by
  intro P₁ P₂
  let M : ℝ := max (|ρ₁ 0 - ρ₂ 0| - 2) (max (|ρ₁ 1 - ρ₂ 1| - 2) (|ρ₁ 2 - ρ₂ 2| - 2))
  have hfeas_iff : ∀ z : Fin 4 → ℝ,
      (∀ r, (pairLPMatrix P₁ P₂ (ρ₁, idQuat) *ᵥ z) r ≤ pairLPRHS P₁ P₂ (ρ₁, idQuat) r) ↔
      ∀ d : Fin 3, |z d.castSucc - ρ₁ d| ≤ 1 + z 3 ∧ |z d.castSucc - ρ₂ d| ≤ 1 + z 3 := fun z ↦ by
    have h1 : (∀ r₁, (pairLPMatrix P₁ P₂ (ρ₁, idQuat) *ᵥ z) (Sum.inl r₁) ≤
        pairLPRHS P₁ P₂ (ρ₁, idQuat) (Sum.inl r₁)) ↔
        ∀ d : Fin 3, |z d.castSucc - ρ₁ d| ≤ 1 + z 3 := by
      simp only [pairLPMatrix_mulVec_inl, pairLPRHS_inl, polytopeLPBlock_mulVec,
        polytopeLPRHS_apply, Pi.sub_apply, PlacedPolytope.actuatedWorldPose_def,
        PlacedPolytope.actuatedWorldPos_def, PlacedPolytope.actuatedWorldQuat_def,
        P₁, mkBoxPolytope_offset, idPose_fst, idPose_snd, idPos_def, quatMul_idQuat,
        quatRot_idQuat, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mulVec, add_zero,
        sub_le_iff_le_add]
      exact box_halfspace_le_iff z ρ₁ idPose
    have h2 : (∀ r₂, (pairLPMatrix P₁ P₂ (ρ₁, idQuat) *ᵥ z) (Sum.inr r₂) ≤
        pairLPRHS P₁ P₂ (ρ₁, idQuat) (Sum.inr r₂)) ↔
        ∀ d : Fin 3, |z d.castSucc - ρ₂ d| ≤ 1 + z 3 := by
      simp only [pairLPMatrix_mulVec_inr, pairLPRHS_inr, polytopeLPBlock_mulVec,
        polytopeLPRHS_apply, Pi.sub_apply, P₂, mkBoxPolytope_offset, quatRot_idQuat,
        Matrix.transpose_one, Matrix.mul_one, sub_le_iff_le_add]
      exact box_halfspace_le_iff z ρ₂ (ρ₂, idQuat)
    rw [Sum.forall, h1, h2, ← forall_and]
  let z₀ : Fin 4 → ℝ := Fin.snoc ((1 / 2 : ℝ) • (ρ₁ + ρ₂)) (M / 2)
  have hz₀_3 : z₀ 3 = M / 2 := by simp [z₀, Fin.snoc]
  have hz₀_feas : ∀ r, (pairLPMatrix P₁ P₂ (ρ₁, idQuat) *ᵥ z₀) r ≤
      pairLPRHS P₁ P₂ (ρ₁, idQuat) r := by
    rw [hfeas_iff]; intro d
    have hd : |ρ₁ d - ρ₂ d| - 2 ≤ M := by
      fin_cases d <;> simp [M, le_max_iff]
    have hc : z₀ d.castSucc = (ρ₁ d + ρ₂ d) / 2 := by simp [z₀, Fin.snoc_castSucc]; ring
    rw [hc, hz₀_3]; refine ⟨?_, ?_⟩
    · rw [show (ρ₁ d + ρ₂ d) / 2 - ρ₁ d = (ρ₂ d - ρ₁ d) / 2 by ring, abs_div,
        abs_of_pos (two_pos : (0 : ℝ) < 2), abs_sub_comm]; linarith
    · rw [show (ρ₁ d + ρ₂ d) / 2 - ρ₂ d = (ρ₁ d - ρ₂ d) / 2 by ring, abs_div,
        abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
  have hleast : IsLeast ((fun z : Fin 4 → ℝ ↦ pairObjCost ⬝ᵥ z) ''
      {z | ∀ r, (pairLPMatrix P₁ P₂ (ρ₁, idQuat) *ᵥ z) r ≤
        pairLPRHS P₁ P₂ (ρ₁, idQuat) r}) M := by
    refine ⟨⟨z₀, hz₀_feas, by
      change pairObjCost ⬝ᵥ z₀ = M; rw [pairObjCost_dotProduct, hz₀_3]; ring⟩, ?_⟩
    rintro y ⟨z, hz, rfl⟩; have hz' := (hfeas_iff z).mp hz
    change pairObjCost ⬝ᵥ z ≥ M; rw [pairObjCost_dotProduct]
    have hd : ∀ d : Fin 3, |ρ₁ d - ρ₂ d| - 2 ≤ 2 * z 3 := fun d ↦ by
      have h1 := abs_le.mp (hz' d).1; have h2 := abs_le.mp (hz' d).2
      linarith [(abs_le.mpr ⟨by linarith, by linarith⟩ : |ρ₁ d - ρ₂ d| ≤ 2 + 2 * z 3)]
    exact max_le (hd 0) (max_le (hd 1) (hd 2))
  rw [exactSDF_def]; exact hleast.csInf_eq

theorem erratum_literal_smoothdistfunc :
    let P₁ := mkBoxPolytope (fun _ ↦ 1) idPose
    let P₂ := mkBoxPolytope (fun _ ↦ 1) (![4, 0, 0], idQuat)
    exactSDF P₁ P₂ idPose = 2 ∧
    Tendsto (fun τ ↦ pairPrimalCentral P₁ P₂ τ idPose 3) (𝓝[>] 0) (𝓝 1) ∧
    pairPrimalCentral P₁ P₂ (1 / 100) idPose 3 < exactSDF P₁ P₂ idPose := by
  intro P₁ P₂
  have hP₁ : P₁.IsRegular := isRegular_unitBox idPos
  have hP₂ : P₂.IsRegular := isRegular_unitBox ![4, 0, 0]
  have hsdf : exactSDF P₁ P₂ idPose = 2 := by
    change exactSDF P₁ P₂ (idPos, idQuat) = 2; rw [exactSDF_unitBoxes]; norm_num [idPos_apply]
  refine ⟨hsdf, ?_, ?_⟩
  · have h := tendsto_smoothSDF hP₁ hP₂ idPose
    simp_rw [smoothSDF_eq_two_mul] at h; rw [hsdf] at h; simpa using h.const_mul (1 / 2 : ℝ)
  · obtain ⟨zStar, _, hzStar, _, _⟩ := pairLP_exists_optimal hP₁ hP₂ idPose
    obtain ⟨z₀, hz₀, -⟩ := exists_strictPrimalFeasible_pairLP P₁ P₂ idPose
    obtain ⟨lam₀, hlam₀_pos, hlam₀_st⟩ := exists_strictDualFeasible_pairLP (P₂ := P₂) hP₁ hP₂
    have hsub := LinearProgramming.dotProduct_centralPathPrimal_sub_le
      (pairLPMatrix_mulVec_injective hP₂ idPose) ⟨z₀, hz₀⟩ ⟨lam₀, hlam₀_pos, hlam₀_st idPose⟩
      (by norm_num : (0 : ℝ) < 1 / 100) hzStar
    rw [← pairPrimalCentral_def, pairObjCost_dotProduct,
      ← exactSDF_eq_dotProduct_of_isOptimal hzStar, hsdf, (by norm_num [P₁, P₂] :
        (Fintype.card (Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces) : ℝ) = 12)] at hsub
    linarith

theorem erratum_pairLPMatrix_rank_four_ne_three :
    let P₁ := mkBoxPolytope (fun _ ↦ 1) idPose
    let P₂ := mkBoxPolytope (fun _ ↦ 1) (![4, 0, 0], idQuat)
    (pairLPMatrix P₁ P₂ idPose).rank = 4 ∧ (pairLPMatrix P₁ P₂ idPose).rank ≠ 3 := by
  intro P₁ P₂
  have hr := pairLPMatrix_rank_eq_four (P₁ := P₁) (P₂ := P₂) (isRegular_unitBox idPos) idPose
  exact ⟨hr, by rw [hr]; norm_num⟩

private lemma exactSDF_unitBox_self_x (x : ℝ) :
    exactSDF (mkBoxPolytope (fun _ ↦ 1) idPose) (mkBoxPolytope (fun _ ↦ 1) idPose)
      (![x, 0, 0], idQuat) = |x| - 2 := by
  change exactSDF _ (mkBoxPolytope (fun _ ↦ 1) (idPos, idQuat)) (![x, 0, 0], idQuat) = |x| - 2
  rw [exactSDF_unitBoxes]; simp only [idPos_apply, sub_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, abs_zero]
  norm_num [max_eq_left (by linarith [abs_nonneg x] : (-2 : ℝ) ≤ |x| - 2)]

private lemma exactSDF_unitBox_shift_x (x₀ t : ℝ) :
    exactSDF (mkBoxPolytope (fun _ ↦ 1) idPose) (mkBoxPolytope (fun _ ↦ 1) idPose)
      (poseEquiv.symm (poseEquiv (![x₀, 0, 0], idQuat) +
        t • (Pi.single (0 : Fin 7) (1 : ℝ) : Fin 7 → ℝ))) = |x₀ + t| - 2 := by
  have hpose : poseEquiv.symm (poseEquiv (![x₀, 0, 0], idQuat) +
      t • (Pi.single (0 : Fin 7) (1 : ℝ) : Fin 7 → ℝ)) = (![x₀ + t, 0, 0], idQuat) := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · rw [poseEquiv_symm_fst, Pi.add_apply, poseEquiv_castAdd, Pi.smul_apply, smul_eq_mul]
      fin_cases i <;> simp
    · have hj : (Fin.natAdd 3 j : Fin 7) ≠ 0 := Fin.ne_of_val_ne (by simp)
      simp [poseEquiv_symm_snd, Pi.add_apply, Pi.smul_apply, hj]
  rw [hpose, exactSDF_unitBox_self_x]

theorem erratum_dirderv_scaling_and_twosided :
    let P₁ := mkBoxPolytope (fun _ ↦ 1) idPose; let P₂ := mkBoxPolytope (fun _ ↦ 1) idPose
    let q₁ : Pose := (![4, 0, 0], idQuat); let d₁ : Fin 7 → ℝ := (2 : ℝ) • Pi.single 0 1
    let q₀ : Pose := idPose; let d₀ : Fin 7 → ℝ := Pi.single 0 1
    (exactDirDeriv P₁ P₂ q₁ d₁ = 2 ∧
      Tendsto (fun h : ℝ ↦ (exactSDF P₁ P₂ (poseEquiv.symm (poseEquiv q₁ + h • d₁)) -
        exactSDF P₁ P₂ q₁) / (h * ‖d₁‖)) (𝓝[>] 0) (𝓝 1)) ∧
    ¬ ∃ L : ℝ, Tendsto (fun h : ℝ ↦ (exactSDF P₁ P₂ (poseEquiv.symm (poseEquiv q₀ + h • d₀)) -
      exactSDF P₁ P₂ q₀) / (h * ‖d₀‖)) (𝓝[≠] 0) (𝓝 L) := by
  intro P₁ P₂ q₁ d₁ q₀ d₀
  have hP₁ : P₁.IsRegular := isRegular_unitBox idPos; have hP₂ : P₂.IsRegular := hP₁
  have hnorm₁ : ‖d₁‖ = 2 := by simp [d₁, norm_smul, Pi.norm_single]
  have hnorm₀ : ‖d₀‖ = 1 := by simp [d₀, Pi.norm_single]
  have hq₁_val : exactSDF P₁ P₂ q₁ = 2 := by
    exact (exactSDF_unitBox_self_x 4).trans (by norm_num)
  have hq₁_shift : ∀ h : ℝ, 0 < h →
      exactSDF P₁ P₂ (poseEquiv.symm (poseEquiv q₁ + h • d₁)) = 2 + 2 * h := fun h hh ↦ by
    have hsm : h • d₁ = (2 * h) • (Pi.single (0 : Fin 7) (1 : ℝ) : Fin 7 → ℝ) := by
      simp [d₁, smul_smul]; ring_nf
    rw [hsm]; exact (exactSDF_unitBox_shift_x 4 (2 * h)).trans (by
      rw [abs_of_pos (by linarith : 0 < 4 + 2 * h)]; ring)
  have hslope₁ : Tendsto (fun h : ℝ ↦ (exactSDF P₁ P₂ (poseEquiv.symm (poseEquiv q₁ + h • d₁)) -
      exactSDF P₁ P₂ q₁) / h) (𝓝[>] 0) (𝓝 2) := tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [hq₁_shift h hh, hq₁_val]; field_simp [hh.ne']; ring)
  refine ⟨⟨tendsto_nhds_unique (tendsto_exactSDF_dirDeriv hP₁ hP₂ q₁ d₁) hslope₁,
    by simpa [hnorm₁, div_div] using hslope₁.div_const ‖d₁‖⟩, ?_⟩
  rintro ⟨L, hL⟩
  have hid0 : idPose = (![0, 0, 0], idQuat) := Prod.ext (funext fun i ↦ by fin_cases i <;> rfl) rfl
  have hq₀_val : exactSDF P₁ P₂ q₀ = -2 := by
    rw [show q₀ = idPose from rfl, hid0]; exact (exactSDF_unitBox_self_x 0).trans (by norm_num)
  have hq₀_shift : ∀ h : ℝ, exactSDF P₁ P₂ (poseEquiv.symm (poseEquiv q₀ + h • d₀)) = |h| - 2 :=
    fun h ↦ by
      rw [show q₀ = idPose from rfl,
        hid0]; exact (exactSDF_unitBox_shift_x 0 h).trans (by rw [zero_add])
  have hpos : Tendsto (fun h : ℝ ↦ (exactSDF P₁ P₂ (poseEquiv.symm (poseEquiv q₀ + h • d₀)) -
      exactSDF P₁ P₂ q₀) / (h * ‖d₀‖)) (𝓝[>] 0) (𝓝 1) := tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [hq₀_shift h, hq₀_val, hnorm₀, abs_of_pos hh]; field_simp [hh.ne']; ring)
  have hneg : Tendsto (fun h : ℝ ↦ (exactSDF P₁ P₂ (poseEquiv.symm (poseEquiv q₀ + h • d₀)) -
      exactSDF P₁ P₂ q₀) / (h * ‖d₀‖)) (𝓝[<] 0) (𝓝 (-1)) := tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
    rw [hq₀_shift h, hq₀_val, hnorm₀, abs_of_neg hh]; field_simp [hh.ne]; ring)
  linarith [tendsto_nhds_unique (hL.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)) hpos,
    tendsto_nhds_unique (hL.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)) hneg]

theorem erratum_rescaled_multiplier_inv :
    let P₁ := mkBoxPolytope (fun _ ↦ 1) idPose
    let P₂ := mkBoxPolytope (fun _ ↦ 1) (![4, 0, 0], idQuat)
    let q₀ := idPose; let τ : ℝ := 1
    let ζ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ := fun _ ↦ 2
    let z := pairPrimalCentral P₁ P₂ τ q₀; let lam := pairDualCentral P₁ P₂ τ q₀
    let lamTilde := fun i ↦ (1 / 2 : ℝ) * lam i
    rescaledPairKKTMap P₁ P₂ τ ζ (Sum.elim z lamTilde) q₀ = 0 ∧ (∀ i, 0 ≤ lamTilde i) ∧
    pairKKTMap P₁ P₂ τ (Sum.elim z (Matrix.diagonal ζ *ᵥ lamTilde)) q₀ = 0 ∧
    pairKKTMap P₁ P₂ τ (Sum.elim z (Matrix.diagonal (fun i ↦ (ζ i)⁻¹) *ᵥ lamTilde)) q₀
      (Sum.inl 3) = 3 / 2 := by
  intro P₁ P₂ q₀ τ ζ z lam lamTilde
  have hP₁ : P₁.IsRegular := isRegular_unitBox idPos
  have hP₂ : P₂.IsRegular := isRegular_unitBox ![4, 0, 0]
  have hcp := isIneqCentralPathPoint_pair hP₁ hP₂ (by norm_num : (0 : ℝ) < τ) q₀
  have horig : pairKKTMap P₁ P₂ τ (Sum.elim z (Matrix.diagonal ζ *ᵥ lamTilde)) q₀ = 0 ∧
      ∀ i, 0 ≤ (Matrix.diagonal ζ *ᵥ lamTilde) i := by
    rw [(show Matrix.diagonal ζ *ᵥ lamTilde = lam from by
      ext i; rw [Matrix.mulVec_diagonal]; dsimp [ζ, lamTilde]; ring)]
    refine ⟨?_, fun i ↦ (hcp.lam_pos i).le⟩; ext (j | i)
    · simpa [pairKKTMap_inl] using congr_fun hcp.stat j
    · simpa [pairKKTMap_inr, sub_eq_zero] using hcp.compSlack i
  have hscaled := (rescaledPairKKTMap_eq_zero_iff (P₁ := P₁) (P₂ := P₂) (q := q₀)
    (by norm_num : (0 : ℝ) < τ) (fun _ ↦ by norm_num : ∀ i, 0 < ζ i) z lamTilde).mpr horig
  refine ⟨hscaled.1, hscaled.2, horig.1, ?_⟩
  rw [pairKKTMap_inl, (show (fun i ↦ (Sum.elim z (Matrix.diagonal (fun i ↦ (ζ i)⁻¹) *ᵥ
      lamTilde)) (Sum.inr i)) = (1 / 4 : ℝ) • lam from by
    ext i; simp only [Sum.elim_inr, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, ζ,
      lamTilde]; ring), Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have h3 := congr_fun hcp.stat 3; rw [Pi.add_apply, pairObjCost_apply] at h3; norm_num at h3
  rw [show ((pairLPMatrix P₁ P₂ q₀)ᵀ *ᵥ lam) 3 = -2 by linarith, pairObjCost_apply]; norm_num

theorem exists_regular_box_collision_witness :
    ∃ (P₁ P₂ : PlacedPolytope) (q₀ : Pose) (τ : ℝ)
      (ζ : Fin P₁.numHalfspaces ⊕ Fin P₂.numHalfspaces → ℝ),
      P₁.IsRegular ∧ P₂.IsRegular ∧ IsUnitQuat q₀.2 ∧ 0 < τ ∧ (∀ i, 0 < ζ i) ∧
      exactSDF P₁ P₂ q₀ = 2 ∧ exactSDF P₁ P₂ q₀ ≤ smoothSDF P₁ P₂ τ q₀ ∧
      AdjointSensitivity.coordGrad
        (fun q' : Fin 7 → ℝ ↦ altSmoothSDF P₁ P₂ τ (poseEquiv.symm q')) (poseEquiv q₀) =
          contactNormalApprox P₁ P₂ τ q₀ ∧
      rescaledPairKKTMap P₁ P₂ τ ζ
        (Sum.elim (pairPrimalCentral P₁ P₂ τ q₀)
          (fun i ↦ (ζ i)⁻¹ * pairDualCentral P₁ P₂ τ q₀ i)) q₀ = 0 := by
  let P₁ := mkBoxPolytope (fun _ ↦ 1) idPose
  let P₂ := mkBoxPolytope (fun _ ↦ 1) (![4, 0, 0], idQuat)
  have hP₁ : P₁.IsRegular := isRegular_unitBox idPos
  have hP₂ : P₂.IsRegular := isRegular_unitBox ![4, 0, 0]
  exact ⟨P₁, P₂, idPose, 1, fun _ ↦ 2, hP₁, hP₂, isUnitQuat_idQuat, zero_lt_one,
    fun _ ↦ zero_lt_two, erratum_literal_smoothdistfunc.1,
    exactSDF_le_smoothSDF hP₁ hP₂ zero_lt_one idPose,
    coordGrad_altSmoothSDF_eq_contactNormalApprox hP₁ hP₂ zero_lt_one idPose, by
      simpa [P₁, P₂, one_div] using erratum_rescaled_multiplier_inv.1⟩

end Section3Witnesses

end Papers.arxiv_2601_22849
