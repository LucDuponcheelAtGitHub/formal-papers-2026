module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Wiggins, "From Transition-State
   Geometry to Gap Times: What Lagrangian Betweenness Measures in Chemical Reaction Dynamics",
   arXiv:2609.14378 (v2), https://arxiv.org/abs/2609.14378. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2609_14378.QuarticOrbit

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Perturbative Duhamel Asymptotics for the Quartic Saddle

Formalizes the variational Duhamel expansion and quadratic Lagrangian betweenness asymptotics
from Section 4.1 (`\label{sec:benchmarks}`, Eqs. 405-429, 469) of Stephen Wiggins, *From
Transition-State Geometry to Gap Times: What Lagrangian Betweenness Measures in Chemical
Reaction Dynamics* (`arXiv:2609.14378v2`), including the 2-DOF energy-section version for
`E > 0`, under standard Lean axioms. Source correspondence (`LB_HCN_arxiv_v2.tex`, Sec.
4.1): Eqs. (405)-(415) (`hasDerivAt_hypTangentMatrix`, `hypTangentMatrix_duhamel_expansion`),
Eqs. (420)-(429) (`quarticCx`, `quarticCp`, `autoLagrangianBetweenness_quartic_expansion`,
`autoLagrangianBetweenness_quarticFull_expansion`), line 469 (`quarticUnstableCoord`,
`quarticStableCoord`, `quarticQuadForm_eq_unstable_stable`,
`autoLagrangianBetweenness_quartic_expansion_US`). Errata: None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_14378

/-! ### Variational ODE and Duhamel Expansion of `M_hyp(t)` (Eqs. 409-415) -/

private noncomputable def toMatrixCLM :
    (HypPhase →L[ℝ] HypPhase) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.mkContinuous
    { toFun := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm
      map_add' := map_add _, map_smul' := map_smul _ } 1 fun T ↦ by
    change ‖(Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T‖ ≤ 1 * ‖T‖
    rw [one_mul, ← Matrix.l2_opNorm_toEuclideanCLM, StarAlgEquiv.apply_symm_apply]

theorem hasDerivAt_hypTangentMatrix {z₀ : HypPhase} (hz : ‖z₀‖ ≤ 1) (t : ℝ) :
    HasDerivAt (fun s ↦ hypTangentMatrix 1 s z₀)
      ((quarticLinGen + !![0, 0; -3 * (quarticHypFlow 1 t z₀).ofLp 0 ^ 2, 0]) *
        hypTangentMatrix 1 t z₀) t := by
  obtain ⟨δ, hδpos, L, hL0, hδ, hfd_bd⟩ := norm_fderiv_quarticHypFlow_le_on_ball hz
  have hcont_vf : Continuous hypHamiltonianVF := differentiable_hypHamiltonianVF.continuous
  let smulR (i : Fin 2) : HypPhase →L[ℝ] (HypPhase →L[ℝ] HypPhase) :=
    ⟨{ toFun := fun y ↦ (hypCoord i).smulRight y
       map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
         simp only [add_apply, ContinuousLinearMap.smulRight_apply]; exact smul_add _ _ _
       map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by
         simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
           RingHom.id_apply]; exact smul_comm _ _ _ },
      LinearMap.continuous_of_finiteDimensional _⟩
  let e₀ : HypPhase := EuclideanSpace.single 0 1; let e₁ : HypPhase := EuclideanSpace.single 1 1
  let dq (u : ℝ) (e : HypPhase) (n : ℕ) : HypPhase :=
    ((n : ℝ) + 1) • (quarticHypFlow 1 u (z₀ + ((n : ℝ) + 1)⁻¹ • e) - quarticHypFlow 1 u z₀)
  have h_ae_fd : AEStronglyMeasurable (fun u ↦ fderiv ℝ (quarticHypFlow 1 u) z₀) volume := by
    have htend (u : ℝ) (e : HypPhase) :
        Tendsto (fun n : ℕ ↦ dq u e n) atTop (𝓝 (fderiv ℝ (quarticHypFlow 1 u) z₀ e)) := by
      have hf0 : HasFDerivAt (quarticHypFlow 1 u) (fderiv ℝ (quarticHypFlow 1 u) z₀)
          (z₀ + (0 : ℝ) • e) := by
        rw [zero_smul, add_zero]; exact (differentiable_quarticHypFlow_apply 1 u z₀).hasFDerivAt
      have hg : HasDerivAt (fun h : ℝ ↦ quarticHypFlow 1 u (z₀ + h • e))
          (fderiv ℝ (quarticHypFlow 1 u) z₀ e) 0 :=
        (hf0.comp_hasDerivAt (0 : ℝ)
          (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z₀)).congr_deriv (by simp)
      exact (hg.tendsto_slope_zero_right.comp (tendsto_inv_atTop_nhdsGT_zero.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))).congr
        fun n ↦ by simp [dq]
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (f := fun n u ↦ smulR 0 (dq u e₀ n) + smulR 1 (dq u e₁ n))
      (fun n ↦ ?_) (Eventually.of_forall fun u ↦ ?_)
    · have hcont_dq (e : HypPhase) : Continuous fun u ↦ dq u e n :=
        (((quarticHypFlow 1).continuous continuous_id (continuous_const (y := z₀ +
          ((n : ℝ) + 1)⁻¹ • e))).sub ((quarticHypFlow 1).continuous continuous_id
            (continuous_const (y := z₀)))).const_smul ((n : ℝ) + 1)
      exact (((smulR 0).continuous.comp (hcont_dq e₀)).add
        ((smulR 1).continuous.comp (hcont_dq e₁))).aestronglyMeasurable
    · have hrep : fderiv ℝ (quarticHypFlow 1 u) z₀ = smulR 0 (fderiv ℝ (quarticHypFlow 1 u) z₀
          e₀) + smulR 1 (fderiv ℝ (quarticHypFlow 1 u) z₀ e₁) := by
        ext v; have hv : v = v.ofLp 0 • e₀ + v.ofLp 1 • e₁ := by
          ext i; fin_cases i <;> simp [e₀, e₁]
        conv_lhs => rw [hv]
        simp [smulR, map_add, map_smul]
      rw [hrep]; exact ((smulR 0).continuous.continuousAt.tendsto.comp (htend u e₀)).add
        ((smulR 1).continuous.continuousAt.tendsto.comp (htend u e₁))
  have hcont_fd_vf : Continuous fun u ↦ fderiv ℝ hypHamiltonianVF (quarticHypFlow 1 u z₀) := by
    rw [show (fun u ↦ fderiv ℝ hypHamiltonianVF (quarticHypFlow 1 u z₀)) = fun u ↦
        Matrix.toEuclideanCLM (𝕜 := ℝ) (quarticLinGen + !![0, 0; -3 * (quarticHypFlow 1 u z₀
          ).ofLp 0 ^ 2, 0]) from funext fun u ↦ fderiv_hypHamiltonianVF_eq _]
    exact Matrix.continuous_toEuclideanCLM.comp (continuous_const.add
      (continuous_lowerLeft (continuous_const.mul ((continuous_quarticHypFlow_zero z₀).pow 2))))
  have h_ae_clm : AEStronglyMeasurable (fun u ↦ (fderiv ℝ hypHamiltonianVF
      (quarticHypFlow 1 u z₀)).comp (fderiv ℝ (quarticHypFlow 1 u) z₀)) volume :=
    ((ContinuousLinearMap.compL ℝ HypPhase HypPhase HypPhase).continuous₂
      ).comp_aestronglyMeasurable (hcont_fd_vf.aestronglyMeasurable.prodMk h_ae_fd)
  have hcomp_bd (u M : ℝ) {z : HypPhase} (hzmem : z ∈ Metric.ball z₀ δ) (huM : |u| ≤ M) :
      ‖(fderiv ℝ hypHamiltonianVF (quarticHypFlow 1 u z)).comp
        (fderiv ℝ (quarticHypFlow 1 u) z)‖ ≤ (1 + 3 * cutoffRadius 1 ^ 2) * Real.exp (L * M) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      (norm_fderiv_hypHamiltonianVF_le_of_mem_ball (quarticHypFlow_mem_ball_of_lt (hδ z hzmem) u))
      ((hfd_bd u z hzmem).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left huM hL0)))
      (norm_nonneg _) (by have := cutoffRadius_pos 1; positivity))
  have hint_clm (a b : ℝ) : IntervalIntegrable (fun u ↦ (fderiv ℝ hypHamiltonianVF
      (quarticHypFlow 1 u z₀)).comp (fderiv ℝ (quarticHypFlow 1 u) z₀)) volume a b := by
    refine IntervalIntegrable.mono_fun' (μ := volume) (g := fun _ ↦
        (1 + 3 * cutoffRadius 1 ^ 2) * Real.exp (L * max |a| |b|))
      intervalIntegrable_const h_ae_clm.restrict (ae_restrict_of_forall_mem measurableSet_uIoc
        fun u hu ↦ hcomp_bd u (max |a| |b|) (Metric.mem_ball_self hδpos) ?_)
    have hle1 : -max |a| |b| ≤ a ∧ a ≤ max |a| |b| := abs_le.mp (le_max_left |a| |b|)
    have hle2 : -max |a| |b| ≤ b ∧ b ≤ max |a| |b| := abs_le.mp (le_max_right |a| |b|)
    rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc hu) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hflow_int (s : ℝ) {z : HypPhase} (hzmem : z ∈ Metric.ball z₀ δ) :
      quarticHypFlow 1 s z = z + ∫ u in (0 : ℝ)..s, hypHamiltonianVF (quarticHypFlow 1 u z) := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hasDerivAt_quarticHypFlow_of_lt (hδ z hzmem) u)
      ((hcont_vf.comp ((quarticHypFlow 1).continuous continuous_id
        (continuous_const (y := z)))).intervalIntegrable 0 s)
    simp only [Flow.map_zero_apply] at hFTC; exact eq_add_of_sub_eq' hFTC.symm
  have hfderiv_s (s : ℝ) : fderiv ℝ (quarticHypFlow 1 s) z₀ = ContinuousLinearMap.id ℝ HypPhase +
      ∫ u in (0 : ℝ)..s, (fderiv ℝ hypHamiltonianVF (quarticHypFlow 1 u z₀)).comp
        (fderiv ℝ (quarticHypFlow 1 u) z₀) := by
    have hcont_z (z : HypPhase) : Continuous fun u ↦ hypHamiltonianVF (quarticHypFlow 1 u z) :=
      hcont_vf.comp ((quarticHypFlow 1).continuous continuous_id (continuous_const (y := z)))
    have hI := hasFDerivAt_integral_of_dominated_of_fderiv_le''
      (F := fun z u ↦ hypHamiltonianVF (quarticHypFlow 1 u z))
      (F' := fun z u ↦ (fderiv ℝ hypHamiltonianVF (quarticHypFlow 1 u z)).comp
        (fderiv ℝ (quarticHypFlow 1 u) z))
      (bound := fun _ ↦ (1 + 3 * cutoffRadius 1 ^ 2) * Real.exp (L * |s|))
      (s := Metric.ball z₀ δ) (Metric.ball_mem_nhds z₀ hδpos)
      (Eventually.of_forall fun z ↦ (hcont_z z).aestronglyMeasurable)
      ((hcont_z z₀).intervalIntegrable 0 s) h_ae_clm.restrict
      (ae_restrict_of_forall_mem measurableSet_uIoc fun u hu z hzmem ↦ hcomp_bd u |s| hzmem <| by
        simpa [Real.dist_eq] using Real.dist_le_of_mem_uIcc (Set.uIoc_subset_uIcc hu)
          Set.left_mem_uIcc) intervalIntegrable_const
      (ae_restrict_of_forall_mem measurableSet_uIoc fun u _ z _ ↦
        (differentiable_hypHamiltonianVF _).hasFDerivAt.comp z
          (differentiable_quarticHypFlow_apply 1 u z).hasFDerivAt)
    exact (((hasFDerivAt_id z₀).add hI).congr_of_eventuallyEq (Filter.eventually_of_mem
      (Metric.ball_mem_nhds z₀ hδpos) fun z hzmem ↦ by
        simpa [Pi.add_apply] using hflow_int s hzmem)).fderiv
  have hcont_fd : Continuous fun s ↦ fderiv ℝ (quarticHypFlow 1 s) z₀ := by
    rw [show (fun s ↦ fderiv ℝ (quarticHypFlow 1 s) z₀) = fun s ↦
        ContinuousLinearMap.id ℝ HypPhase + ∫ u in (0 : ℝ)..s,
          (fderiv ℝ hypHamiltonianVF (quarticHypFlow 1 u z₀)).comp
            (fderiv ℝ (quarticHypFlow 1 u) z₀) from funext hfderiv_s]
    exact continuous_const.add (intervalIntegral.continuous_primitive hint_clm 0)
  have hM_int (s : ℝ) : hypTangentMatrix 1 s z₀ = 1 + ∫ u in (0 : ℝ)..s,
      (quarticLinGen + !![0, 0; -3 * (quarticHypFlow 1 u z₀).ofLp 0 ^ 2, 0]) *
        hypTangentMatrix 1 u z₀ := by
    have hcomm := toMatrixCLM.intervalIntegral_comp_comm (hint_clm 0 s)
    rw [hypTangentMatrix_def]
    change toMatrixCLM (fderiv ℝ (quarticHypFlow 1 s) z₀) = _
    rw [hfderiv_s, map_add, show toMatrixCLM (ContinuousLinearMap.id ℝ HypPhase) = 1 from
      map_one (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm, ← hcomm]
    congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
    change (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm ((fderiv ℝ hypHamiltonianVF
      (quarticHypFlow 1 u z₀)).comp (fderiv ℝ (quarticHypFlow 1 u) z₀)) = _
    rw [fderiv_hypHamiltonianVF_eq, (toEuclideanCLM_hypTangentMatrix 1 u z₀).symm,
      show ∀ A B : HypPhase →L[ℝ] HypPhase, A.comp B = A * B from fun _ _ ↦ rfl,
      ← map_mul, StarAlgEquiv.symm_apply_apply]
  have hcont_int : Continuous fun u ↦ (quarticLinGen + !![0, 0; -3 *
      (quarticHypFlow 1 u z₀).ofLp 0 ^ 2, 0]) * hypTangentMatrix 1 u z₀ :=
    (continuous_const.add (continuous_lowerLeft (continuous_const.mul
      ((continuous_quarticHypFlow_zero z₀).pow 2)))).mul
      (by rw [show (fun u ↦ hypTangentMatrix 1 u z₀) = fun u ↦ toMatrixCLM
            (fderiv ℝ (quarticHypFlow 1 u) z₀) from funext fun u ↦ hypTangentMatrix_def 1 u z₀]
          exact toMatrixCLM.continuous.comp hcont_fd)
  exact ((hcont_int.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add 1).congr_of_eventuallyEq
    (Eventually.of_forall hM_int)

theorem hypTangentMatrix_zero (z₀ : HypPhase) : hypTangentMatrix 1 0 z₀ = 1 := by
  rw [hypTangentMatrix_def, show quarticHypFlow 1 0 = id from funext (Flow.map_zero_apply _),
    fderiv_id, show ContinuousLinearMap.id ℝ HypPhase = 1 from rfl, map_one]

theorem norm_hypTangentMatrix_le {τ : ℝ} {z₀ : HypPhase} (hz : ‖z₀‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 τ) : ‖hypTangentMatrix 1 t z₀‖ ≤ Real.exp (13 * τ) := by
  have hder (u : ℝ) := hasDerivAt_hypTangentMatrix hz u
  have h0 : ‖hypTangentMatrix 1 0 z₀‖ ≤ 1 := by
    rw [hypTangentMatrix_zero, ← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      change ‖v‖ ≤ 1 * ‖v‖; rw [one_mul]
  have hbound : ∀ u ∈ Set.Ico 0 τ,
      ‖(quarticLinGen + !![0, 0; -3 * (quarticHypFlow 1 u z₀).ofLp 0 ^ 2, 0]) *
        hypTangentMatrix 1 u z₀‖ ≤ 13 * ‖hypTangentMatrix 1 u z₀‖ + 0 := fun u _ ↦ by
    rw [add_zero]
    have hdel : ‖(!![0, 0; -3 * (quarticHypFlow 1 u z₀).ofLp 0 ^ 2, 0] :
        Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 12 := (norm_lowerLeft_le_mul ((PiLp.norm_apply_le _ 0).trans
      (norm_quarticHypFlow_le_two hz u))).trans (le_of_eq (by norm_num))
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_add_le _ _).trans (by linarith [norm_quarticLinGen, hdel])) (norm_nonneg _))
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    ((continuous_iff_continuousAt.2 fun s ↦ (hder s).continuousAt).continuousOn)
    (fun u _ ↦ (hder u).hasDerivWithinAt) h0 hbound t ht
  rw [sub_zero, gronwallBound_ε0, one_mul] at hg
  exact hg.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by norm_num)))

private lemma hypTangentMatrix_variation_of_constants {z₀ : HypPhase} (hz : ‖z₀‖ ≤ 1) (t : ℝ) :
    hypTangentMatrix 1 t z₀ - NormedSpace.exp (t • quarticLinGen) =
      ∫ u in (0 : ℝ)..t, NormedSpace.exp ((t - u) • quarticLinGen) *
        !![0, 0; -3 * (quarticHypFlow 1 u z₀).ofLp 0 ^ 2, 0] * hypTangentMatrix 1 u z₀ := by
  let Δ (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; -3 * (quarticHypFlow 1 u z₀).ofLp 0 ^ 2, 0]
  have hW_deriv (u : ℝ) : HasDerivAt (fun s ↦ NormedSpace.exp ((-s) • quarticLinGen) *
      hypTangentMatrix 1 s z₀)
      (NormedSpace.exp ((-u) • quarticLinGen) * Δ u * hypTangentMatrix 1 u z₀) u := by
    refine ((hasDerivAt_exp_neg_quarticLinGen u).mul
      (hasDerivAt_hypTangentMatrix hz u)).congr_deriv ?_; dsimp [Δ]; noncomm_ring
  have hcont_int : Continuous fun u ↦
      NormedSpace.exp ((-u) • quarticLinGen) * Δ u * hypTangentMatrix 1 u z₀ :=
    ((continuous_exp_quarticLinGen.comp continuous_neg).mul (continuous_lowerLeft
      (continuous_const.mul ((continuous_quarticHypFlow_zero z₀).pow 2)))).mul
      (continuous_iff_continuousAt.2 fun u ↦ (hasDerivAt_hypTangentMatrix hz u).continuousAt)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hW_deriv u)
    (hcont_int.intervalIntegrable 0 t)
  simp only [neg_zero, zero_smul, NormedSpace.exp_zero, one_mul, hypTangentMatrix_zero] at hFTC
  let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
    ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ) (NormedSpace.exp (t • quarticLinGen))
  have hcomm := L.intervalIntegral_comp_comm (hcont_int.intervalIntegrable (μ := volume) 0 t)
  have hL_W : L (NormedSpace.exp ((-t) • quarticLinGen) * hypTangentMatrix 1 t z₀ - 1) =
      hypTangentMatrix 1 t z₀ - NormedSpace.exp (t • quarticLinGen) := by
    simp only [L, ContinuousLinearMap.mul_apply', mul_sub, mul_one, ← mul_assoc,
      ← exp_quarticLinGen_add, add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_mul]
  rw [← hL_W, ← hFTC, ← hcomm]; refine intervalIntegral.integral_congr fun u _ ↦ ?_
  simp only [L, ContinuousLinearMap.mul_apply', Δ, ← mul_assoc, ← exp_quarticLinGen_add,
    sub_eq_add_neg]

private lemma norm_hypTangentMatrix_sub_exp_le {τ : ℝ} (hτ : 0 ≤ τ) {z₀ : HypPhase}
    (hz : ‖z₀‖ ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc 0 τ) :
    ‖hypTangentMatrix 1 t z₀ - NormedSpace.exp (t • quarticLinGen)‖ ≤
      (3 * Real.exp (20 * τ)) * t * ‖z₀‖ ^ 2 := by
  rw [hypTangentMatrix_variation_of_constants hz t]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (C := (3 * Real.exp (20 * τ)) * ‖z₀‖ ^ 2) fun u hu ↦ by
    have hu' := hu; rw [Set.uIoc_of_le ht.1] at hu'
    have hu_icc : u ∈ Set.Icc 0 τ := ⟨hu'.1.le, hu'.2.trans ht.2⟩
    have hx := (PiLp.norm_apply_le _ 0).trans
      (norm_quarticHypFlow_le hz ⟨by linarith [hu'.1, hτ], hu_icc.2⟩)
    have hdel : ‖(!![0, 0; -3 * (quarticHypFlow 1 u z₀).ofLp 0 ^ 2, 0] :
        Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 3 * Real.exp (6 * τ) * ‖z₀‖ ^ 2 :=
      (norm_lowerLeft_le_mul hx).trans_eq (by rw [mul_pow, ← Real.exp_nat_mul]; ring_nf)
    calc _ ≤ ‖NormedSpace.exp ((t - u) • quarticLinGen)‖ * ‖(!![0, 0; -3 *
          (quarticHypFlow 1 u z₀).ofLp 0 ^ 2, 0] : Matrix (Fin 2) (Fin 2) ℝ)‖ *
          ‖hypTangentMatrix 1 u z₀‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ Real.exp τ * (3 * Real.exp (6 * τ) * ‖z₀‖ ^ 2) * Real.exp (13 * τ) :=
          mul_le_mul (mul_le_mul (norm_exp_quarticLinGen_sub_le ht hu) hdel (norm_nonneg _)
            (Real.exp_pos _).le) (norm_hypTangentMatrix_le hz hu_icc)
            (norm_nonneg _) (by positivity)
      _ = (3 * Real.exp (20 * τ)) * ‖z₀‖ ^ 2 := by
          rw [show Real.exp τ * (3 * Real.exp (6 * τ) * ‖z₀‖ ^ 2) * Real.exp (13 * τ) =
              3 * (Real.exp τ * Real.exp (6 * τ) * Real.exp (13 * τ)) * ‖z₀‖ ^ 2 by ring,
            ← Real.exp_add, ← Real.exp_add, show τ + 6 * τ + 13 * τ = 20 * τ by ring]
  rw [sub_zero, abs_of_nonneg ht.1] at hn; exact hn.trans_eq (by ring)

/-- Uniform Duhamel expansion of `M_hyp(t)` to error `O(r⁴)` on `[0, τ]` (Eqs. 413-415). -/
theorem hypTangentMatrix_duhamel_expansion {τ : ℝ} (hτ : 0 < τ) :
    ∃ C > 0, ∃ r₀ > 0, ∀ z₀ : HypPhase, ‖z₀‖ ≤ r₀ → ∀ t ∈ Set.Icc 0 τ,
      ‖hypTangentMatrix 1 t z₀ - (NormedSpace.exp (t • quarticLinGen) +
        ∫ u in (0 : ℝ)..t, NormedSpace.exp ((t - u) • quarticLinGen) *
          quarticPerturbA (z₀.ofLp 0) (z₀.ofLp 1) u *
          NormedSpace.exp (u • quarticLinGen))‖ ≤ C * ‖z₀‖ ^ 4 := by
  let C₁ : ℝ := 3 * Real.exp (10 * τ) * (Real.exp (3 * τ) + 2 * Real.exp τ) * Real.exp (13 * τ) +
    36 * Real.exp (22 * τ) * τ
  refine ⟨C₁ * Real.exp τ * τ, by positivity, 1, zero_lt_one, fun z₀ hz t ht ↦ ?_⟩
  let Δ_ex (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
    !![0, 0; -3 * (quarticHypFlow 1 u z₀).ofLp 0 ^ 2, 0]
  let Δ_L (u : ℝ) := quarticPerturbA (z₀.ofLp 0) (z₀.ofLp 1) u
  have hcont_M : Continuous fun u ↦ hypTangentMatrix 1 u z₀ :=
    continuous_iff_continuousAt.2 fun u ↦ (hasDerivAt_hypTangentMatrix hz u).continuousAt
  have hint1 : IntervalIntegrable (fun u ↦ NormedSpace.exp ((t - u) • quarticLinGen) *
      Δ_ex u * hypTangentMatrix 1 u z₀) volume 0 t :=
    (((continuous_exp_quarticLinGen.comp (continuous_const.sub continuous_id)).mul
      (continuous_lowerLeft (continuous_const.mul
        ((continuous_quarticHypFlow_zero z₀).pow 2)))).mul hcont_M).intervalIntegrable 0 t
  have hint2 : IntervalIntegrable (fun u ↦ NormedSpace.exp ((t - u) • quarticLinGen) *
      Δ_L u * NormedSpace.exp (u • quarticLinGen)) volume 0 t :=
    (((continuous_exp_quarticLinGen.comp (continuous_const.sub continuous_id)).mul
      (continuous_quarticPerturbA (z₀.ofLp 0) (z₀.ofLp 1))).mul
      continuous_exp_quarticLinGen).intervalIntegrable 0 t
  rw [show hypTangentMatrix 1 t z₀ - (NormedSpace.exp (t • quarticLinGen) +
        ∫ u in (0 : ℝ)..t, NormedSpace.exp ((t - u) • quarticLinGen) * Δ_L u *
          NormedSpace.exp (u • quarticLinGen)) =
        ∫ u in (0 : ℝ)..t, NormedSpace.exp ((t - u) • quarticLinGen) *
          (Δ_ex u * hypTangentMatrix 1 u z₀ - Δ_L u * NormedSpace.exp (u • quarticLinGen)) by
      rw [sub_add_eq_sub_sub, hypTangentMatrix_variation_of_constants hz t,
        ← intervalIntegral.integral_sub hint1 hint2]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_; dsimp [Δ_ex, Δ_L]; noncomm_ring]
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (C := C₁ * Real.exp τ * ‖z₀‖ ^ 4) fun u hu ↦ by
    have hu' := hu; rw [Set.uIoc_of_le ht.1] at hu'
    have hu_icc : u ∈ Set.Icc 0 τ := ⟨hu'.1.le, hu'.2.trans ht.2⟩
    have hu_symm : u ∈ Set.Icc (-τ) τ := ⟨by linarith [hu_icc.1, hτ], hu_icc.2⟩
    have hx_ex := (PiLp.norm_apply_le _ 0).trans (norm_quarticHypFlow_le hz hu_symm)
    rw [Real.norm_eq_abs] at hx_ex
    have hx_L := abs_quarticLinX_le hτ.le z₀ hu_icc
    have hΔ_diff : ‖Δ_ex u - Δ_L u‖ ≤
        3 * Real.exp (10 * τ) * (Real.exp (3 * τ) + 2 * Real.exp τ) * ‖z₀‖ ^ 4 := by
      rw [show Δ_ex u - Δ_L u = !![0, 0; -3 * ((quarticHypFlow 1 u z₀).ofLp 0 ^ 2 -
            quarticLinX (z₀.ofLp 0) (z₀.ofLp 1) u ^ 2), 0] by
          ext i j; fin_cases i <;> fin_cases j <;> simp [Δ_ex, Δ_L, quarticPerturbA_def]; ring,
        norm_lowerLeft_matrix, abs_mul, abs_neg, abs_of_pos (by norm_num),
        show (quarticHypFlow 1 u z₀).ofLp 0 ^ 2 - quarticLinX (z₀.ofLp 0) (z₀.ofLp 1) u ^ 2 =
          ((quarticHypFlow 1 u z₀).ofLp 0 - quarticLinX (z₀.ofLp 0) (z₀.ofLp 1) u) *
            ((quarticHypFlow 1 u z₀).ofLp 0 + quarticLinX (z₀.ofLp 0) (z₀.ofLp 1) u) by ring,
        abs_mul]
      have hsum : |(quarticHypFlow 1 u z₀).ofLp 0 + quarticLinX (z₀.ofLp 0) (z₀.ofLp 1) u| ≤
          (Real.exp (3 * τ) + 2 * Real.exp τ) * ‖z₀‖ := (abs_add_le _ _).trans (by linarith)
      have hdiff := abs_quarticHypFlow_zero_sub_quarticLinX_le hτ.le hz hu_symm
      calc 3 * (|_ - _| * |_ + _|)
          ≤ 3 * ((Real.exp (10 * τ) * ‖z₀‖ ^ 3) *
              ((Real.exp (3 * τ) + 2 * Real.exp τ) * ‖z₀‖)) := by gcongr
        _ = 3 * Real.exp (10 * τ) * (Real.exp (3 * τ) + 2 * Real.exp τ) * ‖z₀‖ ^ 4 := by ring
    have hΔL_n : ‖Δ_L u‖ ≤ 12 * Real.exp (2 * τ) * ‖z₀‖ ^ 2 := by
      dsimp [Δ_L]; rw [quarticPerturbA_def]
      exact (norm_lowerLeft_le_mul hx_L).trans_eq
        (by rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf)
    have hM_diff : ‖hypTangentMatrix 1 u z₀ - NormedSpace.exp (u • quarticLinGen)‖ ≤
        (3 * Real.exp (20 * τ)) * τ * ‖z₀‖ ^ 2 := (norm_hypTangentMatrix_sub_exp_le hτ.le hz
      hu_icc).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_icc.2
      (by positivity)) (sq_nonneg _))
    have hterm1 : ‖(Δ_ex u - Δ_L u) * hypTangentMatrix 1 u z₀‖ ≤ 3 * Real.exp (10 * τ) *
        (Real.exp (3 * τ) + 2 * Real.exp τ) * Real.exp (13 * τ) * ‖z₀‖ ^ 4 := (norm_mul_le _ _
      ).trans ((mul_le_mul hΔ_diff (norm_hypTangentMatrix_le hz hu_icc) (norm_nonneg _)
      (by positivity)).trans_eq (by ring))
    have hterm2 : ‖Δ_L u * (hypTangentMatrix 1 u z₀ - NormedSpace.exp (u • quarticLinGen))‖ ≤
        36 * Real.exp (22 * τ) * τ * ‖z₀‖ ^ 4 := (norm_mul_le _ _).trans ((mul_le_mul hΔL_n
      hM_diff (norm_nonneg _) (by positivity)).trans_eq (by rw [show (12 * Real.exp (2 * τ) *
        ‖z₀‖ ^ 2) * (3 * Real.exp (20 * τ) * τ * ‖z₀‖ ^ 2) = 36 * (Real.exp (2 * τ) *
        Real.exp (20 * τ)) * τ * ‖z₀‖ ^ 4 by ring, ← Real.exp_add, show 2 * τ + 20 * τ =
        22 * τ by ring]))
    have hinner : ‖Δ_ex u * hypTangentMatrix 1 u z₀ - Δ_L u *
        NormedSpace.exp (u • quarticLinGen)‖ ≤ C₁ * ‖z₀‖ ^ 4 := by
      rw [show Δ_ex u * hypTangentMatrix 1 u z₀ - Δ_L u * NormedSpace.exp (u • quarticLinGen) =
          (Δ_ex u - Δ_L u) * hypTangentMatrix 1 u z₀ + Δ_L u * (hypTangentMatrix 1 u z₀ -
          NormedSpace.exp (u • quarticLinGen)) by noncomm_ring]
      exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by dsimp [C₁]; ring))
    exact (norm_mul_le _ _).trans ((mul_le_mul (norm_exp_quarticLinGen_sub_le ht hu) hinner
      (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring))
  rw [sub_zero, abs_of_nonneg ht.1] at hn
  refine hn.trans ?_
  calc
    C₁ * Real.exp τ * ‖z₀‖ ^ 4 * t = C₁ * Real.exp τ * t * ‖z₀‖ ^ 4 := by ring
    _ ≤ C₁ * Real.exp τ * τ * ‖z₀‖ ^ 4 := by gcongr; exact ht.2

/-! ### Eigenbasis Conjugation and `2 × 2` Top Singular Value Expansion -/

theorem sigmaMax_pert_two_by_two_le (G : Matrix (Fin 2) (Fin 2) ℝ)
    {τ t r B I : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ τ) (hI0 : 0 ≤ I) (hI_sm : (3 / 2) * I ≤ 1 / 4)
    (hG00 : G 0 0 = Real.exp t * (1 - (3 / 2) * I))
    (hG11 : G 1 1 = Real.exp (-t) * (1 + (3 / 2) * I))
    (hG01 : |G 0 1| ≤ B * t * r ^ 2) (hG10 : |G 1 0| ≤ B * t * r ^ 2)
    (hgap_rem : 3 * Real.exp (2 * t) * I + 6 * Real.exp (-2 * t) * I +
      B ^ 2 * t * τ * r ^ 4 ≤ 2 * t) (hB : 0 ≤ B) :
    |sigmaMax (Matrix.toEuclideanCLM (𝕜 := ℝ) G) - G 0 0| ≤
      (2 / 3) * ((B * τ) ^ 2 + ((Real.exp τ + 5 / 4) * B) ^ 2 * τ / 2) * r ^ 4 := by
  have hG00_ge : 3 / 4 ≤ G 0 0 := by rw [hG00]; nlinarith [Real.one_le_exp ht_pos.le]
  have hG00_le : G 0 0 ≤ Real.exp τ := by
    rw [hG00]; exact (mul_le_of_le_one_right (Real.exp_pos _).le (by linarith)).trans
      (Real.exp_le_exp.mpr ht_le)
  have hG11_pos : 0 ≤ G 1 1 := by rw [hG11]; positivity
  have hG11_le : G 1 1 ≤ 5 / 4 := by
    rw [hG11]; nlinarith [Real.exp_pos (-t), Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)]
  let g₁₁ := G 0 0 ^ 2 + G 1 0 ^ 2; let g₁₂ := G 0 0 * G 0 1 + G 1 0 * G 1 1
  let g₂₂ := G 0 1 ^ 2 + G 1 1 ^ 2
  have hgap : 2 * t ≤ g₁₁ - g₂₂ := by
    have hsinh := Real.self_le_sinh_iff.mpr (by linarith : 0 ≤ 2 * t)
    rw [Real.sinh_eq, show -(2 * t) = -2 * t by ring] at hsinh
    have h2t : Real.exp t ^ 2 = Real.exp (2 * t) := by rw [← Real.exp_nat_mul]; ring_nf
    have hm2t : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by rw [← Real.exp_nat_mul]; ring_nf
    have h11 : Real.exp (2 * t) * (1 - 3 * I) ≤ g₁₁ := by
      have : Real.exp (2 * t) * (1 - 3 * I) ≤ G 0 0 ^ 2 := by
        rw [hG00, mul_pow, h2t]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
      dsimp [g₁₁]; linarith [sq_nonneg (G 1 0)]
    have h01 : G 0 1 ^ 2 ≤ B ^ 2 * t * τ * r ^ 4 := by
      rw [← sq_abs (G 0 1)]
      exact (pow_le_pow_left₀ (abs_nonneg _) hG01 2).trans (by
        rw [show (B * t * r ^ 2) ^ 2 = B ^ 2 * t * t * r ^ 4 by ring]; gcongr)
    have h11s : G 1 1 ^ 2 ≤ Real.exp (-2 * t) * (1 + 6 * I) := by
      rw [hG11, mul_pow, hm2t]; exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos _).le
    dsimp [g₂₂]; linarith
  obtain ⟨hlow, hupp⟩ := sigmaMax_sq_fin_two_bounds G
  have hupp'' := hupp (by linarith)
  let s := sigmaMax (Matrix.toEuclideanCLM (𝕜 := ℝ) G)
  have hs_ge : G 0 0 ≤ s := (sq_le_sq₀ (by linarith) (sigmaMax_nonneg _)).mp
    (by linarith [sq_nonneg (G 1 0), hlow])
  have hg12_bd : |g₁₂| ≤ (Real.exp τ + 5 / 4) * B * t * r ^ 2 := by
    calc |g₁₂| ≤ |G 0 0| * |G 0 1| + |G 1 0| * |G 1 1| :=
          (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
      _ ≤ Real.exp τ * (B * t * r ^ 2) + (B * t * r ^ 2) * (5 / 4) := by
          gcongr <;> [exact (abs_of_nonneg (by linarith)).trans_le hG00_le;
            exact (abs_of_nonneg hG11_pos).trans_le hG11_le]
      _ = _ := by ring
  have hg12_div : g₁₂ ^ 2 / (g₁₁ - g₂₂) ≤ ((Real.exp τ + 5 / 4) * B) ^ 2 * τ / 2 * r ^ 4 := by
    have hsq : g₁₂ ^ 2 ≤ ((Real.exp τ + 5 / 4) * B * t * r ^ 2) ^ 2 := by
      rw [← sq_abs g₁₂]; exact pow_le_pow_left₀ (abs_nonneg _) hg12_bd 2
    calc g₁₂ ^ 2 / (g₁₁ - g₂₂) ≤ ((Real.exp τ + 5 / 4) * B * t * r ^ 2) ^ 2 / (2 * t) :=
          div_le_div₀ (by positivity) hsq (by positivity) hgap
      _ = ((Real.exp τ + 5 / 4) * B) ^ 2 * t / 2 * r ^ 4 := by field_simp [ht_pos.ne']
      _ ≤ _ := by gcongr
  have hG10_sq : G 1 0 ^ 2 ≤ (B * τ) ^ 2 * r ^ 4 := by
    rw [← sq_abs (G 1 0)]
    exact (pow_le_pow_left₀ (abs_nonneg _) hG10 2).trans
      ((by gcongr : (B * t * r ^ 2) ^ 2 ≤ (B * τ * r ^ 2) ^ 2).trans_eq (by ring))
  rw [abs_of_nonneg (sub_nonneg.mpr hs_ge)]
  have hprod : (s - G 0 0) * (s + G 0 0) ≤
      (2 / 3) * ((B * τ) ^ 2 + ((Real.exp τ + 5 / 4) * B) ^ 2 * τ / 2) * (3 / 2) * r ^ 4 := by
    nlinarith [show s ^ 2 - G 0 0 ^ 2 ≤ G 1 0 ^ 2 + g₁₂ ^ 2 / (g₁₁ - g₂₂) by linarith]
  nlinarith [sub_nonneg.mpr hs_ge]

private lemma autoStretchFwd_quarticHyp_expansion_unit {τ : ℝ} (hτ : 0 < τ) :
    ∃ C > 0, ∃ r₀ > 0, r₀ ≤ 1 ∧ ∀ z₀ : HypPhase, ‖z₀‖ ≤ r₀ → ∀ t ∈ Set.Icc 0 τ,
      |autoStretchFwd (quarticHypFlow 1) z₀ t -
        Real.exp t * (1 - (3 / 2) * ∫ u in (0 : ℝ)..t,
          quarticLinX (z₀.ofLp 0) (z₀.ofLp 1) u ^ 2)| ≤ C * ‖z₀‖ ^ 4 := by
  obtain ⟨C_d, hC_d, r_d, hr_d, hduhamel⟩ := hypTangentMatrix_duhamel_expansion hτ
  let A : ℝ := 4 * Real.exp (2 * τ); let B : ℝ := 6 * Real.exp (3 * τ)
  let r₁ : ℝ := Real.sqrt (1 / (6 * A * τ + 1))
  let r₂ : ℝ := Real.sqrt (2 / ((3 * Real.exp (2 * τ) + 6) * A + B ^ 2 * τ + 1))
  let r₀ : ℝ := min r_d (min 1 (min r₁ r₂))
  have hr₀_pos : 0 < r₀ := lt_min hr_d (lt_min zero_lt_one (lt_min
    (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity))))
  have hr₀_le1 : r₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  let C_sv : ℝ := (2 / 3) * ((B * τ) ^ 2 + ((Real.exp τ + 5 / 4) * B) ^ 2 * τ / 2)
  refine ⟨C_d + C_sv, by positivity, r₀, hr₀_pos, hr₀_le1, fun z₀ hz t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · suffices h : |(0 : ℝ)| ≤ (C_d + C_sv) * ‖z₀‖ ^ 4 by
      simpa [autoStretchFwd_def, autoTangentMap_def, ← toEuclideanCLM_hypTangentMatrix,
        hypTangentMatrix_zero, show (1 : HypPhase →L[ℝ] HypPhase) =
          ContinuousLinearMap.id ℝ HypPhase from rfl] using h
    rw [abs_zero]; positivity
  · let x₀ := z₀.ofLp 0; let p₀ := z₀.ofLp 1
    let I := ∫ u in (0 : ℝ)..t, quarticLinX x₀ p₀ u ^ 2
    obtain ⟨hG00, hG01, hG10, hG11⟩ := conjDuhamel_entries x₀ p₀ t
    have hI_nonneg : 0 ≤ I := intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
    have hI_le : I ≤ A * t * ‖z₀‖ ^ 2 := by
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
        (C := A * ‖z₀‖ ^ 2) (f := fun u ↦ quarticLinX x₀ p₀ u ^ 2) fun u hu ↦ by
        rw [Set.uIoc_of_le ht.1] at hu; rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (abs_quarticLinX_le hτ.le z₀
          ⟨hu.1.le, hu.2.trans ht.2⟩) 2).trans_eq
          (by rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; dsimp [A]; ring_nf)
      rw [sub_zero, abs_of_nonneg ht.1, Real.norm_of_nonneg hI_nonneg] at hn
      exact hn.trans_eq (by ring)
    have hr1_sq : ‖z₀‖ ^ 2 ≤ 1 / (6 * A * τ + 1) := (pow_le_pow_left₀ (norm_nonneg _)
      (hz.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      2).trans_eq (Real.sq_sqrt (by positivity))
    have hI_small : (3 / 2) * I ≤ 1 / 4 := by
      have h1 : (3 / 2) * I ≤ (3 / 2) * (A * τ * (1 / (6 * A * τ + 1))) := by
        calc (3 / 2) * I ≤ (3 / 2) * (A * t * ‖z₀‖ ^ 2) := by linarith
          _ ≤ _ := by gcongr; exact ht.2
      have h2 : (3 / 2) * (A * τ * (1 / (6 * A * τ + 1))) ≤ 1 / 4 := by
        rw [← mul_assoc, mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith [show 0 ≤ A * τ by positivity]
      exact h1.trans h2
    have hG01_bd : |conjDuhamel x₀ p₀ t 0 1| ≤ B * t * ‖z₀‖ ^ 2 := by
      rw [hG01]; exact abs_duhamel_offDiag_le hτ.le (by norm_num) ht fun _ hu ↦ by
        linarith [hu.1, ht.2]
    have hG10_bd : |conjDuhamel x₀ p₀ t 1 0| ≤ B * t * ‖z₀‖ ^ 2 := by
      rw [hG10]; exact abs_duhamel_offDiag_le hτ.le (by norm_num) ht fun _ hu ↦ by
        linarith [hu.2, ht.2]
    have hr2_sq : ‖z₀‖ ^ 2 ≤ 2 / ((3 * Real.exp (2 * τ) + 6) * A + B ^ 2 * τ + 1) :=
      (pow_le_pow_left₀ (norm_nonneg _) (hz.trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))) 2).trans_eq (Real.sq_sqrt (by positivity))
    have hr4_le2 : ‖z₀‖ ^ 4 ≤ ‖z₀‖ ^ 2 := by
      have h1 : ‖z₀‖ ^ 2 ≤ 1 := by nlinarith [hz.trans hr₀_le1, norm_nonneg z₀]
      nlinarith [sq_nonneg ‖z₀‖]
    have hgap_rem : 3 * Real.exp (2 * t) * I + 6 * Real.exp (-2 * t) * I +
        B ^ 2 * t * τ * ‖z₀‖ ^ 4 ≤ 2 * t := by
      have he1 : Real.exp (2 * t) ≤ Real.exp (2 * τ) := Real.exp_le_exp.mpr (by linarith [ht.2])
      have he2 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
      have hI_sum : (3 * Real.exp (2 * t) + 6 * Real.exp (-2 * t)) * I ≤
          (3 * Real.exp (2 * τ) + 6) * (A * t * ‖z₀‖ ^ 2) := by gcongr; linarith
      have hmul_kr : ((3 * Real.exp (2 * τ) + 6) * A + B ^ 2 * τ) * ‖z₀‖ ^ 2 ≤ 2 := by
        calc _ ≤ ((3 * Real.exp (2 * τ) + 6) * A + B ^ 2 * τ) *
                (2 / ((3 * Real.exp (2 * τ) + 6) * A + B ^ 2 * τ + 1)) := by gcongr
          _ ≤ 2 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      calc 3 * Real.exp (2 * t) * I + 6 * Real.exp (-2 * t) * I + B ^ 2 * t * τ * ‖z₀‖ ^ 4
          ≤ (3 * Real.exp (2 * τ) + 6) * (A * t * ‖z₀‖ ^ 2) + B ^ 2 * τ * ‖z₀‖ ^ 2 * t := by
              nlinarith [show 0 ≤ B ^ 2 * t * τ by positivity]
        _ = ((3 * Real.exp (2 * τ) + 6) * A + B ^ 2 * τ) * ‖z₀‖ ^ 2 * t := by ring
        _ ≤ 2 * t := mul_le_mul_of_nonneg_right hmul_kr ht.1
    have hs_sub := sigmaMax_pert_two_by_two_le (conjDuhamel x₀ p₀ t) ht_pos ht.2
      hI_nonneg hI_small hG00 hG11 hG01_bd hG10_bd hgap_rem (by positivity)
    let s := sigmaMax (Matrix.toEuclideanCLM (𝕜 := ℝ) (conjDuhamel x₀ p₀ t))
    have hdu : |autoStretchFwd (quarticHypFlow 1) z₀ t - s| ≤ C_d * ‖z₀‖ ^ 4 := by
      rw [autoStretchFwd_def, autoTangentMap_def, ← toEuclideanCLM_hypTangentMatrix,
        ← sigmaMax_conj_quarticEigenBasis (hypTangentMatrix 1 t z₀)]
      refine (abs_sigmaMax_sub_le _ _).trans ?_
      rw [← map_sub, Matrix.l2_opNorm_toEuclideanCLM,
        show quarticEigenBasisMatrix * hypTangentMatrix 1 t z₀ * quarticEigenBasisMatrix -
            conjDuhamel x₀ p₀ t =
          quarticEigenBasisMatrix * (hypTangentMatrix 1 t z₀ - duhamelMatrix x₀ p₀ t) *
            quarticEigenBasisMatrix from by rw [conjDuhamel_def]; noncomm_ring,
        norm_conj_quarticEigenBasis, duhamelMatrix_def]
      exact hduhamel z₀ (hz.trans (min_le_left _ _)) t ht
    rw [show autoStretchFwd (quarticHypFlow 1) z₀ t - Real.exp t * (1 - (3 / 2) * I) =
      (autoStretchFwd (quarticHypFlow 1) z₀ t - s) + (s - conjDuhamel x₀ p₀ t 0 0) by
      rw [← hG00]; ring]
    exact (abs_add_le _ _).trans (by dsimp [C_sv]; linarith)

/-- Uniform `O(r⁴)` expansion of the forward stretching factor on `[0, τ]`. -/
theorem autoStretchFwd_quarticHyp_expansion {τ : ℝ} (hτ : 0 < τ) :
    ∃ C > 0, ∃ r₀ > 0, ∀ z₀ : HypPhase, ‖z₀‖ ≤ r₀ → ∀ t ∈ Set.Icc 0 τ,
      |autoStretchFwd (quarticHypFlow 1) z₀ t -
        Real.exp t * (1 - (3 / 2) * ∫ u in (0 : ℝ)..t,
          quarticLinX (z₀.ofLp 0) (z₀.ofLp 1) u ^ 2)| ≤ C * ‖z₀‖ ^ 4 := by
  obtain ⟨C, hC, r₀, hr₀, _, h⟩ := autoStretchFwd_quarticHyp_expansion_unit hτ
  exact ⟨C, hC, r₀, hr₀, h⟩

/-- Uniform `O(r⁴)` expansion of the backward stretching factor on `[0, τ]`. -/
theorem autoStretchBwd_quarticHyp_expansion {τ : ℝ} (hτ : 0 < τ) :
    ∃ C > 0, ∃ r₀ > 0, ∀ z₀ : HypPhase, ‖z₀‖ ≤ r₀ → ∀ s ∈ Set.Icc 0 τ,
      |autoStretchBwd (quarticHypFlow 1) z₀ s -
        Real.exp s * (1 - (3 / 2) * ∫ u in (0 : ℝ)..s,
          quarticLinX (z₀.ofLp 0) (-z₀.ofLp 1) u ^ 2)| ≤ C * ‖z₀‖ ^ 4 := by
  obtain ⟨C, hC, r₀, hr₀, hr₁, hfwd⟩ := autoStretchFwd_quarticHyp_expansion_unit hτ
  refine ⟨C, hC, r₀, hr₀, fun z₀ hz s hs ↦ ?_⟩
  rw [autoStretchBwd_quarticHyp_eq_fwd_timeRev
    (quarticHypHam_le_one_of_norm_le_one (hz.trans hr₁)) s]
  simpa [quarticTimeRev.norm_map, quarticTimeRev_ofLp_zero, quarticTimeRev_ofLp_one] using
    hfwd (quarticTimeRev z₀) (by simpa [quarticTimeRev.norm_map] using hz) s hs

/-! ### Quadratic Expansion of Lagrangian Betweenness and `(U, S)` Coordinates (Eqs. 420-429) -/

/-- Position quadratic coefficient `c_x(τ) = 3(cosh(2τ) - 1)/(8τ) + 3τ/4` (Eq. 426). -/
noncomputable def quarticCx (τ : ℝ) : ℝ :=
  3 * (Real.cosh (2 * τ) - 1) / (8 * τ) + 3 * τ / 4

theorem quarticCx_def (τ : ℝ) :
    quarticCx τ = 3 * (Real.cosh (2 * τ) - 1) / (8 * τ) + 3 * τ / 4 := by rw [quarticCx]

/-- Momentum quadratic coefficient `c_p(τ) = 3(cosh(2τ) - 1)/(8τ) - 3τ/4` (Eq. 427). -/
noncomputable def quarticCp (τ : ℝ) : ℝ :=
  3 * (Real.cosh (2 * τ) - 1) / (8 * τ) - 3 * τ / 4

theorem quarticCp_def (τ : ℝ) :
    quarticCp τ = 3 * (Real.cosh (2 * τ) - 1) / (8 * τ) - 3 * τ / 4 := by rw [quarticCp]

/-- Positivity `0 < c_p(τ)` for `0 < τ`. -/
theorem quarticCp_pos {τ : ℝ} (hτ : 0 < τ) : 0 < quarticCp τ := by
  have hsq : τ ^ 2 < Real.sinh τ ^ 2 := by have := Real.self_lt_sinh_iff.mpr hτ; nlinarith
  have hcosh : Real.cosh (2 * τ) - 1 = 2 * Real.sinh τ ^ 2 := by
    linarith [Real.cosh_two_mul τ, Real.cosh_sq_sub_sinh_sq τ]
  rw [quarticCp_def, hcosh, sub_pos]
  calc 3 * τ / 4 = 3 * (2 * τ ^ 2) / (8 * τ) := by field_simp [hτ.ne']; ring
    _ < 3 * (2 * Real.sinh τ ^ 2) / (8 * τ) := by gcongr

/-- Positivity `0 < c_x(τ)` for `0 < τ`. -/
theorem quarticCx_pos {τ : ℝ} (hτ : 0 < τ) : 0 < quarticCx τ := by
  have hdiff : quarticCx τ = quarticCp τ + 3 * τ / 2 := by rw [quarticCx_def, quarticCp_def]; ring
  linarith [quarticCp_pos hτ]

theorem continuous_autoStretchFwd {z₀ : HypPhase} (hz : ‖z₀‖ ≤ 1) :
    Continuous fun t ↦ autoStretchFwd (quarticHypFlow 1) z₀ t := by
  simp_rw [autoStretchFwd_def, autoTangentMap_def, ← toEuclideanCLM_hypTangentMatrix,
    sigmaMax_def]
  exact continuous_norm.comp (Matrix.continuous_toEuclideanCLM.comp
    (continuous_iff_continuousAt.2 fun u ↦ (hasDerivAt_hypTangentMatrix hz u).continuousAt))

theorem continuous_autoStretchBwd {z₀ : HypPhase} (hz : ‖z₀‖ ≤ 1) :
    Continuous fun s ↦ autoStretchBwd (quarticHypFlow 1) z₀ s := by
  simp_rw [autoStretchBwd_quarticHyp_eq_fwd_timeRev (quarticHypHam_le_one_of_norm_le_one hz)]
  exact continuous_autoStretchFwd (by simpa [quarticTimeRev.norm_map] using hz)

private lemma integral_integral_cosh_sq (τ : ℝ) :
    ∫ s in (0 : ℝ)..τ, (∫ u in (0 : ℝ)..s, Real.cosh u ^ 2) =
      (Real.cosh (2 * τ) - 1) / 8 + τ ^ 2 / 4 := by
  simp_rw [integral_cosh_sq]
  have hder (s : ℝ) : HasDerivAt (fun t ↦ (Real.cosh (2 * t) - 1) / 8 + t ^ 2 / 4)
      (Real.sinh (2 * s) / 4 + s / 2) s :=
    ((((Real.hasDerivAt_cosh (2 * s)).comp s ((hasDerivAt_id s).const_mul 2)).sub_const 1
      |>.div_const 8).add (((hasDerivAt_id s).pow 2).div_const 4)).congr_deriv <| by
        simp only [id_eq]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hder s)
    (Continuous.intervalIntegrable (by fun_prop) 0 τ)]; norm_num

private lemma integral_integral_sinh_sq (τ : ℝ) :
    ∫ s in (0 : ℝ)..τ, (∫ u in (0 : ℝ)..s, Real.sinh u ^ 2) =
      (Real.cosh (2 * τ) - 1) / 8 - τ ^ 2 / 4 := by
  simp_rw [integral_sinh_sq]
  rw [show (fun s ↦ Real.sinh (2 * s) / 4 - s / 2) = fun s ↦ (Real.sinh (2 * s) / 4 + s / 2) - s
      from funext fun _ ↦ by ring,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 τ)
      (Continuous.intervalIntegrable (by fun_prop) 0 τ)]
  have hc := integral_integral_cosh_sq τ; simp_rw [integral_cosh_sq] at hc
  rw [hc, integral_id]; ring

private lemma integral_split_linX_sq (x₀ p₀ τ : ℝ) (hτ : τ ≠ 0) :
    ∫ s in (0 : ℝ)..τ, Real.exp τ * (1 - (3 / 2) *
        ((∫ u in (0 : ℝ)..s, quarticLinX x₀ (-p₀) u ^ 2) +
          ∫ u in (0 : ℝ)..(τ - s), quarticLinX x₀ p₀ u ^ 2)) =
      Real.exp τ * (τ * (1 - quarticCx τ * x₀ ^ 2 - quarticCp τ * p₀ ^ 2)) := by
  let Jp : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, quarticLinX x₀ p₀ u ^ 2
  let Jm : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, quarticLinX x₀ (-p₀) u ^ 2
  have hcont_J : Continuous fun s ↦ Jm s + Jp (τ - s) :=
    (continuous_integral_quarticLinX_sq x₀ (-p₀)).add
      ((continuous_integral_quarticLinX_sq x₀ p₀).comp (continuous_const.sub continuous_id))
  rw [intervalIntegral.integral_const_mul]; congr 1
  rw [intervalIntegral.integral_sub intervalIntegrable_const ((hcont_J.intervalIntegrable 0 τ
    ).const_mul (3 / 2)), intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    intervalIntegral.integral_const_mul]
  have hJm_int : IntervalIntegrable Jm volume 0 τ :=
    (continuous_integral_quarticLinX_sq x₀ (-p₀)).intervalIntegrable 0 τ
  have hJp_int : IntervalIntegrable Jp volume 0 τ :=
    (continuous_integral_quarticLinX_sq x₀ p₀).intervalIntegrable 0 τ
  have hJp_rev : IntervalIntegrable (fun s ↦ Jp (τ - s)) volume 0 τ :=
    ((continuous_integral_quarticLinX_sq x₀ p₀).comp (continuous_const.sub continuous_id)
      ).intervalIntegrable 0 τ
  have hJp_sym : ∫ s in (0 : ℝ)..τ, Jp (τ - s) = ∫ s in (0 : ℝ)..τ, Jp s := by
    simp [intervalIntegral.integral_comp_sub_left]
  rw [intervalIntegral.integral_add hJm_int hJp_rev, hJp_sym,
    ← intervalIntegral.integral_add hJm_int hJp_int]
  have hJm_p (s : ℝ) : Jm s + Jp s = (2 * x₀ ^ 2) * (∫ u in (0 : ℝ)..s, Real.cosh u ^ 2) +
      (2 * p₀ ^ 2) * (∫ u in (0 : ℝ)..s, Real.sinh u ^ 2) := by
    rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by
          simp only [quarticLinX_def]; fun_prop) 0 s) (Continuous.intervalIntegrable (by
          simp only [quarticLinX_def]; fun_prop) 0 s),
      show (fun u ↦ quarticLinX x₀ (-p₀) u ^ 2 + quarticLinX x₀ p₀ u ^ 2) = fun u ↦
          (2 * x₀ ^ 2) * Real.cosh u ^ 2 + (2 * p₀ ^ 2) * Real.sinh u ^ 2 from funext fun u ↦ by
        simp only [quarticLinX_def]; ring,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 s)
        (Continuous.intervalIntegrable (by fun_prop) 0 s),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [hJm_p]
  have hch : IntervalIntegrable
      (fun s ↦ (2 * x₀ ^ 2) * (∫ u in (0 : ℝ)..s, Real.cosh u ^ 2)) volume 0 τ := by
    simp_rw [integral_cosh_sq]
    exact Continuous.intervalIntegrable (by fun_prop) 0 τ
  have hsh : IntervalIntegrable
      (fun s ↦ (2 * p₀ ^ 2) * (∫ u in (0 : ℝ)..s, Real.sinh u ^ 2)) volume 0 τ := by
    simp_rw [integral_sinh_sq]
    exact Continuous.intervalIntegrable (by fun_prop) 0 τ
  rw [intervalIntegral.integral_add hch hsh, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_integral_cosh_sq, integral_integral_sinh_sq,
    quarticCx_def, quarticCp_def]; field_simp [hτ]; ring

theorem abs_autoLagrangianBetweenness_div_exp_sub_quad_le {τ : ℝ} (hτ : 0 < τ) :
    ∃ C > 0, ∃ r₀ > 0, r₀ ≤ 1 ∧ ∀ z₀ : HypPhase, ‖z₀‖ ≤ r₀ →
      |autoLagrangianBetweenness (quarticHypFlow 1) z₀ τ / Real.exp τ -
        (1 - quarticCx τ * z₀.ofLp 0 ^ 2 - quarticCp τ * z₀.ofLp 1 ^ 2)| ≤ C * ‖z₀‖ ^ 4 := by
  obtain ⟨Cf, hCf, rf, hrf, _, hfwd⟩ := autoStretchFwd_quarticHyp_expansion_unit hτ
  let r₀ := min rf 1; have hr₀ : 0 < r₀ := lt_min hrf zero_lt_one
  have hr₀1 : r₀ ≤ 1 := min_le_right _ _
  let K : ℝ := 4 * Real.exp (2 * τ) * τ; let M : ℝ := Real.exp τ * (1 + (3 / 2) * K)
  let C_prod : ℝ := Cf * Real.exp (13 * τ) + M * Cf + Real.exp τ * (9 / 4) * K ^ 2
  refine ⟨C_prod / Real.exp τ + 1, by positivity, r₀, hr₀, hr₀1, fun z₀ hz ↦ ?_⟩
  let x₀ : ℝ := z₀.ofLp 0; let p₀ : ℝ := z₀.ofLp 1
  have hz1 : ‖z₀‖ ≤ 1 := hz.trans hr₀1; have hzrf : ‖z₀‖ ≤ rf := hz.trans (min_le_left _ _)
  let Jp : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, quarticLinX x₀ p₀ u ^ 2
  let Jm : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, quarticLinX x₀ (-p₀) u ^ 2
  have hJ_bd (q₀ t : ℝ) (ht : t ∈ Set.Icc 0 τ) :
      |∫ u in (0 : ℝ)..t, quarticLinX x₀ q₀ u ^ 2| ≤ K * ‖hypPairCLE (x₀, q₀)‖ ^ 2 := by
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := 4 * Real.exp (2 * τ) * ‖hypPairCLE (x₀, q₀)‖ ^ 2)
      (f := fun u ↦ quarticLinX x₀ q₀ u ^ 2) fun u hu ↦ by
      rw [Set.uIoc_of_le ht.1] at hu
      have h := abs_quarticLinX_le hτ.le (hypPairCLE (x₀, q₀)) ⟨hu.1.le, hu.2.trans ht.2⟩
      simp only [hypPairCLE_ofLp_zero, hypPairCLE_ofLp_one] at h
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) h 2).trans_eq
        (by rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf)
    rw [sub_zero, abs_of_nonneg ht.1, Real.norm_eq_abs] at hn
    exact hn.trans ((mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans_eq
      (by dsimp [K]; ring))
  have hzp : hypPairCLE (x₀, p₀) = z₀ := by ext i; fin_cases i <;> simp [x₀, p₀]
  have hzm : hypPairCLE (x₀, -p₀) = quarticTimeRev z₀ := by ext i; fin_cases i <;> simp [x₀, p₀]
  have h_integrand (s : ℝ) (hs : s ∈ Set.Icc 0 τ) :
      |autoSplitProduct (quarticHypFlow 1) z₀ s τ -
        Real.exp τ * (1 - (3 / 2) * (Jm s + Jp (τ - s)))| ≤ C_prod * ‖z₀‖ ^ 4 := by
    have hts : τ - s ∈ Set.Icc 0 τ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hf := hfwd z₀ hzrf (τ - s) hts
    have hb_eq := autoStretchBwd_quarticHyp_eq_fwd_timeRev
      (quarticHypHam_le_one_of_norm_le_one hz1) s
    have hb := hfwd (quarticTimeRev z₀) (by simpa [quarticTimeRev.norm_map] using hzrf) s hs
    simp only [quarticTimeRev_ofLp_zero, quarticTimeRev_ofLp_one, quarticTimeRev.norm_map] at hb
    rw [← hb_eq] at hb
    have hJp_bd : |Jp (τ - s)| ≤ K * ‖z₀‖ ^ 2 := by simpa [Jp, hzp] using hJ_bd p₀ (τ - s) hts
    have hJm_bd : |Jm s| ≤ K * ‖z₀‖ ^ 2 := by
      simpa [Jm, hzm, quarticTimeRev.norm_map] using hJ_bd (-p₀) s hs
    have hSf_bd : |autoStretchFwd (quarticHypFlow 1) z₀ (τ - s)| ≤ Real.exp (13 * τ) := by
      rw [autoStretchFwd_def, autoTangentMap_def, ← toEuclideanCLM_hypTangentMatrix, sigmaMax_def,
        Matrix.l2_opNorm_toEuclideanCLM, abs_of_nonneg (norm_nonneg _)]
      exact norm_hypTangentMatrix_le hz1 hts
    have ha_bd : |Real.exp s * (1 - (3 / 2) * Jm s)| ≤ M := by
      rw [abs_mul, abs_of_pos (Real.exp_pos s)]
      have hK1 : |Jm s| ≤ K :=
        hJm_bd.trans (mul_le_of_le_one_right (by positivity) (by nlinarith [norm_nonneg z₀]))
      have hm : |1 - (3 / 2) * Jm s| ≤ 1 + (3 / 2) * K :=
        (abs_sub _ _).trans (by rw [abs_one, abs_mul, abs_of_pos (by norm_num)]; linarith)
      exact mul_le_mul (Real.exp_le_exp.mpr hs.2) hm (abs_nonneg _) (Real.exp_pos _).le
    let eB := autoStretchBwd (quarticHypFlow 1) z₀ s - Real.exp s * (1 - (3 / 2) * Jm s)
    let eF := autoStretchFwd (quarticHypFlow 1) z₀ (τ - s) -
      Real.exp (τ - s) * (1 - (3 / 2) * Jp (τ - s))
    have h1 : |eB * autoStretchFwd (quarticHypFlow 1) z₀ (τ - s)| ≤ Cf * Real.exp (13 * τ) *
        ‖z₀‖ ^ 4 := by rw [abs_mul]; exact (mul_le_mul hb hSf_bd (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
    have h2 : |(Real.exp s * (1 - (3 / 2) * Jm s)) * eF| ≤ M * Cf * ‖z₀‖ ^ 4 := by
      rw [abs_mul]; exact (mul_le_mul ha_bd hf (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have h3 : |Real.exp τ * (9 / 4) * Jm s * Jp (τ - s)| ≤ Real.exp τ * (9 / 4) * K ^ 2 *
        ‖z₀‖ ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos τ),
        abs_of_pos (by norm_num : (0 : ℝ) < 9 / 4)]
      calc _ ≤ Real.exp τ * (9 / 4) * (K * ‖z₀‖ ^ 2) * (K * ‖z₀‖ ^ 2) := by gcongr
        _ = _ := by ring
    rw [show autoSplitProduct (quarticHypFlow 1) z₀ s τ -
        Real.exp τ * (1 - (3 / 2) * (Jm s + Jp (τ - s))) =
        eB * autoStretchFwd (quarticHypFlow 1) z₀ (τ - s) +
          (Real.exp s * (1 - (3 / 2) * Jm s)) * eF +
          Real.exp τ * (9 / 4) * Jm s * Jp (τ - s) from by
      dsimp [eB, eF]; rw [autoSplitProduct_def, show Real.exp τ = Real.exp s * Real.exp (τ - s)
        from by rw [← Real.exp_add]; ring_nf]; ring]
    calc _ ≤ |eB * autoStretchFwd (quarticHypFlow 1) z₀ (τ - s) +
            (Real.exp s * (1 - (3 / 2) * Jm s)) * eF| +
            |Real.exp τ * (9 / 4) * Jm s * Jp (τ - s)| := abs_add_le _ _
      _ ≤ (Cf * Real.exp (13 * τ) * ‖z₀‖ ^ 4 + M * Cf * ‖z₀‖ ^ 4) +
            Real.exp τ * (9 / 4) * K ^ 2 * ‖z₀‖ ^ 4 :=
          add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3
      _ = C_prod * ‖z₀‖ ^ 4 := by dsimp [C_prod]; ring
  have hcont_J : Continuous fun s ↦ Jm s + Jp (τ - s) :=
    (continuous_integral_quarticLinX_sq x₀ (-p₀)).add
      ((continuous_integral_quarticLinX_sq x₀ p₀).comp (continuous_const.sub continuous_id))
  have hcont_sp : Continuous fun s ↦ autoSplitProduct (quarticHypFlow 1) z₀ s τ := by
    simp_rw [autoSplitProduct_def]
    exact (continuous_autoStretchBwd hz1).mul
      ((continuous_autoStretchFwd hz1).comp (continuous_const.sub continuous_id))
  have hcont_lin : Continuous fun s ↦ Real.exp τ * (1 - (3 / 2) * (Jm s + Jp (τ - s))) :=
    continuous_const.mul (continuous_const.sub (continuous_const.mul hcont_J))
  have hn_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
    (C := C_prod * ‖z₀‖ ^ 4) fun s hs ↦ by
      rw [Set.uIoc_of_le hτ.le] at hs; rw [Real.norm_eq_abs]; exact h_integrand s ⟨hs.1.le, hs.2⟩
  rw [sub_zero, abs_of_nonneg hτ.le, Real.norm_eq_abs,
    intervalIntegral.integral_sub (hcont_sp.intervalIntegrable 0 τ)
      (hcont_lin.intervalIntegrable 0 τ), integral_split_linX_sq x₀ p₀ τ hτ.ne'] at hn_int
  rw [show autoLagrangianBetweenness (quarticHypFlow 1) z₀ τ / Real.exp τ -
      (1 - quarticCx τ * x₀ ^ 2 - quarticCp τ * p₀ ^ 2) =
      (τ⁻¹ / Real.exp τ) * ((∫ s in (0 : ℝ)..τ, autoSplitProduct (quarticHypFlow 1) z₀ s τ) -
        Real.exp τ * (τ * (1 - quarticCx τ * x₀ ^ 2 - quarticCp τ * p₀ ^ 2))) from by
    rw [autoLagrangianBetweenness_def]; field_simp [hτ.ne', (Real.exp_pos τ).ne'],
    abs_mul, abs_of_pos (by positivity : 0 < τ⁻¹ / Real.exp τ)]
  calc (τ⁻¹ / Real.exp τ) * |(∫ s in (0 : ℝ)..τ, autoSplitProduct (quarticHypFlow 1) z₀ s τ) -
          Real.exp τ * (τ * (1 - quarticCx τ * x₀ ^ 2 - quarticCp τ * p₀ ^ 2))|
      ≤ (τ⁻¹ / Real.exp τ) * (C_prod * ‖z₀‖ ^ 4 * τ) := by gcongr
    _ = (C_prod / Real.exp τ) * ‖z₀‖ ^ 4 := by field_simp [hτ.ne']
    _ ≤ (C_prod / Real.exp τ + 1) * ‖z₀‖ ^ 4 := by nlinarith [pow_nonneg (norm_nonneg z₀) 4]

/-- Quadratic asymptotic expansion of Lagrangian betweenness (Eq. 420). -/
theorem autoLagrangianBetweenness_quartic_expansion {τ : ℝ} (hτ : 0 < τ) :
    (fun z₀ : HypPhase ↦
      autoLagrangianBetweenness (quarticHypFlow 1) z₀ τ / Real.exp τ -
        (1 - quarticCx τ * z₀.ofLp 0 ^ 2 - quarticCp τ * z₀.ofLp 1 ^ 2))
      =O[𝓝 0] (fun z₀ ↦ ‖z₀‖ ^ 4) := by
  obtain ⟨C, _, r₀, hr₀, _, hbd⟩ := abs_autoLagrangianBetweenness_div_exp_sub_quad_le hτ
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : HypPhase) hr₀] with z₀ hz₀
  rw [Metric.mem_closedBall, dist_zero_right] at hz₀
  simpa [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg z₀) 4)] using hbd z₀ hz₀

/-- Linear unstable eigenbasis coordinate `U = (x + p) / √2` (line 469). -/
noncomputable def quarticUnstableCoord (x p : ℝ) : ℝ := (x + p) / Real.sqrt 2

theorem quarticUnstableCoord_def (x p : ℝ) :
    quarticUnstableCoord x p = (x + p) / Real.sqrt 2 := by rw [quarticUnstableCoord]

/-- Linear stable eigenbasis coordinate `S = (x - p) / √2` (line 469). -/
noncomputable def quarticStableCoord (x p : ℝ) : ℝ := (x - p) / Real.sqrt 2

theorem quarticStableCoord_def (x p : ℝ) :
    quarticStableCoord x p = (x - p) / Real.sqrt 2 := by rw [quarticStableCoord]

/-- Coefficient difference `c_x(τ) - c_p(τ) = 3τ / 2` governing the `U S` cross term. -/
theorem quarticCx_sub_quarticCp (τ : ℝ) : quarticCx τ - quarticCp τ = 3 * τ / 2 := by
  rw [quarticCx_def, quarticCp_def]; ring

/-- Exact quadratic-form transformation into `(U, S)` coordinates producing the `U S` cross term
(line 469). -/
theorem quarticQuadForm_eq_unstable_stable (τ x p : ℝ) :
    quarticCx τ * x ^ 2 + quarticCp τ * p ^ 2 =
      ((quarticCx τ + quarticCp τ) / 2) *
          (quarticUnstableCoord x p ^ 2 + quarticStableCoord x p ^ 2) +
        (quarticCx τ - quarticCp τ) * quarticUnstableCoord x p * quarticStableCoord x p := by
  rw [quarticUnstableCoord_def, quarticStableCoord_def]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; rw [h2]; ring

/-- Quadratic expansion of Lagrangian betweenness in `(U, S)` eigenbasis coordinates. -/
theorem autoLagrangianBetweenness_quartic_expansion_US {τ : ℝ} (hτ : 0 < τ) :
    (fun z₀ : HypPhase ↦
      autoLagrangianBetweenness (quarticHypFlow 1) z₀ τ / Real.exp τ -
        (1 - ((quarticCx τ + quarticCp τ) / 2) *
          (quarticUnstableCoord (z₀.ofLp 0) (z₀.ofLp 1) ^ 2 +
            quarticStableCoord (z₀.ofLp 0) (z₀.ofLp 1) ^ 2) -
          (3 * τ / 2) * quarticUnstableCoord (z₀.ofLp 0) (z₀.ofLp 1) *
            quarticStableCoord (z₀.ofLp 0) (z₀.ofLp 1)))
      =O[𝓝 0] (fun z₀ ↦ ‖z₀‖ ^ 4) := by
  refine (autoLagrangianBetweenness_quartic_expansion hτ).congr' ?_ EventuallyEq.rfl
  refine Eventually.of_forall fun z₀ ↦ ?_
  have hq := quarticQuadForm_eq_unstable_stable τ (z₀.ofLp 0) (z₀.ofLp 1)
  rw [quarticCx_sub_quarticCp] at hq; linarith

/-- Full 2-DOF quadratic asymptotic expansion on the energy section `y = 0, p_y > 0`
for any `E > 0` (in particular `E = 1 / 2`, Sec. 4.1 Eqs. 359, 365, 386, 420). -/
theorem autoLagrangianBetweenness_quarticFull_expansion {E τ : ℝ} (hE : 0 < E)
    (hτ : 0 < τ) :
    (fun z₀ : HypPhase ↦
      autoLagrangianBetweenness (quarticFullFlow E) (quarticSectionLift E z₀) τ / Real.exp τ -
        (1 - quarticCx τ * z₀.ofLp 0 ^ 2 - quarticCp τ * z₀.ofLp 1 ^ 2))
      =O[𝓝 0] (fun z₀ ↦ ‖z₀‖ ^ 4) := by
  refine (autoLagrangianBetweenness_quartic_expansion hτ).congr' ?_ EventuallyEq.rfl
  have hU : {z₀ : HypPhase | quarticHypHam z₀ < E ∧
      quarticHypHam z₀ < 1 + 1 / 2} ∈ 𝓝 (0 : HypPhase) :=
    ((isOpen_lt (contDiff_quarticHypHam 0).continuous continuous_const).inter
      (isOpen_lt (contDiff_quarticHypHam 0).continuous continuous_const)).mem_nhds
      ⟨by simpa using hE, by simp; norm_num⟩
  filter_upwards [hU] with z₀ ⟨h₁, h₂⟩
  rw [autoLagrangianBetweenness_quarticFull_eq_hyp, quarticSectionLift_def,
    quarticHypProj_quarticPairCLE,
    autoLagrangianBetweenness_quarticHyp_eq_of_lt (h₁.trans (lt_add_of_pos_right E (by norm_num)))
      h₂]

end Papers.arxiv_2609_14378
