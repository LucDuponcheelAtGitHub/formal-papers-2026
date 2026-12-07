module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_10288.OracleUnbiasedness

import PaperLib.Probability.FiltrationEnlargement.Basic
import Mathlib.Tactic.Positivity

/-!
# Conditional Second-Moment Bounds for BROS Gradient and Jacobian Oracles (Lemma 4(ii))

This module formalizes the conditional second-moment bounds in Lemma 4(ii) for the lower- and
upper-level stochastic oracles of
`BrosExecution` from *BROS: Bias-Corrected Randomized Subspaces for Memory-Efficient Single-Loop
Bilevel Optimization* (`arXiv:2605.10288v2`):

* general lifted-direction second-moment contraction `condVar_projLift_le`,
* conditional variance bound for $\widehat{\boldsymbol V}^{k+1}$ (`condVar_VHat_given_F`), and
* conditional variance bound for $\widehat W^{k+1}$ using oracle conditional orthogonality
  (`condVar_WHat_given_F`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Matrix Matrix.Norms.Frobenius
  RealInnerProductSpace Papers.arxiv_2605_10288

namespace Papers.arxiv_2605_10288

/-! ### 1. Continuity and Elementary Growth Helpers -/

section MomentHelpers

private lemma continuous_of_prod_l2_lip_sec {A B C : Type*} [SeminormedAddCommGroup A]
    [SeminormedAddCommGroup B] [SeminormedAddCommGroup C] {f : A → B → C} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ a₁ a₂ b₁ b₂, ‖f a₁ b₁ - f a₂ b₂‖ ≤ L * Real.sqrt (‖a₁ - a₂‖ ^ 2 + ‖b₁ - b₂‖ ^ 2)) :
    Continuous (fun p : A × B ↦ f p.1 p.2) := by
  rw [Metric.continuous_iff]; intro ⟨a, b⟩ ε hε
  refine ⟨ε / (L * Real.sqrt 2), by positivity, fun ⟨a', b'⟩ hp ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hp
  rw [dist_eq_norm]
  have hsq : ‖a' - a‖ ^ 2 + ‖b' - b‖ ^ 2 < 2 * (ε / (L * Real.sqrt 2)) ^ 2 := by
    have ha2 : ‖a' - a‖ ^ 2 < (ε / (L * Real.sqrt 2)) ^ 2 :=
      pow_lt_pow_left₀ hp.1 (norm_nonneg _) two_ne_zero
    have hb2 : ‖b' - b‖ ^ 2 < (ε / (L * Real.sqrt 2)) ^ 2 :=
      pow_lt_pow_left₀ hp.2 (norm_nonneg _) two_ne_zero
    linarith
  have h2eq : 2 * (ε / (L * Real.sqrt 2)) ^ 2 = (ε / L) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; field_simp [hL.ne']
  have hrt : Real.sqrt (‖a' - a‖ ^ 2 + ‖b' - b‖ ^ 2) < ε / L := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / L), ← h2eq]
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  exact (hlip a' a b' b).trans_lt
    ((mul_lt_mul_of_pos_left hrt hL).trans_eq (mul_div_cancel₀ ε hL.ne'))

private lemma continuous_projLift_pair_sec {L : ℕ} {m r n : Fin L → ℕ} :
    Continuous fun q : LayerProjector m r × MatrixBlockSpace r n ↦ projLift q.1 q.2 :=
  (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun ℓ ↦ ((continuous_apply ℓ).comp continuous_fst).matrix_mul
      ((PiLp.continuous_apply 2 _ ℓ).comp continuous_snd)

private lemma continuous_projCompress_pair_sec {L : ℕ} {m r n : Fin L → ℕ} :
    Continuous fun q : LayerProjector m r × MatrixBlockSpace m n ↦ projCompress q.1 q.2 :=
  (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun ℓ ↦ ((continuous_apply ℓ).comp continuous_fst).matrix_transpose.matrix_mul
      ((PiLp.continuous_apply 2 _ ℓ).comp continuous_snd)

private lemma continuous_projLiftedOp_pair_sec {L : ℕ} {m r n : Fin L → ℕ} :
    Continuous fun q : LayerProjector m r × MatrixBlockSpace m n ↦ projLiftedOp q.1 q.2 :=
  (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun ℓ ↦
      ((((continuous_apply ℓ).comp continuous_fst).matrix_mul
        ((continuous_apply ℓ).comp continuous_fst).matrix_transpose)).matrix_mul
        ((PiLp.continuous_apply 2 _ ℓ).comp continuous_snd)

private lemma continuous_gradFX_joint_sec {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (M : BilevelSmoothModel X Y) : Continuous (fun p : X × Y ↦ M.gradFX p.1 p.2) :=
  continuous_of_prod_l2_lip_sec M.L_f1_pos M.norm_gradFX_sub_le

private lemma norm_le_of_prod_l2_lip_sec {A B C : Type*} [SeminormedAddCommGroup A]
    [SeminormedAddCommGroup B] [SeminormedAddCommGroup C] {f : A → B → C} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ a₁ a₂ b₁ b₂, ‖f a₁ b₁ - f a₂ b₂‖ ≤ L * Real.sqrt (‖a₁ - a₂‖ ^ 2 + ‖b₁ - b₂‖ ^ 2))
    (a : A) (b : B) : ‖f a b‖ ≤ ‖f 0 0‖ + L * (‖a‖ + ‖b‖) := by
  have h := hlip a 0 b 0; rw [sub_zero, sub_zero] at h
  have hrt : Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ ‖a‖ + ‖b‖ :=
    (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg a, norm_nonneg b] :
        ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2)).trans_eq
      (Real.sqrt_sq (add_nonneg (norm_nonneg a) (norm_nonneg b)))
  have hmul := mul_le_mul_of_nonneg_left hrt hL
  linarith [norm_le_insert' (f a b) (f 0 0)]

end MomentHelpers

namespace BrosExecution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] [FiniteDimensional ℝ X]
  {L : ℕ} [NeZero L] {m r n : Fin L → ℕ} {hr2 : ∀ ℓ, 2 ≤ r ℓ} {hr : ∀ ℓ, r ℓ ≤ m ℓ}
  {M : BilevelSmoothModel X (MatrixBlockSpace m n)} (E : BrosExecution P ℱ hr2 hr M)

/-! ### 2. Lifted Gradient Contraction and `VHat` Variance -/

/-- General lifted-direction conditional second-moment bound: if $G$ is $\mathcal F_k$-measurable
in $L^2(P)$ and $\tilde U \in L^2(P)$ satisfies $\mathbb E[\tilde U \mid \mathcal F_k^+] =
\boldsymbol P^{k\top} G$ with conditional variance at most $\sigma^2$, then
$\mathbb E[\|\boldsymbol P^k \tilde U - G\|^2 \mid \mathcal F_k] \le
\omega_P \sigma^2 + (\omega_P - 1) \|G\|^2$ a.s. -/
theorem condVar_projLift_le (k : ℕ) {U_tilde : Ω → MatrixBlockSpace r n}
    {G : Ω → MatrixBlockSpace m n} {σ : ℝ} (_hσ : 0 ≤ σ)
    (hU_meas : StronglyMeasurable U_tilde) (hU_L2 : MemLp U_tilde 2 P)
    (hG_meas : StronglyMeasurable[ℱ k] G) (hG_L2 : MemLp G 2 P)
    (hmean : P[U_tilde | E.ℱPlus k] =ᵐ[P] fun ω ↦ projCompress (E.P_proj k ω) (G ω))
    (hvar : P[fun ω ↦ ‖U_tilde ω - projCompress (E.P_proj k ω) (G ω)‖ ^ 2 | E.ℱPlus k] ≤ᵐ[P]
      fun _ ↦ σ ^ 2) :
    P[fun ω ↦ ‖projLift (E.P_proj k ω) (U_tilde ω) - G ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ maxProjRatio m r * σ ^ 2 + (maxProjRatio m r - 1) * ‖G ω‖ ^ 2 := by
  have hω_pos := projRatio_pos m r
  have hP_sm : StronglyMeasurable[E.ℱPlus k] (E.P_proj k) := E.stronglyMeasurable_P_proj_FPlus k
  have hG_sm : StronglyMeasurable[E.ℱPlus k] G := hG_meas.mono (E.ℱ_le_ℱPlus k)
  let compG : Ω → MatrixBlockSpace r n := fun ω ↦ projCompress (E.P_proj k ω) (G ω)
  let opG : Ω → MatrixBlockSpace m n := fun ω ↦ projLiftedOp (E.P_proj k ω) (G ω)
  let D_proj : Ω → MatrixBlockSpace m n := fun ω ↦ opG ω - G ω
  let D_tilde : Ω → MatrixBlockSpace r n := fun ω ↦ U_tilde ω - compG ω
  let D_lift : Ω → MatrixBlockSpace m n := fun ω ↦ projLift (E.P_proj k ω) (D_tilde ω)
  have hcomp_meas : StronglyMeasurable[E.ℱPlus k] compG :=
    continuous_projCompress_pair_sec.comp_stronglyMeasurable (hP_sm.prodMk hG_sm)
  have hcomp_L2 : MemLp compG 2 P := by
    refine (hG_L2.norm.const_mul (Real.sqrt (projRatio m r))).mono'
      (hcomp_meas.mono (E.ℱPlus_le k)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <|
      (norm_sq_projCompress_scaledHaarProj_le hr (E.O_proj k ω) (G ω)).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hω_pos.le])
  have hop_meas : StronglyMeasurable[E.ℱPlus k] opG := by
    rw [show opG = fun ω ↦ projLift (E.P_proj k ω) (compG ω) from
      funext fun ω ↦ (projLift_projCompress (E.P_proj k ω) (G ω)).symm]
    exact continuous_projLift_pair_sec.comp_stronglyMeasurable (hP_sm.prodMk hcomp_meas)
  have hop_L2 : MemLp opG 2 P := by
    refine (hG_L2.norm.const_mul (projRatio m r)).mono'
      (hop_meas.mono (E.ℱPlus_le k)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have h1 : ‖opG ω‖ ^ 2 ≤ projRatio m r * ‖compG ω‖ ^ 2 := by
      change ‖projLiftedOp (E.P_proj k ω) (G ω)‖ ^ 2 ≤ _
      rw [← projLift_projCompress]
      exact norm_sq_projLift_scaledHaarProj_le hr (E.O_proj k ω) (compG ω)
    have h2 := norm_sq_projCompress_scaledHaarProj_le hr (E.O_proj k ω) (G ω)
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    calc ‖opG ω‖ ^ 2 ≤ projRatio m r * (projRatio m r * ‖G ω‖ ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hω_pos.le)
      _ = (projRatio m r * ‖G ω‖) ^ 2 := by ring
  have hDp_meas : StronglyMeasurable[E.ℱPlus k] D_proj := hop_meas.sub hG_sm
  have hDp_L2 : MemLp D_proj 2 P := hop_L2.sub hG_L2
  have hDt_L2 : MemLp D_tilde 2 P := hU_L2.sub hcomp_L2
  have hDt_zero : P[D_tilde | E.ℱPlus k] =ᵐ[P] 0 := by
    have hsub := condExp_sub (hU_L2.integrable one_le_two) (hcomp_L2.integrable one_le_two)
      (E.ℱPlus k)
    have hc := condExp_of_stronglyMeasurable (E.ℱPlus_le k) hcomp_meas
      (hcomp_L2.integrable one_le_two)
    filter_upwards [hsub, hmean] with ω hs hm
    change P[U_tilde - compG | E.ℱPlus k] ω = 0
    rw [hs, Pi.sub_apply, hc, hm, sub_self]
  have hL_meas : ∀ w : MatrixBlockSpace r n,
      StronglyMeasurable[E.ℱPlus k] (fun ω ↦ projLift (E.P_proj k ω) w) := fun w ↦
    continuous_projLift_pair_sec.comp_stronglyMeasurable (hP_sm.prodMk stronglyMeasurable_const)
  have hL_L2 : ∀ w : MatrixBlockSpace r n,
      MemLp (fun ω ↦ projLift (E.P_proj k ω) w) 2 P := fun w ↦
    (memLp_const (Real.sqrt (projRatio m r) * ‖w‖)).mono'
      ((hL_meas w).mono (E.ℱPlus_le k)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <|
        (norm_sq_projLift_scaledHaarProj_le hr (E.O_proj k ω) w).trans_eq
          (by rw [mul_pow, Real.sq_sqrt hω_pos.le]))
  have hDl_meas : StronglyMeasurable D_lift :=
    continuous_projLift_pair_sec.comp_stronglyMeasurable
      ((hP_sm.mono (E.ℱPlus_le k)).prodMk (hU_meas.sub (hcomp_meas.mono (E.ℱPlus_le k))))
  have hDl_L2 : MemLp D_lift 2 P := by
    refine (hDt_L2.norm.const_mul (Real.sqrt (projRatio m r))).mono' hDl_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <|
      (norm_sq_projLift_scaledHaarProj_le hr (E.O_proj k ω) (D_tilde ω)).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hω_pos.le])
  have hDl_zero : P[D_lift | E.ℱPlus k] =ᵐ[P] 0 :=
    (condExp_clm_apply_memLp_eq_zero (E.ℱPlus_le k) hL_meas hL_L2 hDt_L2 hDt_zero).2
  have hsplit : (fun ω ↦ projLift (E.P_proj k ω) (U_tilde ω) - G ω) =ᵐ[P] D_proj + D_lift :=
    Eventually.of_forall fun ω ↦ by
      simp only [Pi.add_apply, D_proj, D_lift, D_tilde, opG, compG, map_sub, projLift_projCompress]
      abel
  have hpyth := condExp_norm_add_sq_ae_eq_of_condExp_zero_sub (E.ℱPlus_le k) hDp_meas hDp_L2 hDl_L2
    hDl_zero hsplit
  have hDl_var : P[fun ω ↦ ‖D_lift ω‖ ^ 2 | E.ℱPlus k] ≤ᵐ[P] fun _ ↦ projRatio m r * σ ^ 2 := by
    have hmono := condExp_mono (m := E.ℱPlus k) (hDl_L2.integrable_norm_pow (by norm_num))
      ((hDt_L2.integrable_norm_pow (by norm_num)).const_mul (projRatio m r))
      (Eventually.of_forall fun ω ↦
        norm_sq_projLift_scaledHaarProj_le hr (E.O_proj k ω) (D_tilde ω))
    have hsmul := condExp_smul (m₀ := mΩ) (μ := P) (projRatio m r)
      (fun ω ↦ ‖D_tilde ω‖ ^ 2) (E.ℱPlus k)
    filter_upwards [hmono, hvar, hsmul] with ω hm hv hs
    change P[fun ω' ↦ ‖D_lift ω'‖ ^ 2 | E.ℱPlus k] ω ≤ P[projRatio m r •
      fun ω' ↦ ‖D_tilde ω'‖ ^ 2 | E.ℱPlus k] ω at hm
    rw [hs, Pi.smul_apply, smul_eq_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hv hω_pos.le)
  have hFPlus_le : P[fun ω ↦ ‖projLift (E.P_proj k ω) (U_tilde ω) - G ω‖ ^ 2 | E.ℱPlus k] ≤ᵐ[P]
      fun ω ↦ ‖D_proj ω‖ ^ 2 + projRatio m r * σ ^ 2 := by
    filter_upwards [hpyth, hDl_var] with ω hp hv
    rw [hp, Pi.add_apply]; exact add_le_add le_rfl hv
  have hdown := condExp_mono (m := ℱ k) (integrable_condExp (m := E.ℱPlus k))
    ((hDp_L2.integrable_norm_pow (by norm_num)).add (integrable_const _)) hFPlus_le
  have htw := condExp_condExp_of_le (E.ℱ_le_ℱPlus k) (E.ℱPlus_le k) (μ := P)
    (f := fun ω ↦ ‖projLift (E.P_proj k ω) (U_tilde ω) - G ω‖ ^ 2)
  have hadd := condExp_add (hDp_L2.integrable_norm_pow (by norm_num))
    (integrable_const (projRatio m r * σ ^ 2)) (ℱ k)
  have hconst : P[fun _ : Ω ↦ projRatio m r * σ ^ 2 | ℱ k] =
      fun _ ↦ projRatio m r * σ ^ 2 := condExp_const (ℱ.le k) _
  have hφ_cont : Continuous fun q : MatrixBlockSpace m n ×
      (∀ ℓ : Fin L, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ) ↦
      ‖projLiftedOp (scaledHaarLayerProj hr q.2) q.1 - q.1‖ ^ 2 :=
    ((continuous_projLiftedOp_pair_sec.comp
      (((continuous_scaledHaarLayerProj hr).comp continuous_snd).prodMk continuous_fst)).sub
      continuous_fst).norm.pow 2
  have hind := condExp_comp_indep_eq_integral (ℱ.le k) hG_meas (E.O_meas k) (E.O_indep k)
    (E.O_law k) hφ_cont (hDp_L2.integrable_norm_pow (by norm_num))
  filter_upwards [hdown, htw, hadd, hind] with ω hd ht ha hi
  have hint_b := integral_haarLayerMeasure_norm_projLiftedOp_sub_sq_le (hr0 hr2) hr (G ω)
  rw [← E.maxProjRatio_eq_projRatio] at hint_b
  change P[fun ω' ↦ ‖projLift (E.P_proj k ω') (U_tilde ω') - G ω'‖ ^ 2 | ℱ k] ω ≤ _
  rw [← ht]
  have hd' : P[P[fun ω' ↦ ‖projLift (E.P_proj k ω') (U_tilde ω') - G ω'‖ ^ 2 | E.ℱPlus k] |
      ℱ k] ω ≤
      P[(fun ω' ↦ ‖D_proj ω'‖ ^ 2) + fun _ ↦ projRatio m r * σ ^ 2 | ℱ k] ω := hd
  rw [ha, Pi.add_apply, hconst] at hd'
  have hi' : P[fun ω' ↦ ‖D_proj ω'‖ ^ 2 | ℱ k] ω =
      ∫ O, ‖projLiftedOp (scaledHaarLayerProj hr O) (G ω) - G ω‖ ^ 2 ∂haarLayerMeasure m := hi
  rw [hi', ← E.maxProjRatio_eq_projRatio] at hd'
  linarith only [hd', hint_b]

/-- Lemma 4(ii):
$\mathbb E[\|\widehat{\boldsymbol V}^{k+1} - \nabla_{\boldsymbol Y} g(x^k, \boldsymbol Y^k)\|^2
\mid \mathcal F_k] \le \sigma_Y^2 + \Lambda_Y \|\boldsymbol Y^k - Y^*(x^k)\|^2$. -/
theorem condVar_VHat_given_F (k : ℕ) :
    P[fun ω ↦ ‖E.VHat k ω - M.gradGY (E.x k ω) (E.ySeq k ω)‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ sigmaYSq (maxProjRatio m r) E.σ_g1 +
        M.lambdaY (maxProjRatio m r) * ‖E.ySeq k ω - M.YStar (E.x k ω)‖ ^ 2 := by
  have hF : E.ℱPlus k = brosFPlus ℱ E.O_proj k := rfl
  have hmean : P[E.VTilde k | E.ℱPlus k] =ᵐ[P]
      fun ω ↦ projCompress (E.P_proj k ω) (M.gradGY (E.x k ω) (E.ySeq k ω)) := by
    have h0 := E.VTilde_mean k; rw [← hF] at h0
    filter_upwards [h0] with ω hω
    simpa only [P_proj_def, M.gradY_projectedObj_g_zero] using hω
  have hvar : P[fun ω ↦ ‖E.VTilde k ω -
        projCompress (E.P_proj k ω) (M.gradGY (E.x k ω) (E.ySeq k ω))‖ ^ 2 | E.ℱPlus k] ≤ᵐ[P]
      fun _ ↦ E.σ_g1 ^ 2 := by
    have h0 := E.VTilde_var k; rw [← hF] at h0
    filter_upwards [h0] with ω hω
    simpa only [P_proj_def, M.gradY_projectedObj_g_zero] using hω
  have hbase := E.condVar_projLift_le k E.hσ_g1 (E.VTilde_meas k) (E.VTilde_memLp k)
    (M.stronglyMeasurable_gradGY (E.x_meas k) (E.ySeq_meas k))
    (M.memLp_gradGY (E.x_memLp k) (E.ySeq_memLp k)) hmean hvar
  have hω_sub : 0 ≤ maxProjRatio m r - 1 := sub_nonneg.mpr E.one_le_maxProjRatio
  filter_upwards [hbase] with ω hω
  have hG_sq : ‖M.gradGY (E.x k ω) (E.ySeq k ω)‖ ^ 2 ≤
      M.L_g1 ^ 2 * ‖E.ySeq k ω - M.YStar (E.x k ω)‖ ^ 2 := by
    have h1 := M.norm_gradGY_sub_le_right (E.x k ω) (E.ySeq k ω) (M.YStar (E.x k ω))
    rw [M.gradGY_YStar, sub_zero] at h1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith only [hsq, show (M.L_g1 * ‖E.ySeq k ω - M.YStar (E.x k ω)‖) ^ 2 =
      M.L_g1 ^ 2 * ‖E.ySeq k ω - M.YStar (E.x k ω)‖ ^ 2 by ring]
  have h2 := mul_le_mul_of_nonneg_left hG_sq hω_sub
  have hVHat : (fun ω' ↦ ‖E.VHat k ω' - M.gradGY (E.x k ω') (E.ySeq k ω')‖ ^ 2) =
      fun ω' ↦ ‖projLift (E.P_proj k ω') (E.VTilde k ω') -
        M.gradGY (E.x k ω') (E.ySeq k ω')‖ ^ 2 := rfl
  rw [hVHat, sigmaYSq_def, BilevelSmoothModel.lambdaY_def]
  linarith only [hω, h2]

/-! ### 3. Conditional Second Moment of $\widehat W^{k+1}$ -/

/-- Lemma 4(ii):
$\mathbb E[\|\widehat W^{k+1} - D_x(x^k, \boldsymbol Y^k, \boldsymbol Z^k)\|^2 \mid \mathcal F_k]
\le \tilde\sigma_{f,1}^2 + (\tilde\sigma_{g,2}^2 + \Lambda_Y) \|\boldsymbol Z^k\|^2$. -/
theorem condVar_WHat_given_F (k : ℕ) :
    P[fun ω ↦ ‖E.WHat k ω - M.fullSpaceDirX (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ E.σ_f1 ^ 2 + (E.σ_g2 ^ 2 + M.lambdaY (maxProjRatio m r)) * ‖E.zSeq k ω‖ ^ 2 := by
  have hF : E.ℱPlus k = brosFPlus ℱ E.O_proj k := rfl
  have hω_pos := projRatio_pos m r
  have hP_sm : StronglyMeasurable[E.ℱPlus k] (E.P_proj k) := E.stronglyMeasurable_P_proj_FPlus k
  let W : Ω → MatrixBlockSpace r n := fun ω ↦ projCompress (E.P_proj k ω) (E.zSeq k ω)
  have hW_meas : StronglyMeasurable[E.ℱPlus k] W :=
    continuous_projCompress_pair_sec.comp_stronglyMeasurable
      (hP_sm.prodMk ((E.zSeq_meas k).mono (E.ℱ_le_ℱPlus k)))
  have hW_L2 : MemLp W 2 P := by
    refine ((E.zSeq_memLp k).norm.const_mul (Real.sqrt (projRatio m r))).mono'
      (hW_meas.mono (E.ℱPlus_le k)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <|
      (norm_sq_projCompress_scaledHaarProj_le hr (E.O_proj k ω) (E.zSeq k ω)).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hω_pos.le])
  have hgradFX_F : StronglyMeasurable[ℱ k] (fun ω ↦ M.gradFX (E.x k ω) (E.ySeq k ω)) :=
    (continuous_gradFX_joint_sec M).comp_stronglyMeasurable ((E.x_meas k).prodMk (E.ySeq_meas k))
  have hgradFX_L2 : MemLp (fun ω ↦ M.gradFX (E.x k ω) (E.ySeq k ω)) 2 P :=
    ((memLp_const ‖M.gradFX 0 0‖).add
      (((E.x_memLp k).norm.add (E.ySeq_memLp k).norm).const_mul M.L_f1)).mono'
      ((hgradFX_F.mono (ℱ.le k))).aestronglyMeasurable (Eventually.of_forall fun ω ↦
        norm_le_of_prod_l2_lip_sec M.L_f1_pos.le M.norm_gradFX_sub_le (E.x k ω) (E.ySeq k ω))
  let A : Ω → X := fun ω ↦ E.UTildeX k ω - M.gradFX (E.x k ω) (E.ySeq k ω)
  let B : Ω → X := fun ω ↦ -E.JNoise k ω (W ω)
  let opZ : Ω → MatrixBlockSpace m n := fun ω ↦ projLiftedOp (E.P_proj k ω) (E.zSeq k ω)
  let C : Ω → X := fun ω ↦ M.jacGXY (E.x k ω) (E.ySeq k ω) (E.zSeq k ω - opZ ω)
  have hA_L2 : MemLp A 2 P := (E.UTildeX_memLp k).sub hgradFX_L2
  have hA_zero : P[A | E.ℱPlus k] =ᵐ[P] 0 := by
    have hmean : P[E.UTildeX k | E.ℱPlus k] =ᵐ[P]
        fun ω ↦ M.gradFX (E.x k ω) (E.ySeq k ω) := by
      have h0 := E.UTildeX_mean k; rw [← hF] at h0
      filter_upwards [h0] with ω hω
      simpa only [P_proj_def, M.gradX_projectedObj_f_zero] using hω
    have hsub := condExp_sub ((E.UTildeX_memLp k).integrable one_le_two)
      (hgradFX_L2.integrable one_le_two) (E.ℱPlus k)
    have hc := condExp_of_stronglyMeasurable (E.ℱPlus_le k)
      (hgradFX_F.mono (E.ℱ_le_ℱPlus k)) (hgradFX_L2.integrable one_le_two)
    filter_upwards [hsub, hmean] with ω hs hm
    change P[E.UTildeX k - fun ω' ↦ M.gradFX (E.x k ω') (E.ySeq k ω') | E.ℱPlus k] ω = 0
    rw [hs, Pi.sub_apply, hc, hm, sub_self]
  have hA_var : P[fun ω ↦ ‖A ω‖ ^ 2 | E.ℱPlus k] ≤ᵐ[P] fun _ ↦ E.σ_f1 ^ 2 := by
    have h0 := E.UTildeX_var k; rw [← hF] at h0
    filter_upwards [h0] with ω hω
    simpa only [A, P_proj_def, M.gradX_projectedObj_f_zero] using hω
  have hJW_L2 : MemLp (fun ω ↦ E.JNoise k ω (W ω)) 2 P :=
    clm_apply_memLp_two (E.ℱPlus_le k) (sq_nonneg _) (E.JNoise_meas k) (E.JNoise_memLp k)
      (E.JNoise_condVar_FPlus k) hW_meas hW_L2
  have hB_L2 : MemLp B 2 P := hJW_L2.neg
  have hB_zero : P[B | E.ℱPlus k] =ᵐ[P] 0 := by
    have hz := clm_condExp_apply_eq_zero (E.ℱPlus_le k) (sq_nonneg _) (E.JNoise_meas k)
      (E.JNoise_memLp k) (E.JNoise_condExp_FPlus k) (E.JNoise_condVar_FPlus k)
      hW_meas.neg hW_L2.neg
    have hcon : B = fun ω ↦ E.JNoise k ω (-W ω) := funext fun ω ↦ by
      simp only [B, ContinuousLinearMap.map_neg]
    exact hcon ▸ hz
  have hB_var : P[fun ω ↦ ‖B ω‖ ^ 2 | E.ℱPlus k] ≤ᵐ[P] fun ω ↦ E.σ_g2 ^ 2 * ‖W ω‖ ^ 2 := by
    have hv := clm_condVar_apply_le (E.ℱPlus_le k) (sq_nonneg _) (E.JNoise_meas k)
      (E.JNoise_memLp k) (E.JNoise_condVar_FPlus k) hW_meas hW_L2
    have hcon : (fun ω ↦ ‖E.JNoise k ω (W ω)‖ ^ 2) = fun ω ↦ ‖B ω‖ ^ 2 :=
      funext fun ω ↦ by simp only [B, norm_neg]
    exact hcon ▸ hv
  have hop_meas : StronglyMeasurable[E.ℱPlus k] opZ := by
    rw [show opZ = fun ω ↦ projLift (E.P_proj k ω) (W ω) from
      funext fun ω ↦ (projLift_projCompress (E.P_proj k ω) (E.zSeq k ω)).symm]
    exact continuous_projLift_pair_sec.comp_stronglyMeasurable (hP_sm.prodMk hW_meas)
  have hop_L2 : MemLp opZ 2 P := by
    refine ((E.zSeq_memLp k).norm.const_mul (projRatio m r)).mono'
      (hop_meas.mono (E.ℱPlus_le k)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have h1 : ‖opZ ω‖ ^ 2 ≤ projRatio m r * ‖W ω‖ ^ 2 := by
      change ‖projLiftedOp (E.P_proj k ω) (E.zSeq k ω)‖ ^ 2 ≤ _
      rw [← projLift_projCompress]
      exact norm_sq_projLift_scaledHaarProj_le hr (E.O_proj k ω) (W ω)
    have h2 := norm_sq_projCompress_scaledHaarProj_le hr (E.O_proj k ω) (E.zSeq k ω)
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    calc ‖opZ ω‖ ^ 2 ≤ projRatio m r * (projRatio m r * ‖E.zSeq k ω‖ ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 hω_pos.le)
      _ = (projRatio m r * ‖E.zSeq k ω‖) ^ 2 := by ring
  have hC_meas : StronglyMeasurable[E.ℱPlus k] C := by
    have hJ : Continuous fun p : X × MatrixBlockSpace m n ↦ M.jacGXY p.1 p.2 :=
      continuous_of_prod_l2_lip_sec M.L_g2_pos M.lipschitz_jacGXY
    have hJ_sm : StronglyMeasurable[E.ℱPlus k] (fun ω ↦ M.jacGXY (E.x k ω) (E.ySeq k ω)) :=
      hJ.comp_stronglyMeasurable
        (((E.x_meas k).mono (E.ℱ_le_ℱPlus k)).prodMk ((E.ySeq_meas k).mono (E.ℱ_le_ℱPlus k)))
    exact isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
      (hJ_sm.prodMk (((E.zSeq_meas k).mono (E.ℱ_le_ℱPlus k)).sub hop_meas))
  have hC_L2 : MemLp C 2 P := by
    refine (((E.zSeq_memLp k).sub hop_L2).norm.const_mul M.L_g1).mono'
      (hC_meas.mono (E.ℱPlus_le k)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (M.norm_jacGXY_le _ _) (norm_nonneg _))
  have hAB_orth : P[fun ω ↦ ⟪A ω, B ω⟫ | E.ℱPlus k] =ᵐ[P] 0 := by
    let _ : MeasurableSpace X := borel X
    have : BorelSpace X := ⟨rfl⟩
    have hA_sup : StronglyMeasurable[E.ℱPlus k ⊔ E.oraclePiece k 0] A := by
      have hU0 : StronglyMeasurable[E.ℱPlus k ⊔ E.oraclePiece k 0] (E.UTildeX k) :=
        (@Measurable.of_comap_le Ω X (E.ℱPlus k ⊔ E.oraclePiece k 0) (borel X) (E.UTildeX k)
          (le_sup_right : E.oraclePiece k 0 ≤ E.ℱPlus k ⊔ E.oraclePiece k 0)).stronglyMeasurable
      exact hU0.sub (hgradFX_F.mono ((E.ℱ_le_ℱPlus k).trans le_sup_left))
    have hB_sup : StronglyMeasurable[E.ℱPlus k ⊔ E.oraclePiece k 4] B := by
      have hJN4 : ∀ w : MatrixBlockSpace r n,
          StronglyMeasurable[E.ℱPlus k ⊔ E.oraclePiece k 4] (fun ω ↦ E.JNoise k ω w) := fun w ↦
        (stronglyMeasurable_clmEval_of_le
          (le_sup_right : E.oraclePiece k 4 ≤ E.ℱPlus k ⊔ E.oraclePiece k 4) w).sub
          ((E.stronglyMeasurable_detJ_apply_FPlus k w).mono le_sup_left)
      exact (stronglyMeasurable_clm_apply hJN4 (hW_meas.mono le_sup_left)).neg
    have hCI0 := E.oraclePiece5_condIndep k {0} {4} (by decide)
    have hCI1 : SubsigmaCondIndep (E.ℱPlus k) (E.oraclePiece k 0) (E.oraclePiece k 4) P :=
      (hCI0.mono_left (le_biSup (E.oraclePiece k) (Finset.mem_singleton_self 0))).mono_right
        (le_biSup (E.oraclePiece k) (Finset.mem_singleton_self 4))
    have hCI2 := subsigmaCondIndep_sup_both (E.ℱPlus_le k) (E.oraclePiece_le k 0)
      (E.oraclePiece_le k 4) hCI1
    have hCI3 := (hCI2.mono_left hA_sup.measurable.comap_le).mono_right hB_sup.measurable.comap_le
    have hA_m : Measurable A :=
      (hA_sup.mono (sup_le (E.ℱPlus_le k) (E.oraclePiece_le k 0))).measurable
    have hB_m : Measurable B :=
      (hB_sup.mono (sup_le (E.ℱPlus_le k) (E.oraclePiece_le k 4))).measurable
    have hA_c : P[fun ω ↦ A ω - (0 : Ω → X) ω | E.ℱPlus k] =ᵐ[P] 0 := by
      rw [show (fun ω ↦ A ω - (0 : Ω → X) ω) = A from funext fun ω ↦ sub_zero (A ω)]
      exact hA_zero
    have hB_c : P[fun ω ↦ B ω - (0 : Ω → X) ω | E.ℱPlus k] =ᵐ[P] 0 := by
      rw [show (fun ω ↦ B ω - (0 : Ω → X) ω) = B from funext fun ω ↦ sub_zero (B ω)]
      exact hB_zero
    have hres := condExp_inner_sub_eq_zero_of_condIndep_sets (E.ℱPlus_le k) hA_m hB_m hA_L2 hB_L2
      (stronglyMeasurable_const : StronglyMeasurable[E.ℱPlus k] (0 : Ω → X))
      (stronglyMeasurable_const : StronglyMeasurable[E.ℱPlus k] (0 : Ω → X))
      MemLp.zero MemLp.zero hA_c hB_c hCI3
    have hres_eq : (fun ω ↦ ⟪A ω - (0 : Ω → X) ω, B ω - (0 : Ω → X) ω⟫) =
        fun ω ↦ ⟪A ω, B ω⟫ := funext fun ω ↦ by simp only [Pi.zero_apply, sub_zero]
    exact hres_eq ▸ hres
  have hAB_L2 : MemLp (A + B) 2 P := hA_L2.add hB_L2
  have hAB_zero : P[A + B | E.ℱPlus k] =ᵐ[P] 0 := by
    have hadd := condExp_add (hA_L2.integrable one_le_two) (hB_L2.integrable one_le_two)
      (E.ℱPlus k)
    filter_upwards [hadd, hA_zero, hB_zero] with ω ha h1 h2
    rw [ha, Pi.add_apply, h1, h2, Pi.zero_apply, add_zero]
  have hAB_var : P[fun ω ↦ ‖(A + B) ω‖ ^ 2 | E.ℱPlus k] ≤ᵐ[P]
      fun ω ↦ E.σ_f1 ^ 2 + E.σ_g2 ^ 2 * ‖W ω‖ ^ 2 := by
    have hAsq_i : Integrable (fun ω ↦ ‖A ω‖ ^ 2) P := hA_L2.integrable_norm_pow (by norm_num)
    have hBsq_i : Integrable (fun ω ↦ ‖B ω‖ ^ 2) P := hB_L2.integrable_norm_pow (by norm_num)
    have hAB_i : Integrable (fun ω ↦ ⟪A ω, B ω⟫) P := int_inner_of_memLp_two hA_L2 hB_L2
    have hnorm_eq : (fun ω ↦ ‖(A + B) ω‖ ^ 2) =
        ((fun ω ↦ ‖A ω‖ ^ 2) + (2 : ℝ) • (fun ω ↦ ⟪A ω, B ω⟫)) + fun ω ↦ ‖B ω‖ ^ 2 := by
      ext ω; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, norm_add_sq_real]
    have hc1 := condExp_add (hAsq_i.add (hAB_i.smul (2 : ℝ))) hBsq_i (E.ℱPlus k)
    have hc2 := condExp_add hAsq_i (hAB_i.smul (2 : ℝ)) (E.ℱPlus k)
    have hcs := condExp_smul (m₀ := mΩ) (μ := P) (2 : ℝ) (fun ω ↦ ⟪A ω, B ω⟫) (E.ℱPlus k)
    rw [hnorm_eq]
    filter_upwards [hc1, hc2, hcs, hAB_orth, hA_var, hB_var] with ω h1 h2 hs ho ha hb
    change P[((fun ω' ↦ ‖A ω'‖ ^ 2) + (2 : ℝ) • fun ω' ↦ ⟪A ω', B ω'⟫) +
      fun ω' ↦ ‖B ω'‖ ^ 2 | E.ℱPlus k] ω ≤ _
    rw [h1, Pi.add_apply, h2, Pi.add_apply]
    change _ + P[(2 : ℝ) • fun ω' ↦ ⟪A ω', B ω'⟫ | E.ℱPlus k] ω + _ ≤ _
    rw [hs, Pi.smul_apply, ho, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero]
    exact add_le_add ha hb
  have hsplit : (fun ω ↦ E.WHat k ω - M.fullSpaceDirX (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)) =ᵐ[P]
      C + (A + B) := Eventually.of_forall fun ω ↦ by
    simp only [Pi.add_apply, C, A, B, WHat_def, liftedDirW_def,
      BilevelSmoothModel.fullSpaceDirX_def, JNoise_def, sub_apply, detJ_def, map_sub]
    change E.UTildeX k ω - E.JTilde k ω (W ω) - _ = _
    dsimp only [W, opZ]
    rw [← projLift_projCompress (E.P_proj k ω) (E.zSeq k ω),
      show (M.jacGXY (E.x k ω) (E.ySeq k ω) ∘SL projLift (E.P_proj k ω))
        (projCompress (E.P_proj k ω) (E.zSeq k ω)) =
        M.jacGXY (E.x k ω) (E.ySeq k ω)
          (projLift (E.P_proj k ω) (projCompress (E.P_proj k ω) (E.zSeq k ω))) from rfl]
    abel
  have hpyth := condExp_norm_add_sq_ae_eq_of_condExp_zero_sub (E.ℱPlus_le k) hC_meas hC_L2 hAB_L2
    hAB_zero hsplit
  have hC_bound : ∀ ω, ‖C ω‖ ^ 2 ≤ M.L_g1 ^ 2 * ‖opZ ω - E.zSeq k ω‖ ^ 2 := fun ω ↦ by
    have h1 := (ContinuousLinearMap.le_opNorm (M.jacGXY (E.x k ω) (E.ySeq k ω))
      (E.zSeq k ω - opZ ω)).trans
      (mul_le_mul_of_nonneg_right (M.norm_jacGXY_le _ _) (norm_nonneg _))
    rw [norm_sub_rev] at h1
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith only [hsq, show (M.L_g1 * ‖opZ ω - E.zSeq k ω‖) ^ 2 =
      M.L_g1 ^ 2 * ‖opZ ω - E.zSeq k ω‖ ^ 2 by ring]
  have hFPlus_le : P[fun ω ↦ ‖E.WHat k ω -
        M.fullSpaceDirX (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)‖ ^ 2 | E.ℱPlus k] ≤ᵐ[P]
      fun ω ↦ M.L_g1 ^ 2 * ‖opZ ω - E.zSeq k ω‖ ^ 2 +
        (E.σ_f1 ^ 2 + E.σ_g2 ^ 2 * ‖W ω‖ ^ 2) := by
    filter_upwards [hpyth, hAB_var] with ω hp hv
    rw [hp, Pi.add_apply]; exact add_le_add (hC_bound ω) hv
  have hopZ_int : Integrable (fun ω ↦ ‖opZ ω - E.zSeq k ω‖ ^ 2) P :=
    (hop_L2.sub (E.zSeq_memLp k)).integrable_norm_pow (by norm_num)
  have hWsq_int : Integrable (fun ω ↦ ‖W ω‖ ^ 2) P := hW_L2.integrable_norm_pow (by norm_num)
  have hrhs_int : Integrable (fun ω ↦ M.L_g1 ^ 2 * ‖opZ ω - E.zSeq k ω‖ ^ 2 +
      (E.σ_f1 ^ 2 + E.σ_g2 ^ 2 * ‖W ω‖ ^ 2)) P :=
    (hopZ_int.const_mul _).add ((integrable_const _).add (hWsq_int.const_mul _))
  have hdown := condExp_mono (m := ℱ k) (integrable_condExp (m := E.ℱPlus k)) hrhs_int hFPlus_le
  have htw := condExp_condExp_of_le (E.ℱ_le_ℱPlus k) (E.ℱPlus_le k) (μ := P)
    (f := fun ω ↦ ‖E.WHat k ω - M.fullSpaceDirX (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)‖ ^ 2)
  have hadd1 := condExp_add (hopZ_int.smul (M.L_g1 ^ 2))
    ((integrable_const (E.σ_f1 ^ 2)).add (hWsq_int.smul (E.σ_g2 ^ 2))) (ℱ k)
  have hadd2 := condExp_add (integrable_const (E.σ_f1 ^ 2)) (hWsq_int.smul (E.σ_g2 ^ 2)) (ℱ k)
  have hs1 := condExp_smul (m₀ := mΩ) (μ := P) (M.L_g1 ^ 2)
    (fun ω ↦ ‖opZ ω - E.zSeq k ω‖ ^ 2) (ℱ k)
  have hs2 := condExp_smul (m₀ := mΩ) (μ := P) (E.σ_g2 ^ 2) (fun ω ↦ ‖W ω‖ ^ 2) (ℱ k)
  have hconst : P[fun _ : Ω ↦ E.σ_f1 ^ 2 | ℱ k] = fun _ ↦ E.σ_f1 ^ 2 :=
    condExp_const (ℱ.le k) _
  have hφ1_cont : Continuous fun q : MatrixBlockSpace m n ×
      (∀ ℓ : Fin L, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ) ↦
      ‖projLiftedOp (scaledHaarLayerProj hr q.2) q.1 - q.1‖ ^ 2 :=
    ((continuous_projLiftedOp_pair_sec.comp
      (((continuous_scaledHaarLayerProj hr).comp continuous_snd).prodMk continuous_fst)).sub
      continuous_fst).norm.pow 2
  have hind1 := condExp_comp_indep_eq_integral (ℱ.le k) (E.zSeq_meas k) (E.O_meas k) (E.O_indep k)
    (E.O_law k) hφ1_cont hopZ_int
  have hφ2_cont : Continuous fun q : MatrixBlockSpace m n ×
      (∀ ℓ : Fin L, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ) ↦
      ‖projCompress (scaledHaarLayerProj hr q.2) q.1‖ ^ 2 :=
    (continuous_projCompress_pair_sec.comp
      (((continuous_scaledHaarLayerProj hr).comp continuous_snd).prodMk continuous_fst)).norm.pow 2
  have hind2 := condExp_comp_indep_eq_integral (ℱ.le k) (E.zSeq_meas k) (E.O_meas k) (E.O_indep k)
    (E.O_law k) hφ2_cont hWsq_int
  filter_upwards [hdown, htw, hind1, hind2, hadd1, hadd2, hs1, hs2] with
    ω hd ht hi1 hi2 ha1 ha2 hs1w hs2w
  change P[fun ω' ↦ ‖E.WHat k ω' - M.fullSpaceDirX (E.x k ω') (E.ySeq k ω') (E.zSeq k ω')‖ ^ 2 |
    ℱ k] ω ≤ _
  rw [← ht]
  have hd' : P[P[fun ω' ↦ ‖E.WHat k ω' - M.fullSpaceDirX (E.x k ω') (E.ySeq k ω') (E.zSeq k ω')‖ ^ 2
      | E.ℱPlus k] | ℱ k] ω ≤
      P[(M.L_g1 ^ 2 • fun ω' ↦ ‖opZ ω' - E.zSeq k ω'‖ ^ 2) +
        ((fun _ ↦ E.σ_f1 ^ 2) + (E.σ_g2 ^ 2 • fun ω' ↦ ‖W ω'‖ ^ 2)) | ℱ k] ω := hd
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hs1w, hs2w, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, hconst] at hd'
  have hi1' : P[fun ω' ↦ ‖opZ ω' - E.zSeq k ω'‖ ^ 2 | ℱ k] ω =
      ∫ O, ‖projLiftedOp (scaledHaarLayerProj hr O) (E.zSeq k ω) - E.zSeq k ω‖ ^ 2
        ∂haarLayerMeasure m := hi1
  have hi2' : P[fun ω' ↦ ‖W ω'‖ ^ 2 | ℱ k] ω =
      ∫ O, ‖projCompress (scaledHaarLayerProj hr O) (E.zSeq k ω)‖ ^ 2 ∂haarLayerMeasure m := hi2
  rw [hi1', hi2'] at hd'
  have hb1 := integral_haarLayerMeasure_norm_projLiftedOp_sub_sq_le (hr0 hr2) hr (E.zSeq k ω)
  have hb2 := integral_haarLayerMeasure_norm_projCompress_sq (hr0 hr2) hr (E.zSeq k ω)
  rw [← E.maxProjRatio_eq_projRatio] at hb1
  rw [hb2] at hd'
  have hm1 := mul_le_mul_of_nonneg_left hb1 (sq_nonneg M.L_g1)
  rw [BilevelSmoothModel.lambdaY_def]
  linarith only [hd', hm1]

end BrosExecution

end Papers.arxiv_2605_10288

end
