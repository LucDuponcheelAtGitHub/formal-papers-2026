module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_10288.HessianSecondMoments
public import Papers.arxiv_2605_10288.OracleSecondMoments

import Mathlib.Tactic.Positivity

/-!
# Auxiliary Residual Variance and Moment Preservation of BROS Directions (Lemma 1 & Lemma 4(ii))

This module completes Lemma 4(ii) and Main-text Lemma 1 for any filtered execution
`BrosExecution` from *BROS:
Bias-Corrected Randomized Subspaces for Memory-Efficient Single-Loop Bilevel Optimization*
(`arXiv:2605.10288v2`):

* `BrosExecution.condVar_SHat_given_F`: conditional second-moment bound for the lifted auxiliary
  residual $\widehat{\boldsymbol S}^{k+1}$,
* `BrosExecution.toBrosFilteredProcess`: embeds any `BrosExecution` into `BrosFilteredProcess`,
* `BrosExecution.condExp_moment_preservation`: unbiasedness of
  $(\widehat{\boldsymbol V}^{k+1}, \widehat{\boldsymbol S}^{k+1}, \widehat W^{k+1})$ given
  $\mathcal F_k$,
* `BrosExecution.condExp_sum_moment_bound_le_Cm`, `BrosExecution.sum_moment_bound_le_Cm`, and
  `BrosExecution.exists_Cm_moment_preservation`: combined conditional and expected moment bounds
  controlled by an iteration-independent constant $C_m > 0$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Matrix Matrix.Norms.Frobenius
  RealInnerProductSpace Papers.arxiv_2605_10288

namespace Papers.arxiv_2605_10288

/-! ### 1. Continuity and Growth Helpers -/

section Helpers

private lemma continuous_of_prod_l2_lip_mp {A B C : Type*} [SeminormedAddCommGroup A]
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

private lemma continuous_gradFY_joint_mp {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (M : BilevelSmoothModel X Y) : Continuous (fun p : X × Y ↦ M.gradFY p.1 p.2) :=
  continuous_of_prod_l2_lip_mp M.L_f1_pos M.norm_gradFY_sub_le

private lemma norm_le_of_prod_l2_lip_mp {A B C : Type*} [SeminormedAddCommGroup A]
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

private lemma continuous_projLift_pair_mp {L : ℕ} {m r n : Fin L → ℕ} :
    Continuous fun q : LayerProjector m r × MatrixBlockSpace r n ↦ projLift q.1 q.2 :=
  (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun ℓ ↦ ((continuous_apply ℓ).comp continuous_fst).matrix_mul
      ((PiLp.continuous_apply 2 _ ℓ).comp continuous_snd)

private lemma norm_sub_sq_le_two_mp {H : Type*} [SeminormedAddCommGroup H] (a b : H) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have htri : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

end Helpers

namespace BrosExecution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] [FiniteDimensional ℝ X]
  {L : ℕ} [NeZero L] {m r n : Fin L → ℕ} {hr2 : ∀ ℓ, 2 ≤ r ℓ} {hr : ∀ ℓ, r ℓ ≤ m ℓ}
  {M : BilevelSmoothModel X (MatrixBlockSpace m n)} (E : BrosExecution P ℱ hr2 hr M)

/-! ### 2. Conditional Second Moment of `SHat` -/

/-- Lemma 4(ii): conditional second-moment bound
$\mathbb E[\|\widehat{\boldsymbol S}^{k+1} - D_Z(x^k, \boldsymbol Y^k, \boldsymbol Z^k)\|^2
\mid \mathcal F_k] \le \sigma_{S,0}^2 + \sigma_{S,2}^2 \|\boldsymbol Y^k - Y^*(x^k)\|^2 +
\Lambda_S \|\boldsymbol Z^k\|^2$. -/
theorem condVar_SHat_given_F (k : ℕ) :
    P[fun ω ↦ ‖E.SHat k ω - M.fullSpaceDirZ (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦
        sigmaS0 (maxProjRatio m r) E.σ_f2 M.L_f0 ^ 2 +
          sigmaS2 (maxProjRatio m r) M.L_f1 ^ 2 * ‖E.ySeq k ω - M.YStar (E.x k ω)‖ ^ 2 +
          LambdaS (LambdaH L (barCorrCoeffA m r) (barCorrCoeffB m r) (barCorrCoeffC m r)
              (LambdaA (maxProjRatio m r) E.σ_g2 M.L_g1)
              (LambdaB (maxProjRatio m r) (dimMaxRN r n) (dimSumRN r n) E.σ_g2 M.L_g1)
              (LambdaC (maxProjRatio m r) (dimMaxRN r n) (dimSumRN r n) E.σ_g2 M.L_g1)) *
            ‖E.zSeq k ω‖ ^ 2 := by
  have hF : E.ℱPlus k = brosFPlus ℱ E.O_proj k := rfl
  have hgradFY_F : StronglyMeasurable[ℱ k] (fun ω ↦ M.gradFY (E.x k ω) (E.ySeq k ω)) :=
    (continuous_gradFY_joint_mp M).comp_stronglyMeasurable ((E.x_meas k).prodMk (E.ySeq_meas k))
  have hgradFY_L2 : MemLp (fun ω ↦ M.gradFY (E.x k ω) (E.ySeq k ω)) 2 P :=
    ((memLp_const ‖M.gradFY 0 0‖).add
      (((E.x_memLp k).norm.add (E.ySeq_memLp k).norm).const_mul M.L_f1)).mono'
      ((hgradFY_F.mono (ℱ.le k))).aestronglyMeasurable (Eventually.of_forall fun ω ↦
        norm_le_of_prod_l2_lip_mp M.L_f1_pos.le M.norm_gradFY_sub_le (E.x k ω) (E.ySeq k ω))
  have hmean : P[E.UTildeY k | E.ℱPlus k] =ᵐ[P]
      fun ω ↦ projCompress (E.P_proj k ω) (M.gradFY (E.x k ω) (E.ySeq k ω)) := by
    have h0 := E.UTildeY_mean k; rw [← hF] at h0
    filter_upwards [h0] with ω hω
    simpa only [P_proj_def, M.gradY_projectedObj_f_zero] using hω
  have hvar : P[fun ω ↦ ‖E.UTildeY k ω -
        projCompress (E.P_proj k ω) (M.gradFY (E.x k ω) (E.ySeq k ω))‖ ^ 2 | E.ℱPlus k] ≤ᵐ[P]
      fun _ ↦ E.σ_f2 ^ 2 := by
    have h0 := E.UTildeY_var k; rw [← hF] at h0
    filter_upwards [h0] with ω hω
    simpa only [P_proj_def, M.gradY_projectedObj_f_zero] using hω
  have hU_var := E.condVar_projLift_le k E.hσ_f2 (E.UTildeY_meas k) (E.UTildeY_memLp k)
    hgradFY_F hgradFY_L2 hmean hvar
  let ΔH : Ω → MatrixBlockSpace m n := fun ω ↦
    E.HCorrHat k ω - M.hessGYY (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)
  let ΔU : Ω → MatrixBlockSpace m n := fun ω ↦
    projLift (E.P_proj k ω) (E.UTildeY k ω) - M.gradFY (E.x k ω) (E.ySeq k ω)
  have hhess_L2 : MemLp (fun ω ↦ M.hessGYY (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)) 2 P := by
    have heq : (fun ω ↦ M.hessGYY (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)) =
        fun ω ↦ M.fullSpaceDirZ (E.x k ω) (E.ySeq k ω) (E.zSeq k ω) +
          M.gradFY (E.x k ω) (E.ySeq k ω) := by
      ext ω; rw [BilevelSmoothModel.fullSpaceDirZ_def, sub_add_cancel]
    rw [heq]
    exact (M.memLp_fullSpaceDirZ (E.x_memLp k) (E.ySeq_memLp k) (E.zSeq_memLp k)).add hgradFY_L2
  have hPU_L2 : MemLp (fun ω ↦ projLift (E.P_proj k ω) (E.UTildeY k ω)) 2 P := by
    have hsm : StronglyMeasurable (fun ω ↦ projLift (E.P_proj k ω) (E.UTildeY k ω)) :=
      continuous_projLift_pair_mp.comp_stronglyMeasurable
        (((E.stronglyMeasurable_P_proj_FPlus k).mono (E.ℱPlus_le k)).prodMk (E.UTildeY_meas k))
    refine ((E.UTildeY_memLp k).norm.const_mul (Real.sqrt (projRatio m r))).mono'
      hsm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <|
      (norm_sq_projLift_scaledHaarProj_le hr (E.O_proj k ω) (E.UTildeY k ω)).trans_eq
        (by rw [mul_pow, Real.sq_sqrt (projRatio_pos m r).le])
  have hΔH_L2 : MemLp ΔH 2 P := (E.HCorrHat_memLp k).sub hhess_L2
  have hΔU_L2 : MemLp ΔU 2 P := hPU_L2.sub hgradFY_L2
  have hΔS_int : Integrable
      (fun ω ↦ ‖E.SHat k ω - M.fullSpaceDirZ (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)‖ ^ 2) P :=
    ((E.SHat_memLp k).sub (M.memLp_fullSpaceDirZ (E.x_memLp k) (E.ySeq_memLp k)
      (E.zSeq_memLp k))).integrable_norm_pow (by norm_num)
  have hΔH_int : Integrable (fun ω ↦ ‖ΔH ω‖ ^ 2) P := hΔH_L2.integrable_norm_pow (by norm_num)
  have hΔU_int : Integrable (fun ω ↦ ‖ΔU ω‖ ^ 2) P := hΔU_L2.integrable_norm_pow (by norm_num)
  have hpt : ∀ ω, ‖E.SHat k ω - M.fullSpaceDirZ (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)‖ ^ 2 ≤
      2 * ‖ΔH ω‖ ^ 2 + 2 * ‖ΔU ω‖ ^ 2 := fun ω ↦ by
    have hsplit : E.SHat k ω - M.fullSpaceDirZ (E.x k ω) (E.ySeq k ω) (E.zSeq k ω) =
        ΔH ω - ΔU ω := by
      dsimp only [ΔH, ΔU]
      rw [SHat_def, liftedDirS_def, HCorrHat_def, BilevelSmoothModel.fullSpaceDirZ_def]
      abel
    rw [hsplit]
    exact norm_sub_sq_le_two_mp (ΔH ω) (ΔU ω)
  have hmono := condExp_mono (m := ℱ k) hΔS_int ((hΔH_int.const_mul 2).add (hΔU_int.const_mul 2))
    (Eventually.of_forall hpt)
  have hadd := condExp_add (hΔH_int.smul (2 : ℝ)) (hΔU_int.smul (2 : ℝ)) (ℱ k)
  have hsH := condExp_smul (m₀ := mΩ) (μ := P) (2 : ℝ) (fun ω ↦ ‖ΔH ω‖ ^ 2) (ℱ k)
  have hsU := condExp_smul (m₀ := mΩ) (μ := P) (2 : ℝ) (fun ω ↦ ‖ΔU ω‖ ^ 2) (ℱ k)
  have hω_sub : 0 ≤ maxProjRatio m r - 1 := sub_nonneg.mpr E.one_le_maxProjRatio
  filter_upwards [hmono, hadd, hsH, hsU, E.condVar_HCorrHat_given_F k, hU_var] with
    ω hm ha sH sU hH hU
  have hm' : P[fun ω' ↦ ‖E.SHat k ω' -
      M.fullSpaceDirZ (E.x k ω') (E.ySeq k ω') (E.zSeq k ω')‖ ^ 2 | ℱ k] ω ≤
      P[((2 : ℝ) • fun ω' ↦ ‖ΔH ω'‖ ^ 2) + ((2 : ℝ) • fun ω' ↦ ‖ΔU ω'‖ ^ 2) | ℱ k] ω := hm
  rw [ha, Pi.add_apply, sH, sU, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hm'
  have hfY_norm : ‖M.gradFY (E.x k ω) (E.ySeq k ω)‖ ≤
      M.L_f0 + M.L_f1 * ‖E.ySeq k ω - M.YStar (E.x k ω)‖ := by
    have hsplit : M.gradFY (E.x k ω) (E.ySeq k ω) =
        M.gradFY (E.x k ω) (M.YStar (E.x k ω)) +
          (M.gradFY (E.x k ω) (E.ySeq k ω) - M.gradFY (E.x k ω) (M.YStar (E.x k ω))) := by abel
    have h1 := norm_add_le (M.gradFY (E.x k ω) (M.YStar (E.x k ω)))
      (M.gradFY (E.x k ω) (E.ySeq k ω) - M.gradFY (E.x k ω) (M.YStar (E.x k ω)))
    rw [← hsplit] at h1
    exact h1.trans (add_le_add (M.norm_gradFY_YStar_le (E.x k ω))
      (M.norm_gradFY_sub_le_right (E.x k ω) (E.ySeq k ω) (M.YStar (E.x k ω))))
  have hfY_sq : ‖M.gradFY (E.x k ω) (E.ySeq k ω)‖ ^ 2 ≤
      2 * M.L_f0 ^ 2 + 2 * M.L_f1 ^ 2 * ‖E.ySeq k ω - M.YStar (E.x k ω)‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hfY_norm 2
    have h2 : (M.L_f0 + M.L_f1 * ‖E.ySeq k ω - M.YStar (E.x k ω)‖) ^ 2 ≤
        2 * M.L_f0 ^ 2 + 2 * (M.L_f1 * ‖E.ySeq k ω - M.YStar (E.x k ω)‖) ^ 2 := by
      nlinarith [sq_nonneg (M.L_f0 - M.L_f1 * ‖E.ySeq k ω - M.YStar (E.x k ω)‖)]
    linarith [hsq, h2, show (M.L_f1 * ‖E.ySeq k ω - M.YStar (E.x k ω)‖) ^ 2 =
      M.L_f1 ^ 2 * ‖E.ySeq k ω - M.YStar (E.x k ω)‖ ^ 2 by ring]
  have hU_full : P[fun ω' ↦ ‖ΔU ω'‖ ^ 2 | ℱ k] ω ≤
      maxProjRatio m r * E.σ_f2 ^ 2 +
        (maxProjRatio m r - 1) *
          (2 * M.L_f0 ^ 2 + 2 * M.L_f1 ^ 2 * ‖E.ySeq k ω - M.YStar (E.x k ω)‖ ^ 2) :=
    hU.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hfY_sq hω_sub))
  rw [sq_sigmaS0 E.one_le_maxProjRatio E.σ_f2 M.L_f0,
    sq_sigmaS2 E.one_le_maxProjRatio M.L_f1,
    sigmaS0Sq_def, sigmaS2Sq_def, LambdaS_def]
  linarith [hm', hH, hU_full]

/-! ### 3. Bridge to `BrosFilteredProcess` and Lemma 1 -/

/-- Canonical embedding of any `BrosExecution` into `BrosFilteredProcess M P ℱ`. -/
@[expose] def toBrosFilteredProcess : BrosFilteredProcess M P ℱ where
  x := E.x
  ySeq := E.ySeq
  zSeq := E.zSeq
  h := E.h
  VHat := E.VHat
  SHat := E.SHat
  WHat := E.WHat
  α := E.α
  β := E.β
  γ := E.γ
  θ := E.θ
  ω_P := maxProjRatio m r
  σ_f1 := E.σ_f1
  σ_g1 := E.σ_g1
  σ_g2 := E.σ_g2
  σ_S0 := sigmaS0 (maxProjRatio m r) E.σ_f2 M.L_f0
  σ_S2 := sigmaS2 (maxProjRatio m r) M.L_f1
  Λ_S := LambdaS (LambdaH L (barCorrCoeffA m r) (barCorrCoeffB m r) (barCorrCoeffC m r)
    (LambdaA (maxProjRatio m r) E.σ_g2 M.L_g1)
    (LambdaB (maxProjRatio m r) (dimMaxRN r n) (dimSumRN r n) E.σ_g2 M.L_g1)
    (LambdaC (maxProjRatio m r) (dimMaxRN r n) (dimSumRN r n) E.σ_g2 M.L_g1))
  hω_P := E.one_le_maxProjRatio
  hΛ_S := LambdaS_nonneg (LambdaH_nonneg L (barCorrCoeffA m r) (barCorrCoeffB m r)
    (barCorrCoeffC m r)
    (LambdaA_nonneg (zero_le_one.trans E.one_le_maxProjRatio) E.σ_g2 M.L_g1)
    (LambdaB_nonneg (zero_le_one.trans E.one_le_maxProjRatio) (dimMaxRN_nonneg r n)
      (dimSumRN_nonneg r n) E.σ_g2 M.L_g1)
    (LambdaC_nonneg (maxProjRatio m r) (dimMaxRN_nonneg r n) (dimSumRN_nonneg r n) E.σ_g2 M.L_g1))
  x_step := E.x_step
  Y_step := E.Y_step
  Z_step := E.Z_step
  h_step := E.h_step
  x_meas := E.x_meas
  ySeq_meas := E.ySeq_meas
  zSeq_meas := E.zSeq_meas
  h_meas := E.h_meas
  x_memLp := E.x_memLp
  ySeq_memLp := E.ySeq_memLp
  zSeq_memLp := E.zSeq_memLp
  h_memLp := E.h_memLp
  VHat_memLp := E.VHat_memLp
  SHat_memLp := E.SHat_memLp
  WHat_memLp := E.WHat_memLp
  condExp_VHat := E.condExp_VHat_sub_eq_zero
  condExp_SHat := E.condExp_SHat_sub_eq_zero
  condExp_WHat := E.condExp_WHat_sub_eq_zero
  condVar_VHat := E.condVar_VHat_given_F
  condVar_SHat := E.condVar_SHat_given_F
  condVar_WHat := E.condVar_WHat_given_F

@[simp] theorem toBrosFilteredProcess_x : E.toBrosFilteredProcess.x = E.x := rfl
@[simp] theorem toBrosFilteredProcess_ySeq : E.toBrosFilteredProcess.ySeq = E.ySeq := rfl
@[simp] theorem toBrosFilteredProcess_zSeq : E.toBrosFilteredProcess.zSeq = E.zSeq := rfl
@[simp] theorem toBrosFilteredProcess_h : E.toBrosFilteredProcess.h = E.h := rfl
@[simp] theorem toBrosFilteredProcess_VHat : E.toBrosFilteredProcess.VHat = E.VHat := rfl
@[simp] theorem toBrosFilteredProcess_SHat : E.toBrosFilteredProcess.SHat = E.SHat := rfl
@[simp] theorem toBrosFilteredProcess_WHat : E.toBrosFilteredProcess.WHat = E.WHat := rfl
@[simp] theorem toBrosFilteredProcess_α : E.toBrosFilteredProcess.α = E.α := rfl
@[simp] theorem toBrosFilteredProcess_β : E.toBrosFilteredProcess.β = E.β := rfl
@[simp] theorem toBrosFilteredProcess_γ : E.toBrosFilteredProcess.γ = E.γ := rfl
@[simp] theorem toBrosFilteredProcess_θ : E.toBrosFilteredProcess.θ = E.θ := rfl
@[simp] theorem toBrosFilteredProcess_ω_P :
    E.toBrosFilteredProcess.ω_P = maxProjRatio m r := rfl
@[simp] theorem toBrosFilteredProcess_σ_f1 : E.toBrosFilteredProcess.σ_f1 = E.σ_f1 := rfl
@[simp] theorem toBrosFilteredProcess_σ_g1 : E.toBrosFilteredProcess.σ_g1 = E.σ_g1 := rfl
@[simp] theorem toBrosFilteredProcess_σ_g2 : E.toBrosFilteredProcess.σ_g2 = E.σ_g2 := rfl
@[simp] theorem toBrosFilteredProcess_σ_S0 :
    E.toBrosFilteredProcess.σ_S0 = sigmaS0 (maxProjRatio m r) E.σ_f2 M.L_f0 := rfl
@[simp] theorem toBrosFilteredProcess_σ_S2 :
    E.toBrosFilteredProcess.σ_S2 = sigmaS2 (maxProjRatio m r) M.L_f1 := rfl
@[simp] theorem toBrosFilteredProcess_Λ_S :
    E.toBrosFilteredProcess.Λ_S =
      LambdaS (LambdaH L (barCorrCoeffA m r) (barCorrCoeffB m r) (barCorrCoeffC m r)
        (LambdaA (maxProjRatio m r) E.σ_g2 M.L_g1)
        (LambdaB (maxProjRatio m r) (dimMaxRN r n) (dimSumRN r n) E.σ_g2 M.L_g1)
        (LambdaC (maxProjRatio m r) (dimMaxRN r n) (dimSumRN r n) E.σ_g2 M.L_g1)) := rfl

/-- Main-text Lemma 1: the three lifted stochastic directions satisfy
$\mathbb E[\widehat{\boldsymbol V}^{k+1} \mid \mathcal F_k] = D_Y^k$,
$\mathbb E[\widehat{\boldsymbol S}^{k+1} \mid \mathcal F_k] = D_Z^k$, and
$\mathbb E[\widehat W^{k+1} \mid \mathcal F_k] = D_x^k$ almost surely. -/
theorem condExp_moment_preservation (k : ℕ) :
    (P[E.VHat k | ℱ k] =ᵐ[P] fun ω ↦ M.gradGY (E.x k ω) (E.ySeq k ω)) ∧
      (P[E.SHat k | ℱ k] =ᵐ[P] fun ω ↦ M.fullSpaceDirZ (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)) ∧
      (P[E.WHat k | ℱ k] =ᵐ[P] fun ω ↦ M.fullSpaceDirX (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)) :=
  ⟨E.condExp_VHat_given_F k, E.condExp_SHat_given_F k, E.condExp_WHat_given_F k⟩

/-- Main-text Lemma 1 (`\label{eq:main_moment_bound}`, conditional form):
combined conditional second-moment bound controlled by the explicit $K$-independent $C_m$. -/
theorem condExp_sum_moment_bound_le_Cm (k : ℕ) :
    P[fun ω ↦ ‖E.VHat k ω - M.gradGY (E.x k ω) (E.ySeq k ω)‖ ^ 2 +
        ‖E.SHat k ω - M.fullSpaceDirZ (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)‖ ^ 2 +
        ‖E.WHat k ω - M.fullSpaceDirX (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ M.Cm (maxProjRatio m r) E.σ_f1 E.σ_g1 E.σ_g2
          (sigmaS0 (maxProjRatio m r) E.σ_f2 M.L_f0) (sigmaS2 (maxProjRatio m r) M.L_f1)
          E.toBrosFilteredProcess.Λ_S *
        (1 + ‖E.ySeq k ω - M.YStar (E.x k ω)‖ ^ 2 + ‖E.zSeq k ω - M.ZStar (E.x k ω)‖ ^ 2) :=
  E.toBrosFilteredProcess.condExp_sum_moment_bound_le_Cm k

/-- Main-text Lemma 1 (`\label{eq:main_moment_bound}`, expected form):
combined expected second-moment bound controlled by $C_m$. -/
theorem sum_moment_bound_le_Cm (k : ℕ) :
    ∫ ω, (‖E.VHat k ω - M.gradGY (E.x k ω) (E.ySeq k ω)‖ ^ 2 +
        ‖E.SHat k ω - M.fullSpaceDirZ (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)‖ ^ 2 +
        ‖E.WHat k ω - M.fullSpaceDirX (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)‖ ^ 2) ∂P ≤
      M.Cm (maxProjRatio m r) E.σ_f1 E.σ_g1 E.σ_g2
          (sigmaS0 (maxProjRatio m r) E.σ_f2 M.L_f0) (sigmaS2 (maxProjRatio m r) M.L_f1)
          E.toBrosFilteredProcess.Λ_S *
        (1 + E.toBrosFilteredProcess.errY k + E.toBrosFilteredProcess.errZ k) :=
  E.toBrosFilteredProcess.sum_moment_bound_le_Cm k

/-- Main-text Lemma 1 (`\label{lem:bros_moment_preservation}`, existential $C_m > 0$ form):
there exists a finite iteration-independent constant $C_m > 0$ satisfying
`\label{eq:main_moment_bound}` for every step $k \ge 0$. -/
theorem exists_Cm_moment_preservation :
    ∃ Cm > 0, ∀ k : ℕ,
      (P[fun ω ↦ ‖E.VHat k ω - M.gradGY (E.x k ω) (E.ySeq k ω)‖ ^ 2 +
          ‖E.SHat k ω - M.fullSpaceDirZ (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)‖ ^ 2 +
          ‖E.WHat k ω - M.fullSpaceDirX (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)‖ ^ 2 | ℱ k] ≤ᵐ[P]
        fun ω ↦ Cm *
          (1 + ‖E.ySeq k ω - M.YStar (E.x k ω)‖ ^ 2 + ‖E.zSeq k ω - M.ZStar (E.x k ω)‖ ^ 2)) :=
  ⟨M.Cm (maxProjRatio m r) E.σ_f1 E.σ_g1 E.σ_g2 (sigmaS0 (maxProjRatio m r) E.σ_f2 M.L_f0)
      (sigmaS2 (maxProjRatio m r) M.L_f1) E.toBrosFilteredProcess.Λ_S,
    M.Cm_pos E.one_le_maxProjRatio E.toBrosFilteredProcess.hΛ_S,
    E.condExp_sum_moment_bound_le_Cm⟩

end BrosExecution

end Papers.arxiv_2605_10288

end
