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
# Probe and Masked-HVP Second-Moment Bounds for BROS (Lemma 4(ii))

This module formalizes the layerwise probe and masked-HVP conditional second-moment building
blocks needed for `\label{eq:LambdaH_active}` in Lemma 4(ii)
of *BROS: Bias-Corrected Randomized Subspaces for Memory-Efficient Single-Loop Bilevel
Optimization* (`arXiv:2605.10288v2`):

* conditional second moment of the bi-probed projected HVP $\tilde{\mathcal H}^{k+1}[\Delta B]$
  (`condVar_HTilde_probe_le`),
* conditional off-diagonal unbiasedness and layer-sum conditional second-moment bound for
  `maskedLiftedHVP` (`maskedLiftedHVP_offDiag_unbiased_and_sum_var`), and
* integrability and $\mathcal F_k$-conditional sum second-moment bounds for the rank-1 and trace
  nuisance correction terms `corrTermBSharp` and `corrTermC` (`condVar_corrTermBSharp_sum_given_F`,
  `condVar_corrTermC_sum_given_F`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Matrix Matrix.Norms.Frobenius
  RealInnerProductSpace Papers.arxiv_2605_10288

namespace Papers.arxiv_2605_10288

/-! ### 1. Continuity and Sum-Integrability Helpers -/

section ProbeHelpers

private lemma continuous_of_prod_l2_lip_hp {A B C : Type*} [SeminormedAddCommGroup A]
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

private lemma continuous_projLift_pair_hp {L : ℕ} {m r n : Fin L → ℕ} :
    Continuous fun q : LayerProjector m r × MatrixBlockSpace r n ↦ projLift q.1 q.2 :=
  (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun ℓ ↦ ((continuous_apply ℓ).comp continuous_fst).matrix_mul
      ((PiLp.continuous_apply 2 _ ℓ).comp continuous_snd)

private lemma continuous_projCompress_pair_hp {L : ℕ} {m r n : Fin L → ℕ} :
    Continuous fun q : LayerProjector m r × MatrixBlockSpace m n ↦ projCompress q.1 q.2 :=
  (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun ℓ ↦ ((continuous_apply ℓ).comp continuous_fst).matrix_transpose.matrix_mul
      ((PiLp.continuous_apply 2 _ ℓ).comp continuous_snd)

private lemma continuous_corrTermBSharp_hp {m₀ r₀ n₀ : ℕ} :
    Continuous fun q : (((Matrix (Fin m₀) (Fin r₀) ℝ × Matrix (Fin m₀) (Fin n₀) ℝ) ×
        Matrix (Fin r₀) (Fin n₀) ℝ) × (Fin n₀ → ℝ)) × (Fin r₀ → ℝ) ↦
      corrTermBSharp q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2 := by
  refine continuous_matrix fun a b ↦ ?_
  simp only [corrTermBSharp_def, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply]
  fun_prop

private lemma continuous_corrTermC_hp {m₀ r₀ n₀ : ℕ} :
    Continuous fun q : ((Matrix (Fin m₀) (Fin n₀) ℝ × Matrix (Fin r₀) (Fin n₀) ℝ) ×
        (Fin n₀ → ℝ)) × (Fin r₀ → ℝ) ↦
      corrTermC q.1.1.1 q.1.1.2 q.1.2 q.2 := by
  refine continuous_matrix fun a b ↦ ?_
  simp only [corrTermC_def, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply]
  fun_prop

private lemma integrable_finsetSum_of_integrable_hp {Ω H ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup H] (s : Finset ι) {f : ι → Ω → H}
    (hf : ∀ i ∈ s, Integrable (f i) P) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero Ω H P
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end ProbeHelpers

namespace BrosExecution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] [FiniteDimensional ℝ X]
  {L : ℕ} [NeZero L] {m r n : Fin L → ℕ} {hr2 : ∀ ℓ, 2 ≤ r ℓ} {hr : ∀ ℓ, r ℓ ≤ m ℓ}
  {M : BilevelSmoothModel X (MatrixBlockSpace m n)} (E : BrosExecution P ℱ hr2 hr M)

/-! ### 2. Bi-Probed HVP Second Moment and Masked HVP Layer Bounds -/

/-- Conditional second-moment bound for the bi-probed projected HVP
$\tilde{\mathcal H}^{k+1}[\Delta\boldsymbol B^{k+1}]$ given $\mathcal F_k^{++}$. -/
theorem condVar_HTilde_probe_le (k : ℕ) :
    let ΔB : Ω → MatrixBlockSpace r n := fun ω ↦
      globalProbeBlock (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω))
    let Mout : Ω → MatrixBlockSpace r n := fun ω ↦ E.HTilde k ω (ΔB ω)
    MemLp Mout 2 P ∧
      P[fun ω ↦ ‖Mout ω‖ ^ 2 | E.ℱPlusPlus k] ≤ᵐ[P]
        fun _ ↦ (E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) * dimSumRN r n := by
  intro ΔB Mout
  have hω_pos := projRatio_pos m r
  have hΔB_meas : StronglyMeasurable[E.ℱPlusPlus k] ΔB :=
    E.stronglyMeasurable_globalProbe_FPlusPlus k
  have hΔB_sq : ∀ ω, ‖ΔB ω‖ ^ 2 = dimSumRN r n := fun ω ↦ by
    dsimp only [ΔB]
    rw [norm_globalProbeBlock_sq (isRademacherVec_layerProbeU _) (isRademacherVec_layerProbeXi _),
      dimSumRN_def]
  have hdet_meas : StronglyMeasurable[E.ℱPlusPlus k] (fun ω ↦ E.detH k ω (ΔB ω)) :=
    stronglyMeasurable_clm_apply
      (fun w ↦ (E.stronglyMeasurable_detH_apply_FPlus k w).mono (E.ℱPlus_le_ℱPlusPlus k)) hΔB_meas
  have hdet_sq : ∀ ω, ‖E.detH k ω (ΔB ω)‖ ^ 2 ≤ projRatio m r ^ 2 * M.L_g1 ^ 2 * dimSumRN r n :=
    fun ω ↦ by
      have h1 := norm_detProjHess_apply_sq_le hr (E.O_proj k ω)
        (M.hessGYY (E.x k ω) (E.ySeq k ω)) M.L_g1_pos.le
        (fun U ↦ (ContinuousLinearMap.le_opNorm _ U).trans
          (mul_le_mul_of_nonneg_right (M.norm_hessGYY_le _ _) (norm_nonneg _))) (ΔB ω)
      rw [← P_proj_def, ← detH_def] at h1
      rwa [hΔB_sq ω] at h1
  have hdet_L2 : MemLp (fun ω ↦ E.detH k ω (ΔB ω)) 2 P := by
    refine (memLp_const (projRatio m r * M.L_g1 * Real.sqrt (dimSumRN r n))).mono'
      (hdet_meas.mono (E.ℱPlusPlus_le k)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    refine le_of_pow_le_pow_left₀ two_ne_zero (by have := M.L_g1_pos; positivity) ?_
    calc ‖E.detH k ω (ΔB ω)‖ ^ 2 ≤ projRatio m r ^ 2 * M.L_g1 ^ 2 * dimSumRN r n := hdet_sq ω
      _ = (projRatio m r * M.L_g1 * Real.sqrt (dimSumRN r n)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (dimSumRN_nonneg r n)]
  have hnoise_L2 : MemLp (fun ω ↦ E.HNoise k ω (ΔB ω)) 2 P :=
    clm_apply_memLp_two (E.ℱPlusPlus_le k) (sq_nonneg _) (E.HNoise_meas k) (E.HNoise_memLp k)
      (E.HNoise_condVar_FPlusPlus k) hΔB_meas (E.memLp_globalProbe k)
  have hnoise_zero : P[fun ω ↦ E.HNoise k ω (ΔB ω) | E.ℱPlusPlus k] =ᵐ[P] 0 :=
    clm_condExp_apply_eq_zero (E.ℱPlusPlus_le k) (sq_nonneg _) (E.HNoise_meas k) (E.HNoise_memLp k)
      (E.HNoise_condExp_FPlusPlus k) (E.HNoise_condVar_FPlusPlus k) hΔB_meas
      (E.memLp_globalProbe k)
  have hnoise_var : P[fun ω ↦ ‖E.HNoise k ω (ΔB ω)‖ ^ 2 | E.ℱPlusPlus k] ≤ᵐ[P]
      fun _ ↦ E.σ_g2 ^ 2 * dimSumRN r n := by
    have hv := clm_condVar_apply_le (E.ℱPlusPlus_le k) (sq_nonneg _) (E.HNoise_meas k)
      (E.HNoise_memLp k) (E.HNoise_condVar_FPlusPlus k) hΔB_meas (E.memLp_globalProbe k)
    have hcon : (fun ω ↦ E.σ_g2 ^ 2 * ‖ΔB ω‖ ^ 2) = fun _ ↦ E.σ_g2 ^ 2 * dimSumRN r n :=
      funext fun ω ↦ by rw [hΔB_sq ω]
    exact hcon ▸ hv
  have hsplit : Mout =ᵐ[P] (fun ω ↦ E.detH k ω (ΔB ω)) + fun ω ↦ E.HNoise k ω (ΔB ω) :=
    Eventually.of_forall fun ω ↦ by
      simp only [Mout, Pi.add_apply, HNoise_def, sub_apply, add_sub_cancel]
  have hMout_L2 : MemLp Mout 2 P := (hdet_L2.add hnoise_L2).ae_eq hsplit.symm
  refine ⟨hMout_L2, ?_⟩
  have hpyth := condExp_norm_add_sq_ae_eq_of_condExp_zero_sub (E.ℱPlusPlus_le k) hdet_meas hdet_L2
    hnoise_L2 hnoise_zero hsplit
  filter_upwards [hpyth, hnoise_var] with ω hp hv
  have hdet_sq_w := hdet_sq ω
  rw [hp, Pi.add_apply]
  linarith only [hv, hdet_sq_w]

/-- Off-diagonal unbiasedness and layer-sum conditional second-moment bound for `maskedLiftedHVP`
given $\mathcal F_k$. -/
theorem maskedLiftedHVP_offDiag_unbiased_and_sum_var (k : ℕ) :
    (∀ t ℓ : Fin L, StronglyMeasurable (fun ω ↦
        maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ) ∧
      MemLp (fun ω ↦ maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ) 2 P) ∧
    (∀ t ℓ : Fin L, t ≠ ℓ →
      P[fun ω ↦ maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ | ℱ k] =ᵐ[P]
        fun ω ↦ hessBlock (M.hessGYY (E.x k ω) (E.ySeq k ω)) ℓ t (E.zSeq k ω t)) ∧
    (∀ t : Fin L,
      P[fun ω ↦ ∑ ℓ : Fin L,
          ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ‖ ^ 2 | ℱ k] ≤ᵐ[P]
        fun ω ↦ projRatio m r * (E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) *
          ‖E.zSeq k ω t‖ ^ 2) := by
  have hω_pos := projRatio_pos m r
  have hP_sm : StronglyMeasurable[E.ℱPlus k] (E.P_proj k) := E.stronglyMeasurable_P_proj_FPlus k
  let Wt : Fin L → Ω → MatrixBlockSpace r n := fun t ω ↦
    blockInsert t ((E.P_proj k ω t)ᵀ * E.zSeq k ω t)
  have hWt_meas : ∀ t : Fin L, StronglyMeasurable[E.ℱPlus k] (Wt t) := fun t ↦
    (blockInsert t).continuous.comp_stronglyMeasurable <|
      (continuous_fst.matrix_transpose.matrix_mul continuous_snd).comp_stronglyMeasurable
        (((continuous_apply t).comp_stronglyMeasurable hP_sm).prodMk
          ((blockExtract t).continuous.comp_stronglyMeasurable
            ((E.zSeq_meas k).mono (E.ℱ_le_ℱPlus k))))
  have hWt_L2 : ∀ t : Fin L, MemLp (Wt t) 2 P := fun t ↦ by
    refine ((E.zSeq_memLp k).norm.const_mul (Real.sqrt (projRatio m r))).mono'
      ((hWt_meas t).mono (E.ℱPlus_le k)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    have h1 : ‖Wt t ω‖ ^ 2 ≤ ‖projCompress (E.P_proj k ω) (E.zSeq k ω)‖ ^ 2 := by
      dsimp only [Wt]; rw [norm_blockInsert, matrixBlockSpace_norm_sq]
      exact Finset.single_le_sum
        (f := fun i : Fin L ↦ ‖projCompress (E.P_proj k ω) (E.zSeq k ω) i‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ t)
    exact h1.trans ((norm_sq_projCompress_scaledHaarProj_le hr (E.O_proj k ω) (E.zSeq k ω)).trans_eq
      (by rw [mul_pow, Real.sq_sqrt hω_pos.le]))
  have hdet_meas : ∀ t : Fin L, StronglyMeasurable[E.ℱPlus k] (fun ω ↦ E.detH k ω (Wt t ω)) :=
    fun t ↦ stronglyMeasurable_clm_apply (E.stronglyMeasurable_detH_apply_FPlus k) (hWt_meas t)
  have hdet_L2 : ∀ t : Fin L, MemLp (fun ω ↦ E.detH k ω (Wt t ω)) 2 P := fun t ↦ by
    refine ((hWt_L2 t).norm.const_mul (projRatio m r * M.L_g1)).mono'
      ((hdet_meas t).mono (E.ℱPlus_le k)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    have hsq := norm_detProjHess_apply_sq_le hr (E.O_proj k ω)
      (M.hessGYY (E.x k ω) (E.ySeq k ω)) M.L_g1_pos.le
      (fun U ↦ (ContinuousLinearMap.le_opNorm _ U).trans
        (mul_le_mul_of_nonneg_right (M.norm_hessGYY_le _ _) (norm_nonneg _))) (Wt t ω)
    rw [← P_proj_def, ← detH_def] at hsq
    exact le_of_pow_le_pow_left₀ two_ne_zero
      (by have := M.L_g1_pos; positivity) (hsq.trans_eq (by ring))
  have hnoise_L2 : ∀ t : Fin L, MemLp (fun ω ↦ E.HNoise k ω (Wt t ω)) 2 P := fun t ↦
    clm_apply_memLp_two (E.ℱPlus_le k) (sq_nonneg _) (E.HNoise_meas k) (E.HNoise_memLp k)
      (E.HNoise_condVar_FPlus k) (hWt_meas t) (hWt_L2 t)
  have hnoise_zero : ∀ t : Fin L, P[fun ω ↦ E.HNoise k ω (Wt t ω) | E.ℱPlus k] =ᵐ[P] 0 := fun t ↦
    clm_condExp_apply_eq_zero (E.ℱPlus_le k) (sq_nonneg _) (E.HNoise_meas k) (E.HNoise_memLp k)
      (E.HNoise_condExp_FPlus k) (E.HNoise_condVar_FPlus k) (hWt_meas t) (hWt_L2 t)
  have hnoise_var : ∀ t : Fin L,
      P[fun ω ↦ ‖E.HNoise k ω (Wt t ω)‖ ^ 2 | E.ℱPlus k] ≤ᵐ[P]
        fun ω ↦ E.σ_g2 ^ 2 * ‖Wt t ω‖ ^ 2 := fun t ↦
    clm_condVar_apply_le (E.ℱPlus_le k) (sq_nonneg _) (E.HNoise_meas k) (E.HNoise_memLp k)
      (E.HNoise_condVar_FPlus k) (hWt_meas t) (hWt_L2 t)
  have hHT_L2 : ∀ t : Fin L, MemLp (fun ω ↦ E.HTilde k ω (Wt t ω)) 2 P := fun t ↦ by
    have heq : (fun ω ↦ E.HTilde k ω (Wt t ω)) =
        fun ω ↦ E.detH k ω (Wt t ω) + E.HNoise k ω (Wt t ω) := funext fun ω ↦ by simp [HNoise_def]
    rw [heq]; exact (hdet_L2 t).add (hnoise_L2 t)
  have hO_sm_L2 : ∀ t ℓ : Fin L,
      StronglyMeasurable (fun ω ↦ maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ) ∧
      MemLp (fun ω ↦ maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ) 2 P :=
    fun t ℓ ↦ by
      have hsm : StronglyMeasurable
          (fun ω ↦ maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ) :=
        (continuous_fst.matrix_mul continuous_snd).comp_stronglyMeasurable
          (((continuous_apply ℓ).comp_stronglyMeasurable (hP_sm.mono (E.ℱPlus_le k))).prodMk
            ((blockExtract ℓ).continuous.comp_stronglyMeasurable
              (stronglyMeasurable_clm_apply (E.HTilde_meas k)
                ((hWt_meas t).mono (E.ℱPlus_le k)))))
      refine ⟨hsm, ((hHT_L2 t).norm.const_mul (Real.sqrt (projRatio m r))).mono'
        hsm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)⟩
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [maskedLiftedHVP_def, P_proj_def, scaledHaarLayerProj_apply,
        norm_sq_scaledHaarProj_mul (hr ℓ) (E.O_proj k ω ℓ)]
      have hblk : ‖(E.HTilde k ω (Wt t ω)) ℓ‖ ^ 2 ≤ ‖E.HTilde k ω (Wt t ω)‖ ^ 2 := by
        rw [matrixBlockSpace_norm_sq]
        exact Finset.single_le_sum (f := fun i : Fin L ↦ ‖(E.HTilde k ω (Wt t ω)) i‖ ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
      calc ((m ℓ : ℝ) / (r ℓ : ℝ)) * ‖(E.HTilde k ω (Wt t ω)) ℓ‖ ^ 2
          ≤ projRatio m r * ‖E.HTilde k ω (Wt t ω)‖ ^ 2 :=
            mul_le_mul (div_le_projRatio m r ℓ) hblk (sq_nonneg _) hω_pos.le
        _ = (Real.sqrt (projRatio m r) * ‖E.HTilde k ω (Wt t ω)‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hω_pos.le]
  refine ⟨hO_sm_L2, ?_, ?_⟩
  · intro t ℓ hne
    let LP : Ω → (MatrixBlockSpace r n →L[ℝ] Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ) := fun ω ↦
      (matrixMulLeftCLM (E.P_proj k ω ℓ)).comp (blockExtract ℓ)
    have hLP_meas : ∀ w : MatrixBlockSpace r n,
        StronglyMeasurable[E.ℱPlus k] (fun ω ↦ LP ω w) := fun w ↦ by
      have heq : (fun ω ↦ LP ω w) = fun ω ↦ E.P_proj k ω ℓ * w ℓ := rfl
      rw [heq]
      exact (continuous_fst.matrix_mul continuous_const).comp_stronglyMeasurable
        (((continuous_apply ℓ).comp_stronglyMeasurable hP_sm).prodMk
          (stronglyMeasurable_const : StronglyMeasurable[E.ℱPlus k] fun _ : Ω ↦ w ℓ))
    have hLP_L2 : ∀ w : MatrixBlockSpace r n, MemLp (fun ω ↦ LP ω w) 2 P := fun w ↦ by
      refine (memLp_const (Real.sqrt (projRatio m r) * ‖w‖)).mono'
        ((hLP_meas w).mono (E.ℱPlus_le k)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      have h1 : ‖E.P_proj k ω ℓ * w ℓ‖ ^ 2 = ((m ℓ : ℝ) / (r ℓ : ℝ)) * ‖w ℓ‖ ^ 2 := by
        rw [P_proj_def, scaledHaarLayerProj_apply, norm_sq_scaledHaarProj_mul]
      have hblk : ‖w ℓ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [matrixBlockSpace_norm_sq]
        exact Finset.single_le_sum (f := fun i : Fin L ↦ ‖w i‖ ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
      change ‖E.P_proj k ω ℓ * w ℓ‖ ^ 2 ≤ _
      rw [h1]
      calc ((m ℓ : ℝ) / (r ℓ : ℝ)) * ‖w ℓ‖ ^ 2 ≤ projRatio m r * ‖w‖ ^ 2 :=
            mul_le_mul (div_le_projRatio m r ℓ) hblk (sq_nonneg _) hω_pos.le
        _ = (Real.sqrt (projRatio m r) * ‖w‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hω_pos.le]
    have hdiff_zero := (condExp_clm_apply_memLp_eq_zero (E.ℱPlus_le k) hLP_meas hLP_L2
      (hnoise_L2 t) (hnoise_zero t)).2
    have hdetO_meas : StronglyMeasurable[E.ℱPlus k]
        (fun ω ↦ maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.detH k ω) t ℓ) :=
      (continuous_fst.matrix_mul continuous_snd).comp_stronglyMeasurable
        (((continuous_apply ℓ).comp_stronglyMeasurable hP_sm).prodMk
          ((blockExtract ℓ).continuous.comp_stronglyMeasurable (hdet_meas t)))
    have hdetO_L2 : MemLp
        (fun ω ↦ maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.detH k ω) t ℓ) 2 P := by
      refine (((hdet_L2 t).norm).const_mul (Real.sqrt (projRatio m r))).mono'
        (hdetO_meas.mono (E.ℱPlus_le k)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [maskedLiftedHVP_def, P_proj_def, scaledHaarLayerProj_apply,
        norm_sq_scaledHaarProj_mul (hr ℓ) (E.O_proj k ω ℓ)]
      have hblk : ‖(E.detH k ω (Wt t ω)) ℓ‖ ^ 2 ≤ ‖E.detH k ω (Wt t ω)‖ ^ 2 := by
        rw [matrixBlockSpace_norm_sq]
        exact Finset.single_le_sum (f := fun i : Fin L ↦ ‖(E.detH k ω (Wt t ω)) i‖ ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
      calc ((m ℓ : ℝ) / (r ℓ : ℝ)) * ‖(E.detH k ω (Wt t ω)) ℓ‖ ^ 2
          ≤ projRatio m r * ‖E.detH k ω (Wt t ω)‖ ^ 2 :=
            mul_le_mul (div_le_projRatio m r ℓ) hblk (sq_nonneg _) hω_pos.le
        _ = (Real.sqrt (projRatio m r) * ‖E.detH k ω (Wt t ω)‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hω_pos.le]
    have hFPlus : P[fun ω ↦ maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ |
        E.ℱPlus k] =ᵐ[P]
        fun ω ↦ maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.detH k ω) t ℓ := by
      have hsub := condExp_sub ((hO_sm_L2 t ℓ).2.integrable one_le_two)
        (hdetO_L2.integrable one_le_two) (E.ℱPlus k)
      have hc := condExp_of_stronglyMeasurable (E.ℱPlus_le k) hdetO_meas
        (hdetO_L2.integrable one_le_two)
      have heq : (fun ω ↦ maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ -
          maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.detH k ω) t ℓ) =
          fun ω ↦ LP ω (E.HNoise k ω (Wt t ω)) := funext fun ω ↦ by
        simp only [LP, maskedLiftedHVP_def, ContinuousLinearMap.comp_apply, blockExtract_apply,
          matrixMulLeftCLM_apply, HNoise_def, sub_apply, PiLp.sub_apply, Wt, ← Matrix.mul_sub]
      filter_upwards [hsub, hdiff_zero] with ω hs hz
      have hz' : P[fun ω' ↦ maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ -
          maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.detH k ω') t ℓ | E.ℱPlus k] ω = 0 := by
        rwa [heq]
      change P[fun ω' ↦ maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ -
          maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.detH k ω') t ℓ | E.ℱPlus k] ω =
        P[fun ω' ↦ maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ | E.ℱPlus k] ω
          - P[fun ω' ↦ maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.detH k ω') t ℓ |
            E.ℱPlus k] ω at hs
      rw [hc] at hs
      exact sub_eq_zero.mp (hs.symm.trans hz')
    let φ : (X × MatrixBlockSpace m n × MatrixBlockSpace m n) ×
        (∀ i : Fin L, Matrix.orthogonalGroup (Fin (m i)) ℝ) →
        Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ := fun q ↦
      maskedLiftedHVP (scaledHaarLayerProj hr q.2) q.1.2.2
        (detProjHess (scaledHaarLayerProj hr q.2) (M.hessGYY q.1.1 q.1.2.1)) t ℓ
    have hφ_cont : Continuous φ := by
      have hP : Continuous fun q : (X × MatrixBlockSpace m n × MatrixBlockSpace m n) ×
          (∀ i : Fin L, Matrix.orthogonalGroup (Fin (m i)) ℝ) ↦ scaledHaarLayerProj hr q.2 :=
        (continuous_scaledHaarLayerProj hr).comp continuous_snd
      have hH : Continuous fun q : (X × MatrixBlockSpace m n × MatrixBlockSpace m n) ×
          (∀ i : Fin L, Matrix.orthogonalGroup (Fin (m i)) ℝ) ↦ M.hessGYY q.1.1 q.1.2.1 :=
        (continuous_of_prod_l2_lip_hp M.L_g2_pos M.lipschitz_hessGYY).comp
          ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_fst.comp continuous_snd).comp continuous_fst))
      have hZ : Continuous fun q : (X × MatrixBlockSpace m n × MatrixBlockSpace m n) ×
          (∀ i : Fin L, Matrix.orthogonalGroup (Fin (m i)) ℝ) ↦ q.1.2.2 :=
        (continuous_snd.comp continuous_snd).comp continuous_fst
      have hWt_c : Continuous fun q : (X × MatrixBlockSpace m n × MatrixBlockSpace m n) ×
          (∀ i : Fin L, Matrix.orthogonalGroup (Fin (m i)) ℝ) ↦
          blockInsert t ((scaledHaarLayerProj hr q.2 t)ᵀ * q.1.2.2 t) :=
        (blockInsert t).continuous.comp
          (((continuous_apply t).comp hP).matrix_transpose.matrix_mul
            ((blockExtract t).continuous.comp hZ))
      have hLift_c := continuous_projLift_pair_hp.comp (hP.prodMk hWt_c)
      have hEv_c := isBoundedBilinearMap_apply.continuous.comp (hH.prodMk hLift_c)
      have hComp_c := continuous_projCompress_pair_hp.comp (hP.prodMk hEv_c)
      exact ((continuous_apply ℓ).comp hP).matrix_mul ((blockExtract ℓ).continuous.comp hComp_c)
    have hind := condExp_comp_indep_eq_integral (ℱ.le k)
      ((E.x_meas k).prodMk ((E.ySeq_meas k).prodMk (E.zSeq_meas k)))
      (E.O_meas k) (E.O_indep k) (E.O_law k) hφ_cont (hdetO_L2.integrable one_le_two)
    have htw := (condExp_condExp_of_le (E.ℱ_le_ℱPlus k) (E.ℱPlus_le k) (μ := P)
      (f := fun ω ↦ maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ)).symm
    have hdown := condExp_congr_ae hFPlus (m := ℱ k)
    have hint_eq : (fun ω ↦ ∫ O, φ ((E.x k ω, E.ySeq k ω, E.zSeq k ω), O) ∂haarLayerMeasure m) =
        fun ω ↦ hessBlock (M.hessGYY (E.x k ω) (E.ySeq k ω)) ℓ t (E.zSeq k ω t) := funext fun ω ↦
      integral_haarLayerMeasure_maskedLiftedHVP_offDiag (hr0 hr2) hr
        (M.hessGYY (E.x k ω) (E.ySeq k ω)) (E.zSeq k ω) hne.symm
    exact htw.trans (hdown.trans (hind.trans (by rw [hint_eq])))
  · intro t
    have hHT_FPlus : P[fun ω ↦ ‖E.HTilde k ω (Wt t ω)‖ ^ 2 | E.ℱPlus k] ≤ᵐ[P]
        fun ω ↦ (E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) * ‖Wt t ω‖ ^ 2 := by
      have hsplit : (fun ω ↦ E.HTilde k ω (Wt t ω)) =ᵐ[P]
          (fun ω ↦ E.detH k ω (Wt t ω)) + fun ω ↦ E.HNoise k ω (Wt t ω) :=
        Eventually.of_forall fun ω ↦ by simp [HNoise_def]
      have hpyth := condExp_norm_add_sq_ae_eq_of_condExp_zero_sub (E.ℱPlus_le k) (hdet_meas t)
        (hdet_L2 t) (hnoise_L2 t) (hnoise_zero t) hsplit
      filter_upwards [hpyth, hnoise_var t] with ω hp hv
      have hdet_sq := norm_detProjHess_apply_sq_le hr (E.O_proj k ω)
        (M.hessGYY (E.x k ω) (E.ySeq k ω)) M.L_g1_pos.le
        (fun U ↦ (ContinuousLinearMap.le_opNorm _ U).trans
          (mul_le_mul_of_nonneg_right (M.norm_hessGYY_le _ _) (norm_nonneg _))) (Wt t ω)
      rw [← P_proj_def, ← detH_def] at hdet_sq
      rw [hp, Pi.add_apply]
      linarith only [hv, hdet_sq]
    have hsum_pt : ∀ ω, ∑ ℓ : Fin L,
        ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ‖ ^ 2 ≤
        projRatio m r * ‖E.HTilde k ω (Wt t ω)‖ ^ 2 := fun ω ↦ by
      have hterm : ∀ ℓ : Fin L,
          ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ‖ ^ 2 ≤
            projRatio m r * ‖(E.HTilde k ω (Wt t ω)) ℓ‖ ^ 2 := fun ℓ ↦ by
        rw [maskedLiftedHVP_def, P_proj_def, scaledHaarLayerProj_apply,
          norm_sq_scaledHaarProj_mul (hr ℓ) (E.O_proj k ω ℓ)]
        exact mul_le_mul_of_nonneg_right (div_le_projRatio m r ℓ) (sq_nonneg _)
      calc ∑ ℓ : Fin L, ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ‖ ^ 2
          ≤ ∑ ℓ : Fin L, projRatio m r * ‖(E.HTilde k ω (Wt t ω)) ℓ‖ ^ 2 :=
            Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ
        _ = projRatio m r * ‖E.HTilde k ω (Wt t ω)‖ ^ 2 := by
            rw [← Finset.mul_sum, matrixBlockSpace_norm_sq]
    have hsum_int : Integrable (fun ω ↦ ∑ ℓ : Fin L,
        ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ‖ ^ 2) P :=
      integrable_finsetSum_of_integrable_hp Finset.univ fun ℓ _ ↦
        (hO_sm_L2 t ℓ).2.integrable_norm_pow (by norm_num)
    have hWtsq_int : Integrable (fun ω ↦ ‖Wt t ω‖ ^ 2) P :=
      (hWt_L2 t).integrable_norm_pow (by norm_num)
    have hsum_FPlus : P[fun ω ↦ ∑ ℓ : Fin L,
        ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ‖ ^ 2 | E.ℱPlus k] ≤ᵐ[P]
        fun ω ↦ projRatio m r * (E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) * ‖Wt t ω‖ ^ 2 := by
      have hmono := condExp_mono (m := E.ℱPlus k) hsum_int
        (((hHT_L2 t).integrable_norm_pow (by norm_num)).const_mul (projRatio m r))
        (Eventually.of_forall fun ω ↦ hsum_pt ω)
      have hsm := condExp_smul (m₀ := mΩ) (μ := P) (projRatio m r)
        (fun ω ↦ ‖E.HTilde k ω (Wt t ω)‖ ^ 2) (E.ℱPlus k)
      filter_upwards [hmono, hHT_FPlus, hsm] with ω hm hv hsm_w
      change _ ≤ P[projRatio m r • fun ω' ↦ ‖E.HTilde k ω' (Wt t ω')‖ ^ 2 | E.ℱPlus k] ω at hm
      rw [hsm_w, Pi.smul_apply, smul_eq_mul] at hm
      exact hm.trans ((mul_le_mul_of_nonneg_left hv hω_pos.le).trans_eq (by ring))
    have hdown := condExp_mono (m := ℱ k) (integrable_condExp (m := E.ℱPlus k))
      (hWtsq_int.const_mul _) hsum_FPlus
    have htw := condExp_condExp_of_le (E.ℱ_le_ℱPlus k) (E.ℱPlus_le k) (μ := P)
      (f := fun ω ↦ ∑ ℓ : Fin L,
        ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ‖ ^ 2)
    have hsm := condExp_smul (m₀ := mΩ) (μ := P)
      (projRatio m r * (E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2))
      (fun ω ↦ ‖Wt t ω‖ ^ 2) (ℱ k)
    have hφ_cont : Continuous fun q : Matrix (Fin (m t)) (Fin (n t)) ℝ ×
        (∀ i : Fin L, Matrix.orthogonalGroup (Fin (m i)) ℝ) ↦
        ‖(scaledHaarProj (hr t) (q.2 t))ᵀ * q.1‖ ^ 2 :=
      (((continuous_scaledHaarProj (hr t)).comp
        ((continuous_apply t).comp continuous_snd)).matrix_transpose.matrix_mul
        continuous_fst).norm.pow 2
    have hind := condExp_comp_indep_eq_integral (ℱ.le k)
      ((blockExtract t).continuous.comp_stronglyMeasurable (E.zSeq_meas k))
      (E.O_meas k) (E.O_indep k) (E.O_law k) hφ_cont
      (hWtsq_int.congr (Eventually.of_forall fun ω ↦ by
        dsimp only [Wt]; rw [norm_blockInsert]; rfl))
    filter_upwards [hdown, htw, hind, hsm] with ω hd ht hi hs
    rw [← ht]
    have hd' : P[P[fun ω' ↦ ∑ ℓ : Fin L,
        ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 | E.ℱPlus k] |
        ℱ k] ω ≤
        P[(projRatio m r * (E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2)) •
          fun ω' ↦ ‖Wt t ω'‖ ^ 2 | ℱ k] ω := hd
    rw [hs, Pi.smul_apply, smul_eq_mul] at hd'
    have hWt_eq : (fun ω' ↦ ‖Wt t ω'‖ ^ 2) =
        fun ω' ↦ ‖(scaledHaarProj (hr t) (E.O_proj k ω' t))ᵀ * E.zSeq k ω' t‖ ^ 2 :=
      funext fun ω' ↦ by dsimp only [Wt]; rw [norm_blockInsert]; rfl
    rw [hWt_eq] at hd'
    have hi' : P[fun ω' ↦ ‖(scaledHaarProj (hr t) (E.O_proj k ω' t))ᵀ * E.zSeq k ω' t‖ ^ 2 |
        ℱ k] ω =
        ∫ O, ‖(scaledHaarProj (hr t) (O t))ᵀ * E.zSeq k ω t‖ ^ 2 ∂haarLayerMeasure m := hi
    rw [hi'] at hd'
    have hint_id : ∫ O, ‖(scaledHaarProj (hr t) (O t))ᵀ * E.zSeq k ω t‖ ^ 2 ∂haarLayerMeasure m =
        ‖E.zSeq k ω t‖ ^ 2 := by
      rw [integral_haarLayerMeasure_eval t
        (F := fun O_t ↦ ‖(scaledHaarProj (hr t) O_t)ᵀ * E.zSeq k ω t‖ ^ 2) (by fun_prop),
        integral_norm_sq_transpose_scaledHaarProj_mul (hr0 hr2 t) (hr t) (E.zSeq k ω t)]
    rwa [hint_id] at hd'

/-! ### 3. Nuisance Correction Terms `corrTermBSharp` and `corrTermC` Second Moments -/

/-- Integrability and $\mathcal F_k$-conditional second-moment bound for the rank-1 nuisance
correction blocks `corrTermBSharp` summed across layers. -/
theorem condVar_corrTermBSharp_sum_given_F (k : ℕ) :
    let ΔB : Ω → MatrixBlockSpace r n := fun ω ↦
      globalProbeBlock (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω))
    let Mout : Ω → MatrixBlockSpace r n := fun ω ↦ E.HTilde k ω (ΔB ω)
    let XB : ∀ ℓ : Fin L, Ω → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ := fun ℓ ω ↦
      corrTermBSharp (E.P_proj k ω ℓ) (E.zSeq k ω ℓ) (Mout ω ℓ)
        (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)
    (∀ ℓ : Fin L, Integrable (fun ω ↦ ‖XB ℓ ω‖ ^ 2) P) ∧
      P[fun ω ↦ ∑ ℓ : Fin L, ‖XB ℓ ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
        fun ω ↦ projRatio m r * dimMaxRN r n * dimSumRN r n *
          (E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) * ‖E.zSeq k ω‖ ^ 2 := by
  intro ΔB Mout XB
  have hω_pos := projRatio_pos m r
  obtain ⟨hMout_L2, hMout_var⟩ := E.condVar_HTilde_probe_le k
  let W_comp : Ω → MatrixBlockSpace r n := fun ω ↦ projCompress (E.P_proj k ω) (E.zSeq k ω)
  have hW_meas : StronglyMeasurable[E.ℱPlusPlus k] W_comp :=
    (continuous_projCompress_pair_hp.comp_stronglyMeasurable
      ((E.stronglyMeasurable_P_proj_FPlus k).prodMk
        ((E.zSeq_meas k).mono (E.ℱ_le_ℱPlus k)))).mono (E.ℱPlus_le_ℱPlusPlus k)
  have hW_L2 : MemLp W_comp 2 P := by
    refine ((E.zSeq_memLp k).norm.const_mul (Real.sqrt (projRatio m r))).mono'
      (hW_meas.mono (E.ℱPlusPlus_le k)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <|
      (norm_sq_projCompress_scaledHaarProj_le hr (E.O_proj k ω) (E.zSeq k ω)).trans_eq
        (by rw [mul_pow, Real.sq_sqrt hω_pos.le])
  have hW_mul_Mout := integrable_and_condExp_mul_le_of_condExp_le_const (E.ℱPlusPlus_le k)
    (mul_nonneg (by positivity) (dimSumRN_nonneg r n))
    (fun _ ↦ sq_nonneg _) ((hW_meas.norm).pow 2) (hW_L2.integrable_norm_pow (by norm_num))
    (fun _ ↦ sq_nonneg _) (hMout_L2.integrable_norm_pow (by norm_num)) hMout_var
  have hP_sm0 : StronglyMeasurable (E.P_proj k) :=
    (E.stronglyMeasurable_P_proj_FPlus k).mono (E.ℱPlus_le k)
  have hz_sm0 : StronglyMeasurable (E.zSeq k) := (E.zSeq_meas k).mono (ℱ.le k)
  have hM_sm0 : StronglyMeasurable Mout :=
    stronglyMeasurable_clm_apply (E.HTilde_meas k)
      ((E.stronglyMeasurable_globalProbe_FPlusPlus k).mono (E.ℱPlusPlus_le k))
  have hu_sm0 : StronglyMeasurable (fun ω ↦ layerProbeU (E.probe k ω)) :=
    (E.stronglyMeasurable_probeU_FPlusPlus k).mono (E.ℱPlusPlus_le k)
  have hξ_sm0 : StronglyMeasurable (fun ω ↦ layerProbeXi (E.probe k ω)) :=
    (E.stronglyMeasurable_probeXi_FPlusPlus k).mono (E.ℱPlusPlus_le k)
  have hXB_sm : ∀ ℓ : Fin L, StronglyMeasurable (fun ω ↦ ‖XB ℓ ω‖ ^ 2) := fun ℓ ↦
    (continuous_corrTermBSharp_hp.comp_stronglyMeasurable
      ((((((continuous_apply ℓ).comp_stronglyMeasurable hP_sm0).prodMk
        ((blockExtract ℓ).continuous.comp_stronglyMeasurable hz_sm0)).prodMk
        ((blockExtract ℓ).continuous.comp_stronglyMeasurable hM_sm0)).prodMk
        ((continuous_apply ℓ).comp_stronglyMeasurable hu_sm0)).prodMk
        ((continuous_apply ℓ).comp_stronglyMeasurable hξ_sm0))).norm.pow 2
  have hterm_pt : ∀ (ℓ : Fin L) (ω : Ω), ‖XB ℓ ω‖ ^ 2 ≤
      projRatio m r * dimMaxRN r n *
        (‖(E.P_proj k ω ℓ)ᵀ * E.zSeq k ω ℓ‖ ^ 2 * ‖Mout ω‖ ^ 2) := fun ℓ ω ↦ by
    have hb := norm_corrTermBSharp_scaledHaarProj_sq_le (hr ℓ) (E.O_proj k ω ℓ) (E.zSeq k ω ℓ)
      (Mout ω ℓ) (isRademacherVec_layerProbeU (E.probe k ω) ℓ)
      (isRademacherVec_layerProbeXi (E.probe k ω) ℓ)
    have hM : ‖Mout ω ℓ‖ ^ 2 ≤ ‖Mout ω‖ ^ 2 := by
      rw [matrixBlockSpace_norm_sq]
      exact Finset.single_le_sum (f := fun i : Fin L ↦ ‖Mout ω i‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
    have h1 := mul_le_mul (div_le_projRatio m r ℓ) (mul_le_dimMaxRN r n ℓ)
      (by positivity) hω_pos.le
    have h2 := mul_le_mul h1 hM (sq_nonneg _) (mul_nonneg hω_pos.le (dimMaxRN_nonneg r n))
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖(E.P_proj k ω ℓ)ᵀ * E.zSeq k ω ℓ‖)
    exact (hb.trans h3).trans_eq (by ring)
  have hXB_int : ∀ ℓ : Fin L, Integrable (fun ω ↦ ‖XB ℓ ω‖ ^ 2) P := fun ℓ ↦ by
    refine (hW_mul_Mout.1.const_mul (projRatio m r * dimMaxRN r n)).mono'
      (hXB_sm ℓ).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hZ : ‖(E.P_proj k ω ℓ)ᵀ * E.zSeq k ω ℓ‖ ^ 2 ≤ ‖W_comp ω‖ ^ 2 := by
      rw [matrixBlockSpace_norm_sq]
      exact Finset.single_le_sum (f := fun i : Fin L ↦ ‖W_comp ω i‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZ (sq_nonneg ‖Mout ω‖))
      (mul_nonneg hω_pos.le (dimMaxRN_nonneg r n))
    exact (hterm_pt ℓ ω).trans (by linarith only [hmul])
  refine ⟨hXB_int, ?_⟩
  have hpt : ∀ ω, ∑ ℓ : Fin L, ‖XB ℓ ω‖ ^ 2 ≤
      projRatio m r * dimMaxRN r n * (‖W_comp ω‖ ^ 2 * ‖Mout ω‖ ^ 2) := fun ω ↦ by
    calc ∑ ℓ : Fin L, ‖XB ℓ ω‖ ^ 2
        ≤ ∑ ℓ : Fin L, projRatio m r * dimMaxRN r n *
            (‖(E.P_proj k ω ℓ)ᵀ * E.zSeq k ω ℓ‖ ^ 2 * ‖Mout ω‖ ^ 2) :=
          Finset.sum_le_sum fun ℓ _ ↦ hterm_pt ℓ ω
      _ = projRatio m r * dimMaxRN r n * (‖W_comp ω‖ ^ 2 * ‖Mout ω‖ ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]; congr 2
          exact (matrixBlockSpace_norm_sq (W_comp ω)).symm
  have hint_B : Integrable (fun ω ↦ ∑ ℓ : Fin L, ‖XB ℓ ω‖ ^ 2) P :=
    integrable_finsetSum_of_integrable_hp Finset.univ fun ℓ _ ↦ hXB_int ℓ
  have hFPP := condExp_mono (m := E.ℱPlusPlus k) hint_B
    (hW_mul_Mout.1.const_mul (projRatio m r * dimMaxRN r n)) (Eventually.of_forall fun ω ↦ hpt ω)
  have hsm_B := condExp_smul (m₀ := mΩ) (μ := P) (projRatio m r * dimMaxRN r n)
    (fun ω ↦ ‖W_comp ω‖ ^ 2 * ‖Mout ω‖ ^ 2) (E.ℱPlusPlus k)
  have hW_FPP : P[fun ω ↦ ∑ ℓ : Fin L, ‖XB ℓ ω‖ ^ 2 | E.ℱPlusPlus k] ≤ᵐ[P]
      fun ω ↦ (projRatio m r * dimMaxRN r n * ((E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) *
        dimSumRN r n)) * ‖W_comp ω‖ ^ 2 := by
    filter_upwards [hFPP, hW_mul_Mout.2, hsm_B] with ω hf hw hsb
    change _ ≤ P[(projRatio m r * dimMaxRN r n) •
      fun ω' ↦ ‖W_comp ω'‖ ^ 2 * ‖Mout ω'‖ ^ 2 | E.ℱPlusPlus k] ω at hf
    rw [hsb, Pi.smul_apply, smul_eq_mul] at hf
    exact hf.trans ((mul_le_mul_of_nonneg_left hw
      (mul_nonneg hω_pos.le (dimMaxRN_nonneg r n))).trans_eq (by ring))
  have hdown := condExp_mono (m := ℱ k) (integrable_condExp (m := E.ℱPlusPlus k))
    ((hW_L2.integrable_norm_pow (by norm_num)).const_mul _) hW_FPP
  have htw := condExp_condExp_of_le (E.ℱ_le_ℱPlusPlus k) (E.ℱPlusPlus_le k) (μ := P)
    (f := fun ω ↦ ∑ ℓ : Fin L, ‖XB ℓ ω‖ ^ 2)
  have hsm2 := condExp_smul (m₀ := mΩ) (μ := P) (projRatio m r * dimMaxRN r n *
    ((E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) * dimSumRN r n))
    (fun ω ↦ ‖W_comp ω‖ ^ 2) (ℱ k)
  have hφ_cont : Continuous fun q : MatrixBlockSpace m n ×
      (∀ ℓ : Fin L, Matrix.orthogonalGroup (Fin (m ℓ)) ℝ) ↦
      ‖projCompress (scaledHaarLayerProj hr q.2) q.1‖ ^ 2 :=
    (continuous_projCompress_pair_hp.comp
      (((continuous_scaledHaarLayerProj hr).comp continuous_snd).prodMk continuous_fst)).norm.pow 2
  have hW_down_F : P[fun ω ↦ ‖W_comp ω‖ ^ 2 | ℱ k] =ᵐ[P] fun ω ↦ ‖E.zSeq k ω‖ ^ 2 := by
    have hind := condExp_comp_indep_eq_integral (ℱ.le k) (E.zSeq_meas k) (E.O_meas k) (E.O_indep k)
      (E.O_law k) hφ_cont (hW_L2.integrable_norm_pow (by norm_num))
    filter_upwards [hind] with ω hω
    change P[fun ω' ↦ ‖W_comp ω'‖ ^ 2 | ℱ k] ω = _ at hω
    rw [integral_haarLayerMeasure_norm_projCompress_sq (hr0 hr2) hr] at hω
    exact hω
  filter_upwards [hdown, htw, hW_down_F, hsm2] with ω hd ht hw hs2
  rw [← ht]
  have hd' : P[P[fun ω' ↦ ∑ ℓ : Fin L, ‖XB ℓ ω'‖ ^ 2 | E.ℱPlusPlus k] | ℱ k] ω ≤
      P[(projRatio m r * dimMaxRN r n * ((E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) *
        dimSumRN r n)) • fun ω' ↦ ‖W_comp ω'‖ ^ 2 | ℱ k] ω := hd
  rw [hs2, Pi.smul_apply, smul_eq_mul, hw] at hd'
  exact hd'.trans_eq (by ring)

/-- Integrability and $\mathcal F_k$-conditional second-moment bound for the trace nuisance
correction blocks `corrTermC` summed across layers. -/
theorem condVar_corrTermC_sum_given_F (k : ℕ) :
    let ΔB : Ω → MatrixBlockSpace r n := fun ω ↦
      globalProbeBlock (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω))
    let Mout : Ω → MatrixBlockSpace r n := fun ω ↦ E.HTilde k ω (ΔB ω)
    let XC : ∀ ℓ : Fin L, Ω → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ := fun ℓ ω ↦
      corrTermC (E.zSeq k ω ℓ) (Mout ω ℓ)
        (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)
    (∀ ℓ : Fin L, Integrable (fun ω ↦ ‖XC ℓ ω‖ ^ 2) P) ∧
      P[fun ω ↦ ∑ ℓ : Fin L, ‖XC ℓ ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
        fun ω ↦ dimMaxRN r n * dimSumRN r n *
          (E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) * ‖E.zSeq k ω‖ ^ 2 := by
  intro ΔB Mout XC
  obtain ⟨hMout_L2, hMout_var⟩ := E.condVar_HTilde_probe_le k
  have hZ_mul_Mout := integrable_and_condExp_mul_le_of_condExp_le_const (E.ℱPlusPlus_le k)
    (mul_nonneg (by positivity) (dimSumRN_nonneg r n))
    (fun _ ↦ sq_nonneg _) (((E.zSeq_meas k).mono (E.ℱ_le_ℱPlusPlus k)).norm.pow 2)
    ((E.zSeq_memLp k).integrable_norm_pow (by norm_num))
    (fun _ ↦ sq_nonneg _) (hMout_L2.integrable_norm_pow (by norm_num)) hMout_var
  have hz_sm0 : StronglyMeasurable (E.zSeq k) := (E.zSeq_meas k).mono (ℱ.le k)
  have hM_sm0 : StronglyMeasurable Mout :=
    stronglyMeasurable_clm_apply (E.HTilde_meas k)
      ((E.stronglyMeasurable_globalProbe_FPlusPlus k).mono (E.ℱPlusPlus_le k))
  have hu_sm0 : StronglyMeasurable (fun ω ↦ layerProbeU (E.probe k ω)) :=
    (E.stronglyMeasurable_probeU_FPlusPlus k).mono (E.ℱPlusPlus_le k)
  have hξ_sm0 : StronglyMeasurable (fun ω ↦ layerProbeXi (E.probe k ω)) :=
    (E.stronglyMeasurable_probeXi_FPlusPlus k).mono (E.ℱPlusPlus_le k)
  have hXC_sm : ∀ ℓ : Fin L, StronglyMeasurable (fun ω ↦ ‖XC ℓ ω‖ ^ 2) := fun ℓ ↦
    (continuous_corrTermC_hp.comp_stronglyMeasurable
      (((((blockExtract ℓ).continuous.comp_stronglyMeasurable hz_sm0).prodMk
        ((blockExtract ℓ).continuous.comp_stronglyMeasurable hM_sm0)).prodMk
        ((continuous_apply ℓ).comp_stronglyMeasurable hu_sm0)).prodMk
        ((continuous_apply ℓ).comp_stronglyMeasurable hξ_sm0))).norm.pow 2
  have hterm_pt : ∀ (ℓ : Fin L) (ω : Ω), ‖XC ℓ ω‖ ^ 2 ≤
      dimMaxRN r n * (‖E.zSeq k ω ℓ‖ ^ 2 * ‖Mout ω‖ ^ 2) := fun ℓ ω ↦ by
    have hc := norm_corrTermC_sq_le (E.zSeq k ω ℓ) (Mout ω ℓ)
      (isRademacherVec_layerProbeU (E.probe k ω) ℓ)
      (isRademacherVec_layerProbeXi (E.probe k ω) ℓ)
    have hM : ‖Mout ω ℓ‖ ^ 2 ≤ ‖Mout ω‖ ^ 2 := by
      rw [matrixBlockSpace_norm_sq]
      exact Finset.single_le_sum (f := fun i : Fin L ↦ ‖Mout ω i‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
    have h1 := mul_le_mul (mul_le_dimMaxRN r n ℓ) hM (sq_nonneg _) (dimMaxRN_nonneg r n)
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖E.zSeq k ω ℓ‖)
    exact (hc.trans_eq (by ring)).trans (h2.trans_eq (by ring))
  have hXC_int : ∀ ℓ : Fin L, Integrable (fun ω ↦ ‖XC ℓ ω‖ ^ 2) P := fun ℓ ↦ by
    refine (hZ_mul_Mout.1.const_mul (dimMaxRN r n)).mono'
      (hXC_sm ℓ).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hZ : ‖E.zSeq k ω ℓ‖ ^ 2 ≤ ‖E.zSeq k ω‖ ^ 2 := by
      rw [matrixBlockSpace_norm_sq]
      exact Finset.single_le_sum (f := fun i : Fin L ↦ ‖E.zSeq k ω i‖ ^ 2)
        (fun i _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZ (sq_nonneg ‖Mout ω‖))
      (dimMaxRN_nonneg r n)
    exact (hterm_pt ℓ ω).trans (by linarith only [hmul])
  refine ⟨hXC_int, ?_⟩
  have hpt : ∀ ω, ∑ ℓ : Fin L, ‖XC ℓ ω‖ ^ 2 ≤
      dimMaxRN r n * (‖E.zSeq k ω‖ ^ 2 * ‖Mout ω‖ ^ 2) := fun ω ↦ by
    calc ∑ ℓ : Fin L, ‖XC ℓ ω‖ ^ 2
        ≤ ∑ ℓ : Fin L, dimMaxRN r n * (‖E.zSeq k ω ℓ‖ ^ 2 * ‖Mout ω‖ ^ 2) :=
          Finset.sum_le_sum fun ℓ _ ↦ hterm_pt ℓ ω
      _ = dimMaxRN r n * (‖E.zSeq k ω‖ ^ 2 * ‖Mout ω‖ ^ 2) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul, ← matrixBlockSpace_norm_sq]
  have hint_C : Integrable (fun ω ↦ ∑ ℓ : Fin L, ‖XC ℓ ω‖ ^ 2) P :=
    integrable_finsetSum_of_integrable_hp Finset.univ fun ℓ _ ↦ hXC_int ℓ
  have hFPP := condExp_mono (m := E.ℱPlusPlus k) hint_C
    (hZ_mul_Mout.1.const_mul (dimMaxRN r n)) (Eventually.of_forall fun ω ↦ hpt ω)
  have hsm_C := condExp_smul (m₀ := mΩ) (μ := P) (dimMaxRN r n)
    (fun ω ↦ ‖E.zSeq k ω‖ ^ 2 * ‖Mout ω‖ ^ 2) (E.ℱPlusPlus k)
  have hZ_FPP : P[fun ω ↦ ∑ ℓ : Fin L, ‖XC ℓ ω‖ ^ 2 | E.ℱPlusPlus k] ≤ᵐ[P]
      fun ω ↦ (dimMaxRN r n * ((E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) *
        dimSumRN r n)) * ‖E.zSeq k ω‖ ^ 2 := by
    filter_upwards [hFPP, hZ_mul_Mout.2, hsm_C] with ω hf hz hsc
    change _ ≤ P[(dimMaxRN r n) • fun ω' ↦ ‖E.zSeq k ω'‖ ^ 2 * ‖Mout ω'‖ ^ 2 |
      E.ℱPlusPlus k] ω at hf
    rw [hsc, Pi.smul_apply, smul_eq_mul] at hf
    exact hf.trans ((mul_le_mul_of_nonneg_left hz (dimMaxRN_nonneg r n)).trans_eq (by ring))
  have hdown := condExp_mono (m := ℱ k) (integrable_condExp (m := E.ℱPlusPlus k))
    (((E.zSeq_memLp k).integrable_norm_pow (by norm_num)).const_mul _) hZ_FPP
  have htw := condExp_condExp_of_le (E.ℱ_le_ℱPlusPlus k) (E.ℱPlusPlus_le k) (μ := P)
    (f := fun ω ↦ ∑ ℓ : Fin L, ‖XC ℓ ω‖ ^ 2)
  have hcZ : P[fun ω ↦ ‖E.zSeq k ω‖ ^ 2 | ℱ k] = fun ω ↦ ‖E.zSeq k ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le k)
      ((continuous_norm.pow 2).comp_stronglyMeasurable (E.zSeq_meas k))
      ((E.zSeq_memLp k).integrable_norm_pow (by norm_num))
  have hsm2 := condExp_smul (m₀ := mΩ) (μ := P) (dimMaxRN r n *
    ((E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) * dimSumRN r n))
    (fun ω ↦ ‖E.zSeq k ω‖ ^ 2) (ℱ k)
  filter_upwards [hdown, htw, hsm2] with ω hd ht hs2
  rw [← ht]
  have hd' : P[P[fun ω' ↦ ∑ ℓ : Fin L, ‖XC ℓ ω'‖ ^ 2 | E.ℱPlusPlus k] | ℱ k] ω ≤
      P[(dimMaxRN r n * ((E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) *
        dimSumRN r n)) • fun ω' ↦ ‖E.zSeq k ω'‖ ^ 2 | ℱ k] ω := hd
  rw [hs2, Pi.smul_apply, smul_eq_mul, hcZ] at hd'
  exact hd'.trans_eq (by ring)

end BrosExecution

end Papers.arxiv_2605_10288

end
