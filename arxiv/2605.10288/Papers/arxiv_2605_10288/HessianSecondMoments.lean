module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Hengrui Zhang, Boao Kong, Engao Zhang, and Kun Yuan, "BROS: Bias-Corrected Randomized
   Subspaces for Memory-Efficient Single-Loop Bilevel Optimization", arXiv:2605.10288 (v2),
   https://arxiv.org/abs/2605.10288. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_10288.HessianProbeMoments

import Mathlib.Tactic.Positivity

/-!
# Multilayer Bias-Corrected HVP Conditional Second Moment

This module completes the conditional second-moment analysis of Lemma 4(ii) for the multilayer
Rademacher bi-probe corrected
Hessian-vector product estimator $\widehat{\mathcal H[\boldsymbol Z]}^{k+1}$ (`HCorrHat`) of
`BrosExecution` from *BROS: Bias-Corrected Randomized Subspaces for Memory-Efficient Single-Loop
Bilevel Optimization* (`arXiv:2605.10288v2`), proving `condVar_HCorrHat_given_F`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Matrix Matrix.Norms.Frobenius
  RealInnerProductSpace Papers.arxiv_2605_10288

namespace Papers.arxiv_2605_10288

/-! ### 1. Algebraic and Integrability Helpers -/

section HessianHelpers

private lemma continuous_of_prod_l2_lip_hs {A B C : Type*} [SeminormedAddCommGroup A]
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

private lemma norm_sub_sub_sq_le_three_hs {H : Type*} [SeminormedAddCommGroup H] (a b c : H) :
    ‖a - b - c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have htri : ‖a - b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_sub_le (a - b) c).trans (add_le_add (norm_sub_le a b) le_rfl)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

private lemma norm_sum_sq_le_card_mul_sum_sq_hs {ι H : Type*} [SeminormedAddCommGroup H]
    (s : Finset ι) (f : ι → H) : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have htri : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le s f
  have hsq : ‖∑ i ∈ s, f i‖ ^ 2 ≤ (∑ i ∈ s, ‖f i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖f i‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  exact hsq.trans hcs

private lemma integrable_finsetSum_of_integrable_hs {Ω H ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup H] (s : Finset ι) {f : ι → Ω → H}
    (hf : ∀ i ∈ s, Integrable (f i) P) : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero Ω H P
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma memLp_finsetSum_of_memLp_hs {Ω H ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [NormedAddCommGroup H] (s : Finset ι) {f : ι → Ω → H}
    (hf : ∀ i ∈ s, MemLp (f i) 2 P) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end HessianHelpers

namespace BrosExecution

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] [FiniteDimensional ℝ X]
  {L : ℕ} [NeZero L] {m r n : Fin L → ℕ} {hr2 : ∀ ℓ, 2 ≤ r ℓ} {hr : ∀ ℓ, r ℓ ≤ m ℓ}
  {M : BilevelSmoothModel X (MatrixBlockSpace m n)} (E : BrosExecution P ℱ hr2 hr M)

/-! ### 2. Conditional Second Moment of `HCorrHat` -/

/-- Multilayer bias-corrected HVP conditional second-moment bound:
$\mathbb E[\|\widehat{\mathcal H[\boldsymbol Z]}^{k+1} -
\mathcal H(x^k, \boldsymbol Y^k)[\boldsymbol Z^k]\|^2 \mid \mathcal F_k] \le
\Lambda_H \|\boldsymbol Z^k\|^2$. -/
theorem condVar_HCorrHat_given_F (k : ℕ) :
    P[fun ω ↦ ‖E.HCorrHat k ω - M.hessGYY (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ LambdaH L (barCorrCoeffA m r) (barCorrCoeffB m r) (barCorrCoeffC m r)
          (LambdaA (maxProjRatio m r) E.σ_g2 M.L_g1)
          (LambdaB (maxProjRatio m r) (dimMaxRN r n) (dimSumRN r n) E.σ_g2 M.L_g1)
          (LambdaC (maxProjRatio m r) (dimMaxRN r n) (dimSumRN r n) E.σ_g2 M.L_g1) *
        ‖E.zSeq k ω‖ ^ 2 := by
  have hω_pos := projRatio_pos m r
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  let ΔB : Ω → MatrixBlockSpace r n := fun ω ↦
    globalProbeBlock (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω))
  let Mout : Ω → MatrixBlockSpace r n := fun ω ↦ E.HTilde k ω (ΔB ω)
  obtain ⟨hO_sm_L2, hO_off_mean, hO_sum_var⟩ := E.maskedLiftedHVP_offDiag_unbiased_and_sum_var k
  obtain ⟨hXB_int, hB_sum_F⟩ := E.condVar_corrTermBSharp_sum_given_F k
  obtain ⟨hXC_int, hC_sum_F⟩ := E.condVar_corrTermC_sum_given_F k
  let D_blk : ∀ ℓ : Fin L, Ω → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ := fun ℓ ω ↦
    diagCorrHVPBlock (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω)
      (layerProbeU (E.probe k ω)) (layerProbeXi (E.probe k ω)) ℓ
  let μ_blk : ∀ t ℓ : Fin L, Ω → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ := fun t ℓ ω ↦
    hessBlock (M.hessGYY (E.x k ω) (E.ySeq k ω)) ℓ t (E.zSeq k ω t)
  let XB : ∀ ℓ : Fin L, Ω → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ := fun ℓ ω ↦
    corrTermBSharp (E.P_proj k ω ℓ) (E.zSeq k ω ℓ) (Mout ω ℓ)
      (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)
  let XC : ∀ ℓ : Fin L, Ω → Matrix (Fin (m ℓ)) (Fin (n ℓ)) ℝ := fun ℓ ω ↦
    corrTermC (E.zSeq k ω ℓ) (Mout ω ℓ)
      (layerProbeU (E.probe k ω) ℓ) (layerProbeXi (E.probe k ω) ℓ)
  have hμ_meas : ∀ t ℓ : Fin L, StronglyMeasurable[ℱ k] (μ_blk t ℓ) := fun t ℓ ↦
    (blockExtract ℓ).continuous.comp_stronglyMeasurable <|
      isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable <|
        ((continuous_of_prod_l2_lip_hs M.L_g2_pos M.lipschitz_hessGYY).comp_stronglyMeasurable
          ((E.x_meas k).prodMk (E.ySeq_meas k))).prodMk
          ((blockInsert t).continuous.comp_stronglyMeasurable
            ((blockExtract t).continuous.comp_stronglyMeasurable (E.zSeq_meas k)))
  have hμ_L2 : ∀ t ℓ : Fin L, MemLp (μ_blk t ℓ) 2 P := fun t ℓ ↦ by
    have hsm := (hμ_meas t ℓ).mono (ℱ.le k)
    refine ((E.zSeq_memLp k).norm.const_mul M.L_g1).mono' hsm.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hblk : ‖μ_blk t ℓ ω‖ ≤ ‖M.hessGYY (E.x k ω) (E.ySeq k ω)
        (blockInsert t (E.zSeq k ω t))‖ := by
      have h1 : ‖μ_blk t ℓ ω‖ ^ 2 ≤ ‖M.hessGYY (E.x k ω) (E.ySeq k ω)
          (blockInsert t (E.zSeq k ω t))‖ ^ 2 := by
        rw [matrixBlockSpace_norm_sq]
        exact Finset.single_le_sum (f := fun i : Fin L ↦
            ‖M.hessGYY (E.x k ω) (E.ySeq k ω) (blockInsert t (E.zSeq k ω t)) i‖ ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h1
    have h2 := (ContinuousLinearMap.le_opNorm (M.hessGYY (E.x k ω) (E.ySeq k ω))
      (blockInsert t (E.zSeq k ω t))).trans
      (mul_le_mul_of_nonneg_right (M.norm_hessGYY_le _ _) (norm_nonneg _))
    rw [norm_blockInsert] at h2
    have hZ : ‖E.zSeq k ω t‖ ≤ ‖E.zSeq k ω‖ := by
      have h1 : ‖E.zSeq k ω t‖ ^ 2 ≤ ‖E.zSeq k ω‖ ^ 2 := by
        rw [matrixBlockSpace_norm_sq]
        exact Finset.single_le_sum (f := fun i : Fin L ↦ ‖E.zSeq k ω i‖ ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ t)
      exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h1
    exact hblk.trans (h2.trans (mul_le_mul_of_nonneg_left hZ M.L_g1_pos.le))
  have hD_L2 : ∀ ℓ : Fin L, MemLp (D_blk ℓ) 2 P := fun ℓ ↦ by
    have heq : D_blk ℓ = fun ω ↦ (E.HCorrHat k ω) ℓ -
        ∑ t ∈ Finset.univ.erase ℓ,
          maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ :=
      funext fun ω ↦ by simp [D_blk, HCorrHat_def, multilayerCorrHVP_apply]
    rw [heq]
    have hsum_L2 : MemLp (fun ω ↦ ∑ t ∈ Finset.univ.erase ℓ,
        maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ) 2 P :=
      memLp_finsetSum_of_memLp_hs (Finset.univ.erase ℓ) fun t _ ↦ (hO_sm_L2 t ℓ).2
    exact ((blockExtract ℓ).comp_memLp' (E.HCorrHat_memLp k)).sub hsum_L2
  have hD_mean : ∀ ℓ : Fin L, P[fun ω ↦ D_blk ℓ ω - μ_blk ℓ ℓ ω | ℱ k] =ᵐ[P] 0 := fun ℓ ↦ by
    have hH_blk : P[fun ω ↦ (E.HCorrHat k ω) ℓ | ℱ k] =ᵐ[P]
        fun ω ↦ (M.hessGYY (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)) ℓ := by
      have hcomm := (blockExtract ℓ).comp_condExp_comm (m := ℱ k)
        ((E.HCorrHat_memLp k).integrable one_le_two)
      filter_upwards [hcomm, E.condExp_HCorrHat_given_F k] with ω hc hm
      have hc' : blockExtract ℓ (P[E.HCorrHat k | ℱ k] ω) =
          P[fun ω' ↦ (E.HCorrHat k ω') ℓ | ℱ k] ω := hc
      rw [← hc', hm]; rfl
    have hsum_int : Integrable (fun ω ↦ ∑ t ∈ Finset.univ.erase ℓ,
        maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ) P :=
      integrable_finsetSum_of_integrable_hs (Finset.univ.erase ℓ) fun t _ ↦
        (hO_sm_L2 t ℓ).2.integrable one_le_two
    have hsum_eq : (fun ω ↦ ∑ t ∈ Finset.univ.erase ℓ,
        maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ) =
        ∑ t ∈ Finset.univ.erase ℓ,
          fun ω ↦ maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ :=
      funext fun ω ↦ (Finset.sum_apply ω (Finset.univ.erase ℓ)
        fun t ω' ↦ maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ).symm
    have hce_sum := condExp_finsetSum (μ := P) (s := Finset.univ.erase ℓ)
      (f := fun t ω ↦ maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ)
      (fun t _ ↦ (hO_sm_L2 t ℓ).2.integrable one_le_two) (ℱ k)
    have hoff_all : ∀ᵐ ω ∂P, ∀ t ∈ Finset.univ.erase ℓ,
        P[fun ω' ↦ maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ | ℱ k] ω =
          μ_blk t ℓ ω :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun t ht ↦
        hO_off_mean t ℓ (Finset.ne_of_mem_erase ht)
    have hD_pt : (fun ω ↦ D_blk ℓ ω - μ_blk ℓ ℓ ω) =
        ((fun ω ↦ (E.HCorrHat k ω) ℓ) -
          (fun ω ↦ ∑ t ∈ Finset.univ.erase ℓ,
            maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ)) - μ_blk ℓ ℓ :=
      funext fun ω ↦ by simp [D_blk, HCorrHat_def, multilayerCorrHVP_apply]
    have hH_blk_int : Integrable (fun ω ↦ (E.HCorrHat k ω) ℓ) P :=
      ((blockExtract ℓ).comp_memLp' (E.HCorrHat_memLp k)).integrable one_le_two
    have hsub1 := condExp_sub hH_blk_int hsum_int (ℱ k)
    have hsub2 := condExp_sub (hH_blk_int.sub hsum_int)
      ((hμ_L2 ℓ ℓ).integrable one_le_two) (ℱ k)
    have hc_μ := condExp_of_stronglyMeasurable (ℱ.le k) (hμ_meas ℓ ℓ)
      ((hμ_L2 ℓ ℓ).integrable one_le_two)
    rw [hD_pt]
    filter_upwards [hsub2, hsub1, hH_blk, hoff_all, hce_sum] with ω hs2 hs1 hHb hoff hcs
    change P[((fun ω' ↦ (E.HCorrHat k ω') ℓ) -
      fun ω' ↦ ∑ t ∈ Finset.univ.erase ℓ,
        maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ) -
      μ_blk ℓ ℓ | ℱ k] ω = 0
    have htot : ((M.hessGYY (E.x k ω) (E.ySeq k ω)) (E.zSeq k ω)).ofLp ℓ =
        μ_blk ℓ ℓ ω + ∑ t ∈ Finset.univ.erase ℓ, μ_blk t ℓ ω := by
      have h0 := (hessBlock_sum_eq_apply (M.hessGYY (E.x k ω) (E.ySeq k ω)) (E.zSeq k ω) ℓ).symm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ)] at h0
      exact h0
    rw [hs2, Pi.sub_apply, hs1, Pi.sub_apply, hHb, hc_μ, hsum_eq, hcs, Finset.sum_apply,
      Finset.sum_congr rfl fun t ht ↦ hoff t ht, htot]
    abel
  have hD_contr : ∀ ℓ : Fin L,
      P[fun ω ↦ ‖D_blk ℓ ω - μ_blk ℓ ℓ ω‖ ^ 2 | ℱ k] ≤ᵐ[P] P[fun ω ↦ ‖D_blk ℓ ω‖ ^ 2 | ℱ k] :=
    fun ℓ ↦ condExp_norm_sub_sq_le (ℱ.le k) (hD_L2 ℓ) (hμ_meas ℓ ℓ) (hμ_L2 ℓ ℓ) (hD_mean ℓ)
  have hOff_contr : ∀ ℓ : Fin L, ∀ t ∈ Finset.univ.erase ℓ,
      P[fun ω ↦ ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ -
        μ_blk t ℓ ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
        P[fun ω ↦ ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ‖ ^ 2 | ℱ k] :=
    fun ℓ t ht ↦ by
      have hne := Finset.ne_of_mem_erase ht
      have hsub := condExp_sub ((hO_sm_L2 t ℓ).2.integrable one_le_two)
        ((hμ_L2 t ℓ).integrable one_le_two) (ℱ k)
      have hc := condExp_of_stronglyMeasurable (ℱ.le k) (hμ_meas t ℓ)
        ((hμ_L2 t ℓ).integrable one_le_two)
      have hzero : P[fun ω ↦ maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ -
          μ_blk t ℓ ω | ℱ k] =ᵐ[P] 0 := by
        filter_upwards [hsub, hO_off_mean t ℓ hne] with ω hs hm
        change P[(fun ω' ↦ maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ) -
          μ_blk t ℓ | ℱ k] ω = 0
        rw [hs, Pi.sub_apply, hc, hm, sub_self]
      exact condExp_norm_sub_sq_le (ℱ.le k) (hO_sm_L2 t ℓ).2 (hμ_meas t ℓ) (hμ_L2 t ℓ) hzero
  have hD_int : ∀ ℓ : Fin L, Integrable (fun ω ↦ ‖D_blk ℓ ω‖ ^ 2) P := fun ℓ ↦
    (hD_L2 ℓ).integrable_norm_pow (by norm_num)
  have hD_err_int : ∀ ℓ : Fin L, Integrable (fun ω ↦ ‖D_blk ℓ ω - μ_blk ℓ ℓ ω‖ ^ 2) P := fun ℓ ↦
    ((hD_L2 ℓ).sub (hμ_L2 ℓ ℓ)).integrable_norm_pow (by norm_num)
  have hOff_err_int : ∀ t ℓ : Fin L,
      Integrable (fun ω ↦ ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ -
        μ_blk t ℓ ω‖ ^ 2) P := fun t ℓ ↦
    ((hO_sm_L2 t ℓ).2.sub (hμ_L2 t ℓ)).integrable_norm_pow (by norm_num)
  have hH_norm_pt : ∀ ω, ‖E.HCorrHat k ω - M.hessGYY (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)‖ ^ 2 ≤
      (L : ℝ) * ∑ ℓ : Fin L, (‖D_blk ℓ ω - μ_blk ℓ ℓ ω‖ ^ 2 +
        ∑ t ∈ Finset.univ.erase ℓ,
          ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ - μ_blk t ℓ ω‖ ^ 2) :=
    fun ω ↦ by
      rw [matrixBlockSpace_norm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ _ ↦ ?_
      have hblk_eq : (E.HCorrHat k ω - M.hessGYY (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)) ℓ =
          ∑ t : Fin L, (if t = ℓ then D_blk ℓ ω - μ_blk ℓ ℓ ω
            else maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ - μ_blk t ℓ ω) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ)]; simp only [↓reduceIte]
        have hs2 : ∑ t ∈ Finset.univ.erase ℓ, (if t = ℓ then D_blk ℓ ω - μ_blk ℓ ℓ ω
            else maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ - μ_blk t ℓ ω) =
            ∑ t ∈ Finset.univ.erase ℓ,
              (maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ - μ_blk t ℓ ω) :=
          Finset.sum_congr rfl fun t ht ↦ by simp [Finset.ne_of_mem_erase ht]
        have htot : (M.hessGYY (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)).ofLp ℓ =
            μ_blk ℓ ℓ ω + ∑ t ∈ Finset.univ.erase ℓ, μ_blk t ℓ ω := by
          have h0 := (hessBlock_sum_eq_apply (M.hessGYY (E.x k ω) (E.ySeq k ω))
            (E.zSeq k ω) ℓ).symm
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ)] at h0
          exact h0
        rw [hs2, PiLp.sub_apply, HCorrHat_def, multilayerCorrHVP_apply, htot,
          Finset.sum_sub_distrib]
        dsimp only [D_blk]; abel
      have hcs := norm_sum_sq_le_card_mul_sum_sq_hs Finset.univ (fun t : Fin L ↦
        if t = ℓ then D_blk ℓ ω - μ_blk ℓ ℓ ω
        else maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ - μ_blk t ℓ ω)
      rw [← hblk_eq, Finset.card_fin] at hcs
      refine hcs.trans_eq ?_
      congr 1
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ℓ)]; simp only [↓reduceIte]
      congr 1
      exact Finset.sum_congr rfl fun t ht ↦ by simp [Finset.ne_of_mem_erase ht]
  have hD_pt : ∀ ℓ ω, ‖D_blk ℓ ω‖ ^ 2 ≤
      3 * barCorrCoeffA m r ^ 2 * ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω)
          (E.HTilde k ω) ℓ ℓ‖ ^ 2 +
        3 * barCorrCoeffB m r ^ 2 * ‖XB ℓ ω‖ ^ 2 +
        3 * barCorrCoeffC m r ^ 2 * ‖XC ℓ ω‖ ^ 2 := fun ℓ ω ↦ by
    have htri := norm_sub_sub_sq_le_three_hs
      (corrCoeffA (m ℓ) (r ℓ) • maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) ℓ ℓ)
      (corrCoeffB (m ℓ) (r ℓ) • XB ℓ ω) (corrCoeffC (m ℓ) (r ℓ) • XC ℓ ω)
    have hA_c : ‖corrCoeffA (m ℓ) (r ℓ) • maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω)
        (E.HTilde k ω) ℓ ℓ‖ ^ 2 ≤
        barCorrCoeffA m r ^ 2 * ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω)
          (E.HTilde k ω) ℓ ℓ‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (corrCoeffA_pos (hr2 ℓ) (hr ℓ)).le, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (corrCoeffA_pos (hr2 ℓ) (hr ℓ)).le
        (corrCoeffA_le_barCorrCoeffA m r ℓ) 2) (sq_nonneg _)
    have hB_c : ‖corrCoeffB (m ℓ) (r ℓ) • XB ℓ ω‖ ^ 2 ≤
        barCorrCoeffB m r ^ 2 * ‖XB ℓ ω‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (corrCoeffB_nonneg (hr2 ℓ) (hr ℓ)), mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (corrCoeffB_nonneg (hr2 ℓ) (hr ℓ))
        (corrCoeffB_le_barCorrCoeffB m r ℓ) 2) (sq_nonneg _)
    have hC_c : ‖corrCoeffC (m ℓ) (r ℓ) • XC ℓ ω‖ ^ 2 ≤
        barCorrCoeffC m r ^ 2 * ‖XC ℓ ω‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (corrCoeffC_nonneg (hr2 ℓ) (hr ℓ)), mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (corrCoeffC_nonneg (hr2 ℓ) (hr ℓ))
        (corrCoeffC_le_barCorrCoeffC m r ℓ) 2) (sq_nonneg _)
    change ‖corrCoeffA (m ℓ) (r ℓ) • maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω)
        (E.HTilde k ω) ℓ ℓ - corrCoeffB (m ℓ) (r ℓ) • XB ℓ ω -
        corrCoeffC (m ℓ) (r ℓ) • XC ℓ ω‖ ^ 2 ≤ _
    linarith only [htri, hA_c, hB_c, hC_c]
  have hRHS_int : Integrable (fun ω ↦ (L : ℝ) * ∑ ℓ : Fin L, (‖D_blk ℓ ω - μ_blk ℓ ℓ ω‖ ^ 2 +
      ∑ t ∈ Finset.univ.erase ℓ,
        ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ - μ_blk t ℓ ω‖ ^ 2))
      P :=
    (integrable_finsetSum_of_integrable_hs Finset.univ fun ℓ _ ↦ (hD_err_int ℓ).add
      (integrable_finsetSum_of_integrable_hs (Finset.univ.erase ℓ) fun t _ ↦
        hOff_err_int t ℓ)).const_mul (L : ℝ)
  have hH_det_meas : StronglyMeasurable
      (fun ω ↦ M.hessGYY (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)) :=
    isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
      (((continuous_of_prod_l2_lip_hs M.L_g2_pos M.lipschitz_hessGYY).comp_stronglyMeasurable
        (((E.x_meas k).mono (ℱ.le k)).prodMk ((E.ySeq_meas k).mono (ℱ.le k)))).prodMk
        ((E.zSeq_meas k).mono (ℱ.le k)))
  have hH_det_L2 : MemLp (fun ω ↦ M.hessGYY (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)) 2 P :=
    ((E.zSeq_memLp k).norm.const_mul M.L_g1).mono' hH_det_meas.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (M.norm_hessGYY_le _ _) (norm_nonneg _)))
  have hH_err_int : Integrable
      (fun ω ↦ ‖E.HCorrHat k ω - M.hessGYY (E.x k ω) (E.ySeq k ω) (E.zSeq k ω)‖ ^ 2) P :=
    ((E.HCorrHat_memLp k).sub hH_det_L2).integrable_norm_pow (by norm_num)
  have hmono_H := condExp_mono (m := ℱ k) hH_err_int hRHS_int (Eventually.of_forall hH_norm_pt)
  have hsm_L := condExp_smul (m₀ := mΩ) (μ := P) (L : ℝ) (fun ω ↦ ∑ ℓ : Fin L,
      (‖D_blk ℓ ω - μ_blk ℓ ℓ ω‖ ^ 2 + ∑ t ∈ Finset.univ.erase ℓ,
        ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ - μ_blk t ℓ ω‖ ^ 2)) (ℱ k)
  have hall_D_contr : ∀ᵐ ω ∂P, ∀ ℓ : Fin L,
      P[fun ω' ↦ ‖D_blk ℓ ω' - μ_blk ℓ ℓ ω'‖ ^ 2 | ℱ k] ω ≤
        P[fun ω' ↦ ‖D_blk ℓ ω'‖ ^ 2 | ℱ k] ω := ae_all_iff.mpr hD_contr
  have hall_Off_contr : ∀ᵐ ω ∂P, ∀ ℓ : Fin L, ∀ t ∈ Finset.univ.erase ℓ,
      P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ -
        μ_blk t ℓ ω'‖ ^ 2 | ℱ k] ω ≤
        P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 |
          ℱ k] ω :=
    ae_all_iff.mpr fun ℓ ↦ (ae_ball_iff (Finset.countable_toSet _)).mpr fun t ht ↦ hOff_contr ℓ t ht
  have hall_D_pt : ∀ ℓ : Fin L, P[fun ω ↦ ‖D_blk ℓ ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ 3 * barCorrCoeffA m r ^ 2 *
          P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') ℓ ℓ‖ ^ 2 |
            ℱ k] ω +
        3 * barCorrCoeffB m r ^ 2 * P[fun ω' ↦ ‖XB ℓ ω'‖ ^ 2 | ℱ k] ω +
        3 * barCorrCoeffC m r ^ 2 * P[fun ω' ↦ ‖XC ℓ ω'‖ ^ 2 | ℱ k] ω := fun ℓ ↦ by
    have hrhs_i : Integrable (fun ω ↦
        3 * barCorrCoeffA m r ^ 2 *
          ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) ℓ ℓ‖ ^ 2 +
        3 * barCorrCoeffB m r ^ 2 * ‖XB ℓ ω‖ ^ 2 +
        3 * barCorrCoeffC m r ^ 2 * ‖XC ℓ ω‖ ^ 2) P :=
      ((((hO_sm_L2 ℓ ℓ).2.integrable_norm_pow (by norm_num)).const_mul _).add
        ((hXB_int ℓ).const_mul _)).add ((hXC_int ℓ).const_mul _)
    have hm := condExp_mono (m := ℱ k) (hD_int ℓ) hrhs_i (Eventually.of_forall (hD_pt ℓ))
    have ha1 := condExp_add
      ((((hO_sm_L2 ℓ ℓ).2.integrable_norm_pow (by norm_num)).smul (3 * barCorrCoeffA m r ^ 2)))
      ((hXB_int ℓ).smul (3 * barCorrCoeffB m r ^ 2)) (ℱ k)
    have ha2 := condExp_add
      (((((hO_sm_L2 ℓ ℓ).2.integrable_norm_pow (by norm_num)).smul
          (3 * barCorrCoeffA m r ^ 2))).add ((hXB_int ℓ).smul (3 * barCorrCoeffB m r ^ 2)))
      ((hXC_int ℓ).smul (3 * barCorrCoeffC m r ^ 2)) (ℱ k)
    have hsA := condExp_smul (m₀ := mΩ) (μ := P) (3 * barCorrCoeffA m r ^ 2)
      (fun ω ↦ ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) ℓ ℓ‖ ^ 2) (ℱ k)
    have hsB := condExp_smul (m₀ := mΩ) (μ := P) (3 * barCorrCoeffB m r ^ 2)
      (fun ω ↦ ‖XB ℓ ω‖ ^ 2) (ℱ k)
    have hsC := condExp_smul (m₀ := mΩ) (μ := P) (3 * barCorrCoeffC m r ^ 2)
      (fun ω ↦ ‖XC ℓ ω‖ ^ 2) (ℱ k)
    filter_upwards [hm, ha1, ha2, hsA, hsB, hsC] with ω hω h1 h2 sA sB sC
    change _ ≤ P[((3 * barCorrCoeffA m r ^ 2) • fun ω' ↦
        ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') ℓ ℓ‖ ^ 2) +
      ((3 * barCorrCoeffB m r ^ 2) • fun ω' ↦ ‖XB ℓ ω'‖ ^ 2) +
      ((3 * barCorrCoeffC m r ^ 2) • fun ω' ↦ ‖XC ℓ ω'‖ ^ 2) | ℱ k] ω at hω
    rwa [h2, Pi.add_apply, h1, Pi.add_apply, sA, sB, sC, Pi.smul_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hω
  have hall_D_pt : ∀ᵐ ω ∂P, ∀ ℓ : Fin L, P[fun ω' ↦ ‖D_blk ℓ ω'‖ ^ 2 | ℱ k] ω ≤
      3 * barCorrCoeffA m r ^ 2 *
          P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') ℓ ℓ‖ ^ 2 |
            ℱ k] ω +
        3 * barCorrCoeffB m r ^ 2 * P[fun ω' ↦ ‖XB ℓ ω'‖ ^ 2 | ℱ k] ω +
        3 * barCorrCoeffC m r ^ 2 * P[fun ω' ↦ ‖XC ℓ ω'‖ ^ 2 | ℱ k] ω :=
    ae_all_iff.mpr hall_D_pt
  have hce_outer := condExp_finsetSum (μ := P) (s := Finset.univ)
    (f := fun ℓ ω ↦ ‖D_blk ℓ ω - μ_blk ℓ ℓ ω‖ ^ 2 + ∑ t ∈ Finset.univ.erase ℓ,
      ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ - μ_blk t ℓ ω‖ ^ 2)
    (fun ℓ _ ↦ (hD_err_int ℓ).add
      (integrable_finsetSum_of_integrable_hs (Finset.univ.erase ℓ) fun t _ ↦ hOff_err_int t ℓ))
    (ℱ k)
  have hce_mid : ∀ ℓ : Fin L, P[fun ω ↦ ‖D_blk ℓ ω - μ_blk ℓ ℓ ω‖ ^ 2 +
      ∑ t ∈ Finset.univ.erase ℓ,
        ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ - μ_blk t ℓ ω‖ ^ 2 |
      ℱ k] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ ‖D_blk ℓ ω' - μ_blk ℓ ℓ ω'‖ ^ 2 | ℱ k] ω +
        ∑ t ∈ Finset.univ.erase ℓ,
          P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ -
            μ_blk t ℓ ω'‖ ^ 2 | ℱ k] ω := fun ℓ ↦ by
    have ha := condExp_add (hD_err_int ℓ)
      (integrable_finsetSum_of_integrable_hs (Finset.univ.erase ℓ) fun t _ ↦ hOff_err_int t ℓ)
      (ℱ k)
    have hs := condExp_finsetSum (μ := P) (s := Finset.univ.erase ℓ)
      (f := fun t ω ↦ ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ -
        μ_blk t ℓ ω‖ ^ 2)
      (fun t _ ↦ hOff_err_int t ℓ) (ℱ k)
    have hsum_fn : (fun ω ↦ ∑ t ∈ Finset.univ.erase ℓ,
        ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ - μ_blk t ℓ ω‖ ^ 2) =
        ∑ t ∈ Finset.univ.erase ℓ, fun ω ↦
          ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ - μ_blk t ℓ ω‖ ^ 2 :=
      funext fun ω ↦ (Finset.sum_apply ω (Finset.univ.erase ℓ) fun t ω' ↦
        ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ -
          μ_blk t ℓ ω'‖ ^ 2).symm
    filter_upwards [ha, hs] with ω h1 h2
    change P[(fun ω' ↦ ‖D_blk ℓ ω' - μ_blk ℓ ℓ ω'‖ ^ 2) +
      fun ω' ↦ ∑ t ∈ Finset.univ.erase ℓ,
        ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ -
          μ_blk t ℓ ω'‖ ^ 2 | ℱ k] ω = _
    rw [h1, Pi.add_apply, hsum_fn, h2, Finset.sum_apply]
  have hall_ce_mid : ∀ᵐ ω ∂P, ∀ ℓ : Fin L,
      P[fun ω' ↦ ‖D_blk ℓ ω' - μ_blk ℓ ℓ ω'‖ ^ 2 + ∑ t ∈ Finset.univ.erase ℓ,
        ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ - μ_blk t ℓ ω'‖ ^ 2 |
        ℱ k] ω =
        P[fun ω' ↦ ‖D_blk ℓ ω' - μ_blk ℓ ℓ ω'‖ ^ 2 | ℱ k] ω +
          ∑ t ∈ Finset.univ.erase ℓ,
            P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ -
              μ_blk t ℓ ω'‖ ^ 2 | ℱ k] ω :=
    ae_all_iff.mpr hce_mid
  have hce_XB := condExp_finsetSum (μ := P) (s := Finset.univ)
    (f := fun ℓ ω ↦ ‖XB ℓ ω‖ ^ 2) (fun ℓ _ ↦ hXB_int ℓ) (ℱ k)
  have hce_XC := condExp_finsetSum (μ := P) (s := Finset.univ)
    (f := fun ℓ ω ↦ ‖XC ℓ ω‖ ^ 2) (fun ℓ _ ↦ hXC_int ℓ) (ℱ k)
  have hce_O_all : ∀ᵐ ω ∂P, ∀ t : Fin L,
      P[fun ω' ↦ ∑ ℓ : Fin L,
        ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 | ℱ k] ω =
      ∑ ℓ : Fin L,
        P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 |
          ℱ k] ω := by
    refine ae_all_iff.mpr fun t ↦ ?_
    have h1 := condExp_finsetSum (μ := P) (s := Finset.univ)
      (f := fun ℓ ω ↦ ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ‖ ^ 2)
      (fun ℓ _ ↦ (hO_sm_L2 t ℓ).2.integrable_norm_pow (by norm_num)) (ℱ k)
    have hsum_fn : (fun ω ↦ ∑ ℓ : Fin L,
        ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ‖ ^ 2) =
        ∑ ℓ : Fin L, fun ω ↦
          ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ‖ ^ 2 :=
      funext fun ω ↦ (Finset.sum_apply ω Finset.univ fun ℓ ω' ↦
        ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2).symm
    filter_upwards [h1] with ω hω
    rw [hsum_fn, hω, Finset.sum_apply]
  have hall_O_sum_var : ∀ᵐ ω ∂P, ∀ t : Fin L,
      P[fun ω' ↦ ∑ ℓ : Fin L,
        ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 | ℱ k] ω ≤
      projRatio m r * (E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) * ‖E.zSeq k ω t‖ ^ 2 :=
    ae_all_iff.mpr hO_sum_var
  have hall_O_nn : ∀ᵐ ω ∂P, ∀ t ℓ : Fin L,
      0 ≤ P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 |
        ℱ k] ω :=
    ae_all_iff.mpr fun t ↦ ae_all_iff.mpr fun ℓ ↦
      condExp_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
  have houter_fn : (fun ω ↦ ∑ ℓ : Fin L, (‖D_blk ℓ ω - μ_blk ℓ ℓ ω‖ ^ 2 +
      ∑ t ∈ Finset.univ.erase ℓ,
        ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ - μ_blk t ℓ ω‖ ^ 2)) =
      ∑ ℓ : Fin L, fun ω ↦ ‖D_blk ℓ ω - μ_blk ℓ ℓ ω‖ ^ 2 + ∑ t ∈ Finset.univ.erase ℓ,
        ‖maskedLiftedHVP (E.P_proj k ω) (E.zSeq k ω) (E.HTilde k ω) t ℓ - μ_blk t ℓ ω‖ ^ 2 :=
    funext fun ω ↦ (Finset.sum_apply ω Finset.univ fun ℓ ω' ↦
      ‖D_blk ℓ ω' - μ_blk ℓ ℓ ω'‖ ^ 2 + ∑ t ∈ Finset.univ.erase ℓ,
        ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ -
          μ_blk t ℓ ω'‖ ^ 2).symm
  have hXB_fn : (fun ω ↦ ∑ ℓ : Fin L, ‖XB ℓ ω‖ ^ 2) = ∑ ℓ : Fin L, fun ω ↦ ‖XB ℓ ω‖ ^ 2 :=
    funext fun ω ↦ (Finset.sum_apply ω Finset.univ fun ℓ ω' ↦ ‖XB ℓ ω'‖ ^ 2).symm
  have hXC_fn : (fun ω ↦ ∑ ℓ : Fin L, ‖XC ℓ ω‖ ^ 2) = ∑ ℓ : Fin L, fun ω ↦ ‖XC ℓ ω‖ ^ 2 :=
    funext fun ω ↦ (Finset.sum_apply ω Finset.univ fun ℓ ω' ↦ ‖XC ℓ ω'‖ ^ 2).symm
  filter_upwards [hmono_H, hall_ce_mid, hall_D_contr, hall_Off_contr, hall_D_pt,
    hB_sum_F, hC_sum_F, hce_O_all, hall_O_sum_var, hall_O_nn,
    hsm_L, hce_outer, hce_XB, hce_XC]
    with ω hmh hcm hcD hcOff hDp hB_f hC_f hceO hOvar hOnn hsm_L' hce_outer' hce_XB' hce_XC'
  change P[(L : ℝ) • fun ω' ↦ ∑ ℓ : Fin L, (‖D_blk ℓ ω' - μ_blk ℓ ℓ ω'‖ ^ 2 +
      ∑ t ∈ Finset.univ.erase ℓ,
        ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ - μ_blk t ℓ ω'‖ ^ 2) |
    ℱ k] ω = _ at hsm_L'
  have hce_outer'' : P[fun ω' ↦ ∑ ℓ : Fin L, (‖D_blk ℓ ω' - μ_blk ℓ ℓ ω'‖ ^ 2 +
      ∑ t ∈ Finset.univ.erase ℓ,
        ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ - μ_blk t ℓ ω'‖ ^ 2) |
      ℱ k] ω =
      ∑ ℓ : Fin L, P[fun ω' ↦ ‖D_blk ℓ ω' - μ_blk ℓ ℓ ω'‖ ^ 2 +
        ∑ t ∈ Finset.univ.erase ℓ,
          ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ -
            μ_blk t ℓ ω'‖ ^ 2 | ℱ k] ω := by
    rw [houter_fn, hce_outer', Finset.sum_apply]
  rw [Pi.smul_apply, smul_eq_mul, hce_outer''] at hsm_L'
  rw [hXB_fn, hce_XB', Finset.sum_apply] at hB_f
  rw [hXC_fn, hce_XC', Finset.sum_apply] at hC_f
  have h1 : P[fun ω' ↦ ‖E.HCorrHat k ω' - M.hessGYY (E.x k ω') (E.ySeq k ω') (E.zSeq k ω')‖ ^ 2 |
      ℱ k] ω ≤
      (L : ℝ) * ∑ ℓ : Fin L, (P[fun ω' ↦ ‖D_blk ℓ ω' - μ_blk ℓ ℓ ω'‖ ^ 2 | ℱ k] ω +
        ∑ t ∈ Finset.univ.erase ℓ, P[fun ω' ↦
          ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ -
            μ_blk t ℓ ω'‖ ^ 2 | ℱ k] ω) := by
    refine hmh.trans (hsm_L'.le.trans_eq (congrArg ((L : ℝ) * ·) ?_))
    exact Finset.sum_congr rfl fun ℓ _ ↦ hcm ℓ
  have h2 : ∑ ℓ : Fin L, (P[fun ω' ↦ ‖D_blk ℓ ω' - μ_blk ℓ ℓ ω'‖ ^ 2 | ℱ k] ω +
        ∑ t ∈ Finset.univ.erase ℓ, P[fun ω' ↦
          ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ -
            μ_blk t ℓ ω'‖ ^ 2 | ℱ k] ω) ≤
      ∑ ℓ : Fin L, (3 * barCorrCoeffA m r ^ 2 *
          P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') ℓ ℓ‖ ^ 2 |
            ℱ k] ω +
        ∑ t ∈ Finset.univ.erase ℓ,
          P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 |
            ℱ k] ω +
        3 * barCorrCoeffB m r ^ 2 * P[fun ω' ↦ ‖XB ℓ ω'‖ ^ 2 | ℱ k] ω +
        3 * barCorrCoeffC m r ^ 2 * P[fun ω' ↦ ‖XC ℓ ω'‖ ^ 2 | ℱ k] ω) := by
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    have hd_sum := (hcD ℓ).trans (hDp ℓ)
    have hoff_sum : ∑ t ∈ Finset.univ.erase ℓ, P[fun ω' ↦
          ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ -
            μ_blk t ℓ ω'‖ ^ 2 | ℱ k] ω ≤
        ∑ t ∈ Finset.univ.erase ℓ, P[fun ω' ↦
          ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 | ℱ k] ω :=
      Finset.sum_le_sum fun t ht ↦ hcOff ℓ t ht
    linarith only [hd_sum, hoff_sum]
  have hO_part : ∑ ℓ : Fin L, (3 * barCorrCoeffA m r ^ 2 *
          P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') ℓ ℓ‖ ^ 2 |
            ℱ k] ω +
        ∑ t ∈ Finset.univ.erase ℓ,
          P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 |
            ℱ k] ω) ≤
      (1 + 3 * barCorrCoeffA m r ^ 2) *
        (projRatio m r * (E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) * ‖E.zSeq k ω‖ ^ 2) := by
    have hdiag_le : ∑ ℓ : Fin L,
        P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') ℓ ℓ‖ ^ 2 |
          ℱ k] ω ≤
        ∑ t : Fin L, ∑ ℓ : Fin L,
          P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 |
            ℱ k] ω := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun ℓ _ ↦
        Finset.single_le_sum (fun t _ ↦ hOnn t ℓ) (Finset.mem_univ ℓ)
    have hoff_le : ∑ ℓ : Fin L, ∑ t ∈ Finset.univ.erase ℓ,
        P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 |
          ℱ k] ω ≤
        ∑ t : Fin L, ∑ ℓ : Fin L,
          P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 |
            ℱ k] ω := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun ℓ _ ↦
        Finset.sum_le_univ_sum_of_nonneg fun t ↦ hOnn t ℓ
    have hdouble_le : ∑ t : Fin L, ∑ ℓ : Fin L,
        P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 |
          ℱ k] ω ≤
        projRatio m r * (E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) * ‖E.zSeq k ω‖ ^ 2 := by
      calc ∑ t : Fin L, ∑ ℓ : Fin L, P[fun ω' ↦
            ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 | ℱ k] ω
          = ∑ t : Fin L, P[fun ω' ↦ ∑ ℓ : Fin L,
              ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 |
              ℱ k] ω := Finset.sum_congr rfl fun t _ ↦ (hceO t).symm
        _ ≤ ∑ t : Fin L, projRatio m r * (E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) *
              ‖E.zSeq k ω t‖ ^ 2 := Finset.sum_le_sum fun t _ ↦ hOvar t
        _ = projRatio m r * (E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) * ‖E.zSeq k ω‖ ^ 2 := by
            rw [← Finset.mul_sum, ← matrixBlockSpace_norm_sq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hm1 := mul_le_mul_of_nonneg_left hdiag_le (by positivity : 0 ≤ 3 * barCorrCoeffA m r ^ 2)
    have htot := add_le_add hm1 hoff_le
    have hcomb : 3 * barCorrCoeffA m r ^ 2 *
          (∑ t : Fin L, ∑ ℓ : Fin L, P[fun ω' ↦
            ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 | ℱ k] ω) +
        (∑ t : Fin L, ∑ ℓ : Fin L, P[fun ω' ↦
          ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 | ℱ k] ω) =
        (1 + 3 * barCorrCoeffA m r ^ 2) *
          (∑ t : Fin L, ∑ ℓ : Fin L, P[fun ω' ↦
            ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 | ℱ k] ω) := by
      ring
    exact htot.trans (hcomb.le.trans (mul_le_mul_of_nonneg_left hdouble_le (by positivity)))
  have hsum_split : ∑ ℓ : Fin L, (3 * barCorrCoeffA m r ^ 2 *
          P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') ℓ ℓ‖ ^ 2 |
            ℱ k] ω +
        ∑ t ∈ Finset.univ.erase ℓ,
          P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 |
            ℱ k] ω +
        3 * barCorrCoeffB m r ^ 2 * P[fun ω' ↦ ‖XB ℓ ω'‖ ^ 2 | ℱ k] ω +
        3 * barCorrCoeffC m r ^ 2 * P[fun ω' ↦ ‖XC ℓ ω'‖ ^ 2 | ℱ k] ω) =
      (∑ ℓ : Fin L, (3 * barCorrCoeffA m r ^ 2 *
          P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') ℓ ℓ‖ ^ 2 |
            ℱ k] ω +
        ∑ t ∈ Finset.univ.erase ℓ,
          P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 |
            ℱ k] ω)) +
      3 * barCorrCoeffB m r ^ 2 * (∑ ℓ : Fin L, P[fun ω' ↦ ‖XB ℓ ω'‖ ^ 2 | ℱ k] ω) +
      3 * barCorrCoeffC m r ^ 2 * (∑ ℓ : Fin L, P[fun ω' ↦ ‖XC ℓ ω'‖ ^ 2 | ℱ k] ω) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hB_half : projRatio m r * dimMaxRN r n * dimSumRN r n *
      (E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) * ‖E.zSeq k ω‖ ^ 2 ≤
      LambdaB (maxProjRatio m r) (dimMaxRN r n) (dimSumRN r n) E.σ_g2 M.L_g1 *
        ‖E.zSeq k ω‖ ^ 2 := by
    rw [LambdaB_def, E.maxProjRatio_eq_projRatio]
    have hnn : 0 ≤ projRatio m r * dimMaxRN r n * dimSumRN r n *
        (E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) * ‖E.zSeq k ω‖ ^ 2 := by
      have := dimMaxRN_nonneg r n; have := dimSumRN_nonneg r n; positivity
    linarith only [hnn]
  have hC_half : dimMaxRN r n * dimSumRN r n *
      (E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) * ‖E.zSeq k ω‖ ^ 2 ≤
      LambdaC (maxProjRatio m r) (dimMaxRN r n) (dimSumRN r n) E.σ_g2 M.L_g1 *
        ‖E.zSeq k ω‖ ^ 2 := by
    rw [LambdaC_def, E.maxProjRatio_eq_projRatio]
    have hnn : 0 ≤ dimMaxRN r n * dimSumRN r n *
        (E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) * ‖E.zSeq k ω‖ ^ 2 := by
      have := dimMaxRN_nonneg r n; have := dimSumRN_nonneg r n; positivity
    linarith only [hnn]
  have hA_half : projRatio m r * (E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) * ‖E.zSeq k ω‖ ^ 2 ≤
      LambdaA (maxProjRatio m r) E.σ_g2 M.L_g1 * ‖E.zSeq k ω‖ ^ 2 := by
    rw [LambdaA_def, E.maxProjRatio_eq_projRatio]
    have hnn : 0 ≤ projRatio m r * (E.σ_g2 ^ 2 + projRatio m r ^ 2 * M.L_g1 ^ 2) *
        ‖E.zSeq k ω‖ ^ 2 := by positivity
    linarith only [hnn]
  have hcomb_B := mul_le_mul_of_nonneg_left (hB_f.trans hB_half)
    (by positivity : 0 ≤ 3 * barCorrCoeffB m r ^ 2)
  have hcomb_C := mul_le_mul_of_nonneg_left (hC_f.trans hC_half)
    (by positivity : 0 ≤ 3 * barCorrCoeffC m r ^ 2)
  have hcomb_A := hO_part.trans (mul_le_mul_of_nonneg_left hA_half (by positivity))
  have h3 : (L : ℝ) * (∑ ℓ : Fin L, (3 * barCorrCoeffA m r ^ 2 *
        P[fun ω' ↦ ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') ℓ ℓ‖ ^ 2 |
          ℱ k] ω +
      ∑ t ∈ Finset.univ.erase ℓ, P[fun ω' ↦
        ‖maskedLiftedHVP (E.P_proj k ω') (E.zSeq k ω') (E.HTilde k ω') t ℓ‖ ^ 2 | ℱ k] ω +
      3 * barCorrCoeffB m r ^ 2 * P[fun ω' ↦ ‖XB ℓ ω'‖ ^ 2 | ℱ k] ω +
      3 * barCorrCoeffC m r ^ 2 * P[fun ω' ↦ ‖XC ℓ ω'‖ ^ 2 | ℱ k] ω)) ≤
      LambdaH L (barCorrCoeffA m r) (barCorrCoeffB m r) (barCorrCoeffC m r)
          (LambdaA (maxProjRatio m r) E.σ_g2 M.L_g1)
          (LambdaB (maxProjRatio m r) (dimMaxRN r n) (dimSumRN r n) E.σ_g2 M.L_g1)
          (LambdaC (maxProjRatio m r) (dimMaxRN r n) (dimSumRN r n) E.σ_g2 M.L_g1) *
        ‖E.zSeq k ω‖ ^ 2 := by
    rw [hsum_split, LambdaH_def]
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hcomb_A hcomb_B) hcomb_C)
      hL_pos.le).trans_eq ?_
    ring
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 hL_pos.le).trans h3)

end BrosExecution

end Papers.arxiv_2605_10288

end
