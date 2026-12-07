module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahryar Zehtabi, Dong-Jun Han, Seyyedali
   Hosseinalipour, Christopher Brinton, "Sporadic Gradient Tracking over Directed Graphs: A
   Theoretical Perspective on Decentralized Federated Learning", arXiv:2602.00791 (v1),
   https://arxiv.org/abs/2602.00791. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00791.SporadicIdentities

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation

/-!
# Sporadic Gradient Tracking Discrepancy Bounds for `Spod-GT`

Formalization of `Lemma B.1` (`lemma:graderror`) of `arXiv:2602.00791v1`, decomposing the tracking
discrepancy `ḡ_v^(k) → ∇F(x̄_{φ̂}^(k))` across SGD mini-batch variance, local Lipschitz
smoothness, and Bernoulli gradient-computation sporadicity.

## Main declarations

* `avgGradFX`, `avgGradFXBar`: `v^(k)`-weighted exact gradient averages at `X^(k)` and `x̄^(k)`.
* `gradError_sgd`, `gradError_lipschitz`, `gradError_bernoulli`: `Lemma B.1(i)-(iii)`.

## Source correspondence

Corresponds to `appendix.tex`
(`Lemma B.1`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section GradError

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

/-- Client average of `v_i^(k) ∇F_i(X_i^(k))`: `overline{∇F(X^(k))}_{v^(k)}`. -/
@[expose]
def avgGradFX (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  weightedGradAvg (S.v k ω) fun i ↦ P.gradF i (S.X k ω i)

/-- Client average of `v_i^(k) ∇F_i(x̄_{φ̂}^(k))`: `overline{∇F(1 x̄_{φ̂}^(k))}_{v^(k)}`. -/
@[expose]
def avgGradFXBar (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin n) :=
  weightedGradAvg (S.v k ω) fun i ↦ P.gradF i (xBar S k ω)

lemma avgGradFX_def (k : ℕ) (ω : Ω) :
    avgGradFX S k ω = (m : ℝ)⁻¹ • ∑ i, S.v k ω i • P.gradF i (S.X k ω i) := rfl

lemma avgGradFXBar_def (k : ℕ) (ω : Ω) :
    avgGradFXBar S k ω = (m : ℝ)⁻¹ • ∑ i, S.v k ω i • P.gradF i (xBar S k ω) := rfl

lemma avgGradFX_memLp (k : ℕ) : MemLp (fun ω ↦ avgGradFX S k ω) 2 μ := by
  have _ := S.prob
  simp_rw [avgGradFX_def]
  exact (memLp_finsetSum Finset.univ fun i _ ↦
    v_memLp_smul S k i (gradF_X_memLp S k i)).const_smul ((m : ℝ)⁻¹)

lemma avgGradFXBar_memLp (k : ℕ) : MemLp (fun ω ↦ avgGradFXBar S k ω) 2 μ := by
  have _ := S.prob
  simp_rw [avgGradFXBar_def]
  exact (memLp_finsetSum Finset.univ fun i _ ↦
    v_memLp_smul S k i (gradF_xBar_memLp S k i)).const_smul ((m : ℝ)⁻¹)

lemma avgGradFX_stronglyMeasurable_𝒢V (k : ℕ) :
    StronglyMeasurable[S.𝒢V k] (fun ω ↦ avgGradFX S k ω) := by
  simp_rw [avgGradFX_def]
  exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    (S.v_meas k i).smul (gradF_X_stronglyMeasurable_𝒢V S k i)).const_smul ((m : ℝ)⁻¹)

lemma gBarV_memLp (k : ℕ) : MemLp (fun ω ↦ gBarV S k ω) 2 μ := by
  have _ := S.prob
  simp_rw [gBarV_def]
  exact (memLp_finsetSum Finset.univ fun i _ ↦
    v_memLp_smul S k i (S.g_memLp k i)).const_smul ((m : ℝ)⁻¹)

lemma integral_v_mul_norm_g_sub_gradF_sq_le (k : ℕ) (i : Fin m) :
    ∫ ω, S.v k ω i * ‖S.g k ω i - P.gradF i (S.X k ω i)‖ ^ 2 ∂μ ≤
      S.σ₀ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) +
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * S.p i * globalLip P ^ 2) *
          ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ +
        2 * (S.σ₁ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)) *
          ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
  have _ := S.prob
  have hdiff_mem : MemLp (fun ω ↦ S.g k ω i - P.gradF i (S.X k ω i)) 2 μ :=
    (S.g_memLp k i).sub (gradF_X_memLp S k i)
  have hnorm_int : Integrable (fun ω ↦ ‖S.g k ω i - P.gradF i (S.X k ω i)‖ ^ 2) μ :=
    hdiff_mem.integrable_norm_pow two_ne_zero
  have hv_bdd : ∀ᵐ ω ∂μ, ‖S.v k ω i‖ ≤ (1 : ℝ) := Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(process_v_bdd S (k := k) (ω := ω) (i := i)).1],
      (process_v_bdd S).2⟩
  have hv_mul_int : Integrable (fun ω ↦ S.v k ω i *
      ‖S.g k ω i - P.gradF i (S.X k ω i)‖ ^ 2) μ :=
    hnorm_int.bdd_mul (v_stronglyMeasurable S k i).aestronglyMeasurable hv_bdd
  have hcond_eq : μ[fun ω ↦ S.v k ω i * ‖S.g k ω i - P.gradF i (S.X k ω i)‖ ^ 2 | S.𝒢V k] =ᵐ[μ]
      (fun ω ↦ S.v k ω i) * μ[fun ω ↦ ‖S.g k ω i - P.gradF i (S.X k ω i)‖ ^ 2 | S.𝒢V k] :=
    condExp_mul_of_stronglyMeasurable_left (S.v_meas k i) hv_mul_int hnorm_int
  have hgX_int : Integrable (fun ω ↦ ‖globalGrad P (S.X k ω i)‖ ^ 2) μ :=
    (globalGrad_X_memLp S k i).integrable_norm_pow two_ne_zero
  have hrhs_int : Integrable (fun ω ↦ S.v k ω i * (((1 - (S.B i : ℝ) / S.D i) / S.B i) *
      (S.σ₀ i ^ 2 + S.σ₁ i ^ 2 * ‖globalGrad P (S.X k ω i)‖ ^ 2))) μ :=
    (((integrable_const _).add (hgX_int.const_mul _)).const_mul _).bdd_mul
      (v_stronglyMeasurable S k i).aestronglyMeasurable hv_bdd
  have hce_int : Integrable (fun ω ↦ S.v k ω i *
      (μ[fun ω' ↦ ‖S.g k ω' i - P.gradF i (S.X k ω' i)‖ ^ 2 | S.𝒢V k] ω)) μ :=
    (integrable_condExp : Integrable
      (μ[fun ω ↦ ‖S.g k ω i - P.gradF i (S.X k ω i)‖ ^ 2 | S.𝒢V k]) μ).bdd_mul
      (v_stronglyMeasurable S k i).aestronglyMeasurable hv_bdd
  have hae_le : (fun ω ↦ S.v k ω i *
        (μ[fun ω' ↦ ‖S.g k ω' i - P.gradF i (S.X k ω' i)‖ ^ 2 | S.𝒢V k] ω)) ≤ᵐ[μ]
      fun ω ↦ S.v k ω i * (((1 - (S.B i : ℝ) / S.D i) / S.B i) *
        (S.σ₀ i ^ 2 + S.σ₁ i ^ 2 * ‖globalGrad P (S.X k ω i)‖ ^ 2)) := by
    filter_upwards [S.g_var_le k i] with ω hω
    exact mul_le_mul_of_nonneg_left hω (process_v_bdd S (k := k) (ω := ω) (i := i)).1
  have hstep1 : ∫ ω, S.v k ω i * ‖S.g k ω i - P.gradF i (S.X k ω i)‖ ^ 2 ∂μ ≤
      ∫ ω, S.v k ω i * (((1 - (S.B i : ℝ) / S.D i) / S.B i) *
        (S.σ₀ i ^ 2 + S.σ₁ i ^ 2 * ‖globalGrad P (S.X k ω i)‖ ^ 2)) ∂μ := by
    calc ∫ ω, S.v k ω i * ‖S.g k ω i - P.gradF i (S.X k ω i)‖ ^ 2 ∂μ
        = ∫ ω, μ[fun ω' ↦ S.v k ω' i * ‖S.g k ω' i - P.gradF i (S.X k ω' i)‖ ^ 2 |
            S.𝒢V k] ω ∂μ := (integral_condExp (process_𝒢V_le S k)).symm
      _ = ∫ ω, S.v k ω i *
            (μ[fun ω' ↦ ‖S.g k ω' i - P.gradF i (S.X k ω' i)‖ ^ 2 | S.𝒢V k] ω) ∂μ :=
          integral_congr_ae hcond_eq
      _ ≤ ∫ ω, S.v k ω i * (((1 - (S.B i : ℝ) / S.D i) / S.B i) *
            (S.σ₀ i ^ 2 + S.σ₁ i ^ 2 * ‖globalGrad P (S.X k ω i)‖ ^ 2)) ∂μ :=
          integral_mono_ae hce_int hrhs_int hae_le
  have hmeas_rhs : StronglyMeasurable[S.𝒢 k] (fun ω ↦ ((1 - (S.B i : ℝ) / S.D i) / S.B i) *
      (S.σ₀ i ^ 2 + S.σ₁ i ^ 2 * ‖globalGrad P (S.X k ω i)‖ ^ 2)) :=
    (stronglyMeasurable_const.add
      ((((global_smooth P).continuous_grad.comp_stronglyMeasurable
        (S.X_meas k i)).norm.pow 2).const_mul _)).const_mul _
  have hstep2 : ∫ ω, S.v k ω i * (((1 - (S.B i : ℝ) / S.D i) / S.B i) *
        (S.σ₀ i ^ 2 + S.σ₁ i ^ 2 * ‖globalGrad P (S.X k ω i)‖ ^ 2)) ∂μ =
      S.p i * ((1 - (S.B i : ℝ) / S.D i) / S.B i) *
        (S.σ₀ i ^ 2 + S.σ₁ i ^ 2 * ∫ ω, ‖globalGrad P (S.X k ω i)‖ ^ 2 ∂μ) := by
    rw [integral_v_mul_of_meas S k i hmeas_rhs, integral_const_mul,
      integral_add (integrable_const _) (hgX_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    ring
  have hlip_pt : ∀ ω, ‖globalGrad P (S.X k ω i)‖ ^ 2 ≤
      2 * globalLip P ^ 2 * ‖S.X k ω i - xBar S k ω‖ ^ 2 +
        2 * ‖globalGrad P (xBar S k ω)‖ ^ 2 := fun ω ↦ by
    have hsub : globalGrad P (S.X k ω i) =
        (globalGrad P (S.X k ω i) - globalGrad P (xBar S k ω)) +
          globalGrad P (xBar S k ω) := by abel
    have h1 : ‖globalGrad P (S.X k ω i)‖ ^ 2 ≤
        2 * ‖globalGrad P (S.X k ω i) - globalGrad P (xBar S k ω)‖ ^ 2 +
          2 * ‖globalGrad P (xBar S k ω)‖ ^ 2 := by
      have htri : ‖globalGrad P (S.X k ω i)‖ ≤
          ‖globalGrad P (S.X k ω i) - globalGrad P (xBar S k ω)‖ +
            ‖globalGrad P (xBar S k ω)‖ := by
        calc ‖globalGrad P (S.X k ω i)‖
            = ‖(globalGrad P (S.X k ω i) - globalGrad P (xBar S k ω)) +
                globalGrad P (xBar S k ω)‖ := congrArg norm hsub
          _ ≤ _ := norm_add_le _ _
      calc ‖globalGrad P (S.X k ω i)‖ ^ 2
          ≤ (‖globalGrad P (S.X k ω i) - globalGrad P (xBar S k ω)‖ +
              ‖globalGrad P (xBar S k ω)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ 2 * ‖globalGrad P (S.X k ω i) - globalGrad P (xBar S k ω)‖ ^ 2 +
              2 * ‖globalGrad P (xBar S k ω)‖ ^ 2 := by
            nlinarith [sq_nonneg (‖globalGrad P (S.X k ω i) - globalGrad P (xBar S k ω)‖ -
              ‖globalGrad P (xBar S k ω)‖)]
    have hlip := (global_smooth P).lipschitz (S.X k ω i) (xBar S k ω)
    have hsq : ‖globalGrad P (S.X k ω i) - globalGrad P (xBar S k ω)‖ ^ 2 ≤
        (globalLip P * ‖S.X k ω i - xBar S k ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hlip 2
    nlinarith [mul_pow (globalLip P) ‖S.X k ω i - xBar S k ω‖ 2]
  have hx_diff_int : Integrable (fun ω ↦ ‖S.X k ω i - xBar S k ω‖ ^ 2) μ :=
    ((X_memLp S k i).sub (xBar_memLp S k)).integrable_norm_pow two_ne_zero
  have hgxbar_int : Integrable (fun ω ↦ ‖globalGrad P (xBar S k ω)‖ ^ 2) μ :=
    (globalGrad_xBar_memLp S k).integrable_norm_pow two_ne_zero
  have hstep3 : ∫ ω, ‖globalGrad P (S.X k ω i)‖ ^ 2 ∂μ ≤
      2 * globalLip P ^ 2 * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ +
        2 * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
    calc ∫ ω, ‖globalGrad P (S.X k ω i)‖ ^ 2 ∂μ
        ≤ ∫ ω, 2 * globalLip P ^ 2 * ‖S.X k ω i - xBar S k ω‖ ^ 2 +
            2 * ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ :=
          integral_mono hgX_int
            ((hx_diff_int.const_mul _).add (hgxbar_int.const_mul _)) hlip_pt
      _ = 2 * globalLip P ^ 2 * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ +
            2 * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
          rw [integral_add (hx_diff_int.const_mul _) (hgxbar_int.const_mul _),
            integral_const_mul, integral_const_mul]
  have hBD_nn : 0 ≤ (1 - (S.B i : ℝ) / S.D i) / S.B i :=
    div_nonneg (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr (S.D_pos i))).mpr
      (Nat.cast_le.mpr (S.B_le_D i)))) (Nat.cast_nonneg _)
  have hc_nn : 0 ≤ S.p i * ((1 - (S.B i : ℝ) / S.D i) / S.B i) :=
    mul_nonneg (S.p_pos i).le hBD_nn
  calc ∫ ω, S.v k ω i * ‖S.g k ω i - P.gradF i (S.X k ω i)‖ ^ 2 ∂μ
      ≤ S.p i * ((1 - (S.B i : ℝ) / S.D i) / S.B i) *
          (S.σ₀ i ^ 2 + S.σ₁ i ^ 2 * ∫ ω, ‖globalGrad P (S.X k ω i)‖ ^ 2 ∂μ) :=
        hstep1.trans hstep2.le
    _ ≤ S.p i * ((1 - (S.B i : ℝ) / S.D i) / S.B i) *
          (S.σ₀ i ^ 2 + S.σ₁ i ^ 2 *
            (2 * globalLip P ^ 2 * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ +
              2 * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hstep3 (sq_nonneg _))) hc_nn
    _ = S.σ₀ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) +
          (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * S.p i * globalLip P ^ 2) *
            ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ +
          2 * (S.σ₁ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)) *
            ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
        have hB : (S.B i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := S.B_pos i; omega)
        field_simp [hB]
        ring

lemma integral_gBarV_sub_avgGradFX_norm_sq_le_sum (k : ℕ) :
    ∫ ω, ‖gBarV S k ω - avgGradFX S k ω‖ ^ 2 ∂μ ≤
      avgSigma0Sq S +
        (m : ℝ)⁻¹ * ∑ i, (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * S.p i *
            globalLip P ^ 2) * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ +
        2 * avgSigma1Sq S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
  have _ := S.prob
  have hm0 : 0 < m := by have hm := M.hm; omega
  have hpt : ∀ ω, ‖gBarV S k ω - avgGradFX S k ω‖ ^ 2 ≤
      (m : ℝ)⁻¹ * ∑ i, S.v k ω i * ‖S.g k ω i - P.gradF i (S.X k ω i)‖ ^ 2 := fun ω ↦ by
    have hrew : gBarV S k ω - avgGradFX S k ω =
        meanVec fun i ↦ S.v k ω i • (S.g k ω i - P.gradF i (S.X k ω i)) := by
      simp_rw [gBarV_def, avgGradFX_def, meanVec_def, ← smul_sub, ← Finset.sum_sub_distrib,
        ← smul_sub]
    rw [hrew]
    refine (norm_meanVec_sq_le hm0 _).trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (process_v_bdd S (k := k) (ω := ω) (i := i)).1, mul_pow,
      v_sq_eq]
  have hlhs_int : Integrable (fun ω ↦ ‖gBarV S k ω - avgGradFX S k ω‖ ^ 2) μ :=
    ((gBarV_memLp S k).sub (avgGradFX_memLp S k)).integrable_norm_pow two_ne_zero
  have hterm_int : ∀ i, Integrable (fun ω ↦
      S.v k ω i * ‖S.g k ω i - P.gradF i (S.X k ω i)‖ ^ 2) μ := fun i ↦
    ((S.g_memLp k i).sub (gradF_X_memLp S k i)).integrable_norm_pow two_ne_zero |>.bdd_mul
      (v_stronglyMeasurable S k i).aestronglyMeasurable
      (Eventually.of_forall (p := fun ω ↦ ‖S.v k ω i‖ ≤ (1 : ℝ)) fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [(process_v_bdd S (k := k) (ω := ω) (i := i)).1],
          (process_v_bdd S).2⟩)
  have hrhs_int : Integrable (fun ω ↦
      (m : ℝ)⁻¹ * ∑ i, S.v k ω i * ‖S.g k ω i - P.gradF i (S.X k ω i)‖ ^ 2) μ :=
    (integrable_finsetSum _ fun i _ ↦ hterm_int i).const_mul _
  calc ∫ ω, ‖gBarV S k ω - avgGradFX S k ω‖ ^ 2 ∂μ
      ≤ ∫ ω, (m : ℝ)⁻¹ * ∑ i, S.v k ω i * ‖S.g k ω i - P.gradF i (S.X k ω i)‖ ^ 2 ∂μ :=
        integral_mono hlhs_int hrhs_int hpt
    _ = (m : ℝ)⁻¹ * ∑ i, ∫ ω, S.v k ω i * ‖S.g k ω i - P.gradF i (S.X k ω i)‖ ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hterm_int i]
    _ ≤ (m : ℝ)⁻¹ * ∑ i, (S.σ₀ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) +
          (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * S.p i * globalLip P ^ 2) *
            ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ +
          2 * (S.σ₁ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)) *
            ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ integral_v_mul_norm_g_sub_gradF_sq_le S k i)
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = avgSigma0Sq S +
          (m : ℝ)⁻¹ * ∑ i, (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * S.p i *
              globalLip P ^ 2) * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ +
          2 * avgSigma1Sq S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
        simp_rw [avgSigma0Sq_def, avgSigma1Sq_def, avgFin_def, Finset.sum_add_distrib]
        have hsum3 : ∑ i, 2 * (S.σ₁ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ *
              (1 - (S.B i : ℝ) / S.D i)) * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ =
            (2 * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ) *
              ∑ i, S.σ₁ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum3]
        ring

/-- `Lemma B.1(i)`: SGD variance contribution to the sporadic gradient tracking discrepancy. -/
theorem gradError_sgd (k : ℕ) :
    ∫ ω, ‖gBarV S k ω - avgGradFX S k ω‖ ^ 2 ∂μ ≤
      avgSigma0Sq S +
        2 * globalLip P ^ 2 / m *
          (have : NeZero m := ⟨by have hm := M.hm; omega⟩;
            Finset.univ.sup' Finset.univ_nonempty fun i ↦
              S.σ₁ i ^ 2 * S.p i * (1 - (S.B i : ℝ) / S.D i) / (S.B i * phiHat S i)) *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        2 * avgSigma1Sq S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
  have _ := S.prob
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hx_int : ∀ i, Integrable (fun ω ↦ phiHat S i * ‖S.X k ω i - xBar S k ω‖ ^ 2) μ := fun i ↦
    (((X_memLp S k i).sub (xBar_memLp S k)).integrable_norm_pow two_ne_zero).const_mul (phiHat S i)
  have hsum_int : ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ =
      ∑ i, phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ := by
    simp_rw [weightedRowNormSq_def]
    rw [integral_finsetSum _ fun i _ ↦ hx_int i]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have hmid : (m : ℝ)⁻¹ * ∑ i, (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * S.p i *
        globalLip P ^ 2) * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ ≤
      2 * globalLip P ^ 2 / m *
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦
          S.σ₁ i ^ 2 * S.p i * (1 - (S.B i : ℝ) / S.D i) / (S.B i * phiHat S i)) *
        ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ := by
    rw [hsum_int, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsup : S.σ₁ i ^ 2 * S.p i * (1 - (S.B i : ℝ) / S.D i) / (S.B i * phiHat S i) ≤
        Finset.univ.sup' Finset.univ_nonempty fun j ↦
          S.σ₁ j ^ 2 * S.p j * (1 - (S.B j : ℝ) / S.D j) / (S.B j * phiHat S j) :=
      Finset.le_sup' (f := fun j ↦
        S.σ₁ j ^ 2 * S.p j * (1 - (S.B j : ℝ) / S.D j) / (S.B j * phiHat S j)) (Finset.mem_univ i)
    have hB : (S.B i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := S.B_pos i; omega)
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have hm := M.hm; omega)
    have hL : 0 ≤ 2 * globalLip P ^ 2 / m * (phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ) :=
      mul_nonneg (div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Nat.cast_nonneg _))
        (mul_nonneg (phiHat_pos S i).le (integral_nonneg fun ω ↦ sq_nonneg _))
    calc (m : ℝ)⁻¹ * ((2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * S.p i *
          globalLip P ^ 2) * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ)
        = (S.σ₁ i ^ 2 * S.p i * (1 - (S.B i : ℝ) / S.D i) / (S.B i * phiHat S i)) *
            (2 * globalLip P ^ 2 / m * (phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ)) := by
          field_simp [hB, hm_ne, (phiHat_pos S i).ne']
      _ ≤ (Finset.univ.sup' Finset.univ_nonempty fun j ↦
            S.σ₁ j ^ 2 * S.p j * (1 - (S.B j : ℝ) / S.D j) / (S.B j * phiHat S j)) *
            (2 * globalLip P ^ 2 / m * (phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ)) :=
          mul_le_mul_of_nonneg_right hsup hL
      _ = 2 * globalLip P ^ 2 / m * (Finset.univ.sup' Finset.univ_nonempty fun j ↦
            S.σ₁ j ^ 2 * S.p j * (1 - (S.B j : ℝ) / S.D j) / (S.B j * phiHat S j)) *
            (phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ) := by ring
  exact (integral_gBarV_sub_avgGradFX_norm_sq_le_sum S k).trans (by linarith)

lemma integral_avgGradFX_sub_avgGradFXBar_norm_sq_le_sum (k : ℕ) :
    ∫ ω, ‖avgGradFX S k ω - avgGradFXBar S k ω‖ ^ 2 ∂μ ≤
      (m : ℝ)⁻¹ * ∑ i, (S.p i * P.L i ^ 2) * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ := by
  have _ := S.prob
  have hm0 : 0 < m := by have hm := M.hm; omega
  have hpt : ∀ ω, ‖avgGradFX S k ω - avgGradFXBar S k ω‖ ^ 2 ≤
      (m : ℝ)⁻¹ * ∑ i, S.v k ω i * (P.L i ^ 2 * ‖S.X k ω i - xBar S k ω‖ ^ 2) := fun ω ↦ by
    have hrew : avgGradFX S k ω - avgGradFXBar S k ω =
        meanVec fun i ↦ S.v k ω i • (P.gradF i (S.X k ω i) - P.gradF i (xBar S k ω)) := by
      simp_rw [avgGradFX_def, avgGradFXBar_def, meanVec_def, ← smul_sub, ← Finset.sum_sub_distrib,
        ← smul_sub]
    rw [hrew]
    refine (norm_meanVec_sq_le hm0 _).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [norm_smul, Real.norm_of_nonneg (process_v_bdd S (k := k) (ω := ω) (i := i)).1, mul_pow,
      v_sq_eq]
    have hlip : ‖P.gradF i (S.X k ω i) - P.gradF i (xBar S k ω)‖ ^ 2 ≤
        (P.L i * ‖S.X k ω i - xBar S k ω‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((P.smooth i).lipschitz _ _) 2
    rw [mul_pow] at hlip
    exact mul_le_mul_of_nonneg_left hlip (process_v_bdd S (k := k) (ω := ω) (i := i)).1
  have hlhs_int : Integrable (fun ω ↦ ‖avgGradFX S k ω - avgGradFXBar S k ω‖ ^ 2) μ :=
    ((avgGradFX_memLp S k).sub (avgGradFXBar_memLp S k)).integrable_norm_pow two_ne_zero
  have hx_int : ∀ i, Integrable (fun ω ↦ P.L i ^ 2 * ‖S.X k ω i - xBar S k ω‖ ^ 2) μ := fun i ↦
    (((X_memLp S k i).sub (xBar_memLp S k)).integrable_norm_pow two_ne_zero).const_mul _
  have hterm_int : ∀ i, Integrable (fun ω ↦
      S.v k ω i * (P.L i ^ 2 * ‖S.X k ω i - xBar S k ω‖ ^ 2)) μ := fun i ↦
    (hx_int i).bdd_mul (v_stronglyMeasurable S k i).aestronglyMeasurable
      (Eventually.of_forall (p := fun ω ↦ ‖S.v k ω i‖ ≤ (1 : ℝ)) fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [(process_v_bdd S (k := k) (ω := ω) (i := i)).1],
          (process_v_bdd S).2⟩)
  have hrhs_int : Integrable (fun ω ↦
      (m : ℝ)⁻¹ * ∑ i, S.v k ω i * (P.L i ^ 2 * ‖S.X k ω i - xBar S k ω‖ ^ 2)) μ :=
    (integrable_finsetSum _ fun i _ ↦ hterm_int i).const_mul _
  calc ∫ ω, ‖avgGradFX S k ω - avgGradFXBar S k ω‖ ^ 2 ∂μ
      ≤ ∫ ω, (m : ℝ)⁻¹ * ∑ i, S.v k ω i * (P.L i ^ 2 * ‖S.X k ω i - xBar S k ω‖ ^ 2) ∂μ :=
        integral_mono hlhs_int hrhs_int hpt
    _ = (m : ℝ)⁻¹ * ∑ i, ∫ ω, S.v k ω i * (P.L i ^ 2 * ‖S.X k ω i - xBar S k ω‖ ^ 2) ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hterm_int i]
    _ = (m : ℝ)⁻¹ * ∑ i, (S.p i * P.L i ^ 2) * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmeas : StronglyMeasurable[S.𝒢 k]
            (fun ω ↦ P.L i ^ 2 * ‖S.X k ω i - xBar S k ω‖ ^ 2) :=
          ((((S.X_meas k i).sub (xBar_stronglyMeasurable_𝒢 S k)).norm).pow 2).const_mul _
        rw [integral_v_mul_of_meas S k i hmeas, integral_const_mul, mul_assoc]

/-- `Lemma B.1(ii)`: local Lipschitz smoothness contribution to the tracking discrepancy. -/
theorem gradError_lipschitz (k : ℕ) :
    ∫ ω, ‖avgGradFX S k ω - avgGradFXBar S k ω‖ ^ 2 ∂μ ≤
      (m : ℝ)⁻¹ *
        (have : NeZero m := ⟨by have hm := M.hm; omega⟩;
          Finset.univ.sup' Finset.univ_nonempty fun i ↦ S.p i / phiHat S i * P.L i ^ 2) *
        ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ := by
  have _ := S.prob
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hx_int : ∀ i, Integrable (fun ω ↦ phiHat S i * ‖S.X k ω i - xBar S k ω‖ ^ 2) μ := fun i ↦
    (((X_memLp S k i).sub (xBar_memLp S k)).integrable_norm_pow two_ne_zero).const_mul (phiHat S i)
  have hsum_int : ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ =
      ∑ i, phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ := by
    simp_rw [weightedRowNormSq_def]
    rw [integral_finsetSum _ fun i _ ↦ hx_int i]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  refine (integral_avgGradFX_sub_avgGradFXBar_norm_sq_le_sum S k).trans ?_
  rw [hsum_int, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg m))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsup : S.p i / phiHat S i * P.L i ^ 2 ≤
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ S.p j / phiHat S j * P.L j ^ 2 :=
    Finset.le_sup' (f := fun j ↦ S.p j / phiHat S j * P.L j ^ 2) (Finset.mem_univ i)
  have hnn : 0 ≤ phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ :=
    mul_nonneg (phiHat_pos S i).le (integral_nonneg fun ω ↦ sq_nonneg _)
  calc (S.p i * P.L i ^ 2) * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ
      = (S.p i / phiHat S i * P.L i ^ 2) * (phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ) := by
        field_simp [(phiHat_pos S i).ne']
    _ ≤ (Finset.univ.sup' Finset.univ_nonempty fun j ↦ S.p j / phiHat S j * P.L j ^ 2) *
          (phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_right hsup hnn

/-- `Lemma B.1(iii)`: Bernoulli gradient-computation sporadicity contribution. -/
theorem gradError_bernoulli (G : GradDiversity P) (k : ℕ) :
    ∫ ω, ‖avgGradFXBar S k ω - globalGrad P (xBar S k ω)‖ ^ 2 ∂μ ≤
      avgDelta0Sq G S + avgDelta1Sq G S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
  have _ := S.prob
  have hm0 : 0 < m := by have hm := M.hm; omega
  have hpt : ∀ ω, ‖avgGradFXBar S k ω - globalGrad P (xBar S k ω)‖ ^ 2 ≤
      (m : ℝ)⁻¹ * ∑ i, (1 - S.v k ω i) *
        (G.δ₀ i ^ 2 + G.δ₁ i ^ 2 * ‖globalGrad P (xBar S k ω)‖ ^ 2) := fun ω ↦ by
    have hrew : avgGradFXBar S k ω - globalGrad P (xBar S k ω) =
        meanVec fun i ↦ (1 - S.v k ω i) • (-P.gradF i (xBar S k ω)) := by
      simp_rw [avgGradFXBar_def, globalGrad_def, meanVec_def, ← smul_sub, ← Finset.sum_sub_distrib,
        sub_smul, one_smul, smul_neg]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ by abel
    rw [hrew]
    refine (norm_meanVec_sq_le hm0 _).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
    have h1v : 0 ≤ 1 - S.v k ω i := sub_nonneg.mpr (process_v_bdd S).2
    rw [norm_smul, Real.norm_of_nonneg h1v, norm_neg, mul_pow, one_sub_v_sq_eq]
    exact mul_le_mul_of_nonneg_left (G.grad_sq_le i (xBar S k ω)) h1v
  have hlhs_int : Integrable (fun ω ↦ ‖avgGradFXBar S k ω - globalGrad P (xBar S k ω)‖ ^ 2) μ :=
    ((avgGradFXBar_memLp S k).sub (globalGrad_xBar_memLp S k)).integrable_norm_pow two_ne_zero
  have hgx_int : Integrable (fun ω ↦ ‖globalGrad P (xBar S k ω)‖ ^ 2) μ :=
    (globalGrad_xBar_memLp S k).integrable_norm_pow two_ne_zero
  have hdiv_int : ∀ i, Integrable (fun ω ↦
      G.δ₀ i ^ 2 + G.δ₁ i ^ 2 * ‖globalGrad P (xBar S k ω)‖ ^ 2) μ := fun i ↦
    (integrable_const _).add (hgx_int.const_mul _)
  have hterm_int : ∀ i, Integrable (fun ω ↦
      (1 - S.v k ω i) * (G.δ₀ i ^ 2 + G.δ₁ i ^ 2 * ‖globalGrad P (xBar S k ω)‖ ^ 2)) μ :=
    fun i ↦ (hdiv_int i).bdd_mul (stronglyMeasurable_const.sub
      (v_stronglyMeasurable S k i)).aestronglyMeasurable
      (Eventually.of_forall (p := fun ω ↦ ‖1 - S.v k ω i‖ ≤ (1 : ℝ)) fun ω ↦ by
        have hb := process_v_bdd S (k := k) (ω := ω) (i := i)
        rw [Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩)
  have hrhs_int : Integrable (fun ω ↦ (m : ℝ)⁻¹ * ∑ i,
      (1 - S.v k ω i) * (G.δ₀ i ^ 2 + G.δ₁ i ^ 2 * ‖globalGrad P (xBar S k ω)‖ ^ 2)) μ :=
    (integrable_finsetSum _ fun i _ ↦ hterm_int i).const_mul _
  calc ∫ ω, ‖avgGradFXBar S k ω - globalGrad P (xBar S k ω)‖ ^ 2 ∂μ
      ≤ ∫ ω, (m : ℝ)⁻¹ * ∑ i, (1 - S.v k ω i) *
          (G.δ₀ i ^ 2 + G.δ₁ i ^ 2 * ‖globalGrad P (xBar S k ω)‖ ^ 2) ∂μ :=
        integral_mono hlhs_int hrhs_int hpt
    _ = (m : ℝ)⁻¹ * ∑ i, ∫ ω, (1 - S.v k ω i) *
          (G.δ₀ i ^ 2 + G.δ₁ i ^ 2 * ‖globalGrad P (xBar S k ω)‖ ^ 2) ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hterm_int i]
    _ = (m : ℝ)⁻¹ * ∑ i, (1 - S.p i) *
          (G.δ₀ i ^ 2 + G.δ₁ i ^ 2 * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmeas : StronglyMeasurable[S.𝒢 k] (fun ω ↦
            G.δ₀ i ^ 2 + G.δ₁ i ^ 2 * ‖globalGrad P (xBar S k ω)‖ ^ 2) :=
          stronglyMeasurable_const.add
            ((((globalGrad_xBar_stronglyMeasurable_𝒢 S k).norm).pow 2).const_mul _)
        rw [integral_one_sub_v_mul_of_meas S k i hmeas,
          integral_add (integrable_const _) (hgx_int.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul]
    _ = avgDelta0Sq G S + avgDelta1Sq G S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
        simp_rw [avgDelta0Sq_def, avgDelta1Sq_def, avgFin_def, mul_add, Finset.sum_add_distrib]
        have hsum : ∑ i, (1 - S.p i) * (G.δ₁ i ^ 2 * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ) =
            (∑ i, (1 - S.p i) * G.δ₁ i ^ 2) * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum]
        ring

end GradError

end

end Papers.arxiv_2602_00791
