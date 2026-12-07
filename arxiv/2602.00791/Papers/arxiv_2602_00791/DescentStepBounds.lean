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

public import Papers.arxiv_2602_00791.GradErrorBounds

/-!
# Descent Effect on Model Consensus Bounds for `Spod-GT`

Formalization of `Lemma B.2` (`lemma:descenteffect`) of `arXiv:2602.00791v1`, bounding
`E[‖ȳ^(k)‖²]`, `‖Y^(k)‖_{π̂⁻¹}²`, and the `φ̂`-weighted descent step variance
`E[‖Λ_η^(k) B̂^(k) Y^(k) - 1 φ̂ᵀ Λ_η^(k) B̂^(k) Y^(k)‖_{φ̂}²]`.

## Main declarations

* `descentEffect_yBar`, `descentEffect_yPiInv`, `descentEffect_yPiInv_integral`,
  `descentEffect_etaBy_phiNormSq`, `descentEffect_yConsPhi`: `Lemma B.2(i)-(iii)`.

## Source correspondence

Corresponds to `appendix.tex` (`Lemma B.2`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section DescentEffect

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

/-- `Lemma B.2(i)`: upper bound on `E[‖ȳ^(k)‖²]` combining `Lemma B.1(i)-(iii)` with combined
client-wise `max` constant `κ₁` and global gradient coefficient `κ₂`. -/
theorem descentEffect_yBar (G : GradDiversity P) (k : ℕ) :
    ∫ ω, ‖yBar S k ω‖ ^ 2 ∂μ ≤
      avgSigma0Sq S + 3 * avgDelta0Sq G S +
        (kappa1 S / m) *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        kappa2 G S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
  have _ := S.prob
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  simp_rw [yBar_eq_gBarV S k]
  have hdiff_int : Integrable (fun ω ↦ ‖gBarV S k ω - avgGradFX S k ω‖ ^ 2) μ :=
    ((gBarV_memLp S k).sub (avgGradFX_memLp S k)).integrable_norm_pow two_ne_zero
  have hav_int : Integrable (fun ω ↦ ‖avgGradFX S k ω‖ ^ 2) μ :=
    (avgGradFX_memLp S k).integrable_norm_pow two_ne_zero
  have hcross_int : Integrable (fun ω ↦ ⟪gBarV S k ω - avgGradFX S k ω, avgGradFX S k ω⟫) μ :=
    memLp_integrable_inner ((gBarV_memLp S k).sub (avgGradFX_memLp S k)) (avgGradFX_memLp S k)
  have hcross_zero : ∫ ω, ⟪gBarV S k ω - avgGradFX S k ω, avgGradFX S k ω⟫ ∂μ = 0 := by
    have hexp : ∀ ω, ⟪gBarV S k ω - avgGradFX S k ω, avgGradFX S k ω⟫ =
        (m : ℝ)⁻¹ * ∑ i, ⟪S.g k ω i - P.gradF i (S.X k ω i),
          S.v k ω i • avgGradFX S k ω⟫ := fun ω ↦ by
      have hd : gBarV S k ω - avgGradFX S k ω =
          (m : ℝ)⁻¹ • ∑ i, S.v k ω i • (S.g k ω i - P.gradF i (S.X k ω i)) := by
        simp_rw [gBarV_def, avgGradFX_def, ← smul_sub, ← Finset.sum_sub_distrib, ← smul_sub]
      rw [hd, real_inner_smul_left, sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]
    have hterm_int : ∀ i, Integrable (fun ω ↦
        ⟪S.g k ω i - P.gradF i (S.X k ω i), S.v k ω i • avgGradFX S k ω⟫) μ := fun i ↦
      memLp_integrable_inner ((S.g_memLp k i).sub (gradF_X_memLp S k i))
        (v_memLp_smul S k i (avgGradFX_memLp S k))
    simp_rw [hexp, integral_const_mul, integral_finsetSum _ fun i _ ↦ hterm_int i]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
    have hh_mem : MemLp (fun ω ↦ S.v k ω i • avgGradFX S k ω) 2 μ :=
      v_memLp_smul S k i (avgGradFX_memLp S k)
    have hh_meas : StronglyMeasurable[S.𝒢V k] (fun ω ↦ S.v k ω i • avgGradFX S k ω) :=
      (S.v_meas k i).smul (avgGradFX_stronglyMeasurable_𝒢V S k)
    exact gradF_X_sub_g_integral_inner_eq_zero S k i hh_mem hh_meas
  have hnorm_eq : ∫ ω, ‖gBarV S k ω‖ ^ 2 ∂μ =
      ∫ ω, ‖gBarV S k ω - avgGradFX S k ω‖ ^ 2 ∂μ + ∫ ω, ‖avgGradFX S k ω‖ ^ 2 ∂μ := by
    have hpt : ∀ ω, ‖gBarV S k ω‖ ^ 2 =
        ‖gBarV S k ω - avgGradFX S k ω‖ ^ 2 + ‖avgGradFX S k ω‖ ^ 2 +
          2 * ⟪gBarV S k ω - avgGradFX S k ω, avgGradFX S k ω⟫ := fun ω ↦ by
      have hrew : ‖gBarV S k ω‖ ^ 2 =
          ‖(gBarV S k ω - avgGradFX S k ω) + avgGradFX S k ω‖ ^ 2 := by
        congr 2; abel
      rw [hrew, norm_add_sq_real]
      ring
    simp_rw [hpt]
    rw [integral_add
        (f := fun ω ↦ ‖gBarV S k ω - avgGradFX S k ω‖ ^ 2 + ‖avgGradFX S k ω‖ ^ 2)
        (g := fun ω ↦ 2 * ⟪gBarV S k ω - avgGradFX S k ω, avgGradFX S k ω⟫)
        (hdiff_int.add hav_int) (hcross_int.const_mul 2),
      integral_add (f := fun ω ↦ ‖gBarV S k ω - avgGradFX S k ω‖ ^ 2)
        (g := fun ω ↦ ‖avgGradFX S k ω‖ ^ 2) hdiff_int hav_int,
      integral_const_mul, hcross_zero, mul_zero, add_zero]
  have hyoung3 : ∀ ω, ‖avgGradFX S k ω‖ ^ 2 ≤
      3 * ‖avgGradFX S k ω - avgGradFXBar S k ω‖ ^ 2 +
        3 * ‖avgGradFXBar S k ω - globalGrad P (xBar S k ω)‖ ^ 2 +
        3 * ‖globalGrad P (xBar S k ω)‖ ^ 2 := fun ω ↦ by
    set a := avgGradFX S k ω - avgGradFXBar S k ω
    set b := avgGradFXBar S k ω - globalGrad P (xBar S k ω)
    set c := globalGrad P (xBar S k ω)
    have hsum : avgGradFX S k ω = a + b + c := by simp only [a, b, c]; abel
    have htri : ‖avgGradFX S k ω‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
      calc ‖avgGradFX S k ω‖ = ‖a + b + c‖ := congrArg norm hsum
        _ ≤ ‖a + b‖ + ‖c‖ := norm_add_le _ _
        _ ≤ (‖a‖ + ‖b‖) + ‖c‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = ‖a‖ + ‖b‖ + ‖c‖ := by ring
    calc ‖avgGradFX S k ω‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
          nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]
  have hav_le : ∫ ω, ‖avgGradFX S k ω‖ ^ 2 ∂μ ≤
      3 * ∫ ω, ‖avgGradFX S k ω - avgGradFXBar S k ω‖ ^ 2 ∂μ +
        3 * ∫ ω, ‖avgGradFXBar S k ω - globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
        3 * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
    have i1 : Integrable (fun ω ↦ ‖avgGradFX S k ω - avgGradFXBar S k ω‖ ^ 2) μ :=
      ((avgGradFX_memLp S k).sub (avgGradFXBar_memLp S k)).integrable_norm_pow two_ne_zero
    have i2 : Integrable (fun ω ↦ ‖avgGradFXBar S k ω - globalGrad P (xBar S k ω)‖ ^ 2) μ :=
      ((avgGradFXBar_memLp S k).sub (globalGrad_xBar_memLp S k)).integrable_norm_pow two_ne_zero
    have i3 : Integrable (fun ω ↦ ‖globalGrad P (xBar S k ω)‖ ^ 2) μ :=
      (globalGrad_xBar_memLp S k).integrable_norm_pow two_ne_zero
    calc ∫ ω, ‖avgGradFX S k ω‖ ^ 2 ∂μ
        ≤ ∫ ω, 3 * ‖avgGradFX S k ω - avgGradFXBar S k ω‖ ^ 2 +
            3 * ‖avgGradFXBar S k ω - globalGrad P (xBar S k ω)‖ ^ 2 +
            3 * ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ :=
          integral_mono hav_int (((i1.const_mul 3).add (i2.const_mul 3)).add (i3.const_mul 3))
            hyoung3
      _ = 3 * ∫ ω, ‖avgGradFX S k ω - avgGradFXBar S k ω‖ ^ 2 ∂μ +
            3 * ∫ ω, ‖avgGradFXBar S k ω - globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
            3 * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
          rw [integral_add
              (f := fun ω ↦ 3 * ‖avgGradFX S k ω - avgGradFXBar S k ω‖ ^ 2 +
                3 * ‖avgGradFXBar S k ω - globalGrad P (xBar S k ω)‖ ^ 2)
              (g := fun ω ↦ 3 * ‖globalGrad P (xBar S k ω)‖ ^ 2)
              ((i1.const_mul 3).add (i2.const_mul 3)) (i3.const_mul 3),
            integral_add (f := fun ω ↦ 3 * ‖avgGradFX S k ω - avgGradFXBar S k ω‖ ^ 2)
              (g := fun ω ↦ 3 * ‖avgGradFXBar S k ω - globalGrad P (xBar S k ω)‖ ^ 2)
              (i1.const_mul 3) (i2.const_mul 3),
            integral_const_mul, integral_const_mul, integral_const_mul]
  have hx_int : ∀ i, Integrable (fun ω ↦ phiHat S i * ‖S.X k ω i - xBar S k ω‖ ^ 2) μ := fun i ↦
    (((X_memLp S k i).sub (xBar_memLp S k)).integrable_norm_pow two_ne_zero).const_mul (phiHat S i)
  have hsum_int : ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ =
      ∑ i, phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ := by
    simp_rw [weightedRowNormSq_def]
    rw [integral_finsetSum _ fun i _ ↦ hx_int i]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have hcons_le : (m : ℝ)⁻¹ * ∑ i, (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) *
        S.p i * globalLip P ^ 2) * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ +
      3 * ((m : ℝ)⁻¹ * ∑ i, (S.p i * P.L i ^ 2) * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ) ≤
      (kappa1 S / m) * ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ := by
    rw [hsum_int, div_mul_eq_mul_div, mul_div_right_comm, ← inv_mul_eq_div, mul_assoc,
      mul_left_comm 3 (m : ℝ)⁻¹, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg m))
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle := le_kappa1 S i
    have hnn : 0 ≤ phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ :=
      mul_nonneg (phiHat_pos S i).le (integral_nonneg fun ω ↦ sq_nonneg _)
    calc (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * S.p i * globalLip P ^ 2) *
          ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ +
          3 * ((S.p i * P.L i ^ 2) * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ)
        = (S.p i / phiHat S i *
            (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
              3 * P.L i ^ 2)) * (phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ) := by
          field_simp [(phiHat_pos S i).ne']
      _ ≤ kappa1 S * (phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_right hle hnn
  have h1 := integral_gBarV_sub_avgGradFX_norm_sq_le_sum S k
  have h2 := integral_avgGradFX_sub_avgGradFXBar_norm_sq_le_sum S k
  have h3 := gradError_bernoulli S G k
  rw [kappa2_def]
  linarith

/-- `Lemma B.2(ii)` (pointwise): decomposition of `‖Y^(k)‖_{π̂⁻¹}²`. -/
theorem descentEffect_yPiInv (k : ℕ) (ω : Ω) :
    weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω) ≤
      weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) +
        (m : ℝ) ^ 2 * ‖yBar S k ω‖ ^ 2 := by
  have hid := weightedRowNormSq_piInv_sub_mean_eq S (S.Y k ω)
  have hy : yBar S k ω = meanVec (S.Y k ω) := rfl
  rw [← hy] at hid
  linarith

/-- `Lemma B.2(ii)` (expected value form). -/
lemma descentEffect_yPiInv_integral (k : ℕ) :
    ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω) ∂μ ≤
      ∫ ω, weightedRowNormSq (piHat S)
          (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
        (m : ℝ) ^ 2 * ∫ ω, ‖yBar S k ω‖ ^ 2 ∂μ := by
  have _ := S.prob
  have hpi_int : Integrable (fun ω ↦ weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω)) μ :=
    integrable_finsetSum _ fun i _ ↦
      ((Y_memLp S k i).integrable_norm_pow two_ne_zero).const_mul _
  have hm_mem : MemLp (fun ω ↦ (m : ℝ) • yBar S k ω) 2 μ := (yBar_memLp S k).const_smul (m : ℝ)
  have hcons_int : Integrable (fun ω ↦ weightedRowNormSq (piHat S)
      (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω)) μ :=
    integrable_finsetSum _ fun i _ ↦
      ((((Y_memLp S k i).const_smul (piHat S i)⁻¹).sub hm_mem).integrable_norm_pow
        two_ne_zero).const_mul _
  have hybar_int : Integrable (fun ω ↦ (m : ℝ) ^ 2 * ‖yBar S k ω‖ ^ 2) μ :=
    ((yBar_memLp S k).integrable_norm_pow two_ne_zero).const_mul _
  calc ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω) ∂μ
      ≤ ∫ ω, weightedRowNormSq (piHat S)
          (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) +
          (m : ℝ) ^ 2 * ‖yBar S k ω‖ ^ 2 ∂μ :=
        integral_mono hpi_int (hcons_int.add hybar_int) (descentEffect_yPiInv S k)
    _ = ∫ ω, weightedRowNormSq (piHat S)
          (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
        (m : ℝ) ^ 2 * ∫ ω, ‖yBar S k ω‖ ^ 2 ∂μ := by
        rw [integral_add hcons_int hybar_int, integral_const_mul]

/-- Bound on `E[‖Λ_η^(k) B̂^(k) Y^(k)‖_{φ̂}²]` supporting both `Lemma B.2(iii)` and `Lemma B.5(ii)`.
-/
lemma descentEffect_etaBy_phiNormSq (k : ℕ) :
    ∫ ω, weightedRowNormSq (phiHat S)
        (fun i ↦ S.η k i • ∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j) ∂μ ≤
      kappa3 S * maxEta S k ^ 2 * ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω) ∂μ := by
  have _ := S.prob
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by have hm := M.hm; omega)
  let u : Ω → Fin m → EuclideanSpace ℝ (Fin n) :=
    fun ω i ↦ ∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j
  let v : Ω → Fin m → EuclideanSpace ℝ (Fin n) :=
    fun ω i ↦ ∑ j, expectedColMatrix M S.pHat i j • S.Y k ω j
  have hu_mem : ∀ i, MemLp (fun ω ↦ u ω i) 2 μ := fun i ↦
    memLp_finsetSum Finset.univ fun j _ ↦ memLp_smul_of_bound zero_le_one
      (sporadicColMatrix_stronglyMeasurable S k i j).aestronglyMeasurable
      (fun ω ↦ sporadicColMatrix_abs_le_one S k ω i j) (Y_memLp S k j)
  have hlhs_eq : ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.η k i • u ω i) ∂μ =
      ∑ i, phiHat S i * S.η k i ^ 2 * ∫ ω, ‖u ω i‖ ^ 2 ∂μ := by
    have hpt : ∀ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.η k i • u ω i) =
        ∑ i, (phiHat S i * S.η k i ^ 2) * ‖u ω i‖ ^ 2 := fun ω ↦ by
      rw [weightedRowNormSq_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (S.η_nonneg k i), mul_pow]; ring
    simp_rw [hpt]
    rw [integral_finsetSum _ fun i _ ↦
      ((hu_mem i).integrable_norm_pow two_ne_zero).const_mul _]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have hpi_max : 0 < Matrix.maxVecEntry (piHat S) := Matrix.maxVecEntry_pos_of_pos (piHat_pos S)
  have hpi_min : 0 < Matrix.minVecEntry (piHat S) := Matrix.minVecEntry_pos_of_pos (piHat_pos S)
  have hphi_max : 0 < Matrix.maxVecEntry (phiHat S) := Matrix.maxVecEntry_pos_of_pos (phiHat_pos S)
  have hjensen_exp : ∀ ω i, ‖v ω i‖ ^ 2 ≤
      (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
        ∑ j, expectedColMatrix M S.pHat i j * ‖S.Y k ω j‖ ^ 2 := fun ω i ↦ by
    set s : ℝ := ∑ l, expectedColMatrix M S.pHat i l
    have hB_nn : ∀ a b, 0 ≤ expectedColMatrix M S.pHat a b := fun a b ↦
      Matrix.nonneg_of_mem_colStochastic
        (expectedColMatrix_mem_colStochastic M (fun x y ↦ (S.pHat_pos x y).le) S.pHat_le_one)
    have hs_pos : 0 < s := by
      have hd := expectedColMatrix_diag_pos M S.pHat_le_one i
      exact hd.trans_le (Finset.single_le_sum (fun l _ ↦ hB_nn i l) (Finset.mem_univ i))
    have hsq : ‖v ω i‖ ^ 2 ≤ s * ∑ j, expectedColMatrix M S.pHat i j * ‖S.Y k ω j‖ ^ 2 := by
      have hrew : v ω i = s • ∑ j, (expectedColMatrix M S.pHat i j / s) • S.Y k ω j := by
        simp_rw [v, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_div_cancel₀ _ hs_pos.ne']
      rw [hrew, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow]
      have hw_nn : ∀ j ∈ Finset.univ, 0 ≤ expectedColMatrix M S.pHat i j / s := fun j _ ↦
        div_nonneg (hB_nn i j) hs_pos.le
      have hw_sum : ∑ j ∈ Finset.univ, expectedColMatrix M S.pHat i j / s = 1 := by
        rw [← Finset.sum_div, div_self hs_pos.ne']
      have hj : ‖∑ j, (expectedColMatrix M S.pHat i j / s) • S.Y k ω j‖ ^ 2 ≤
          ∑ j, (expectedColMatrix M S.pHat i j / s) * ‖S.Y k ω j‖ ^ 2 := by
        have htri : ‖∑ j, (expectedColMatrix M S.pHat i j / s) • S.Y k ω j‖ ≤
            ∑ j, (expectedColMatrix M S.pHat i j / s) * ‖S.Y k ω j‖ := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg (hw_nn j (Finset.mem_univ j))]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun j ↦ Real.sqrt (expectedColMatrix M S.pHat i j / s))
          (fun j ↦ Real.sqrt (expectedColMatrix M S.pHat i j / s) * ‖S.Y k ω j‖)
        have h1 : (∑ j, Real.sqrt (expectedColMatrix M S.pHat i j / s) *
            (Real.sqrt (expectedColMatrix M S.pHat i j / s) * ‖S.Y k ω j‖)) =
            ∑ j, (expectedColMatrix M S.pHat i j / s) * ‖S.Y k ω j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, Real.mul_self_sqrt (hw_nn j (Finset.mem_univ j))]
        have h2 : ∑ j, Real.sqrt (expectedColMatrix M S.pHat i j / s) ^ 2 = 1 := by
          trans ∑ j, expectedColMatrix M S.pHat i j / s
          · exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hw_nn j (Finset.mem_univ j))
          · exact hw_sum
        have h3 : ∑ j, (Real.sqrt (expectedColMatrix M S.pHat i j / s) * ‖S.Y k ω j‖) ^ 2 =
            ∑ j, (expectedColMatrix M S.pHat i j / s) * ‖S.Y k ω j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_pow, Real.sq_sqrt (hw_nn j (Finset.mem_univ j))]
        rw [h1, h2, one_mul, h3] at hcs
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
      calc s ^ 2 * ‖∑ j, (expectedColMatrix M S.pHat i j / s) • S.Y k ω j‖ ^ 2
          ≤ s ^ 2 * ∑ j, (expectedColMatrix M S.pHat i j / s) * ‖S.Y k ω j‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hj (sq_nonneg _)
        _ = s * ∑ j, expectedColMatrix M S.pHat i j * ‖S.Y k ω j‖ ^ 2 := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            field_simp [hs_pos.ne']
    have hs_le : s ≤ Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S) := by
      have hs_ub : s ≤ (Matrix.minVecEntry (piHat S))⁻¹ * piHat S i := by
        have hmv := congrFun (piHat_mulVec S) i
        simp only [Matrix.mulVec, dotProduct] at hmv
        calc s = ∑ l, (piHat S l)⁻¹ * (expectedColMatrix M S.pHat i l * piHat S l) := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              field_simp [(piHat_pos S l).ne']
          _ ≤ ∑ l, (Matrix.minVecEntry (piHat S))⁻¹ *
                (expectedColMatrix M S.pHat i l * piHat S l) := by
              refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right
                (inv_anti₀ hpi_min (Matrix.minVecEntry_le (piHat S) l))
                (mul_nonneg (hB_nn i l) (piHat_pos S l).le)
          _ = (Matrix.minVecEntry (piHat S))⁻¹ * piHat S i := by
              rw [← Finset.mul_sum, hmv]
      calc s ≤ (Matrix.minVecEntry (piHat S))⁻¹ * piHat S i := hs_ub
        _ ≤ (Matrix.minVecEntry (piHat S))⁻¹ * Matrix.maxVecEntry (piHat S) :=
            mul_le_mul_of_nonneg_left (Matrix.le_maxVecEntry (piHat S) i)
              (inv_nonneg.mpr hpi_min.le)
        _ = Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S) := by ring
    exact hsq.trans (mul_le_mul_of_nonneg_right hs_le
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB_nn i j) (sq_nonneg _)))
  have hv_sum_int : ∀ i, ∫ ω, ‖v ω i‖ ^ 2 ∂μ ≤
      (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
        ∑ j, expectedColMatrix M S.pHat i j * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := fun i ↦ by
    have hv_mem : MemLp (fun ω ↦ v ω i) 2 μ :=
      memLp_finsetSum Finset.univ fun j _ ↦
        (Y_memLp S k j).const_smul (expectedColMatrix M S.pHat i j)
    have hrhs_int : Integrable (fun ω ↦
        (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
          ∑ j, expectedColMatrix M S.pHat i j * ‖S.Y k ω j‖ ^ 2) μ :=
      (integrable_finsetSum _ fun j _ ↦
        ((Y_memLp S k j).integrable_norm_pow two_ne_zero).const_mul _).const_mul _
    calc ∫ ω, ‖v ω i‖ ^ 2 ∂μ
        ≤ ∫ ω, (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
            ∑ j, expectedColMatrix M S.pHat i j * ‖S.Y k ω j‖ ^ 2 ∂μ :=
          integral_mono (hv_mem.integrable_norm_pow two_ne_zero) hrhs_int (fun ω ↦ hjensen_exp ω i)
      _ = (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
            ∑ j, expectedColMatrix M S.pHat i j * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ ↦
            ((Y_memLp S k j).integrable_norm_pow two_ne_zero).const_mul _]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hy_int_sum : ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω) ∂μ =
      ∑ j, (piHat S j)⁻¹ * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := by
    simp_rw [weightedRowNormSq_def]
    rw [integral_finsetSum _ fun j _ ↦
      ((Y_memLp S k j).integrable_norm_pow two_ne_zero).const_mul _]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hcol_sum : ∀ j, ∑ i, expectedColMatrix M S.pHat i j = 1 := fun j ↦
    Matrix.sum_col_of_mem_colStochastic
      (expectedColMatrix_mem_colStochastic M (fun x y ↦ (S.pHat_pos x y).le) S.pHat_le_one) j
  have hweight_le : ∀ i, phiHat S i * S.η k i ^ 2 ≤
      Matrix.maxVecEntry (phiHat S) * maxEta S k ^ 2 := fun i ↦
    mul_le_mul (Matrix.le_maxVecEntry (phiHat S) i)
      (pow_le_pow_left₀ (S.η_nonneg k i) (le_maxEta S k i) 2) (sq_nonneg _) hphi_max.le
  have h1 : ∑ i, phiHat S i * S.η k i ^ 2 * ∫ ω, ‖u ω i‖ ^ 2 ∂μ ≤
      (Matrix.maxVecEntry (phiHat S) * maxEta S k ^ 2) *
        ∑ i, (∫ ω, ‖v ω i‖ ^ 2 ∂μ +
          (∑ l ∈ Finset.univ.filter (· ≠ i),
            M.B l i ^ 2 * S.pHat l i * (1 - S.pHat l i)) * ∫ ω, ‖S.Y k ω i‖ ^ 2 ∂μ +
          ∑ j ∈ Finset.univ.filter (· ≠ i),
            M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j) * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hu_eq : ∫ ω, ‖u ω i‖ ^ 2 ∂μ =
        ∫ ω, ‖v ω i‖ ^ 2 ∂μ +
          (∑ l ∈ Finset.univ.filter (· ≠ i),
            M.B l i ^ 2 * S.pHat l i * (1 - S.pHat l i)) * ∫ ω, ‖S.Y k ω i‖ ^ 2 ∂μ +
          ∑ j ∈ Finset.univ.filter (· ≠ i),
            M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j) * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ :=
      integral_sporadicCol_mul_norm_sq S k i (Y_memLp S k) (S.Y_meas k)
    rw [hu_eq]
    exact mul_le_mul_of_nonneg_right (hweight_le i) (hu_eq ▸ integral_nonneg fun ω ↦ sq_nonneg _)
  have htermA : ∑ i, ∫ ω, ‖v ω i‖ ^ 2 ∂μ ≤
      (Matrix.maxVecEntry (piHat S) ^ 2 / Matrix.minVecEntry (piHat S)) *
        ∑ j, (piHat S j)⁻¹ * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := by
    have h1a : ∑ i, ∫ ω, ‖v ω i‖ ^ 2 ∂μ ≤
        (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
          ∑ i, ∑ j, expectedColMatrix M S.pHat i j * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hv_sum_int i
    have h2a : ∑ i, ∑ j, expectedColMatrix M S.pHat i j * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ =
        ∑ j, ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, hcol_sum j, one_mul]
    have h3a : ∑ j, ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ ≤
        Matrix.maxVecEntry (piHat S) * ∑ j, (piHat S j)⁻¹ * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj_nn : 0 ≤ ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
      calc ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ
          = (piHat S j * (piHat S j)⁻¹) * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := by
            rw [mul_inv_cancel₀ (piHat_pos S j).ne', one_mul]
        _ ≤ Matrix.maxVecEntry (piHat S) * ((piHat S j)⁻¹ * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right (Matrix.le_maxVecEntry (piHat S) j)
              (mul_nonneg (inv_nonneg.mpr (piHat_pos S j).le) hj_nn)
    calc ∑ i, ∫ ω, ‖v ω i‖ ^ 2 ∂μ
        ≤ (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
            ∑ j, ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := h2a ▸ h1a
      _ ≤ (Matrix.maxVecEntry (piHat S) / Matrix.minVecEntry (piHat S)) *
            (Matrix.maxVecEntry (piHat S) * ∑ j, (piHat S j)⁻¹ * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left h3a (div_nonneg hpi_max.le hpi_min.le)
      _ = (Matrix.maxVecEntry (piHat S) ^ 2 / Matrix.minVecEntry (piHat S)) *
            ∑ j, (piHat S j)⁻¹ * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := by ring
  have hlink_nn : ∀ a b, 0 ≤ M.B a b ^ 2 * S.pHat a b * (1 - S.pHat a b) := fun a b ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (S.pHat_pos a b).le) (sub_nonneg.mpr (S.pHat_le_one a b))
  have htermB : ∑ i, (∑ l ∈ Finset.univ.filter (· ≠ i),
        M.B l i ^ 2 * S.pHat l i * (1 - S.pHat l i)) * ∫ ω, ‖S.Y k ω i‖ ^ 2 ∂μ ≤
      (m : ℝ) * (Matrix.maxVecEntry fun j ↦ piHat S j * colLinkVar S j) *
        ∑ j, (piHat S j)⁻¹ * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj_nn : 0 ≤ ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    have hle_col : ∑ l ∈ Finset.univ.filter (· ≠ j),
          M.B l j ^ 2 * S.pHat l j * (1 - S.pHat l j) ≤ (m : ℝ) * colLinkVar S j := by
      rw [colLinkVar_def, avgFin_def, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ hlink_nn _ _
    have hsup : piHat S j * colLinkVar S j ≤
        Matrix.maxVecEntry fun r ↦ piHat S r * colLinkVar S r :=
      Matrix.le_maxVecEntry (fun r ↦ piHat S r * colLinkVar S r) j
    calc (∑ l ∈ Finset.univ.filter (· ≠ j),
            M.B l j ^ 2 * S.pHat l j * (1 - S.pHat l j)) * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ
        ≤ ((m : ℝ) * colLinkVar S j) * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_right hle_col hj_nn
      _ = (m : ℝ) * (piHat S j * colLinkVar S j) * ((piHat S j)⁻¹ * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ) := by
          field_simp [(piHat_pos S j).ne']
      _ ≤ (m : ℝ) * (Matrix.maxVecEntry fun r ↦ piHat S r * colLinkVar S r) *
            ((piHat S j)⁻¹ * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsup hm_pos.le)
            (mul_nonneg (inv_nonneg.mpr (piHat_pos S j).le) hj_nn)
  have htermC : ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i),
        M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j) * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ ≤
      (m : ℝ) * (Matrix.maxVecEntry fun j ↦ piHat S j * colLinkVar S j) *
        ∑ j, (piHat S j)⁻¹ * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := by
    have hswap : ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i),
          M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j) * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ =
        ∑ j, (∑ i ∈ Finset.univ.filter (· ≠ j),
          M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, Ne.symm hij]
    exact hswap ▸ htermB
  rw [hlhs_eq, hy_int_sum, kappa3_def]
  calc ∑ i, phiHat S i * S.η k i ^ 2 * ∫ ω, ‖u ω i‖ ^ 2 ∂μ
      ≤ (Matrix.maxVecEntry (phiHat S) * maxEta S k ^ 2) *
          (∑ i, ∫ ω, ‖v ω i‖ ^ 2 ∂μ +
            ∑ i, (∑ l ∈ Finset.univ.filter (· ≠ i),
              M.B l i ^ 2 * S.pHat l i * (1 - S.pHat l i)) * ∫ ω, ‖S.Y k ω i‖ ^ 2 ∂μ +
            ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i),
              M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j) * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ) := by
          simpa only [Finset.sum_add_distrib] using h1
    _ ≤ (Matrix.maxVecEntry (phiHat S) * maxEta S k ^ 2) *
          ((Matrix.maxVecEntry (piHat S) ^ 2 / Matrix.minVecEntry (piHat S) +
              2 * (m : ℝ) * Matrix.maxVecEntry fun j ↦ piHat S j * colLinkVar S j) *
            ∑ j, (piHat S j)⁻¹ * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hphi_max.le (sq_nonneg _))
          linarith
    _ = Matrix.maxVecEntry (phiHat S) *
          (Matrix.maxVecEntry (piHat S) ^ 2 / Matrix.minVecEntry (piHat S) +
            2 * (m : ℝ) * Matrix.maxVecEntry fun j ↦ piHat S j * colLinkVar S j) *
          maxEta S k ^ 2 * ∑ j, (piHat S j)⁻¹ * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := by ring

/-- `Lemma B.2(iii)`: `φ̂`-weighted variance of the sporadic descent step
`Λ_η^(k) B̂^(k) Y^(k)`. -/
theorem descentEffect_yConsPhi (k : ℕ) :
    ∫ ω, weightedRowNormSq (phiHat S)
        (fun i ↦ (S.η k i • ∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j) -
          weightedAvg (phiHat S)
            (fun l ↦ S.η k l • ∑ j, sporadicColMatrix M (S.vHat k ω) l j • S.Y k ω j)) ∂μ ≤
      kappa3 S * maxEta S k ^ 2 *
        ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω) ∂μ := by
  have _ := S.prob
  let w : Ω → Fin m → EuclideanSpace ℝ (Fin n) :=
    fun ω i ↦ S.η k i • ∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j
  have hw_mem : ∀ i, MemLp (fun ω ↦ w ω i) 2 μ := fun i ↦
    (memLp_finsetSum Finset.univ fun j _ ↦ memLp_smul_of_bound zero_le_one
      (sporadicColMatrix_stronglyMeasurable S k i j).aestronglyMeasurable
      (fun ω ↦ sporadicColMatrix_abs_le_one S k ω i j) (Y_memLp S k j)).const_smul (S.η k i)
  have hw_bar_mem : MemLp (fun ω ↦ weightedAvg (phiHat S) (w ω)) 2 μ := by
    simp_rw [weightedAvg_def]
    exact memLp_finsetSum Finset.univ fun i _ ↦ (hw_mem i).const_smul (phiHat S i)
  have hlhs_int : Integrable (fun ω ↦ weightedRowNormSq (phiHat S)
      (fun i ↦ w ω i - weightedAvg (phiHat S) (w ω))) μ :=
    integrable_finsetSum _ fun i _ ↦
      (((hw_mem i).sub hw_bar_mem).integrable_norm_pow two_ne_zero).const_mul _
  have hrhs_int : Integrable (fun ω ↦ weightedRowNormSq (phiHat S) (w ω)) μ :=
    integrable_finsetSum _ fun i _ ↦ ((hw_mem i).integrable_norm_pow two_ne_zero).const_mul _
  calc ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ w ω i - weightedAvg (phiHat S) (w ω)) ∂μ
      ≤ ∫ ω, weightedRowNormSq (phiHat S) (w ω) ∂μ :=
        integral_mono hlhs_int hrhs_int fun ω ↦
          weightedRowNormSq_sub_weightedAvg_le (phiHat_sum S) _
    _ ≤ kappa3 S * maxEta S k ^ 2 *
          ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω) ∂μ :=
        descentEffect_etaBy_phiNormSq S k

end DescentEffect

end

end Papers.arxiv_2602_00791
