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

public import Papers.arxiv_2602_00791.ColContraction
public import Papers.arxiv_2602_00791.DescentStepBounds

/-!
# Gradient Consensus Bound (`Lemma B.6`) for `Spod-GT`

Formalization of repaired `Lemma B.6` (`lemma:gradconsensus`, with the omitted factor of `m` on
`1 ∇F(x̄_{φ̂}^(k))` restored) for `arXiv:2602.00791v1`.

## Main declarations

* `gradConsensus_le`: repaired `Lemma B.6` bounding
  `E[‖Λ_{π̂}⁻¹ B̂^(k) Y^(k) - m 1 ∇F(x̄^(k))‖_{π̂}²]`.

## Source correspondence

Corresponds to `appendix.tex` (`Lemma B.6`).

## Formalization Notes

* Restores the omitted factor of `m` on `1 ∇F(x̄_{φ̂}^(k))` (`Eq. (33)` vs. `Eq. (68)`);
  see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section LemmaB6

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

/-- Repaired `Lemma B.6` (with omitted factor `m` on `∇F(x̄_{φ̂}^(k))` restored): bound on
`E[‖Λ_{π̂}⁻¹ B̂^(k) Y^(k) - m 1 ∇F(x̄_{φ̂}^(k))‖_{π̂}²]`. -/
theorem gradConsensus_le (G : GradDiversity P) (R_B : Matrix.DirectedRouting M.B) (k : ℕ) :
    ∫ ω, weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • (∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j) -
          (m : ℝ) • globalGrad P (xBar S k ω)) ∂μ ≤
      3 * (rhoHatB S R_B + rho0B S) *
        ∫ ω, weightedRowNormSq (piHat S)
          (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
        (m : ℝ) ^ 2 * (1 + 3 * rho0B S) * (avgSigma0Sq S + 3 * avgDelta0Sq G S) +
        (m : ℝ) * (1 + 3 * rho0B S) * kappa1 S *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        (m : ℝ) ^ 2 *
          (2 * avgSigma1Sq S + 3 * avgDelta1Sq G S + 3 * rho0B S * kappa2 G S) *
          ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
  have _ := S.prob
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have hm := M.hm; omega)
  let t1 : Ω → Fin m → EuclideanSpace ℝ (Fin n) := fun ω i ↦
    (piHat S i)⁻¹ • (∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j) -
      (m : ℝ) • yBar S k ω
  let t2 : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ (m : ℝ) • (gBarV S k ω - avgGradFX S k ω)
  let t3 : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    (m : ℝ) • (avgGradFX S k ω - avgGradFXBar S k ω)
  let t4 : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    (m : ℝ) • (avgGradFXBar S k ω - globalGrad P (xBar S k ω))
  have ht1_mem : ∀ i, MemLp (fun ω ↦ t1 ω i) 2 μ := fun i ↦
    ((memLp_finsetSum Finset.univ fun j _ ↦ memLp_smul_of_bound zero_le_one
      (sporadicColMatrix_stronglyMeasurable S k i j).aestronglyMeasurable
      (fun ω ↦ sporadicColMatrix_abs_le_one S k ω i j) (Y_memLp S k j)).const_smul
      (piHat S i)⁻¹).sub ((yBar_memLp S k).const_smul (m : ℝ))
  have ht2_mem : MemLp t2 2 μ := ((gBarV_memLp S k).sub (avgGradFX_memLp S k)).const_smul (m : ℝ)
  have ht3_mem : MemLp t3 2 μ :=
    ((avgGradFX_memLp S k).sub (avgGradFXBar_memLp S k)).const_smul (m : ℝ)
  have ht4_mem : MemLp t4 2 μ :=
    ((avgGradFXBar_memLp S k).sub (globalGrad_xBar_memLp S k)).const_smul (m : ℝ)
  have ht1_sum_zero : ∀ ω, ∑ i, piHat S i • t1 ω i = 0 := fun ω ↦ by
    have hsto := sporadicColMatrix_mem_colStochastic M
      (fun a b ↦ (process_vHat_bdd S (k := k) (ω := ω) (i := a) (j := b)).1)
      (fun a b ↦ (process_vHat_bdd S (k := k) (ω := ω) (i := a) (j := b)).2)
    have h1 : ∑ i, piHat S i • ((piHat S i)⁻¹ •
        ∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j) = ∑ j, S.Y k ω j := by
      calc ∑ i, piHat S i • ((piHat S i)⁻¹ •
              ∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j)
          = ∑ i, ∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [smul_smul, mul_inv_cancel₀ (piHat_pos S i).ne', one_smul]
        _ = ∑ j, (∑ i, sporadicColMatrix M (S.vHat k ω) i j) • S.Y k ω j := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ by simp only [Finset.sum_smul]
        _ = ∑ j, S.Y k ω j := Finset.sum_congr rfl fun j _ ↦ by
            rw [Matrix.sum_col_of_mem_colStochastic hsto j, one_smul]
    have h2 : ∑ i, piHat S i • ((m : ℝ) • yBar S k ω) = ∑ j, S.Y k ω j := by
      rw [← Finset.sum_smul, piHat_sum S, one_smul, yBar_def, smul_smul, mul_inv_cancel₀ hm_ne,
        one_smul]
    simp only [t1, smul_sub, Finset.sum_sub_distrib, h1, h2, sub_self]
  have hpt_ortho : ∀ ω, weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • (∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j) -
          (m : ℝ) • globalGrad P (xBar S k ω)) =
      weightedRowNormSq (piHat S) (t1 ω) + ‖t2 ω + (t3 ω + t4 ω)‖ ^ 2 := fun ω ↦ by
    have hrew : ∀ i, (piHat S i)⁻¹ • (∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j) -
        (m : ℝ) • globalGrad P (xBar S k ω) = t1 ω i + (t2 ω + (t3 ω + t4 ω)) := fun i ↦ by
      simp only [t1, t2, t3, t4, yBar_eq_gBarV S k, smul_sub]
      abel
    have hpt : ∀ i, piHat S i *
        ‖(piHat S i)⁻¹ • (∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j) -
          (m : ℝ) • globalGrad P (xBar S k ω)‖ ^ 2 =
        piHat S i * ‖t1 ω i‖ ^ 2 + piHat S i * (2 * ⟪t1 ω i, t2 ω + (t3 ω + t4 ω)⟫) +
          piHat S i * ‖t2 ω + (t3 ω + t4 ω)‖ ^ 2 := fun i ↦ by
      rw [hrew i, norm_add_sq_real]; ring
    rw [weightedRowNormSq_def, weightedRowNormSq_def]
    simp_rw [hpt, Finset.sum_add_distrib]
    have hcross : ∑ i, piHat S i * (2 * ⟪t1 ω i, t2 ω + (t3 ω + t4 ω)⟫) = 0 := by
      calc ∑ i, piHat S i * (2 * ⟪t1 ω i, t2 ω + (t3 ω + t4 ω)⟫)
          = 2 * ∑ i, ⟪piHat S i • t1 ω i, t2 ω + (t3 ω + t4 ω)⟫ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [real_inner_smul_left]; ring
        _ = 2 * ⟪∑ i, piHat S i • t1 ω i, t2 ω + (t3 ω + t4 ω)⟫ := by rw [← sum_inner]
        _ = 0 := by rw [ht1_sum_zero ω, inner_zero_left, mul_zero]
    have hconst : ∑ i, piHat S i * ‖t2 ω + (t3 ω + t4 ω)‖ ^ 2 = ‖t2 ω + (t3 ω + t4 ω)‖ ^ 2 := by
      rw [← Finset.sum_mul, piHat_sum S, one_mul]
    rw [hcross, add_zero, hconst]
  have ht1_int : Integrable (fun ω ↦ weightedRowNormSq (piHat S) (t1 ω)) μ :=
    integrable_finsetSum _ fun i _ ↦ ((ht1_mem i).integrable_norm_pow two_ne_zero).const_mul _
  have hu_int : Integrable (fun ω ↦ ‖t2 ω + (t3 ω + t4 ω)‖ ^ 2) μ :=
    (ht2_mem.add (ht3_mem.add ht4_mem)).integrable_norm_pow two_ne_zero
  have hcross_zero : ∫ ω, ⟪t2 ω, t3 ω + t4 ω⟫ ∂μ = 0 := by
    have hrew : ∀ ω, t2 ω = ∑ i, S.v k ω i • (S.g k ω i - P.gradF i (S.X k ω i)) := fun ω ↦ by
      simp only [t2, gBarV_def, avgGradFX_def, ← smul_sub, ← Finset.sum_sub_distrib, smul_smul,
        mul_inv_cancel₀ hm_ne, one_smul]
    have hmeas34 : StronglyMeasurable[S.𝒢V k] (fun ω ↦ t3 ω + t4 ω) := by
      have hm_avgFX := avgGradFX_stronglyMeasurable_𝒢V S k
      have hm_avgFXBar : StronglyMeasurable[S.𝒢V k] (fun ω ↦ avgGradFXBar S k ω) := by
        simp_rw [avgGradFXBar_def]
        exact (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
          (S.v_meas k i).smul ((gradF_xBar_stronglyMeasurable_𝒢 S k i).mono
            (S.𝒢_le_𝒢V k))).const_smul ((m : ℝ)⁻¹)
      have hm_gg : StronglyMeasurable[S.𝒢V k] (fun ω ↦ globalGrad P (xBar S k ω)) :=
        (globalGrad_xBar_stronglyMeasurable_𝒢 S k).mono (S.𝒢_le_𝒢V k)
      exact ((hm_avgFX.sub hm_avgFXBar).const_smul (m : ℝ)).add
        ((hm_avgFXBar.sub hm_gg).const_smul (m : ℝ))
    have hterm_int : ∀ i, Integrable
        (fun ω ↦ ⟪S.g k ω i - P.gradF i (S.X k ω i), S.v k ω i • (t3 ω + t4 ω)⟫) μ := fun i ↦
      memLp_integrable_inner ((S.g_memLp k i).sub (gradF_X_memLp S k i))
        (v_memLp_smul S k i (ht3_mem.add ht4_mem))
    have hexp : ∀ ω, ⟪t2 ω, t3 ω + t4 ω⟫ =
        ∑ i, ⟪S.g k ω i - P.gradF i (S.X k ω i), S.v k ω i • (t3 ω + t4 ω)⟫ := fun ω ↦ by
      rw [hrew ω, sum_inner]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [real_inner_smul_left, real_inner_smul_right]
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ ↦ hterm_int i]
    exact Finset.sum_eq_zero fun i _ ↦ gradF_X_sub_g_integral_inner_eq_zero S k i
      (v_memLp_smul S k i (ht3_mem.add ht4_mem)) ((S.v_meas k i).smul hmeas34)
  have hu_le : ∫ ω, ‖t2 ω + (t3 ω + t4 ω)‖ ^ 2 ∂μ ≤
      (m : ℝ) ^ 2 * ∫ ω, ‖gBarV S k ω - avgGradFX S k ω‖ ^ 2 ∂μ +
        2 * (m : ℝ) ^ 2 * ∫ ω, ‖avgGradFX S k ω - avgGradFXBar S k ω‖ ^ 2 ∂μ +
        2 * (m : ℝ) ^ 2 * ∫ ω, ‖avgGradFXBar S k ω - globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
    have ht2_int : Integrable (fun ω ↦ ‖t2 ω‖ ^ 2) μ := ht2_mem.integrable_norm_pow two_ne_zero
    have ht34_int : Integrable (fun ω ↦ ‖t3 ω + t4 ω‖ ^ 2) μ :=
      (ht3_mem.add ht4_mem).integrable_norm_pow two_ne_zero
    have ht3_int : Integrable (fun ω ↦ ‖t3 ω‖ ^ 2) μ := ht3_mem.integrable_norm_pow two_ne_zero
    have ht4_int : Integrable (fun ω ↦ ‖t4 ω‖ ^ 2) μ := ht4_mem.integrable_norm_pow two_ne_zero
    have hc_int : Integrable (fun ω ↦ 2 * ⟪t2 ω, t3 ω + t4 ω⟫) μ :=
      (memLp_integrable_inner ht2_mem (ht3_mem.add ht4_mem)).const_mul 2
    have h1 : ∫ ω, ‖t2 ω + (t3 ω + t4 ω)‖ ^ 2 ∂μ =
        ∫ ω, ‖t2 ω‖ ^ 2 ∂μ + ∫ ω, ‖t3 ω + t4 ω‖ ^ 2 ∂μ := by
      have hpt : ∀ ω, ‖t2 ω + (t3 ω + t4 ω)‖ ^ 2 =
          (‖t2 ω‖ ^ 2 + ‖t3 ω + t4 ω‖ ^ 2) + 2 * ⟪t2 ω, t3 ω + t4 ω⟫ := fun ω ↦ by
        rw [norm_add_sq_real]; ring
      simp_rw [hpt]
      rw [integral_add (f := fun ω ↦ ‖t2 ω‖ ^ 2 + ‖t3 ω + t4 ω‖ ^ 2)
          (g := fun ω ↦ 2 * ⟪t2 ω, t3 ω + t4 ω⟫) (ht2_int.add ht34_int) hc_int,
        integral_add (f := fun ω ↦ ‖t2 ω‖ ^ 2) (g := fun ω ↦ ‖t3 ω + t4 ω‖ ^ 2) ht2_int ht34_int,
        integral_const_mul, hcross_zero, mul_zero, add_zero]
    have h2 : ∫ ω, ‖t3 ω + t4 ω‖ ^ 2 ∂μ ≤ 2 * ∫ ω, ‖t3 ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖t4 ω‖ ^ 2 ∂μ := by
      calc ∫ ω, ‖t3 ω + t4 ω‖ ^ 2 ∂μ
          ≤ ∫ ω, 2 * ‖t3 ω‖ ^ 2 + 2 * ‖t4 ω‖ ^ 2 ∂μ :=
            integral_mono ht34_int ((ht3_int.const_mul 2).add (ht4_int.const_mul 2)) fun ω ↦
              (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (t3 ω) (t4 ω)) 2).trans
                (by nlinarith [sq_nonneg (‖t3 ω‖ - ‖t4 ω‖)])
        _ = 2 * ∫ ω, ‖t3 ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖t4 ω‖ ^ 2 ∂μ := by
            rw [integral_add (ht3_int.const_mul 2) (ht4_int.const_mul 2),
              integral_const_mul, integral_const_mul]
    have hm_n : ∀ u : EuclideanSpace ℝ (Fin n), ‖(m : ℝ) • u‖ ^ 2 = (m : ℝ) ^ 2 * ‖u‖ ^ 2 :=
      fun u ↦ by rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg m), mul_pow]
    simp_rw [t2, t3, t4, hm_n, integral_const_mul] at h1 h2
    linarith
  have h1 : ∫ ω, weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • (∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j) -
          (m : ℝ) • globalGrad P (xBar S k ω)) ∂μ =
      ∫ ω, weightedRowNormSq (piHat S) (t1 ω) ∂μ + ∫ ω, ‖t2 ω + (t3 ω + t4 ω)‖ ^ 2 ∂μ := by
    simp_rw [hpt_ortho]
    exact integral_add ht1_int hu_int
  have hcol := sporadicCol_Y_contraction S R_B k
  have hcol_weak : ∫ ω, weightedRowNormSq (piHat S) (t1 ω) ∂μ ≤
      3 * (rhoHatB S R_B + rho0B S) *
        ∫ ω, weightedRowNormSq (piHat S)
          (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
        3 * (m : ℝ) ^ 2 * rho0B S * ∫ ω, ‖yBar S k ω‖ ^ 2 ∂μ := by
    have hnn1 : 0 ≤ (rhoHatB S R_B + rho0B S) * ∫ ω, weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ :=
      mul_nonneg (add_nonneg (rhoHatB_mem_Ico S R_B).1 (rho0B_nonneg S))
        (integral_nonneg fun ω ↦ weightedRowNormSq_nonneg (fun i ↦ (piHat_pos S i).le) _)
    have hnn2 : 0 ≤ (m : ℝ) ^ 2 * rho0B S * ∫ ω, ‖yBar S k ω‖ ^ 2 ∂μ :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (rho0B_nonneg S)) (integral_nonneg fun ω ↦ sq_nonneg _)
    change ∫ ω, weightedRowNormSq (piHat S) (t1 ω) ∂μ ≤ _
    linarith
  have hybar := descentEffect_yBar S G k
  have hm2_rho0B_nn : 0 ≤ 3 * (m : ℝ) ^ 2 * rho0B S := by positivity [rho0B_nonneg S]
  have hybar_mul := mul_le_mul_of_nonneg_left hybar hm2_rho0B_nn
  have hsgd := integral_gBarV_sub_avgGradFX_norm_sq_le_sum S k
  have hlip := integral_avgGradFX_sub_avgGradFXBar_norm_sq_le_sum S k
  have hbern := gradError_bernoulli S G k
  have hx_int : ∀ i, Integrable (fun ω ↦ phiHat S i * ‖S.X k ω i - xBar S k ω‖ ^ 2) μ := fun i ↦
    (((X_memLp S k i).sub (xBar_memLp S k)).integrable_norm_pow two_ne_zero).const_mul (phiHat S i)
  have hsum_int : ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ =
      ∑ i, phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ := by
    simp_rw [weightedRowNormSq_def]
    rw [integral_finsetSum _ fun i _ ↦ hx_int i]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have hX_comb : (m : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ i, (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 /
        S.B i) * S.p i * globalLip P ^ 2) * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ) +
      2 * (m : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ i, (S.p i * P.L i ^ 2) *
        ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ) ≤
      (m : ℝ) * kappa1 S *
        ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ := by
    rw [hsum_int]
    have hlhs_rew : (m : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ i, (2 * ((1 - (S.B i : ℝ) / S.D i) *
          S.σ₁ i ^ 2 / S.B i) * S.p i * globalLip P ^ 2) * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ) +
        2 * (m : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ i, (S.p i * P.L i ^ 2) *
          ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ) =
        ∑ i, ((m : ℝ) * (S.p i / phiHat S i *
          (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
            2 * P.L i ^ 2))) * (phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hm_ne, (phiHat_pos S i).ne']
    rw [hlhs_rew, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hnn : 0 ≤ phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ :=
      mul_nonneg (phiHat_pos S i).le (integral_nonneg fun ω ↦ sq_nonneg _)
    have hle_k1 : S.p i / phiHat S i *
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
          2 * P.L i ^ 2) ≤ kappa1 S := by
      have h23 : 2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
            2 * P.L i ^ 2 ≤
          2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
            3 * P.L i ^ 2 := by
        linarith [sq_nonneg (P.L i)]
      exact (mul_le_mul_of_nonneg_left h23
        (div_nonneg (S.p_pos i).le (phiHat_pos S i).le)).trans (le_kappa1 S i)
    calc _ ≤ ((m : ℝ) * kappa1 S) * (phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle_k1 (Nat.cast_nonneg _)) hnn
      _ = _ := by ring
  have hm2_delta_nn : 0 ≤ (m : ℝ) ^ 2 * avgDelta0Sq G S :=
    mul_nonneg (sq_nonneg _) (avgDelta0Sq_nonneg G S)
  have hm2_delta1_nn :
      0 ≤ (m : ℝ) ^ 2 * avgDelta1Sq G S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (avgDelta1Sq_nonneg G S))
      (integral_nonneg fun ω ↦ sq_nonneg _)
  have hm2_sgd := mul_le_mul_of_nonneg_left hsgd (sq_nonneg (m : ℝ))
  have hm2_lip := mul_le_mul_of_nonneg_left hlip (by positivity : 0 ≤ 2 * (m : ℝ) ^ 2)
  have hm2_bern := mul_le_mul_of_nonneg_left hbern (by positivity : 0 ≤ 2 * (m : ℝ) ^ 2)
  have hybar_exp : 3 * (m : ℝ) ^ 2 * rho0B S * ∫ ω, ‖yBar S k ω‖ ^ 2 ∂μ ≤
      3 * (m : ℝ) ^ 2 * rho0B S * (avgSigma0Sq S + 3 * avgDelta0Sq G S) +
        (m : ℝ) * (3 * rho0B S) * kappa1 S *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        (m : ℝ) ^ 2 * (3 * rho0B S * kappa2 G S) *
          ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
    refine hybar_mul.trans_eq ?_
    have hm_cancel : 3 * (m : ℝ) ^ 2 * rho0B S * (kappa1 S / m) =
        (m : ℝ) * (3 * rho0B S) * kappa1 S := by
      field_simp [hm_ne]
    calc 3 * (m : ℝ) ^ 2 * rho0B S * (avgSigma0Sq S + 3 * avgDelta0Sq G S +
          kappa1 S / m * ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
          kappa2 G S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ)
        = 3 * (m : ℝ) ^ 2 * rho0B S * (avgSigma0Sq S + 3 * avgDelta0Sq G S) +
            (3 * (m : ℝ) ^ 2 * rho0B S * (kappa1 S / m)) *
              ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
            (m : ℝ) ^ 2 * (3 * rho0B S * kappa2 G S) *
              ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by ring
      _ = _ := by rw [hm_cancel]
  have hu_exp : ∫ ω, ‖t2 ω + (t3 ω + t4 ω)‖ ^ 2 ∂μ ≤
      (m : ℝ) ^ 2 * (avgSigma0Sq S + 3 * avgDelta0Sq G S) +
        (m : ℝ) * kappa1 S *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        (m : ℝ) ^ 2 * (2 * avgSigma1Sq S + 3 * avgDelta1Sq G S) *
          ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
    have h0 : ∫ ω, ‖t2 ω + (t3 ω + t4 ω)‖ ^ 2 ∂μ ≤
        (m : ℝ) ^ 2 * avgSigma0Sq S + 2 * (m : ℝ) ^ 2 * avgDelta0Sq G S +
          (m : ℝ) * kappa1 S *
            ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
          (2 * (m : ℝ) ^ 2 * avgSigma1Sq S + 2 * (m : ℝ) ^ 2 * avgDelta1Sq G S) *
            ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
      have hm2_sgd_exp : (m : ℝ) ^ 2 * ∫ ω, ‖gBarV S k ω - avgGradFX S k ω‖ ^ 2 ∂μ ≤
          (m : ℝ) ^ 2 * avgSigma0Sq S +
            (m : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ i, (2 * ((1 - (S.B i : ℝ) / S.D i) *
              S.σ₁ i ^ 2 / S.B i) * S.p i * globalLip P ^ 2) *
              ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ) +
            2 * (m : ℝ) ^ 2 * avgSigma1Sq S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
        refine hm2_sgd.trans_eq ?_; ring
      have hm2_bern_exp : 2 * (m : ℝ) ^ 2 *
            ∫ ω, ‖avgGradFXBar S k ω - globalGrad P (xBar S k ω)‖ ^ 2 ∂μ ≤
          2 * (m : ℝ) ^ 2 * avgDelta0Sq G S +
            2 * (m : ℝ) ^ 2 * avgDelta1Sq G S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
        refine hm2_bern.trans_eq ?_; ring
      linarith
    linarith [show (m : ℝ) ^ 2 * (avgSigma0Sq S + 3 * avgDelta0Sq G S) =
        (m : ℝ) ^ 2 * avgSigma0Sq S + 2 * (m : ℝ) ^ 2 * avgDelta0Sq G S +
          (m : ℝ) ^ 2 * avgDelta0Sq G S by ring,
      show (m : ℝ) ^ 2 * (2 * avgSigma1Sq S + 3 * avgDelta1Sq G S) *
          ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ =
        (2 * (m : ℝ) ^ 2 * avgSigma1Sq S + 2 * (m : ℝ) ^ 2 * avgDelta1Sq G S) *
          ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
          (m : ℝ) ^ 2 * avgDelta1Sq G S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ by ring]
  calc ∫ ω, weightedRowNormSq (piHat S)
        (fun i ↦ (piHat S i)⁻¹ • (∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j) -
          (m : ℝ) • globalGrad P (xBar S k ω)) ∂μ
      = ∫ ω, weightedRowNormSq (piHat S) (t1 ω) ∂μ + ∫ ω, ‖t2 ω + (t3 ω + t4 ω)‖ ^ 2 ∂μ := h1
    _ ≤ (3 * (rhoHatB S R_B + rho0B S) *
          ∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
          3 * (m : ℝ) ^ 2 * rho0B S * (avgSigma0Sq S + 3 * avgDelta0Sq G S) +
          (m : ℝ) * (3 * rho0B S) * kappa1 S *
            ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
          (m : ℝ) ^ 2 * (3 * rho0B S * kappa2 G S) *
            ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ) +
        ((m : ℝ) ^ 2 * (avgSigma0Sq S + 3 * avgDelta0Sq G S) +
          (m : ℝ) * kappa1 S *
            ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
          (m : ℝ) ^ 2 * (2 * avgSigma1Sq S + 3 * avgDelta1Sq G S) *
            ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ) := by
          linarith [hcol_weak, hybar_exp, hu_exp]
    _ = _ := by ring

end LemmaB6

end

end Papers.arxiv_2602_00791
