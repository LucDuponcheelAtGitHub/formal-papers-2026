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
# Sporadic Stochastic Gradient Tracking Difference Bound (`Lemma B.5(iii)`)

Formalization of repaired `Lemma B.5(iii)` (`lemma:trackingeffect`) of `arXiv:2602.00791v1`
with sharp repaired `κ₄'`, `κ₅'`, and `4 m` coefficients replacing the literal `appendix.tex`
Eq. (32) constants.

## Main declarations

* `trackingEffect_sporadicSgdDivSharp`: repaired `Lemma B.5(iii)` bounding
  `E[‖Λ_v^(k+1) G^(k+1) - Λ_v^(k) G^(k)‖²]`.

## Source correspondence

Corresponds to `appendix.tex` (`Lemma B.5`).

## Formalization Notes

* Uses repaired `κ₄' = 2 κ₄`, `κ₅'`, and `4 m` coefficients in place of the literal
  `appendix.tex` Eq. (32) constants; see `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section LemmaB5iii

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

private lemma trackingEffect_one_client (G : GradDiversity P) (k : ℕ) (i : Fin m) :
    ∫ ω, ‖S.v (k + 1) ω i • S.g (k + 1) ω i - S.v k ω i • S.g k ω i‖ ^ 2 ∂μ ≤
      4 * S.p i * (S.σ₀ i ^ 2 * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) +
          5 * (1 - S.p i) * G.δ₀ i ^ 2) +
        kappa4Sharp S * (phiHat S i * ∫ ω, ‖S.X (k + 1) ω i - xBar S (k + 1) ω‖ ^ 2 ∂μ +
          phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ) +
        4 * S.p i * (2 * S.σ₁ i ^ 2 * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) +
            5 * (1 - S.p i) * G.δ₁ i ^ 2) *
          ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
        (4 * (S.p i * S.σ₁ i ^ 2 * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)) * globalLip P ^ 2 +
            10 * (S.p i * P.L i ^ 2)) *
          ∫ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ := by
  have _ := S.prob
  let A : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    S.v (k + 1) ω i • (S.g (k + 1) ω i - P.gradF i (S.X (k + 1) ω i))
  let B : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    S.v k ω i • (P.gradF i (S.X k ω i) - S.g k ω i)
  let C : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    S.v (k + 1) ω i • P.gradF i (S.X (k + 1) ω i) - S.v k ω i • P.gradF i (S.X k ω i)
  have hA_mem : MemLp A 2 μ :=
    v_memLp_smul S (k + 1) i ((S.g_memLp (k + 1) i).sub (gradF_X_memLp S (k + 1) i))
  have hB_mem : MemLp B 2 μ :=
    v_memLp_smul S k i ((gradF_X_memLp S k i).sub (S.g_memLp k i))
  have hC_mem : MemLp C 2 μ :=
    (v_memLp_smul S (k + 1) i (gradF_X_memLp S (k + 1) i)).sub
      (v_memLp_smul S k i (gradF_X_memLp S k i))
  have hBC_meas : StronglyMeasurable[S.𝒢V (k + 1)] (fun ω ↦ B ω + C ω) := by
    have hv_k : StronglyMeasurable[S.𝒢V (k + 1)] (fun ω ↦ S.v k ω i) :=
      (S.v_meas k i).mono ((S.𝒢V_le_ℋ k).trans ((S.ℋ_le_𝒢_succ k).trans (S.𝒢_le_𝒢V (k + 1))))
    have hg_k : StronglyMeasurable[S.𝒢V (k + 1)] (fun ω ↦ S.g k ω i) :=
      (S.g_meas k i).mono ((S.ℋ_le_𝒢_succ k).trans (S.𝒢_le_𝒢V (k + 1)))
    have hXk : StronglyMeasurable[S.𝒢V (k + 1)] (fun ω ↦ P.gradF i (S.X k ω i)) :=
      ((P.smooth i).continuous_grad.comp_stronglyMeasurable (S.X_meas k i)).mono
        ((process_𝒢_le_ℋ S k).trans ((S.ℋ_le_𝒢_succ k).trans (S.𝒢_le_𝒢V (k + 1))))
    have hXk1 : StronglyMeasurable[S.𝒢V (k + 1)] (fun ω ↦ P.gradF i (S.X (k + 1) ω i)) :=
      gradF_X_stronglyMeasurable_𝒢V S (k + 1) i
    exact (hv_k.smul (hXk.sub hg_k)).add (((S.v_meas (k + 1) i).smul hXk1).sub (hv_k.smul hXk))
  have hsplit_main : ∀ ω, S.v (k + 1) ω i • S.g (k + 1) ω i - S.v k ω i • S.g k ω i =
      A ω + (B ω + C ω) := fun ω ↦ by
    simp only [A, B, C, smul_sub]; abel
  have hcross_zero : ∫ ω, ⟪A ω, B ω + C ω⟫ ∂μ = 0 := by
    have hrew : ∀ ω, ⟪A ω, B ω + C ω⟫ =
        ⟪S.g (k + 1) ω i - P.gradF i (S.X (k + 1) ω i), S.v (k + 1) ω i • (B ω + C ω)⟫ :=
      fun ω ↦ by simp only [A, real_inner_smul_left, real_inner_smul_right]
    simp_rw [hrew]
    exact gradF_X_sub_g_integral_inner_eq_zero S (k + 1) i
      (v_memLp_smul S (k + 1) i (hB_mem.add hC_mem)) ((S.v_meas (k + 1) i).smul hBC_meas)
  have hsplit_int : ∫ ω, ‖S.v (k + 1) ω i • S.g (k + 1) ω i - S.v k ω i • S.g k ω i‖ ^ 2 ∂μ ≤
      ∫ ω, ‖A ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖B ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖C ω‖ ^ 2 ∂μ := by
    have hA_int : Integrable (fun ω ↦ ‖A ω‖ ^ 2) μ := hA_mem.integrable_norm_pow two_ne_zero
    have hBC_int : Integrable (fun ω ↦ ‖B ω + C ω‖ ^ 2) μ :=
      (hB_mem.add hC_mem).integrable_norm_pow two_ne_zero
    have hc_int : Integrable (fun ω ↦ 2 * ⟪A ω, B ω + C ω⟫) μ :=
      (memLp_integrable_inner hA_mem (hB_mem.add hC_mem)).const_mul 2
    have h1 : ∫ ω, ‖A ω + (B ω + C ω)‖ ^ 2 ∂μ =
        ∫ ω, ‖A ω‖ ^ 2 ∂μ + ∫ ω, ‖B ω + C ω‖ ^ 2 ∂μ := by
      have hpt : ∀ ω, ‖A ω + (B ω + C ω)‖ ^ 2 =
          (‖A ω‖ ^ 2 + ‖B ω + C ω‖ ^ 2) + 2 * ⟪A ω, B ω + C ω⟫ := fun ω ↦ by
        rw [norm_add_sq_real]; ring
      simp_rw [hpt]
      rw [integral_add (f := fun ω ↦ ‖A ω‖ ^ 2 + ‖B ω + C ω‖ ^ 2)
          (g := fun ω ↦ 2 * ⟪A ω, B ω + C ω⟫) (hA_int.add hBC_int) hc_int,
        integral_add (f := fun ω ↦ ‖A ω‖ ^ 2) (g := fun ω ↦ ‖B ω + C ω‖ ^ 2) hA_int hBC_int,
        integral_const_mul, hcross_zero, mul_zero, add_zero]
    have hB_int : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ := hB_mem.integrable_norm_pow two_ne_zero
    have hC_int : Integrable (fun ω ↦ ‖C ω‖ ^ 2) μ := hC_mem.integrable_norm_pow two_ne_zero
    have h2 : ∫ ω, ‖B ω + C ω‖ ^ 2 ∂μ ≤ 2 * ∫ ω, ‖B ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖C ω‖ ^ 2 ∂μ := by
      have hpt : ∀ ω, ‖B ω + C ω‖ ^ 2 ≤ 2 * ‖B ω‖ ^ 2 + 2 * ‖C ω‖ ^ 2 := fun ω ↦
        (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (B ω) (C ω)) 2).trans
          (by nlinarith [sq_nonneg (‖B ω‖ - ‖C ω‖)])
      calc ∫ ω, ‖B ω + C ω‖ ^ 2 ∂μ
          ≤ ∫ ω, 2 * ‖B ω‖ ^ 2 + 2 * ‖C ω‖ ^ 2 ∂μ :=
            integral_mono hBC_int ((hB_int.const_mul 2).add (hC_int.const_mul 2)) hpt
        _ = 2 * ∫ ω, ‖B ω‖ ^ 2 ∂μ + 2 * ∫ ω, ‖C ω‖ ^ 2 ∂μ := by
            rw [integral_add (hB_int.const_mul 2) (hC_int.const_mul 2),
              integral_const_mul, integral_const_mul]
    simp_rw [hsplit_main]
    linarith
  have hA_bound : ∫ ω, ‖A ω‖ ^ 2 ∂μ ≤
      S.σ₀ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) +
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * S.p i * globalLip P ^ 2) *
          ∫ ω, ‖S.X (k + 1) ω i - xBar S (k + 1) ω‖ ^ 2 ∂μ +
        4 * (S.σ₁ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)) *
          (globalLip P ^ 2 * ∫ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ +
            ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ) := by
    have hA_rew : ∀ ω, ‖A ω‖ ^ 2 =
        S.v (k + 1) ω i * ‖S.g (k + 1) ω i - P.gradF i (S.X (k + 1) ω i)‖ ^ 2 := fun ω ↦ by
      rw [norm_smul, Real.norm_of_nonneg (process_v_bdd S).1, mul_pow, v_sq_eq]
    have hgrad_xBar1 : ∫ ω, ‖globalGrad P (xBar S (k + 1) ω)‖ ^ 2 ∂μ ≤
        2 * globalLip P ^ 2 * ∫ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ +
          2 * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
      have i1 : Integrable (fun ω ↦ ‖globalGrad P (xBar S (k + 1) ω)‖ ^ 2) μ :=
        (globalGrad_xBar_memLp S (k + 1)).integrable_norm_pow two_ne_zero
      have idiff : Integrable (fun ω ↦ ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2) μ :=
        ((xBar_memLp S (k + 1)).sub (xBar_memLp S k)).integrable_norm_pow two_ne_zero
      have i0 : Integrable (fun ω ↦ ‖globalGrad P (xBar S k ω)‖ ^ 2) μ :=
        (globalGrad_xBar_memLp S k).integrable_norm_pow two_ne_zero
      have hpt : ∀ ω, ‖globalGrad P (xBar S (k + 1) ω)‖ ^ 2 ≤
          2 * globalLip P ^ 2 * ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 +
            2 * ‖globalGrad P (xBar S k ω)‖ ^ 2 := fun ω ↦ by
        set u := globalGrad P (xBar S (k + 1) ω) - globalGrad P (xBar S k ω)
        set v := globalGrad P (xBar S k ω)
        have htri : ‖globalGrad P (xBar S (k + 1) ω)‖ ≤ ‖u‖ + ‖v‖ := by
          rw [show globalGrad P (xBar S (k + 1) ω) = u + v by simp only [u, v]; abel]
          exact norm_add_le _ _
        have hsq : ‖globalGrad P (xBar S (k + 1) ω)‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (by nlinarith [sq_nonneg (‖u‖ - ‖v‖)])
        have hlip : ‖u‖ ^ 2 ≤ (globalLip P * ‖xBar S (k + 1) ω - xBar S k ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((global_smooth P).lipschitz _ _) 2
        rw [mul_pow] at hlip
        linarith
      calc ∫ ω, ‖globalGrad P (xBar S (k + 1) ω)‖ ^ 2 ∂μ
          ≤ ∫ ω, 2 * globalLip P ^ 2 * ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 +
              2 * ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ :=
            integral_mono i1 ((idiff.const_mul _).add (i0.const_mul _)) hpt
        _ = _ := by
            rw [integral_add (idiff.const_mul _) (i0.const_mul _),
              integral_const_mul, integral_const_mul]
    simp_rw [hA_rew]
    have hbase := integral_v_mul_norm_g_sub_gradF_sq_le S (k + 1) i
    have hBD : 0 ≤ 1 - (S.B i : ℝ) / S.D i :=
      sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr (S.D_pos i))).mpr
        (Nat.cast_le.mpr (S.B_le_D i)))
    have hcoeff_nn :
        0 ≤ 2 * (S.σ₁ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)) := by
      have hp := (S.p_pos i).le
      positivity
    linarith [mul_le_mul_of_nonneg_left hgrad_xBar1 hcoeff_nn]
  have hB_bound : 2 * ∫ ω, ‖B ω‖ ^ 2 ∂μ ≤
      2 * (S.σ₀ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)) +
        (4 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * S.p i * globalLip P ^ 2) *
          ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ +
        4 * (S.σ₁ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)) *
          ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
    have hB_rew : ∀ ω, ‖B ω‖ ^ 2 = S.v k ω i * ‖S.g k ω i - P.gradF i (S.X k ω i)‖ ^ 2 :=
      fun ω ↦ by
        rw [norm_smul, Real.norm_of_nonneg (process_v_bdd S).1, mul_pow, v_sq_eq,
          norm_sub_rev]
    simp_rw [hB_rew]
    linarith [integral_v_mul_norm_g_sub_gradF_sq_le S k i]
  let t1 : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    S.v (k + 1) ω i • (P.gradF i (S.X (k + 1) ω i) - P.gradF i (xBar S (k + 1) ω))
  let t2 : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    (S.v (k + 1) ω i * (1 - S.v k ω i)) • P.gradF i (xBar S k ω)
  let t3 : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    S.v (k + 1) ω i • (P.gradF i (xBar S (k + 1) ω) - P.gradF i (xBar S k ω))
  let t4 : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    -((1 - S.v (k + 1) ω i) * S.v k ω i) • P.gradF i (xBar S k ω)
  let t5 : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    S.v k ω i • (P.gradF i (xBar S k ω) - P.gradF i (S.X k ω i))
  have hC_rew : ∀ ω, C ω = t1 ω + t2 ω + t3 ω + t4 ω + t5 ω := fun ω ↦ by
    simp only [C, t1, t2, t3, t4, t5, smul_sub, neg_smul, mul_sub, sub_mul, mul_one, one_mul,
      sub_smul]
    abel
  have ht1_mem : MemLp t1 2 μ :=
    v_memLp_smul S (k + 1) i ((gradF_X_memLp S (k + 1) i).sub (gradF_xBar_memLp S (k + 1) i))
  have ht2_mem : MemLp t2 2 μ :=
    memLp_smul_of_bound (c := (1 : ℝ)) zero_le_one
      (a := fun ω ↦ S.v (k + 1) ω i * (1 - S.v k ω i))
      ((v_stronglyMeasurable S (k + 1) i).mul
        (stronglyMeasurable_const.sub (v_stronglyMeasurable S k i))).aestronglyMeasurable
      (fun ω ↦ by
        have hv1 := process_v_bdd S (k := k + 1) (ω := ω) (i := i)
        have hv0 := process_v_bdd S (k := k) (ω := ω) (i := i)
        rw [abs_mul, abs_of_nonneg hv1.1, abs_of_nonneg (sub_nonneg.mpr hv0.2)]
        nlinarith)
      (gradF_xBar_memLp S k i)
  have ht3_mem : MemLp t3 2 μ :=
    v_memLp_smul S (k + 1) i ((gradF_xBar_memLp S (k + 1) i).sub (gradF_xBar_memLp S k i))
  have ht4_mem : MemLp t4 2 μ :=
    memLp_smul_of_bound (c := (1 : ℝ)) zero_le_one
      (a := fun ω ↦ -((1 - S.v (k + 1) ω i) * S.v k ω i))
      ((stronglyMeasurable_const.sub (v_stronglyMeasurable S (k + 1) i)).mul
        (v_stronglyMeasurable S k i)).neg.aestronglyMeasurable
      (fun ω ↦ by
        have hv1 := process_v_bdd S (k := k + 1) (ω := ω) (i := i)
        have hv0 := process_v_bdd S (k := k) (ω := ω) (i := i)
        rw [abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hv1.2), abs_of_nonneg hv0.1]
        nlinarith)
      (gradF_xBar_memLp S k i)
  have ht5_mem : MemLp t5 2 μ :=
    v_memLp_smul S k i ((gradF_xBar_memLp S k i).sub (gradF_X_memLp S k i))
  have ht1_int : Integrable (fun ω ↦ ‖t1 ω‖ ^ 2) μ := ht1_mem.integrable_norm_pow two_ne_zero
  have ht2_int : Integrable (fun ω ↦ ‖t2 ω‖ ^ 2) μ := ht2_mem.integrable_norm_pow two_ne_zero
  have ht3_int : Integrable (fun ω ↦ ‖t3 ω‖ ^ 2) μ := ht3_mem.integrable_norm_pow two_ne_zero
  have ht4_int : Integrable (fun ω ↦ ‖t4 ω‖ ^ 2) μ := ht4_mem.integrable_norm_pow two_ne_zero
  have ht5_int : Integrable (fun ω ↦ ‖t5 ω‖ ^ 2) μ := ht5_mem.integrable_norm_pow two_ne_zero
  have hC_young : ∫ ω, ‖C ω‖ ^ 2 ∂μ ≤ 5 * (∫ ω, ‖t1 ω‖ ^ 2 ∂μ + ∫ ω, ‖t2 ω‖ ^ 2 ∂μ +
      ∫ ω, ‖t3 ω‖ ^ 2 ∂μ + ∫ ω, ‖t4 ω‖ ^ 2 ∂μ + ∫ ω, ‖t5 ω‖ ^ 2 ∂μ) := by
    have hpt : ∀ ω, ‖C ω‖ ^ 2 ≤
        5 * (‖t1 ω‖ ^ 2 + ‖t2 ω‖ ^ 2 + ‖t3 ω‖ ^ 2 + ‖t4 ω‖ ^ 2 + ‖t5 ω‖ ^ 2) := fun ω ↦ by
      have htri : ‖C ω‖ ≤ ‖t1 ω‖ + ‖t2 ω‖ + ‖t3 ω‖ + ‖t4 ω‖ + ‖t5 ω‖ := by
        rw [hC_rew]
        calc ‖t1 ω + t2 ω + t3 ω + t4 ω + t5 ω‖
            ≤ ‖t1 ω + t2 ω + t3 ω + t4 ω‖ + ‖t5 ω‖ := norm_add_le _ _
          _ ≤ (‖t1 ω + t2 ω + t3 ω‖ + ‖t4 ω‖) + ‖t5 ω‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ((‖t1 ω + t2 ω‖ + ‖t3 ω‖) + ‖t4 ω‖) + ‖t5 ω‖ :=
              add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
          _ ≤ (((‖t1 ω‖ + ‖t2 ω‖) + ‖t3 ω‖) + ‖t4 ω‖) + ‖t5 ω‖ :=
              add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
          _ = _ := by ring
      calc ‖C ω‖ ^ 2 ≤ (‖t1 ω‖ + ‖t2 ω‖ + ‖t3 ω‖ + ‖t4 ω‖ + ‖t5 ω‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
        _ ≤ 5 * (‖t1 ω‖ ^ 2 + ‖t2 ω‖ ^ 2 + ‖t3 ω‖ ^ 2 + ‖t4 ω‖ ^ 2 + ‖t5 ω‖ ^ 2) := by
            nlinarith [sq_nonneg (‖t1 ω‖ - ‖t2 ω‖), sq_nonneg (‖t1 ω‖ - ‖t3 ω‖),
              sq_nonneg (‖t1 ω‖ - ‖t4 ω‖), sq_nonneg (‖t1 ω‖ - ‖t5 ω‖),
              sq_nonneg (‖t2 ω‖ - ‖t3 ω‖), sq_nonneg (‖t2 ω‖ - ‖t4 ω‖),
              sq_nonneg (‖t2 ω‖ - ‖t5 ω‖), sq_nonneg (‖t3 ω‖ - ‖t4 ω‖),
              sq_nonneg (‖t3 ω‖ - ‖t5 ω‖), sq_nonneg (‖t4 ω‖ - ‖t5 ω‖)]
    have hrhs_int : Integrable (fun ω ↦
        5 * (‖t1 ω‖ ^ 2 + ‖t2 ω‖ ^ 2 + ‖t3 ω‖ ^ 2 + ‖t4 ω‖ ^ 2 + ‖t5 ω‖ ^ 2)) μ :=
      ((((ht1_int.add ht2_int).add ht3_int).add ht4_int).add ht5_int).const_mul 5
    calc ∫ ω, ‖C ω‖ ^ 2 ∂μ
        ≤ ∫ ω, 5 * (‖t1 ω‖ ^ 2 + ‖t2 ω‖ ^ 2 + ‖t3 ω‖ ^ 2 + ‖t4 ω‖ ^ 2 + ‖t5 ω‖ ^ 2) ∂μ :=
          integral_mono (hC_mem.integrable_norm_pow two_ne_zero) hrhs_int hpt
      _ = _ := by
          rw [integral_const_mul,
            integral_add (f := fun ω ↦ ‖t1 ω‖ ^ 2 + ‖t2 ω‖ ^ 2 + ‖t3 ω‖ ^ 2 + ‖t4 ω‖ ^ 2)
              (g := fun ω ↦ ‖t5 ω‖ ^ 2) (((ht1_int.add ht2_int).add ht3_int).add ht4_int)
              ht5_int,
            integral_add (f := fun ω ↦ ‖t1 ω‖ ^ 2 + ‖t2 ω‖ ^ 2 + ‖t3 ω‖ ^ 2)
              (g := fun ω ↦ ‖t4 ω‖ ^ 2) ((ht1_int.add ht2_int).add ht3_int) ht4_int,
            integral_add (f := fun ω ↦ ‖t1 ω‖ ^ 2 + ‖t2 ω‖ ^ 2)
              (g := fun ω ↦ ‖t3 ω‖ ^ 2) (ht1_int.add ht2_int) ht3_int,
            integral_add (f := fun ω ↦ ‖t1 ω‖ ^ 2) (g := fun ω ↦ ‖t2 ω‖ ^ 2) ht1_int ht2_int]
  have ht1_le : ∫ ω, ‖t1 ω‖ ^ 2 ∂μ ≤ S.p i * P.L i ^ 2 *
      ∫ ω, ‖S.X (k + 1) ω i - xBar S (k + 1) ω‖ ^ 2 ∂μ := by
    have hx_int : Integrable (fun ω ↦ P.L i ^ 2 * ‖S.X (k + 1) ω i - xBar S (k + 1) ω‖ ^ 2) μ :=
      (((X_memLp S (k + 1) i).sub (xBar_memLp S (k + 1))).integrable_norm_pow
        two_ne_zero).const_mul _
    have hmul_int : Integrable (fun ω ↦ S.v (k + 1) ω i *
        (P.L i ^ 2 * ‖S.X (k + 1) ω i - xBar S (k + 1) ω‖ ^ 2)) μ :=
      hx_int.bdd_mul (v_stronglyMeasurable S (k + 1) i).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [(process_v_bdd S (k := k + 1) (ω := ω) (i := i)).1],
            (process_v_bdd S).2⟩)
    have hpt : ∀ ω, ‖t1 ω‖ ^ 2 ≤
        S.v (k + 1) ω i * (P.L i ^ 2 * ‖S.X (k + 1) ω i - xBar S (k + 1) ω‖ ^ 2) := fun ω ↦ by
      rw [norm_smul, Real.norm_of_nonneg (process_v_bdd S).1, mul_pow, v_sq_eq]
      have hlip : ‖P.gradF i (S.X (k + 1) ω i) - P.gradF i (xBar S (k + 1) ω)‖ ^ 2 ≤
          P.L i ^ 2 * ‖S.X (k + 1) ω i - xBar S (k + 1) ω‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((P.smooth i).lipschitz _ _) 2
      exact mul_le_mul_of_nonneg_left hlip (process_v_bdd S).1
    have hmeas : StronglyMeasurable[S.𝒢 (k + 1)]
        (fun ω ↦ P.L i ^ 2 * ‖S.X (k + 1) ω i - xBar S (k + 1) ω‖ ^ 2) :=
      ((((S.X_meas (k + 1) i).sub (xBar_stronglyMeasurable_𝒢 S (k + 1))).norm).pow 2).const_mul _
    calc ∫ ω, ‖t1 ω‖ ^ 2 ∂μ
        ≤ ∫ ω, S.v (k + 1) ω i * (P.L i ^ 2 * ‖S.X (k + 1) ω i - xBar S (k + 1) ω‖ ^ 2) ∂μ :=
          integral_mono ht1_int hmul_int hpt
      _ = S.p i * ∫ ω, P.L i ^ 2 * ‖S.X (k + 1) ω i - xBar S (k + 1) ω‖ ^ 2 ∂μ :=
          integral_v_mul_of_meas S (k + 1) i hmeas
      _ = _ := by rw [integral_const_mul, mul_assoc]
  have ht5_le : ∫ ω, ‖t5 ω‖ ^ 2 ∂μ ≤ S.p i * P.L i ^ 2 *
      ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ := by
    have hx_int : Integrable (fun ω ↦ P.L i ^ 2 * ‖S.X k ω i - xBar S k ω‖ ^ 2) μ :=
      (((X_memLp S k i).sub (xBar_memLp S k)).integrable_norm_pow two_ne_zero).const_mul _
    have hmul_int : Integrable (fun ω ↦ S.v k ω i *
        (P.L i ^ 2 * ‖S.X k ω i - xBar S k ω‖ ^ 2)) μ :=
      hx_int.bdd_mul (v_stronglyMeasurable S k i).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [(process_v_bdd S (k := k) (ω := ω) (i := i)).1],
            (process_v_bdd S).2⟩)
    have hpt : ∀ ω, ‖t5 ω‖ ^ 2 ≤
        S.v k ω i * (P.L i ^ 2 * ‖S.X k ω i - xBar S k ω‖ ^ 2) := fun ω ↦ by
      rw [norm_smul, Real.norm_of_nonneg (process_v_bdd S).1, mul_pow, v_sq_eq, norm_sub_rev]
      have hlip : ‖P.gradF i (S.X k ω i) - P.gradF i (xBar S k ω)‖ ^ 2 ≤
          P.L i ^ 2 * ‖S.X k ω i - xBar S k ω‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((P.smooth i).lipschitz _ _) 2
      exact mul_le_mul_of_nonneg_left hlip (process_v_bdd S).1
    have hmeas : StronglyMeasurable[S.𝒢 k]
        (fun ω ↦ P.L i ^ 2 * ‖S.X k ω i - xBar S k ω‖ ^ 2) :=
      ((((S.X_meas k i).sub (xBar_stronglyMeasurable_𝒢 S k)).norm).pow 2).const_mul _
    calc ∫ ω, ‖t5 ω‖ ^ 2 ∂μ
        ≤ ∫ ω, S.v k ω i * (P.L i ^ 2 * ‖S.X k ω i - xBar S k ω‖ ^ 2) ∂μ :=
          integral_mono ht5_int hmul_int hpt
      _ = S.p i * ∫ ω, P.L i ^ 2 * ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ :=
          integral_v_mul_of_meas S k i hmeas
      _ = _ := by rw [integral_const_mul, mul_assoc]
  have ht3_le : ∫ ω, ‖t3 ω‖ ^ 2 ∂μ ≤ S.p i * P.L i ^ 2 *
      ∫ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ := by
    have hx_int : Integrable (fun ω ↦ P.L i ^ 2 * ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2) μ :=
      (((xBar_memLp S (k + 1)).sub (xBar_memLp S k)).integrable_norm_pow two_ne_zero).const_mul _
    have hmul_int : Integrable (fun ω ↦ S.v (k + 1) ω i *
        (P.L i ^ 2 * ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2)) μ :=
      hx_int.bdd_mul (v_stronglyMeasurable S (k + 1) i).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith [(process_v_bdd S (k := k + 1) (ω := ω) (i := i)).1],
            (process_v_bdd S).2⟩)
    have hpt : ∀ ω, ‖t3 ω‖ ^ 2 ≤
        S.v (k + 1) ω i * (P.L i ^ 2 * ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2) := fun ω ↦ by
      rw [norm_smul, Real.norm_of_nonneg (process_v_bdd S).1, mul_pow, v_sq_eq]
      have hlip : ‖P.gradF i (xBar S (k + 1) ω) - P.gradF i (xBar S k ω)‖ ^ 2 ≤
          P.L i ^ 2 * ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((P.smooth i).lipschitz _ _) 2
      exact mul_le_mul_of_nonneg_left hlip (process_v_bdd S).1
    have hmeas : StronglyMeasurable[S.𝒢 (k + 1)]
        (fun ω ↦ P.L i ^ 2 * ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2) :=
      ((((xBar_stronglyMeasurable_𝒢 S (k + 1)).sub
        ((xBar_stronglyMeasurable_𝒢 S k).mono
          ((process_𝒢_le_ℋ S k).trans (S.ℋ_le_𝒢_succ k)))).norm).pow 2).const_mul _
    calc ∫ ω, ‖t3 ω‖ ^ 2 ∂μ
        ≤ ∫ ω, S.v (k + 1) ω i * (P.L i ^ 2 * ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2) ∂μ :=
          integral_mono ht3_int hmul_int hpt
      _ = S.p i * ∫ ω, P.L i ^ 2 * ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ :=
          integral_v_mul_of_meas S (k + 1) i hmeas
      _ = _ := by rw [integral_const_mul, mul_assoc]
  have hgrad_xBar_int : ∫ ω, ‖P.gradF i (xBar S k ω)‖ ^ 2 ∂μ ≤
      G.δ₀ i ^ 2 + G.δ₁ i ^ 2 * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
    have igf : Integrable (fun ω ↦ ‖P.gradF i (xBar S k ω)‖ ^ 2) μ :=
      (gradF_xBar_memLp S k i).integrable_norm_pow two_ne_zero
    have igg : Integrable (fun ω ↦ ‖globalGrad P (xBar S k ω)‖ ^ 2) μ :=
      (globalGrad_xBar_memLp S k).integrable_norm_pow two_ne_zero
    calc ∫ ω, ‖P.gradF i (xBar S k ω)‖ ^ 2 ∂μ
        ≤ ∫ ω, G.δ₀ i ^ 2 + G.δ₁ i ^ 2 * ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ :=
          integral_mono igf ((integrable_const _).add (igg.const_mul _)) fun ω ↦
            G.grad_sq_le i (xBar S k ω)
      _ = _ := by
          rw [integral_add (integrable_const _) (igg.const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul]
  have ht2_eq : ∫ ω, ‖t2 ω‖ ^ 2 ∂μ =
      S.p i * (1 - S.p i) * ∫ ω, ‖P.gradF i (xBar S k ω)‖ ^ 2 ∂μ := by
    have hpt : ∀ ω, ‖t2 ω‖ ^ 2 =
        S.v (k + 1) ω i * ((1 - S.v k ω i) * ‖P.gradF i (xBar S k ω)‖ ^ 2) := fun ω ↦ by
      have hv1 := process_v_bdd S (k := k + 1) (ω := ω) (i := i)
      have hv0 := process_v_bdd S (k := k) (ω := ω) (i := i)
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hv1.1 (sub_nonneg.mpr hv0.2)), mul_pow,
        mul_pow, v_sq_eq, one_sub_v_sq_eq, mul_assoc]
    have hmeas1 : StronglyMeasurable[S.𝒢 (k + 1)]
        (fun ω ↦ (1 - S.v k ω i) * ‖P.gradF i (xBar S k ω)‖ ^ 2) :=
      ((stronglyMeasurable_const.sub (v_stronglyMeasurable_ℋ S k i)).mul
        (((gradF_xBar_stronglyMeasurable_𝒢 S k i).mono (process_𝒢_le_ℋ S k)).norm.pow 2)).mono
          (S.ℋ_le_𝒢_succ k)
    have hmeas2 : StronglyMeasurable[S.𝒢 k] (fun ω ↦ ‖P.gradF i (xBar S k ω)‖ ^ 2) :=
      ((gradF_xBar_stronglyMeasurable_𝒢 S k i).norm).pow 2
    simp_rw [hpt]
    rw [integral_v_mul_of_meas S (k + 1) i hmeas1,
      integral_one_sub_v_mul_of_meas S k i hmeas2, mul_assoc]
  have ht4_eq : ∫ ω, ‖t4 ω‖ ^ 2 ∂μ =
      (1 - S.p i) * S.p i * ∫ ω, ‖P.gradF i (xBar S k ω)‖ ^ 2 ∂μ := by
    have hpt : ∀ ω, ‖t4 ω‖ ^ 2 =
        (1 - S.v (k + 1) ω i) * (S.v k ω i * ‖P.gradF i (xBar S k ω)‖ ^ 2) := fun ω ↦ by
      have hv1 := process_v_bdd S (k := k + 1) (ω := ω) (i := i)
      have hv0 := process_v_bdd S (k := k) (ω := ω) (i := i)
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hv1.2) hv0.1),
        mul_pow, mul_pow, one_sub_v_sq_eq, v_sq_eq, mul_assoc]
    have hmeas1 : StronglyMeasurable[S.𝒢 (k + 1)]
        (fun ω ↦ S.v k ω i * ‖P.gradF i (xBar S k ω)‖ ^ 2) :=
      ((v_stronglyMeasurable_ℋ S k i).mul
        (((gradF_xBar_stronglyMeasurable_𝒢 S k i).mono (process_𝒢_le_ℋ S k)).norm.pow 2)).mono
          (S.ℋ_le_𝒢_succ k)
    have hmeas2 : StronglyMeasurable[S.𝒢 k] (fun ω ↦ ‖P.gradF i (xBar S k ω)‖ ^ 2) :=
      ((gradF_xBar_stronglyMeasurable_𝒢 S k i).norm).pow 2
    simp_rw [hpt]
    rw [integral_one_sub_v_mul_of_meas S (k + 1) i hmeas1,
      integral_v_mul_of_meas S k i hmeas2, mul_assoc]
  have hx1_le : (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * S.p i * globalLip P ^ 2 +
        10 * (S.p i * P.L i ^ 2)) * ∫ ω, ‖S.X (k + 1) ω i - xBar S (k + 1) ω‖ ^ 2 ∂μ ≤
      kappa4Sharp S * (phiHat S i * ∫ ω, ‖S.X (k + 1) ω i - xBar S (k + 1) ω‖ ^ 2 ∂μ) := by
    have hk4 : (S.p i / phiHat S i) *
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
          5 * P.L i ^ 2) ≤ kappa4 S := le_kappa4 S i
    have h24 : (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * S.p i * globalLip P ^ 2 +
          10 * (S.p i * P.L i ^ 2)) ≤
        kappa4Sharp S * phiHat S i := by
      have hB_nn : 0 ≤ (1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr
          (S.D_pos i))).mpr (Nat.cast_le.mpr (S.B_le_D i)))) (sq_nonneg _)) (Nat.cast_nonneg _)
      calc 2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * S.p i * globalLip P ^ 2 +
            10 * (S.p i * P.L i ^ 2)
          ≤ 4 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * S.p i * globalLip P ^ 2 +
              10 * (S.p i * P.L i ^ 2) := by
            linarith [mul_nonneg (mul_nonneg hB_nn (S.p_pos i).le) (sq_nonneg (globalLip P))]
        _ = 2 * ((S.p i / phiHat S i) *
              (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
                5 * P.L i ^ 2)) * phiHat S i := by field_simp [(phiHat_pos S i).ne']; ring
        _ ≤ 2 * kappa4 S * phiHat S i :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hk4 zero_le_two) (phiHat_pos S i).le
        _ = kappa4Sharp S * phiHat S i := by rw [kappa4Sharp_def]
    calc _ ≤ (kappa4Sharp S * phiHat S i) *
          ∫ ω, ‖S.X (k + 1) ω i - xBar S (k + 1) ω‖ ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_right h24 (integral_nonneg fun ω ↦ sq_nonneg _)
      _ = _ := by ring
  have hx0_le : (4 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * S.p i * globalLip P ^ 2 +
        10 * (S.p i * P.L i ^ 2)) * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ ≤
      kappa4Sharp S * (phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ) := by
    have hk4 : (S.p i / phiHat S i) *
        (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
          5 * P.L i ^ 2) ≤ kappa4 S := le_kappa4 S i
    have h24 : 4 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * S.p i * globalLip P ^ 2 +
          10 * (S.p i * P.L i ^ 2) ≤ kappa4Sharp S * phiHat S i := by
      calc _ = 2 * ((S.p i / phiHat S i) *
              (2 * ((1 - (S.B i : ℝ) / S.D i) * S.σ₁ i ^ 2 / S.B i) * globalLip P ^ 2 +
                5 * P.L i ^ 2)) * phiHat S i := by field_simp [(phiHat_pos S i).ne']; ring
        _ ≤ 2 * kappa4 S * phiHat S i :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hk4 zero_le_two) (phiHat_pos S i).le
        _ = kappa4Sharp S * phiHat S i := by rw [kappa4Sharp_def]
    calc _ ≤ (kappa4Sharp S * phiHat S i) * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_right h24 (integral_nonneg fun ω ↦ sq_nonneg _)
      _ = _ := by ring
  have hsigma0_nn : 0 ≤ S.σ₀ i ^ 2 * S.p i * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) := by
    have hBD : 0 ≤ 1 - (S.B i : ℝ) / S.D i :=
      sub_nonneg.mpr
        ((div_le_one (Nat.cast_pos.mpr (S.D_pos i))).mpr (Nat.cast_le.mpr (S.B_le_D i)))
    have hp := (S.p_pos i).le
    positivity
  have hp_sub_nn : 0 ≤ S.p i * (1 - S.p i) :=
    mul_nonneg (S.p_pos i).le (sub_nonneg.mpr (S.p_le_one i))
  have ht24_le : 10 * (∫ ω, ‖t2 ω‖ ^ 2 ∂μ + ∫ ω, ‖t4 ω‖ ^ 2 ∂μ) ≤
      20 * S.p i * (1 - S.p i) *
        (G.δ₀ i ^ 2 + G.δ₁ i ^ 2 * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ) := by
    have hlin : 10 * (∫ ω, ‖t2 ω‖ ^ 2 ∂μ + ∫ ω, ‖t4 ω‖ ^ 2 ∂μ) =
        20 * (S.p i * (1 - S.p i)) * ∫ ω, ‖P.gradF i (xBar S k ω)‖ ^ 2 ∂μ := by
      rw [ht2_eq, ht4_eq]; ring
    rw [hlin]
    linarith [mul_le_mul_of_nonneg_left hgrad_xBar_int
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) hp_sub_nn)]
  linarith

/-- Sharp repaired `Lemma B.5(iii)`: bound on `E[‖Λ_v^(k+1) G^(k+1) - Λ_v^(k) G^(k)‖²]` using
`κ₄'`, `κ₅'`, and `4 m` coefficients. -/
theorem trackingEffect_sporadicSgdDivSharp (G : GradDiversity P) (k : ℕ) :
    ∫ ω, rowNormSq (fun i ↦ S.v (k + 1) ω i • S.g (k + 1) ω i - S.v k ω i • S.g k ω i) ∂μ ≤
      4 * (m : ℝ) * avgMixed0 G S +
        kappa4Sharp S *
          (∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X (k + 1) ω i - xBar S (k + 1) ω) ∂μ +
            ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ) +
        4 * (m : ℝ) * avgMixed1 G S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
        (m : ℝ) * kappa5Sharp S * ∫ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ := by
  have _ := S.prob
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have hm := M.hm; omega)
  have hlhs_eq : ∫ ω, rowNormSq
        (fun i ↦ S.v (k + 1) ω i • S.g (k + 1) ω i - S.v k ω i • S.g k ω i) ∂μ =
      ∑ i, ∫ ω, ‖S.v (k + 1) ω i • S.g (k + 1) ω i - S.v k ω i • S.g k ω i‖ ^ 2 ∂μ := by
    simp_rw [rowNormSq_def]
    exact integral_finsetSum _ fun i _ ↦
      ((v_memLp_smul S (k + 1) i (S.g_memLp (k + 1) i)).sub
        (v_memLp_smul S k i (S.g_memLp k i))).integrable_norm_pow two_ne_zero
  have hx1_int : ∀ i,
      Integrable (fun ω ↦ phiHat S i * ‖S.X (k + 1) ω i - xBar S (k + 1) ω‖ ^ 2) μ := fun i ↦
    (((X_memLp S (k + 1) i).sub (xBar_memLp S (k + 1))).integrable_norm_pow
      two_ne_zero).const_mul (phiHat S i)
  have hx1_eq : ∫ ω, weightedRowNormSq (phiHat S)
        (fun i ↦ S.X (k + 1) ω i - xBar S (k + 1) ω) ∂μ =
      ∑ i, phiHat S i * ∫ ω, ‖S.X (k + 1) ω i - xBar S (k + 1) ω‖ ^ 2 ∂μ := by
    simp_rw [weightedRowNormSq_def]
    rw [integral_finsetSum _ fun i _ ↦ hx1_int i]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have hx0_int : ∀ i, Integrable (fun ω ↦ phiHat S i * ‖S.X k ω i - xBar S k ω‖ ^ 2) μ :=
    fun i ↦
      (((X_memLp S k i).sub (xBar_memLp S k)).integrable_norm_pow two_ne_zero).const_mul
        (phiHat S i)
  have hx0_eq : ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ =
      ∑ i, phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ := by
    simp_rw [weightedRowNormSq_def]
    rw [integral_finsetSum _ fun i _ ↦ hx0_int i]
    exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have hsum : ∑ i, ∫ ω, ‖S.v (k + 1) ω i • S.g (k + 1) ω i - S.v k ω i • S.g k ω i‖ ^ 2 ∂μ ≤
      (∑ i, 4 * S.p i * (S.σ₀ i ^ 2 * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) +
          5 * (1 - S.p i) * G.δ₀ i ^ 2)) +
      (∑ i, kappa4Sharp S * (phiHat S i * ∫ ω, ‖S.X (k + 1) ω i - xBar S (k + 1) ω‖ ^ 2 ∂μ +
          phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ)) +
      (∑ i, 4 * S.p i * (2 * S.σ₁ i ^ 2 * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) +
          5 * (1 - S.p i) * G.δ₁ i ^ 2) * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ) +
      ∑ i, (4 * (S.p i * S.σ₁ i ^ 2 * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)) * globalLip P ^ 2 +
          10 * (S.p i * P.L i ^ 2)) * ∫ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ trackingEffect_one_client S G k i
  rw [hlhs_eq]
  refine hsum.trans_eq ?_
  have hs1 : ∑ i, 4 * S.p i * (S.σ₀ i ^ 2 * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) +
        5 * (1 - S.p i) * G.δ₀ i ^ 2) = 4 * (m : ℝ) * avgMixed0 G S := by
    rw [avgMixed0_def, avgFin_def, mul_assoc (4 : ℝ) (m : ℝ), mul_inv_cancel_left₀ hm0,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hs2 : ∑ i, kappa4Sharp S *
        (phiHat S i * ∫ ω, ‖S.X (k + 1) ω i - xBar S (k + 1) ω‖ ^ 2 ∂μ +
          phiHat S i * ∫ ω, ‖S.X k ω i - xBar S k ω‖ ^ 2 ∂μ) =
      kappa4Sharp S * (∫ ω, weightedRowNormSq (phiHat S)
        (fun i ↦ S.X (k + 1) ω i - xBar S (k + 1) ω) ∂μ +
        ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ) := by
    rw [hx1_eq, hx0_eq, ← Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs3 : ∑ i, 4 * S.p i * (2 * S.σ₁ i ^ 2 * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i) +
        5 * (1 - S.p i) * G.δ₁ i ^ 2) * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ =
      4 * (m : ℝ) * avgMixed1 G S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
    rw [avgMixed1_def, avgFin_def, ← Finset.sum_mul]
    congr 1
    rw [mul_assoc (4 : ℝ) (m : ℝ), mul_inv_cancel_left₀ hm0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hs4 : ∑ i, (4 * (S.p i * S.σ₁ i ^ 2 * (S.B i : ℝ)⁻¹ * (1 - (S.B i : ℝ) / S.D i)) *
        globalLip P ^ 2 + 10 * (S.p i * P.L i ^ 2)) *
        ∫ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ =
      (m : ℝ) * kappa5Sharp S * ∫ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ := by
    rw [kappa5Sharp_def, avgFin_def, avgFin_def, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_add_distrib, mul_add]
    congr 1
    · rw [show (m : ℝ) * (4 * ((m : ℝ)⁻¹ * ∑ i, S.p i * S.σ₁ i ^ 2 * (S.B i : ℝ)⁻¹ *
            (1 - (S.B i : ℝ) / S.D i)) * globalLip P ^ 2) =
          4 * ((m : ℝ) * (m : ℝ)⁻¹) * (∑ i, S.p i * S.σ₁ i ^ 2 * (S.B i : ℝ)⁻¹ *
            (1 - (S.B i : ℝ) / S.D i)) * globalLip P ^ 2 by ring,
        mul_inv_cancel₀ hm0, mul_one, Finset.mul_sum, Finset.sum_mul]
    · rw [← Finset.mul_sum, mul_left_comm (m : ℝ) 10, mul_inv_cancel_left₀ hm0]
  rw [hs1, hs2, hs3, hs4]

end LemmaB5iii

end

end Papers.arxiv_2602_00791
