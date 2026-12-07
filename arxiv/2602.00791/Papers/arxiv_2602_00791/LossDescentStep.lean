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

public import Papers.arxiv_2602_00791.MainLemmas

/-!
# One-Step Loss Descent Lemma (`Lemma C.3`) for `Spod-GT`

Formalization of repaired `Lemma C.3` (`lemma:loss`) of `arXiv:2602.00791v1`.

## Main declarations

* `lossDescent_step`: repaired `Lemma C.3` (`ψ₀₁'`, `ψ₀₂'`, `γ₀'`, `ω₀'`), bounding one-step
  expected global loss `E[F(x̄_{φ̂}^(k+1))]`.

## Source correspondence

Corresponds to `appendix.tex` (`Lemma C.3`).

## Formalization Notes

* `lossDescent_step` restores the `(L̄ / 2) E[‖x̄^(k+1) - x̄^(k)‖²]` smoothness term and replaces
  averaged `φ̂_i η_i` with `max_i (φ̂_i η_i)` in `ψ₀₁'`, `ψ₀₂'`, `γ₀'`, `ω₀'`.
  See `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section LemmaC3

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

/-- Repaired `Lemma C.3` (`lemma:loss`): one-step expected global loss descent inequality in
terms of `γ₀'^(k)`, `ψ₀₁'^(k)`, `ψ₀₂'^(k)`, and `ω₀'^(k)`. -/
theorem lossDescent_step (G : GradDiversity P) (R_B : Matrix.DirectedRouting M.B) (k : ℕ) :
    ∫ ω, globalF P (xBar S (k + 1) ω) ∂μ ≤
      ∫ ω, globalF P (xBar S k ω) ∂μ -
        gamma0Sharp G S k * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
        psi01Sharp S k *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        psi02Sharp S R_B k *
          ∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
        omega0Sharp G S k := by
  have _ := S.prob
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by have hm := M.hm; omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hsmooth := (global_smooth P).apply_le_add_inner_add_div_norm_sq
  let tA : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ ∑ i, phiHat S i •
    ∑ j, (sporadicRowMatrix M (S.vHat k ω) i j - expectedRowMatrix M S.pHat i j) • S.X k ω j
  let tB : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    - ∑ i, (phiHat S i * S.η k i) • ∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j
  have hsplit : ∀ ω, xBar S (k + 1) ω - xBar S k ω = tA ω + tB ω := fun ω ↦ by
    have hx_eq : xBar S k ω =
        ∑ i, phiHat S i • ∑ j, expectedRowMatrix M S.pHat i j • S.X k ω j := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hstat := phiHat_vecMul S
      simp_rw [← Finset.sum_smul]
      rw [xBar_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := congrFun hstat j
      simp only [Matrix.vecMul, dotProduct] at hj
      rw [hj]
    rw [xBar_step, hx_eq]
    simp only [tA, tB, sub_smul, Finset.sum_sub_distrib, smul_sub]
    abel
  have htA_mem : MemLp tA 2 μ :=
    memLp_finsetSum Finset.univ fun i _ ↦ (memLp_finsetSum Finset.univ fun j _ ↦
      memLp_smul_of_bound zero_le_two
        ((sporadicRowMatrix_stronglyMeasurable S k i j).sub
          stronglyMeasurable_const).aestronglyMeasurable
        (fun ω ↦ (abs_sub _ _).trans (by
          have hsto := expectedRowMatrix_mem_rowStochastic M
            (fun a b ↦ (S.pHat_pos a b).le) S.pHat_le_one
          have h2 : |expectedRowMatrix M S.pHat i j| ≤ 1 := abs_le.mpr
            ⟨by linarith [Matrix.nonneg_of_mem_rowStochastic hsto (i := i) (j := j)],
              Matrix.le_one_of_mem_rowStochastic hsto⟩
          linarith [sporadicRowMatrix_abs_le_one S k ω i j]))
        (X_memLp S k j)).const_smul (phiHat S i)
  have htB_mem : MemLp tB 2 μ :=
    (memLp_finsetSum Finset.univ fun i _ ↦ (memLp_finsetSum Finset.univ fun j _ ↦
      memLp_smul_of_bound zero_le_one
        (sporadicColMatrix_stronglyMeasurable S k i j).aestronglyMeasurable
        (fun ω ↦ sporadicColMatrix_abs_le_one S k ω i j) (Y_memLp S k j)).const_smul
      (phiHat S i * S.η k i)).neg
  have htA_cross_zero : ∫ ω, ⟪globalGrad P (xBar S k ω), tA ω⟫ ∂μ = 0 := by
    have hterm_int : ∀ i j, Integrable (fun ω ↦
        (phiHat S i * (sporadicRowMatrix M (S.vHat k ω) i j - expectedRowMatrix M S.pHat i j)) *
          ⟪globalGrad P (xBar S k ω), S.X k ω j⟫) μ := fun i j ↦
      (memLp_integrable_inner (globalGrad_xBar_memLp S k) (X_memLp S k j)).bdd_mul
        (((sporadicRowMatrix_stronglyMeasurable S k i j).sub
          stronglyMeasurable_const).const_mul _).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          have hsto := expectedRowMatrix_mem_rowStochastic M
            (fun a b ↦ (S.pHat_pos a b).le) S.pHat_le_one
          have h2 : |expectedRowMatrix M S.pHat i j| ≤ 1 := abs_le.mpr
            ⟨by linarith [Matrix.nonneg_of_mem_rowStochastic hsto (i := i) (j := j)],
              Matrix.le_one_of_mem_rowStochastic hsto⟩
          have hdiff : |sporadicRowMatrix M (S.vHat k ω) i j -
              expectedRowMatrix M S.pHat i j| ≤ 2 :=
            (abs_sub _ _).trans (by linarith [sporadicRowMatrix_abs_le_one S k ω i j])
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (phiHat_pos S i).le]
          exact mul_le_mul_of_nonneg_left hdiff (phiHat_pos S i).le)
    have hexp : ∀ ω, ⟪globalGrad P (xBar S k ω), tA ω⟫ =
        ∑ i, ∑ j, (phiHat S i * (sporadicRowMatrix M (S.vHat k ω) i j -
          expectedRowMatrix M S.pHat i j)) * ⟪globalGrad P (xBar S k ω), S.X k ω j⟫ :=
      fun ω ↦ by
        simp only [tA, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_right, inner_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_right]; ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm_int i j]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hterm_int i j]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hf_m : Measurable fun w : Fin m → Fin m → ℝ ↦
        phiHat S i * (sporadicRowMatrix M w i j - expectedRowMatrix M S.pHat i j) := by
      refine measurable_const.mul (Measurable.sub ?_ measurable_const)
      by_cases hij : i = j
      · subst hij; simp_rw [sporadicRowMatrix_apply_self]
        exact measurable_const.sub (Finset.measurable_sum _ fun l _ ↦
          measurable_const.mul ((measurable_pi_apply l).comp
            (measurable_pi_apply i : Measurable fun w : Fin m → Fin m → ℝ ↦ w i)))
      · simp_rw [sporadicRowMatrix_apply_ne M _ hij]
        exact measurable_const.mul ((measurable_pi_apply j).comp
          (measurable_pi_apply i : Measurable fun w : Fin m → Fin m → ℝ ↦ w i))
    have hh_m : StronglyMeasurable[S.ℋ k] fun ω ↦ ⟪globalGrad P (xBar S k ω), S.X k ω j⟫ :=
      ((globalGrad_xBar_stronglyMeasurable_𝒢 S k).mono (process_𝒢_le_ℋ S k)).inner
        (X_stronglyMeasurable_ℋ S k j)
    rw [integral_vHat_mul_of_meas S hf_m hh_m]
    refine mul_eq_zero_of_left ?_ _
    rw [integral_const_mul]
    refine mul_eq_zero_of_right _ ?_
    have hint_vHat : ∀ a b, Integrable (fun ω ↦ S.vHat k ω a b - S.pHat a b) μ := fun a b ↦
      (Integrable.of_mem_Icc 0 1 (vHat_stronglyMeasurable S k a b).aemeasurable
        (Eventually.of_forall fun ω ↦ process_vHat_bdd S)).sub (integrable_const _)
    by_cases hij : i = j
    · subst hij
      have hsub : ∀ ω, sporadicRowMatrix M (S.vHat k ω) i i - expectedRowMatrix M S.pHat i i =
          -∑ l ∈ Finset.univ.filter (· ≠ i), M.A i l * (S.vHat k ω i l - S.pHat i l) :=
        fun ω ↦ by
          simp only [sporadicRowMatrix_apply_self, expectedRowMatrix_apply_self, mul_sub,
            Finset.sum_sub_distrib]; ring
      simp_rw [hsub, integral_neg, neg_eq_zero]
      rw [integral_finsetSum _ fun l _ ↦ (hint_vHat i l).const_mul _]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [integral_const_mul, integral_sub (Integrable.of_mem_Icc 0 1
          (vHat_stronglyMeasurable S k i l).aemeasurable
          (Eventually.of_forall fun ω ↦ process_vHat_bdd S)) (integrable_const _),
        integral_const, probReal_univ, one_smul, S.vHat_mean, sub_self, mul_zero]
    · have hsub : ∀ ω, sporadicRowMatrix M (S.vHat k ω) i j - expectedRowMatrix M S.pHat i j =
          M.A i j * (S.vHat k ω i j - S.pHat i j) := fun ω ↦ by
        rw [sporadicRowMatrix_apply_ne M _ hij, expectedRowMatrix_apply_ne M _ hij, mul_sub]
      simp_rw [hsub, integral_const_mul]
      rw [integral_sub (Integrable.of_mem_Icc 0 1
          (vHat_stronglyMeasurable S k i j).aemeasurable
          (Eventually.of_forall fun ω ↦ process_vHat_bdd S)) (integrable_const _),
        integral_const, probReal_univ, one_smul, S.vHat_mean, sub_self, mul_zero]
  have htB_pt : ∀ ω, ⟪globalGrad P (xBar S k ω), tB ω⟫ ≤
      -((m : ℝ) ^ 2 / 2 * avgFin (fun i ↦ phiHat S i * piHat S i * S.η k i)) *
          ‖globalGrad P (xBar S k ω)‖ ^ 2 +
        (maxPhiEta S k / (2 * m)) * weightedRowNormSq (piHat S) (fun i ↦
          (piHat S i)⁻¹ • (∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j) -
            (m : ℝ) • globalGrad P (xBar S k ω)) := fun ω ↦ by
    set g := globalGrad P (xBar S k ω)
    let y : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦
      (piHat S i)⁻¹ • ∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j
    have hrew : ⟪g, tB ω⟫ =
        ∑ i, (phiHat S i * piHat S i * S.η k i) *
          (- (m : ℝ) * ‖g‖ ^ 2 + ⟪g, (m : ℝ) • g - y i⟫) := by
      simp only [tB, inner_neg_right, inner_sum, real_inner_smul_right]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hy_eq : ⟪g, y i⟫ = (piHat S i)⁻¹ *
          ∑ j, sporadicColMatrix M (S.vHat k ω) i j * ⟪g, S.Y k ω j⟫ := by
        simp only [y, real_inner_smul_right, inner_sum]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hy_eq]
      field_simp [(piHat_pos S i).ne']
      ring
    have ham : ∀ i, - (m : ℝ) * ‖g‖ ^ 2 + ⟪g, (m : ℝ) • g - y i⟫ ≤
        -((m : ℝ) / 2) * ‖g‖ ^ 2 + (2 * (m : ℝ))⁻¹ * ‖y i - (m : ℝ) • g‖ ^ 2 := fun i ↦ by
      have hcs : ⟪g, (m : ℝ) • g - y i⟫ ≤ ‖g‖ * ‖(m : ℝ) • g - y i‖ :=
        real_inner_le_norm _ _
      rw [norm_sub_rev] at hcs
      have hmul : 2 * (m : ℝ) * (‖g‖ * ‖y i - (m : ℝ) • g‖) ≤
          2 * (m : ℝ) * ((m : ℝ) / 2 * ‖g‖ ^ 2 + (2 * (m : ℝ))⁻¹ * ‖y i - (m : ℝ) • g‖ ^ 2) := by
        have hsq : 0 ≤ ((m : ℝ) * ‖g‖ - ‖y i - (m : ℝ) • g‖) ^ 2 := sq_nonneg _
        have heq : 2 * (m : ℝ) * ((m : ℝ) / 2 * ‖g‖ ^ 2 +
              (2 * (m : ℝ))⁻¹ * ‖y i - (m : ℝ) • g‖ ^ 2) =
            ((m : ℝ) * ‖g‖) ^ 2 + ‖y i - (m : ℝ) • g‖ ^ 2 := by
          field_simp [hm_ne]
        rw [heq]; linarith
      have hy_le : ‖g‖ * ‖y i - (m : ℝ) • g‖ ≤
          (m : ℝ) / 2 * ‖g‖ ^ 2 + (2 * (m : ℝ))⁻¹ * ‖y i - (m : ℝ) • g‖ ^ 2 :=
        le_of_mul_le_mul_left hmul (by positivity)
      linarith
    have hsum1 : ∑ i, (phiHat S i * piHat S i * S.η k i) * (-((m : ℝ) / 2) * ‖g‖ ^ 2) =
        -((m : ℝ) ^ 2 / 2 * avgFin (fun i ↦ phiHat S i * piHat S i * S.η k i)) * ‖g‖ ^ 2 := by
      rw [avgFin_def, ← Finset.sum_mul]
      field_simp [hm_ne]
    have hsum2 : ∑ i, (phiHat S i * piHat S i * S.η k i) *
          ((2 * (m : ℝ))⁻¹ * ‖y i - (m : ℝ) • g‖ ^ 2) ≤
        (maxPhiEta S k / (2 * m)) * weightedRowNormSq (piHat S) (fun i ↦ y i - (m : ℝ) • g) := by
      rw [weightedRowNormSq_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hnn : 0 ≤ piHat S i * ‖y i - (m : ℝ) • g‖ ^ 2 :=
        mul_nonneg (piHat_pos S i).le (sq_nonneg _)
      calc (phiHat S i * piHat S i * S.η k i) * ((2 * (m : ℝ))⁻¹ * ‖y i - (m : ℝ) • g‖ ^ 2)
          = ((phiHat S i * S.η k i) / (2 * m)) * (piHat S i * ‖y i - (m : ℝ) • g‖ ^ 2) := by
            field_simp [hm_ne]
        _ ≤ (maxPhiEta S k / (2 * m)) * (piHat S i * ‖y i - (m : ℝ) • g‖ ^ 2) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (le_maxPhiEta S k i) (by positivity)) hnn
    calc ⟪g, tB ω⟫
        ≤ ∑ i, (phiHat S i * piHat S i * S.η k i) *
            (-((m : ℝ) / 2) * ‖g‖ ^ 2 + (2 * (m : ℝ))⁻¹ * ‖y i - (m : ℝ) • g‖ ^ 2) := by
          rw [hrew]
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (ham i) ?_
          exact mul_nonneg (mul_nonneg (phiHat_pos S i).le (piHat_pos S i).le) (S.η_nonneg k i)
      _ = (∑ i, (phiHat S i * piHat S i * S.η k i) * (-((m : ℝ) / 2) * ‖g‖ ^ 2)) +
            ∑ i, (phiHat S i * piHat S i * S.η k i) *
              ((2 * (m : ℝ))⁻¹ * ‖y i - (m : ℝ) • g‖ ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ _ := add_le_add hsum1.le hsum2
  have igf0 : Integrable (fun ω ↦ globalF P (xBar S k ω)) μ := globalF_xBar_integrable S k
  have igf1 : Integrable (fun ω ↦ globalF P (xBar S (k + 1) ω)) μ :=
    globalF_xBar_integrable S (k + 1)
  have igg : Integrable (fun ω ↦ ‖globalGrad P (xBar S k ω)‖ ^ 2) μ :=
    (globalGrad_xBar_memLp S k).integrable_norm_pow two_ne_zero
  have itA_in : Integrable (fun ω ↦ ⟪globalGrad P (xBar S k ω), tA ω⟫) μ :=
    memLp_integrable_inner (globalGrad_xBar_memLp S k) htA_mem
  have itB_in : Integrable (fun ω ↦ ⟪globalGrad P (xBar S k ω), tB ω⟫) μ :=
    memLp_integrable_inner (globalGrad_xBar_memLp S k) htB_mem
  have hdiff_in : Integrable (fun ω ↦ ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2) μ :=
    ((xBar_memLp S (k + 1)).sub (xBar_memLp S k)).integrable_norm_pow two_ne_zero
  have hgc_int : Integrable (fun ω ↦ weightedRowNormSq (piHat S) (fun i ↦
      (piHat S i)⁻¹ • (∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j) -
        (m : ℝ) • globalGrad P (xBar S k ω))) μ :=
    integrable_finsetSum _ fun i _ ↦
      ((((memLp_finsetSum Finset.univ fun j _ ↦ memLp_smul_of_bound zero_le_one
        (sporadicColMatrix_stronglyMeasurable S k i j).aestronglyMeasurable
        (fun ω ↦ sporadicColMatrix_abs_le_one S k ω i j) (Y_memLp S k j)).const_smul
        (piHat S i)⁻¹).sub ((globalGrad_xBar_memLp S k).const_smul
        (m : ℝ))).integrable_norm_pow two_ne_zero).const_mul _
  have hrhs_in : Integrable (fun ω ↦ globalF P (xBar S k ω) +
      (⟪globalGrad P (xBar S k ω), tA ω⟫ + ⟪globalGrad P (xBar S k ω), tB ω⟫) +
      globalLip P / 2 * ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2) μ :=
    (igf0.add (itA_in.add itB_in)).add (hdiff_in.const_mul _)
  have hpt_main : ∀ ω, globalF P (xBar S (k + 1) ω) ≤ globalF P (xBar S k ω) +
      (⟪globalGrad P (xBar S k ω), tA ω⟫ + ⟪globalGrad P (xBar S k ω), tB ω⟫) +
      globalLip P / 2 * ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 := fun ω ↦ by
    have hs := hsmooth (xBar S k ω) (xBar S (k + 1) ω)
    nth_rw 1 [hsplit ω] at hs
    rwa [inner_add_right] at hs
  have hint_main : ∫ ω, globalF P (xBar S (k + 1) ω) ∂μ ≤
      ∫ ω, globalF P (xBar S k ω) ∂μ + ∫ ω, ⟪globalGrad P (xBar S k ω), tB ω⟫ ∂μ +
        globalLip P / 2 * ∫ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ := by
    calc ∫ ω, globalF P (xBar S (k + 1) ω) ∂μ
        ≤ ∫ ω, globalF P (xBar S k ω) +
            (⟪globalGrad P (xBar S k ω), tA ω⟫ + ⟪globalGrad P (xBar S k ω), tB ω⟫) +
            globalLip P / 2 * ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ :=
          integral_mono igf1 hrhs_in hpt_main
      _ = _ := by
          rw [integral_add
              (f := fun ω ↦ globalF P (xBar S k ω) +
                (⟪globalGrad P (xBar S k ω), tA ω⟫ + ⟪globalGrad P (xBar S k ω), tB ω⟫))
              (g := fun ω ↦ globalLip P / 2 * ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2)
              (igf0.add (itA_in.add itB_in)) (hdiff_in.const_mul _),
            integral_add (f := fun ω ↦ globalF P (xBar S k ω))
              (g := fun ω ↦ ⟪globalGrad P (xBar S k ω), tA ω⟫ +
                ⟪globalGrad P (xBar S k ω), tB ω⟫) igf0 (itA_in.add itB_in),
            integral_add (f := fun ω ↦ ⟪globalGrad P (xBar S k ω), tA ω⟫)
              (g := fun ω ↦ ⟪globalGrad P (xBar S k ω), tB ω⟫) itA_in itB_in,
            htA_cross_zero, zero_add, integral_const_mul]
  have hint_B : ∫ ω, ⟪globalGrad P (xBar S k ω), tB ω⟫ ∂μ ≤
      -((m : ℝ) ^ 2 / 2 * avgFin (fun i ↦ phiHat S i * piHat S i * S.η k i)) *
          ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
        (maxPhiEta S k / (2 * m)) * ∫ ω, weightedRowNormSq (piHat S) (fun i ↦
          (piHat S i)⁻¹ • (∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j) -
            (m : ℝ) • globalGrad P (xBar S k ω)) ∂μ := by
    calc ∫ ω, ⟪globalGrad P (xBar S k ω), tB ω⟫ ∂μ
        ≤ ∫ ω, -((m : ℝ) ^ 2 / 2 * avgFin (fun i ↦ phiHat S i * piHat S i * S.η k i)) *
              ‖globalGrad P (xBar S k ω)‖ ^ 2 +
            (maxPhiEta S k / (2 * m)) * weightedRowNormSq (piHat S) (fun i ↦
              (piHat S i)⁻¹ • (∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j) -
                (m : ℝ) • globalGrad P (xBar S k ω)) ∂μ :=
          integral_mono itB_in ((igg.const_mul _).add (hgc_int.const_mul _)) htB_pt
      _ = _ := by
          rw [integral_add
              (f := fun ω ↦ -((m : ℝ) ^ 2 / 2 * avgFin (fun i ↦ phiHat S i * piHat S i * S.η k i))
                * ‖globalGrad P (xBar S k ω)‖ ^ 2)
              (g := fun ω ↦ (maxPhiEta S k / (2 * m)) * weightedRowNormSq (piHat S) (fun i ↦
                (piHat S i)⁻¹ • (∑ j, sporadicColMatrix M (S.vHat k ω) i j • S.Y k ω j) -
                  (m : ℝ) • globalGrad P (xBar S k ω)))
              (igg.const_mul _) (hgc_int.const_mul _),
            integral_const_mul, integral_const_mul]
  have hgc_mul := mul_le_mul_of_nonneg_left (gradConsensus_le S G R_B k)
    (div_nonneg (maxPhiEta_nonneg S k) (mul_nonneg zero_le_two hm_pos.le))
  have hstep_dx := trackingEffect_modelOneStep S k
  have hpi_inv := descentEffect_yPiInv_integral S k
  have hybar := descentEffect_yBar S G k
  have hL_nn : 0 ≤ globalLip P / 2 := div_nonneg (globalLip_pos (by have hm := M.hm; omega) P).le
    zero_le_two
  have hstep_mul := mul_le_mul_of_nonneg_left hstep_dx hL_nn
  have hpi_mul := mul_le_mul_of_nonneg_left hpi_inv
    (mul_nonneg hL_nn (mul_nonneg (kappa3_pos S).le (sq_nonneg (maxEta S k))))
  have hybar_mul := mul_le_mul_of_nonneg_left hybar
    (mul_nonneg (mul_nonneg hL_nn (mul_nonneg (kappa3_pos S).le (sq_nonneg (maxEta S k))))
      (sq_nonneg (m : ℝ)))
  have hgc_rew :
      (maxPhiEta S k / (2 * m)) * (3 * (rhoHatB S R_B + rho0B S) *
          ∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
        (m : ℝ) ^ 2 * (1 + 3 * rho0B S) * (avgSigma0Sq S + 3 * avgDelta0Sq G S) +
        (m : ℝ) * (1 + 3 * rho0B S) * kappa1 S *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        (m : ℝ) ^ 2 * (2 * avgSigma1Sq S + 3 * avgDelta1Sq G S + 3 * rho0B S * kappa2 G S) *
          ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ) =
      (3 * maxPhiEta S k * rhoTildeB S R_B / (2 * m)) *
          ∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
        ((m : ℝ) / 2 * (1 + 3 * rho0B S) * maxPhiEta S k * (avgSigma0Sq S + 3 * avgDelta0Sq G S)) +
        ((1 + 3 * rho0B S) / 2 * kappa1 S * maxPhiEta S k) *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        ((m : ℝ) / 2 * (maxPhiEta S k *
          (2 * avgSigma1Sq S + 3 * avgDelta1Sq G S + 3 * rho0B S * kappa2 G S))) *
          ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ := by
    rw [rhoTildeB_def]
    field_simp [hm_ne]
  have hstep_rew :
      (globalLip P / 2) * (rho0A S *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        kappa3 S * maxEta S k ^ 2 * (∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
          (m : ℝ) ^ 2 * (avgSigma0Sq S + 3 * avgDelta0Sq G S +
            kappa1 S / m *
              ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
            kappa2 G S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ))) =
      ((globalLip P / 2) * (rho0A S + (m : ℝ) * kappa1 S * kappa3 S * maxEta S k ^ 2)) *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        ((globalLip P / 2) * kappa3 S * maxEta S k ^ 2) *
          ∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
        ((globalLip P / 2) * (m : ℝ) ^ 2 * kappa2 G S * kappa3 S * maxEta S k ^ 2) *
          ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
        ((globalLip P / 2) * (m : ℝ) ^ 2 * kappa3 S * maxEta S k ^ 2 *
          (avgSigma0Sq S + 3 * avgDelta0Sq G S)) := by
    field_simp [hm_ne]; ring
  have hstep_comb :
      globalLip P / 2 * ∫ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ ≤
      (globalLip P / 2) * (rho0A S *
          ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        kappa3 S * maxEta S k ^ 2 * (∫ ω, weightedRowNormSq (piHat S)
            (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
          (m : ℝ) ^ 2 * (avgSigma0Sq S + 3 * avgDelta0Sq G S +
            kappa1 S / m *
              ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
            kappa2 G S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ))) := by
    have hk3 := (kappa3_pos S).le
    calc globalLip P / 2 * ∫ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ
        ≤ globalLip P / 2 * (rho0A S *
            ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
            kappa3 S * maxEta S k ^ 2 *
              ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω) ∂μ) := hstep_mul
      _ ≤ (globalLip P / 2) * (rho0A S *
            ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
            kappa3 S * maxEta S k ^ 2 * (∫ ω, weightedRowNormSq (piHat S)
                (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
              (m : ℝ) ^ 2 * (avgSigma0Sq S + 3 * avgDelta0Sq G S +
                kappa1 S / m *
                  ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
                kappa2 G S * ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ))) := by
          gcongr
          exact hpi_inv.trans (by gcongr)
  rw [hstep_rew] at hstep_comb
  rw [hgc_rew] at hgc_mul
  rw [gamma0Sharp_def, psi01Sharp_def, psi02Sharp_def, omega0Sharp_def]
  have hgoal_rew :
      ∫ ω, globalF P (xBar S k ω) ∂μ -
          ((m : ℝ) / 2 * ((m : ℝ) * avgFin (fun i ↦ phiHat S i * piHat S i * S.η k i) -
            maxPhiEta S k * (2 * avgSigma1Sq S + 3 * avgDelta1Sq G S +
              3 * rho0B S * kappa2 G S)) -
            (globalLip P / 2) * (m : ℝ) ^ 2 * kappa2 G S * kappa3 S * maxEta S k ^ 2) *
            ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
          ((1 + 3 * rho0B S) / 2 * kappa1 S * maxPhiEta S k +
            (globalLip P / 2) * (rho0A S + (m : ℝ) * kappa1 S * kappa3 S * maxEta S k ^ 2)) *
            ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
          (3 * maxPhiEta S k * rhoTildeB S R_B / (2 * m) +
            (globalLip P / 2) * kappa3 S * maxEta S k ^ 2) *
            ∫ ω, weightedRowNormSq (piHat S)
              (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
          ((m : ℝ) / 2 * (1 + 3 * rho0B S) * maxPhiEta S k * (avgSigma0Sq S + 3 * avgDelta0Sq G S) +
            (globalLip P / 2) * (m : ℝ) ^ 2 * kappa3 S * maxEta S k ^ 2 *
              (avgSigma0Sq S + 3 * avgDelta0Sq G S)) =
      (∫ ω, globalF P (xBar S k ω) ∂μ +
        (-((m : ℝ) ^ 2 / 2 * avgFin (fun i ↦ phiHat S i * piHat S i * S.η k i)) *
            ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
          ((3 * maxPhiEta S k * rhoTildeB S R_B / (2 * m)) *
            ∫ ω, weightedRowNormSq (piHat S)
              (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
          ((m : ℝ) / 2 * (1 + 3 * rho0B S) * maxPhiEta S k *
            (avgSigma0Sq S + 3 * avgDelta0Sq G S)) +
          ((1 + 3 * rho0B S) / 2 * kappa1 S * maxPhiEta S k) *
            ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
          ((m : ℝ) / 2 * (maxPhiEta S k *
            (2 * avgSigma1Sq S + 3 * avgDelta1Sq G S + 3 * rho0B S * kappa2 G S))) *
            ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ))) +
        (((globalLip P / 2) * (rho0A S + (m : ℝ) * kappa1 S * kappa3 S * maxEta S k ^ 2)) *
            ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
          ((globalLip P / 2) * kappa3 S * maxEta S k ^ 2) *
            ∫ ω, weightedRowNormSq (piHat S)
              (fun i ↦ (piHat S i)⁻¹ • S.Y k ω i - (m : ℝ) • yBar S k ω) ∂μ +
          ((globalLip P / 2) * (m : ℝ) ^ 2 * kappa2 G S * kappa3 S * maxEta S k ^ 2) *
            ∫ ω, ‖globalGrad P (xBar S k ω)‖ ^ 2 ∂μ +
          ((globalLip P / 2) * (m : ℝ) ^ 2 * kappa3 S * maxEta S k ^ 2 *
            (avgSigma0Sq S + 3 * avgDelta0Sq G S))) := by
    ring
  rw [hgoal_rew]
  linarith [hint_main, hint_B, hgc_mul, hstep_comb]

end LemmaC3

end

end Papers.arxiv_2602_00791
