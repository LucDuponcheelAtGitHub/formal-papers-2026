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

public import Papers.arxiv_2602_00791.ModelStepDecomp

/-!
# Average Model One-Step Bound (`Lemma B.5(ii)`) for `Spod-GT`

Formalization of `Lemma B.5(ii)` (`lemma:trackingeffect`) of `arXiv:2602.00791v1`, bounding
`E[‖x̄_{φ̂}^(k+1) - x̄_{φ̂}^(k)‖²]` in terms of model consensus dispersion and tracking energy.

## Main declarations

* `trackingEffect_modelOneStep`: `Lemma B.5(ii)`, verbatim bound on `E[‖x̄^(k+1) - x̄^(k)‖²]`.

## Source correspondence

Corresponds to `appendix.tex` (`Lemma B.5`).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section LemmaB5ii

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)

/-- `Lemma B.5(ii)`: verbatim bound on `E[‖x̄_{φ̂}^(k+1) - x̄_{φ̂}^(k)‖²]`. -/
theorem trackingEffect_modelOneStep (k : ℕ) :
    ∫ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ ≤
      rho0A S * ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ +
        kappa3 S * maxEta S k ^ 2 *
          ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω) ∂μ := by
  have _ := S.prob
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  let d : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦
    - ∑ i, (phiHat S i * S.η k i) • ∑ j, expectedColMatrix M S.pHat i j • S.Y k ω j
  let w : Ω → Fin m × Fin m → EuclideanSpace ℝ (Fin n) := fun ω e ↦
    if e.1 = e.2 then 0
    else (phiHat S e.1 * M.A e.1 e.2) • (S.X k ω e.2 - S.X k ω e.1) -
      (M.B e.1 e.2 * (phiHat S e.1 * S.η k e.1 - phiHat S e.2 * S.η k e.2)) • S.Y k ω e.2
  have hd_mem : MemLp d 2 μ :=
    (memLp_finsetSum Finset.univ fun i _ ↦ (memLp_finsetSum Finset.univ fun j _ ↦
      (Y_memLp S k j).const_smul (expectedColMatrix M S.pHat i j)).const_smul
      (phiHat S i * S.η k i)).neg
  have hd_meas : StronglyMeasurable[S.ℋ k] d :=
    (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        (S.Y_meas k j).const_smul (expectedColMatrix M S.pHat i j)).const_smul
        (phiHat S i * S.η k i)).neg
  have hw_mem : ∀ e, MemLp (fun ω ↦ w ω e) 2 μ := fun e ↦ by
    by_cases he : e.1 = e.2
    · simp only [w, he, ↓reduceIte]; exact memLp_const _
    · simp only [w, he, ↓reduceIte]
      exact (((X_memLp S k e.2).sub (X_memLp S k e.1)).const_smul
        (phiHat S e.1 * M.A e.1 e.2)).sub ((Y_memLp S k e.2).const_smul
        (M.B e.1 e.2 * (phiHat S e.1 * S.η k e.1 - phiHat S e.2 * S.η k e.2)))
  have hw_meas : ∀ e, StronglyMeasurable[S.ℋ k] (fun ω ↦ w ω e) := fun e ↦ by
    by_cases he : e.1 = e.2
    · simp only [w, he, ↓reduceIte]; exact stronglyMeasurable_const
    · simp only [w, he, ↓reduceIte]
      exact (((X_stronglyMeasurable_ℋ S k e.2).sub (X_stronglyMeasurable_ℋ S k e.1)).const_smul
        (phiHat S e.1 * M.A e.1 e.2)).sub ((S.Y_meas k e.2).const_smul
        (M.B e.1 e.2 * (phiHat S e.1 * S.η k e.1 - phiHat S e.2 * S.η k e.2)))
  have hvHat_int_zero : ∀ e : Fin m × Fin m,
      ∫ ω, S.vHat k ω e.1 e.2 - S.pHat e.1 e.2 ∂μ = 0 := fun e ↦ by
    rw [integral_sub (Integrable.of_mem_Icc 0 1 (vHat_stronglyMeasurable S k e.1 e.2).aemeasurable
        (Eventually.of_forall fun ω ↦ process_vHat_bdd S)) (integrable_const _),
      integral_const, probReal_univ, one_smul, S.vHat_mean, sub_self]
  have hcross_int : ∀ e : Fin m × Fin m,
      Integrable (fun ω ↦ (S.vHat k ω e.1 e.2 - S.pHat e.1 e.2) * ⟪d ω, w ω e⟫) μ := fun e ↦
    (memLp_integrable_inner hd_mem (hw_mem e)).bdd_mul
      ((vHat_stronglyMeasurable S k e.1 e.2).sub stronglyMeasurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        have hv : |S.vHat k ω e.1 e.2 - S.pHat e.1 e.2| ≤ 1 := by
          have hb := process_vHat_bdd S (k := k) (ω := ω) (i := e.1) (j := e.2)
          exact abs_le.mpr
            ⟨by linarith [S.pHat_le_one e.1 e.2], by linarith [S.pHat_pos e.1 e.2]⟩
        simpa only [Real.norm_eq_abs] using hv)
  have hquad_int : ∀ e₁ e₂ : Fin m × Fin m,
      Integrable (fun ω ↦
        ((S.vHat k ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) *
          (S.vHat k ω e₂.1 e₂.2 - S.pHat e₂.1 e₂.2)) * ⟪w ω e₁, w ω e₂⟫) μ := fun e₁ e₂ ↦
    (memLp_integrable_inner (hw_mem e₁) (hw_mem e₂)).bdd_mul
      (((vHat_stronglyMeasurable S k e₁.1 e₁.2).sub stronglyMeasurable_const).mul
        ((vHat_stronglyMeasurable S k e₂.1 e₂.2).sub
          stronglyMeasurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        have hv1 : |S.vHat k ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2| ≤ 1 := by
          have hb := process_vHat_bdd S (k := k) (ω := ω) (i := e₁.1) (j := e₁.2)
          exact abs_le.mpr
            ⟨by linarith [S.pHat_le_one e₁.1 e₁.2], by linarith [S.pHat_pos e₁.1 e₁.2]⟩
        have hv2 : |S.vHat k ω e₂.1 e₂.2 - S.pHat e₂.1 e₂.2| ≤ 1 := by
          have hb := process_vHat_bdd S (k := k) (ω := ω) (i := e₂.1) (j := e₂.2)
          exact abs_le.mpr
            ⟨by linarith [S.pHat_le_one e₂.1 e₂.2], by linarith [S.pHat_pos e₂.1 e₂.2]⟩
        simpa only [Real.norm_eq_abs, abs_mul] using
          (mul_le_mul hv1 hv2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hd_int : Integrable (fun ω ↦ ‖d ω‖ ^ 2) μ := hd_mem.integrable_norm_pow two_ne_zero
  have hexp_sq : ∀ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 =
      ‖d ω‖ ^ 2 +
        2 * ∑ e : Fin m × Fin m, (S.vHat k ω e.1 e.2 - S.pHat e.1 e.2) * ⟪d ω, w ω e⟫ +
        ∑ e₁ : Fin m × Fin m, ∑ e₂ : Fin m × Fin m,
          ((S.vHat k ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) *
            (S.vHat k ω e₂.1 e₂.2 - S.pHat e₂.1 e₂.2)) * ⟪w ω e₁, w ω e₂⟫ := fun ω ↦ by
    rw [xBar_step_martingale_eq S k ω, norm_add_sq_real]
    have hcross : 2 * ⟪d ω, ∑ e : Fin m × Fin m,
          (S.vHat k ω e.1 e.2 - S.pHat e.1 e.2) • w ω e⟫ =
        2 * ∑ e : Fin m × Fin m,
          (S.vHat k ω e.1 e.2 - S.pHat e.1 e.2) * ⟪d ω, w ω e⟫ := by
      rw [inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [real_inner_smul_right]
    have hquad : ‖∑ e : Fin m × Fin m,
          (S.vHat k ω e.1 e.2 - S.pHat e.1 e.2) • w ω e‖ ^ 2 =
        ∑ e₁ : Fin m × Fin m, ∑ e₂ : Fin m × Fin m,
          ((S.vHat k ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) *
            (S.vHat k ω e₂.1 e₂.2 - S.pHat e₂.1 e₂.2)) * ⟪w ω e₁, w ω e₂⟫ := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]; ring
    change ‖d ω‖ ^ 2 + 2 * ⟪d ω, ∑ e : Fin m × Fin m,
          (S.vHat k ω e.1 e.2 - S.pHat e.1 e.2) • w ω e⟫ +
        ‖∑ e : Fin m × Fin m,
          (S.vHat k ω e.1 e.2 - S.pHat e.1 e.2) • w ω e‖ ^ 2 = _
    rw [hcross, hquad]
  have hlhs_eq : ∫ ω, ‖xBar S (k + 1) ω - xBar S k ω‖ ^ 2 ∂μ =
      ∫ ω, ‖d ω‖ ^ 2 ∂μ +
        ∑ e : Fin m × Fin m, S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2) * ∫ ω, ‖w ω e‖ ^ 2 ∂μ := by
    simp_rw [hexp_sq]
    have i2 : Integrable (fun ω ↦
        2 * ∑ e : Fin m × Fin m, (S.vHat k ω e.1 e.2 - S.pHat e.1 e.2) * ⟪d ω, w ω e⟫) μ :=
      (integrable_finsetSum _ fun e _ ↦ hcross_int e).const_mul 2
    have i3 : Integrable (fun ω ↦ ∑ e₁ : Fin m × Fin m, ∑ e₂ : Fin m × Fin m,
        ((S.vHat k ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) *
          (S.vHat k ω e₂.1 e₂.2 - S.pHat e₂.1 e₂.2)) * ⟪w ω e₁, w ω e₂⟫) μ :=
      integrable_finsetSum _ fun e₁ _ ↦ integrable_finsetSum _ fun e₂ _ ↦ hquad_int e₁ e₂
    rw [integral_add
        (f := fun ω ↦ ‖d ω‖ ^ 2 + 2 * ∑ e : Fin m × Fin m,
          (S.vHat k ω e.1 e.2 - S.pHat e.1 e.2) * ⟪d ω, w ω e⟫)
        (g := fun ω ↦ ∑ e₁ : Fin m × Fin m, ∑ e₂ : Fin m × Fin m,
          ((S.vHat k ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) *
            (S.vHat k ω e₂.1 e₂.2 - S.pHat e₂.1 e₂.2)) * ⟪w ω e₁, w ω e₂⟫)
        (hd_int.add i2) i3,
      integral_add (f := fun ω ↦ ‖d ω‖ ^ 2)
        (g := fun ω ↦ 2 * ∑ e : Fin m × Fin m,
          (S.vHat k ω e.1 e.2 - S.pHat e.1 e.2) * ⟪d ω, w ω e⟫)
        hd_int i2,
      integral_const_mul, integral_finsetSum _ fun e _ ↦ hcross_int e]
    have hc0 : ∑ e : Fin m × Fin m,
        ∫ ω, (S.vHat k ω e.1 e.2 - S.pHat e.1 e.2) * ⟪d ω, w ω e⟫ ∂μ = 0 :=
      Finset.sum_eq_zero fun e _ ↦ by
        have hfm : Measurable fun u : Fin m → Fin m → ℝ ↦ u e.1 e.2 - S.pHat e.1 e.2 :=
          ((measurable_pi_apply e.2).comp
            (measurable_pi_apply e.1 : Measurable fun u : Fin m → Fin m → ℝ ↦ u e.1)).sub
              measurable_const
        rw [integral_vHat_mul_of_meas S hfm (hd_meas.inner (hw_meas e)), hvHat_int_zero e,
          zero_mul]
    rw [hc0, mul_zero, add_zero,
      integral_finsetSum _ fun e₁ _ ↦ integrable_finsetSum _ fun e₂ _ ↦ hquad_int e₁ e₂]
    congr 1
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    rw [integral_finsetSum _ fun e₂ _ ↦ hquad_int e₁ e₂]
    have hdiag : ∀ e₂ : Fin m × Fin m,
        ∫ ω, ((S.vHat k ω e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) *
          (S.vHat k ω e₂.1 e₂.2 - S.pHat e₂.1 e₂.2)) * ⟪w ω e₁, w ω e₂⟫ ∂μ =
        if e₂ = e₁ then S.pHat e₁.1 e₁.2 * (1 - S.pHat e₁.1 e₁.2) * ∫ ω, ‖w ω e₁‖ ^ 2 ∂μ
        else 0 := fun e₂ ↦ by
      have hfm : Measurable fun u : Fin m → Fin m → ℝ ↦
          (u e₁.1 e₁.2 - S.pHat e₁.1 e₁.2) * (u e₂.1 e₂.2 - S.pHat e₂.1 e₂.2) :=
        (((measurable_pi_apply e₁.2).comp
            (measurable_pi_apply e₁.1 : Measurable fun u : Fin m → Fin m → ℝ ↦ u e₁.1)).sub
              measurable_const).mul
          (((measurable_pi_apply e₂.2).comp
            (measurable_pi_apply e₂.1 : Measurable fun u : Fin m → Fin m → ℝ ↦ u e₂.1)).sub
              measurable_const)
      rw [integral_vHat_mul_of_meas S hfm ((hw_meas e₁).inner (hw_meas e₂)),
        integral_vHat_sub_mul_vHat_sub S k e₁ e₂]
      by_cases he : e₂ = e₁
      · subst he; simp
      · simp [he, Ne.symm he]
    simp_rw [hdiag, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hphi_max : 0 < Matrix.maxVecEntry (phiHat S) := Matrix.maxVecEntry_pos_of_pos (phiHat_pos S)
  have hphi_min : 0 < Matrix.minVecEntry (phiHat S) := Matrix.minVecEntry_pos_of_pos (phiHat_pos S)
  have hphi_max_le : Matrix.maxVecEntry (phiHat S) ≤ 1 :=
    Matrix.maxVecEntry_le_of_sum_eq_one (fun i ↦ (phiHat_pos S i).le) (phiHat_sum S)
  have hd_le : ∫ ω, ‖d ω‖ ^ 2 ∂μ ≤
      Matrix.maxVecEntry (phiHat S) *
        (Matrix.maxVecEntry (piHat S) ^ 2 / Matrix.minVecEntry (piHat S)) *
        maxEta S k ^ 2 * ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω) ∂μ := by
    have hv_mem : ∀ i, MemLp (fun ω ↦ ∑ j, expectedColMatrix M S.pHat i j • S.Y k ω j) 2 μ :=
      fun i ↦ memLp_finsetSum Finset.univ fun j _ ↦
        (Y_memLp S k j).const_smul (expectedColMatrix M S.pHat i j)
    have hpt : ∀ ω, ‖d ω‖ ^ 2 ≤ Matrix.maxVecEntry (phiHat S) * maxEta S k ^ 2 *
        ∑ i, ‖∑ j, expectedColMatrix M S.pHat i j • S.Y k ω j‖ ^ 2 := fun ω ↦ by
      have hd_rew : d ω = - weightedAvg (phiHat S)
          (fun i ↦ S.η k i • ∑ j, expectedColMatrix M S.pHat i j • S.Y k ω j) := by
        simp only [d, weightedAvg_def, Finset.smul_sum, smul_smul, mul_assoc]
      rw [hd_rew, norm_neg]
      refine (weighted_jensen_norm_sq (fun i ↦ (phiHat_pos S i).le) (phiHat_sum S) _).trans ?_
      rw [weightedRowNormSq_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (S.η_nonneg k i), mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (Matrix.le_maxVecEntry (phiHat S) i)
          (pow_le_pow_left₀ (S.η_nonneg k i) (le_maxEta S k i) 2) (sq_nonneg _) hphi_max.le)
        (sq_nonneg _)
    have hrhs_int : Integrable (fun ω ↦ Matrix.maxVecEntry (phiHat S) * maxEta S k ^ 2 *
        ∑ i, ‖∑ j, expectedColMatrix M S.pHat i j • S.Y k ω j‖ ^ 2) μ :=
      (integrable_finsetSum _ fun i _ ↦ (hv_mem i).integrable_norm_pow two_ne_zero).const_mul _
    calc ∫ ω, ‖d ω‖ ^ 2 ∂μ
        ≤ ∫ ω, Matrix.maxVecEntry (phiHat S) * maxEta S k ^ 2 *
            ∑ i, ‖∑ j, expectedColMatrix M S.pHat i j • S.Y k ω j‖ ^ 2 ∂μ :=
          integral_mono hd_int hrhs_int hpt
      _ = Matrix.maxVecEntry (phiHat S) * maxEta S k ^ 2 *
            ∫ ω, ∑ i, ‖∑ j, expectedColMatrix M S.pHat i j • S.Y k ω j‖ ^ 2 ∂μ :=
          integral_const_mul _ _
      _ ≤ Matrix.maxVecEntry (phiHat S) * maxEta S k ^ 2 *
            ((Matrix.maxVecEntry (piHat S) ^ 2 / Matrix.minVecEntry (piHat S)) *
              ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω) ∂μ) :=
          mul_le_mul_of_nonneg_left (expectedCol_Y_sum_norm_sq_le S k)
            (mul_nonneg hphi_max.le (sq_nonneg _))
      _ = _ := by ring
  let supA : ℝ := Finset.univ.sup' Finset.univ_nonempty fun e : Fin m × Fin m ↦
    M.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)
  have hsupA_le : ∀ i j, M.A i j ^ 2 * S.pHat i j * (1 - S.pHat i j) ≤ supA := fun i j ↦
    Finset.le_sup' (f := fun e : Fin m × Fin m ↦
      M.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) (Finset.mem_univ (i, j))
  have hsupA_nn : 0 ≤ supA := le_trans
    (mul_nonneg (mul_nonneg (sq_nonneg _) (S.pHat_pos 0 0).le) (sub_nonneg.mpr (S.pHat_le_one 0 0)))
    (hsupA_le 0 0)
  let z : Ω → Fin m → EuclideanSpace ℝ (Fin n) := fun ω i ↦ S.X k ω i - xBar S k ω
  have hz_mem : ∀ j, MemLp (fun ω ↦ z ω j) 2 μ := fun j ↦ (X_memLp S k j).sub (xBar_memLp S k)
  have hz_int : ∀ j, Integrable (fun ω ↦ ‖z ω j‖ ^ 2) μ := fun j ↦
    (hz_mem j).integrable_norm_pow two_ne_zero
  have hsplit_w : ∑ e : Fin m × Fin m, S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2) * ∫ ω, ‖w ω e‖ ^ 2 ∂μ ≤
      (∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i),
        2 * phiHat S i ^ 2 * (M.A i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) *
          ∫ ω, ‖S.X k ω j - S.X k ω i‖ ^ 2 ∂μ) +
      ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i),
        2 * (phiHat S i * S.η k i - phiHat S j * S.η k j) ^ 2 *
          (M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := by
    have hpt_e : ∀ e : Fin m × Fin m,
        S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2) * ∫ ω, ‖w ω e‖ ^ 2 ∂μ ≤
        if e.1 = e.2 then 0
        else 2 * phiHat S e.1 ^ 2 * (M.A e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) *
            ∫ ω, ‖S.X k ω e.2 - S.X k ω e.1‖ ^ 2 ∂μ +
          2 * (phiHat S e.1 * S.η k e.1 - phiHat S e.2 * S.η k e.2) ^ 2 *
            (M.B e.1 e.2 ^ 2 * S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2)) *
            ∫ ω, ‖S.Y k ω e.2‖ ^ 2 ∂μ := fun e ↦ by
      by_cases he : e.1 = e.2
      · simp [w, he]
      · simp only [w, he, ite_false]
        have hx_i : Integrable (fun ω ↦ ‖S.X k ω e.2 - S.X k ω e.1‖ ^ 2) μ :=
          ((X_memLp S k e.2).sub (X_memLp S k e.1)).integrable_norm_pow two_ne_zero
        have hy_i : Integrable (fun ω ↦ ‖S.Y k ω e.2‖ ^ 2) μ :=
          (Y_memLp S k e.2).integrable_norm_pow two_ne_zero
        have hpt : ∀ ω, ‖(phiHat S e.1 * M.A e.1 e.2) • (S.X k ω e.2 - S.X k ω e.1) -
            (M.B e.1 e.2 * (phiHat S e.1 * S.η k e.1 - phiHat S e.2 * S.η k e.2)) •
              S.Y k ω e.2‖ ^ 2 ≤
            2 * (phiHat S e.1 * M.A e.1 e.2) ^ 2 * ‖S.X k ω e.2 - S.X k ω e.1‖ ^ 2 +
            2 * (M.B e.1 e.2 * (phiHat S e.1 * S.η k e.1 - phiHat S e.2 * S.η k e.2)) ^ 2 *
              ‖S.Y k ω e.2‖ ^ 2 := fun ω ↦ by
          set u := (phiHat S e.1 * M.A e.1 e.2) • (S.X k ω e.2 - S.X k ω e.1)
          set v := (M.B e.1 e.2 * (phiHat S e.1 * S.η k e.1 - phiHat S e.2 * S.η k e.2)) •
            S.Y k ω e.2
          have htri : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
          have hsq : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 :=
            (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
              (by nlinarith [sq_nonneg (‖u‖ - ‖v‖)])
          have hu_sq : ‖u‖ ^ 2 =
              (phiHat S e.1 * M.A e.1 e.2) ^ 2 * ‖S.X k ω e.2 - S.X k ω e.1‖ ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          have hv_sq : ‖v‖ ^ 2 =
              (M.B e.1 e.2 * (phiHat S e.1 * S.η k e.1 - phiHat S e.2 * S.η k e.2)) ^ 2 *
                ‖S.Y k ω e.2‖ ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          rw [hu_sq, hv_sq] at hsq
          linarith
        have hw_e : Integrable (fun ω ↦ ‖w ω e‖ ^ 2) μ := (hw_mem e).integrable_norm_pow two_ne_zero
        simp only [w, he, ite_false] at hw_e
        have hlin : ∫ ω, ‖(phiHat S e.1 * M.A e.1 e.2) • (S.X k ω e.2 - S.X k ω e.1) -
              (M.B e.1 e.2 * (phiHat S e.1 * S.η k e.1 - phiHat S e.2 * S.η k e.2)) •
                S.Y k ω e.2‖ ^ 2 ∂μ ≤
            2 * (phiHat S e.1 * M.A e.1 e.2) ^ 2 * ∫ ω, ‖S.X k ω e.2 - S.X k ω e.1‖ ^ 2 ∂μ +
            2 * (M.B e.1 e.2 * (phiHat S e.1 * S.η k e.1 - phiHat S e.2 * S.η k e.2)) ^ 2 *
              ∫ ω, ‖S.Y k ω e.2‖ ^ 2 ∂μ := by
          calc ∫ ω, ‖_‖ ^ 2 ∂μ
              ≤ ∫ ω, 2 * (phiHat S e.1 * M.A e.1 e.2) ^ 2 * ‖S.X k ω e.2 - S.X k ω e.1‖ ^ 2 +
                  2 * (M.B e.1 e.2 * (phiHat S e.1 * S.η k e.1 - phiHat S e.2 * S.η k e.2)) ^ 2 *
                    ‖S.Y k ω e.2‖ ^ 2 ∂μ :=
                integral_mono hw_e ((hx_i.const_mul _).add (hy_i.const_mul _)) hpt
            _ = _ := by
                rw [integral_add (hx_i.const_mul _) (hy_i.const_mul _),
                  integral_const_mul, integral_const_mul]
        have hp_nn : 0 ≤ S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2) :=
          mul_nonneg (S.pHat_pos e.1 e.2).le (sub_nonneg.mpr (S.pHat_le_one e.1 e.2))
        calc S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2) * ∫ ω, ‖_‖ ^ 2 ∂μ
            ≤ S.pHat e.1 e.2 * (1 - S.pHat e.1 e.2) *
                (2 * (phiHat S e.1 * M.A e.1 e.2) ^ 2 * ∫ ω, ‖S.X k ω e.2 - S.X k ω e.1‖ ^ 2 ∂μ +
                 2 * (M.B e.1 e.2 * (phiHat S e.1 * S.η k e.1 - phiHat S e.2 * S.η k e.2)) ^ 2 *
                   ∫ ω, ‖S.Y k ω e.2‖ ^ 2 ∂μ) :=
              mul_le_mul_of_nonneg_left hlin hp_nn
          _ = _ := by ring
    refine (Finset.sum_le_sum fun e _ ↦ hpt_e e).trans_eq ?_
    rw [Fintype.sum_prod_type]
    have hrow : ∀ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℝ) else
          2 * phiHat S i ^ 2 * (M.A i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) *
            ∫ ω, ‖S.X k ω j - S.X k ω i‖ ^ 2 ∂μ +
          2 * (phiHat S i * S.η k i - phiHat S j * S.η k j) ^ 2 *
            (M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ) =
        (∑ j ∈ Finset.univ.filter (· ≠ i),
          2 * phiHat S i ^ 2 * (M.A i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) *
            ∫ ω, ‖S.X k ω j - S.X k ω i‖ ^ 2 ∂μ) +
        ∑ j ∈ Finset.univ.filter (· ≠ i),
          2 * (phiHat S i * S.η k i - phiHat S j * S.η k j) ^ 2 *
            (M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := fun i ↦ by
      rw [← Finset.sum_add_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i = j <;> simp [hij, Ne.symm]
    simp_rw [hrow, Finset.sum_add_distrib]
  have hx_part : ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i),
        2 * phiHat S i ^ 2 * (M.A i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) *
          ∫ ω, ‖S.X k ω j - S.X k ω i‖ ^ 2 ∂μ ≤
      rho0A S * ∫ ω, weightedRowNormSq (phiHat S) (fun i ↦ S.X k ω i - xBar S k ω) ∂μ := by
    have hpair_le : ∀ i j, ∫ ω, ‖S.X k ω j - S.X k ω i‖ ^ 2 ∂μ ≤
        2 * ∫ ω, ‖z ω j‖ ^ 2 ∂μ + 2 * ∫ ω, ‖z ω i‖ ^ 2 ∂μ := fun i j ↦ by
      have hpt : ∀ ω, ‖S.X k ω j - S.X k ω i‖ ^ 2 ≤ 2 * ‖z ω j‖ ^ 2 + 2 * ‖z ω i‖ ^ 2 :=
        fun ω ↦ by
          rw [show S.X k ω j - S.X k ω i = z ω j - z ω i by simp only [z]; abel]
          exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (z ω j) (z ω i)) 2).trans
            (by nlinarith [sq_nonneg (‖z ω j‖ - ‖z ω i‖)])
      calc ∫ ω, ‖S.X k ω j - S.X k ω i‖ ^ 2 ∂μ
          ≤ ∫ ω, 2 * ‖z ω j‖ ^ 2 + 2 * ‖z ω i‖ ^ 2 ∂μ :=
            integral_mono (((X_memLp S k j).sub (X_memLp S k i)).integrable_norm_pow two_ne_zero)
              (((hz_int j).const_mul 2).add ((hz_int i).const_mul 2)) hpt
        _ = 2 * ∫ ω, ‖z ω j‖ ^ 2 ∂μ + 2 * ∫ ω, ‖z ω i‖ ^ 2 ∂μ := by
            rw [integral_add ((hz_int j).const_mul 2) ((hz_int i).const_mul 2),
              integral_const_mul, integral_const_mul]
    have h1 : ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i),
          2 * phiHat S i ^ 2 * (M.A i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) *
            ∫ ω, ‖S.X k ω j - S.X k ω i‖ ^ 2 ∂μ ≤
        4 * supA * ∑ i, phiHat S i ^ 2 * ∑ j ∈ Finset.univ.filter (· ≠ i),
          (∫ ω, ‖z ω j‖ ^ 2 ∂μ + ∫ ω, ‖z ω i‖ ^ 2 ∂μ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hc_nn : 0 ≤ M.A i j ^ 2 * S.pHat i j * (1 - S.pHat i j) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (S.pHat_pos i j).le)
          (sub_nonneg.mpr (S.pHat_le_one i j))
      have hz_nn : 0 ≤ ∫ ω, ‖z ω j‖ ^ 2 ∂μ + ∫ ω, ‖z ω i‖ ^ 2 ∂μ :=
        add_nonneg (integral_nonneg fun ω ↦ sq_nonneg _) (integral_nonneg fun ω ↦ sq_nonneg _)
      calc 2 * phiHat S i ^ 2 * (M.A i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) *
            ∫ ω, ‖S.X k ω j - S.X k ω i‖ ^ 2 ∂μ
          ≤ 2 * phiHat S i ^ 2 * (M.A i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) *
              (2 * ∫ ω, ‖z ω j‖ ^ 2 ∂μ + 2 * ∫ ω, ‖z ω i‖ ^ 2 ∂μ) :=
            mul_le_mul_of_nonneg_left (hpair_le i j) (by positivity)
        _ = 4 * phiHat S i ^ 2 * (M.A i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) *
              (∫ ω, ‖z ω j‖ ^ 2 ∂μ + ∫ ω, ‖z ω i‖ ^ 2 ∂μ) := by ring
        _ ≤ 4 * phiHat S i ^ 2 * supA * (∫ ω, ‖z ω j‖ ^ 2 ∂μ + ∫ ω, ‖z ω i‖ ^ 2 ∂μ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hsupA_le i j) (by positivity)) hz_nn
        _ = phiHat S i ^ 2 * (4 * supA * (∫ ω, ‖z ω j‖ ^ 2 ∂μ + ∫ ω, ‖z ω i‖ ^ 2 ∂μ)) := by ring
    have hrew : ∑ i, phiHat S i ^ 2 * ∑ j ∈ Finset.univ.filter (· ≠ i),
          (∫ ω, ‖z ω j‖ ^ 2 ∂μ + ∫ ω, ‖z ω i‖ ^ 2 ∂μ) =
        ∑ r : Fin m, ((∑ i ∈ Finset.univ.filter (· ≠ r), phiHat S i ^ 2) +
          ((m : ℝ) - 1) * phiHat S r ^ 2) * ∫ ω, ‖z ω r‖ ^ 2 ∂μ := by
      have hterm : ∀ i : Fin m, phiHat S i ^ 2 * ∑ j ∈ Finset.univ.filter (· ≠ i),
            (∫ ω, ‖z ω j‖ ^ 2 ∂μ + ∫ ω, ‖z ω i‖ ^ 2 ∂μ) =
          (∑ j ∈ Finset.univ.filter (· ≠ i), phiHat S i ^ 2 * ∫ ω, ‖z ω j‖ ^ 2 ∂μ) +
            ((m : ℝ) - 1) * phiHat S i ^ 2 * ∫ ω, ‖z ω i‖ ^ 2 ∂μ := fun i ↦ by
        have hcard : ((Finset.univ.filter (· ≠ i) : Finset (Fin m)).card : ℝ) = (m : ℝ) - 1 := by
          have hm1 : 1 ≤ m := by have hm := M.hm; omega
          rw [show Finset.univ.filter (· ≠ i) = Finset.univ.erase i by
            ext j; simp [Finset.mem_erase, ne_comm], Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, Nat.cast_sub hm1, Nat.cast_one]
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, mul_add]
        congr 1
        · rw [Finset.mul_sum]
        · ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hcomm : ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i), phiHat S i ^ 2 * ∫ ω, ‖z ω j‖ ^ 2 ∂μ =
          ∑ r, (∑ i ∈ Finset.univ.filter (· ≠ r), phiHat S i ^ 2) * ∫ ω, ‖z ω r‖ ^ 2 ∂μ := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hri : r = i <;> simp [hri, Ne.symm]
      rw [hcomm, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hcoeff : ∀ r : Fin m, (∑ i ∈ Finset.univ.filter (· ≠ r), phiHat S i ^ 2) +
          ((m : ℝ) - 1) * phiHat S r ^ 2 ≤ ((m : ℝ) - 1) * Matrix.maxVecEntry (phiHat S) := by
      intro r
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast M.hm
      have hphi_le_one : phiHat S r ≤ 1 :=
        (Matrix.le_maxVecEntry (phiHat S) r).trans hphi_max_le
      have hsq_sum : ∑ i ∈ Finset.univ.filter (· ≠ r), phiHat S i ^ 2 ≤
          Matrix.maxVecEntry (phiHat S) * (1 - phiHat S r) := by
        have hpart : phiHat S r + ∑ i ∈ Finset.univ.filter (· ≠ r), phiHat S i = 1 := by
          have herase : Finset.univ.erase r = Finset.univ.filter (· ≠ r) := by
            ext i; simp [Finset.mem_erase]
          rw [← herase, Finset.add_sum_erase Finset.univ (phiHat S) (Finset.mem_univ r),
            phiHat_sum S]
        calc ∑ i ∈ Finset.univ.filter (· ≠ r), phiHat S i ^ 2
            = ∑ i ∈ Finset.univ.filter (· ≠ r), phiHat S i * phiHat S i := by
              refine Finset.sum_congr rfl fun i _ ↦ sq _
          _ ≤ ∑ i ∈ Finset.univ.filter (· ≠ r), Matrix.maxVecEntry (phiHat S) * phiHat S i :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_right (Matrix.le_maxVecEntry (phiHat S) i) (phiHat_pos S i).le
          _ = Matrix.maxVecEntry (phiHat S) * ∑ i ∈ Finset.univ.filter (· ≠ r), phiHat S i := by
              rw [← Finset.mul_sum]
          _ = Matrix.maxVecEntry (phiHat S) * (1 - phiHat S r) := by congr 1; linarith
      have hself : ((m : ℝ) - 1) * phiHat S r ^ 2 ≤
          Matrix.maxVecEntry (phiHat S) * (((m : ℝ) - 1) * phiHat S r) := by
        calc ((m : ℝ) - 1) * phiHat S r ^ 2
            = phiHat S r * (((m : ℝ) - 1) * phiHat S r) := by ring
          _ ≤ Matrix.maxVecEntry (phiHat S) * (((m : ℝ) - 1) * phiHat S r) :=
              mul_le_mul_of_nonneg_right (Matrix.le_maxVecEntry (phiHat S) r)
                (by nlinarith [phiHat_pos S r])
      calc (∑ i ∈ Finset.univ.filter (· ≠ r), phiHat S i ^ 2) + ((m : ℝ) - 1) * phiHat S r ^ 2
          ≤ Matrix.maxVecEntry (phiHat S) * (1 - phiHat S r) +
              Matrix.maxVecEntry (phiHat S) * (((m : ℝ) - 1) * phiHat S r) :=
            add_le_add hsq_sum hself
        _ = Matrix.maxVecEntry (phiHat S) * (1 + ((m : ℝ) - 2) * phiHat S r) := by ring
        _ ≤ Matrix.maxVecEntry (phiHat S) * (1 + ((m : ℝ) - 2) * 1) :=
            mul_le_mul_of_nonneg_left
              (add_le_add_right (mul_le_mul_of_nonneg_left hphi_le_one (by linarith :
                (0 : ℝ) ≤ (m : ℝ) - 2)) 1)
              hphi_max.le
        _ = ((m : ℝ) - 1) * Matrix.maxVecEntry (phiHat S) := by ring
    have hint_eq : ∫ ω, weightedRowNormSq (phiHat S) (z ω) ∂μ =
        ∑ r, phiHat S r * ∫ ω, ‖z ω r‖ ^ 2 ∂μ := by
      simp_rw [weightedRowNormSq_def]
      rw [integral_finsetSum _ fun r _ ↦ (hz_int r).const_mul (phiHat S r)]
      exact Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _
    refine h1.trans ?_
    rw [hrew, hint_eq, rho0A_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hr_nn : 0 ≤ ∫ ω, ‖z ω r‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    have hphi_min_le : Matrix.minVecEntry (phiHat S) ≤ phiHat S r := Matrix.minVecEntry_le _ r
    have h2 : 4 * supA * (((m : ℝ) - 1) * Matrix.maxVecEntry (phiHat S)) ≤
        4 * ((m : ℝ) - 1) * (Matrix.maxVecEntry (phiHat S) / Matrix.minVecEntry (phiHat S)) *
          supA * phiHat S r := by
      have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
        have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast M.hm
        linarith
      calc 4 * supA * (((m : ℝ) - 1) * Matrix.maxVecEntry (phiHat S))
          = 4 * ((m : ℝ) - 1) * (Matrix.maxVecEntry (phiHat S) / Matrix.minVecEntry (phiHat S)) *
              supA * Matrix.minVecEntry (phiHat S) := by field_simp [hphi_min.ne']
        _ ≤ 4 * ((m : ℝ) - 1) * (Matrix.maxVecEntry (phiHat S) / Matrix.minVecEntry (phiHat S)) *
              supA * phiHat S r :=
            mul_le_mul_of_nonneg_left hphi_min_le (by positivity)
    calc 4 * supA *
          (((∑ i ∈ Finset.univ.filter (· ≠ r), phiHat S i ^ 2) +
              ((m : ℝ) - 1) * phiHat S r ^ 2) * ∫ ω, ‖z ω r‖ ^ 2 ∂μ)
        ≤ 4 * supA * ((((m : ℝ) - 1) * Matrix.maxVecEntry (phiHat S)) * ∫ ω, ‖z ω r‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcoeff r) hr_nn) (by positivity)
      _ = (4 * supA * (((m : ℝ) - 1) * Matrix.maxVecEntry (phiHat S))) *
            ∫ ω, ‖z ω r‖ ^ 2 ∂μ := by ring
      _ ≤ (4 * ((m : ℝ) - 1) * (Matrix.maxVecEntry (phiHat S) / Matrix.minVecEntry (phiHat S)) *
            supA * phiHat S r) * ∫ ω, ‖z ω r‖ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_right h2 hr_nn
      _ = _ := by ring
  have hy_part : ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i),
        2 * (phiHat S i * S.η k i - phiHat S j * S.η k j) ^ 2 *
          (M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ ≤
      Matrix.maxVecEntry (phiHat S) *
        (2 * (m : ℝ) * Matrix.maxVecEntry fun j ↦ piHat S j * colLinkVar S j) *
        maxEta S k ^ 2 * ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω) ∂μ := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by have hm := M.hm; omega)
    have hdiff_sq : ∀ i j : Fin m, (phiHat S i * S.η k i - phiHat S j * S.η k j) ^ 2 ≤
        Matrix.maxVecEntry (phiHat S) * maxEta S k ^ 2 := fun i j ↦ by
      have ha0 : 0 ≤ phiHat S i * S.η k i := mul_nonneg (phiHat_pos S i).le (S.η_nonneg k i)
      have hb0 : 0 ≤ phiHat S j * S.η k j := mul_nonneg (phiHat_pos S j).le (S.η_nonneg k j)
      have ha1 : phiHat S i * S.η k i ≤ Matrix.maxVecEntry (phiHat S) * maxEta S k :=
        mul_le_mul (Matrix.le_maxVecEntry (phiHat S) i) (le_maxEta S k i) (S.η_nonneg k i)
          hphi_max.le
      have hb1 : phiHat S j * S.η k j ≤ Matrix.maxVecEntry (phiHat S) * maxEta S k :=
        mul_le_mul (Matrix.le_maxVecEntry (phiHat S) j) (le_maxEta S k j) (S.η_nonneg k j)
          hphi_max.le
      have habs : |phiHat S i * S.η k i - phiHat S j * S.η k j| ≤
          Matrix.maxVecEntry (phiHat S) * maxEta S k :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      calc (phiHat S i * S.η k i - phiHat S j * S.η k j) ^ 2
          = |phiHat S i * S.η k i - phiHat S j * S.η k j| ^ 2 := (sq_abs _).symm
        _ ≤ (Matrix.maxVecEntry (phiHat S) * maxEta S k) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = (Matrix.maxVecEntry (phiHat S) * Matrix.maxVecEntry (phiHat S)) * maxEta S k ^ 2 := by
            ring
        _ ≤ (Matrix.maxVecEntry (phiHat S) * 1) * maxEta S k ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hphi_max_le hphi_max.le) (sq_nonneg _)
        _ = Matrix.maxVecEntry (phiHat S) * maxEta S k ^ 2 := by ring
    have hy_sum_eq : ∫ ω, weightedRowNormSq (fun i ↦ (piHat S i)⁻¹) (S.Y k ω) ∂μ =
        ∑ j, (piHat S j)⁻¹ * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := by
      simp_rw [weightedRowNormSq_def]
      rw [integral_finsetSum _ fun j _ ↦
        ((Y_memLp S k j).integrable_norm_pow two_ne_zero).const_mul _]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    have hswap : ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i),
          2 * (phiHat S i * S.η k i - phiHat S j * S.η k j) ^ 2 *
            (M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ ≤
        ∑ j, (2 * Matrix.maxVecEntry (phiHat S) * maxEta S k ^ 2) *
          (∑ i ∈ Finset.univ.filter (· ≠ j), M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) *
          ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := by
      have h1 : ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i),
            2 * (phiHat S i * S.η k i - phiHat S j * S.η k j) ^ 2 *
              (M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ ≤
          ∑ i, ∑ j ∈ Finset.univ.filter (· ≠ i),
            (2 * Matrix.maxVecEntry (phiHat S) * maxEta S k ^ 2) *
              (M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hnn : 0 ≤ (M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) *
            ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ :=
          mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (S.pHat_pos i j).le)
            (sub_nonneg.mpr (S.pHat_le_one i j))) (integral_nonneg fun ω ↦ sq_nonneg _)
        calc 2 * (phiHat S i * S.η k i - phiHat S j * S.η k j) ^ 2 *
              (M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ
            = (2 * (phiHat S i * S.η k i - phiHat S j * S.η k j) ^ 2) *
                ((M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) *
                  ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ) := by ring
          _ ≤ (2 * (Matrix.maxVecEntry (phiHat S) * maxEta S k ^ 2)) *
                ((M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hdiff_sq i j) zero_le_two) hnn
          _ = (2 * Matrix.maxVecEntry (phiHat S) * maxEta S k ^ 2) *
                (M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := by ring
      refine h1.trans_eq ?_
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : j = i
      · simp [hij]
      · simp [hij, Ne.symm hij, mul_assoc]
    refine hswap.trans ?_
    rw [hy_sum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj_nn : 0 ≤ ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg _
    have hcol_le : ∑ i ∈ Finset.univ.filter (· ≠ j),
          M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j) ≤ (m : ℝ) * colLinkVar S j := by
      rw [colLinkVar_def, avgFin_def, ← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (S.pHat_pos i j).le)
          (sub_nonneg.mpr (S.pHat_le_one i j))
    have hsup : piHat S j * colLinkVar S j ≤
        Matrix.maxVecEntry fun r ↦ piHat S r * colLinkVar S r :=
      Matrix.le_maxVecEntry (fun r ↦ piHat S r * colLinkVar S r) j
    calc (2 * Matrix.maxVecEntry (phiHat S) * maxEta S k ^ 2) *
          (∑ i ∈ Finset.univ.filter (· ≠ j), M.B i j ^ 2 * S.pHat i j * (1 - S.pHat i j)) *
          ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ
        ≤ (2 * Matrix.maxVecEntry (phiHat S) * maxEta S k ^ 2) * ((m : ℝ) * colLinkVar S j) *
            ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcol_le (by positivity)) hj_nn
      _ = (2 * (m : ℝ) * Matrix.maxVecEntry (phiHat S) * maxEta S k ^ 2) *
            (piHat S j * colLinkVar S j) * ((piHat S j)⁻¹ * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ) := by
          field_simp [(piHat_pos S j).ne']
      _ ≤ (2 * (m : ℝ) * Matrix.maxVecEntry (phiHat S) * maxEta S k ^ 2) *
            (Matrix.maxVecEntry fun r ↦ piHat S r * colLinkVar S r) *
            ((piHat S j)⁻¹ * ∫ ω, ‖S.Y k ω j‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsup (by positivity))
            (mul_nonneg (inv_nonneg.mpr (piHat_pos S j).le) hj_nn)
      _ = _ := by ring
  rw [hlhs_eq, kappa3_def]
  linarith [hd_le, hsplit_w, hx_part, hy_part]

end LemmaB5ii

end

end Papers.arxiv_2602_00791
