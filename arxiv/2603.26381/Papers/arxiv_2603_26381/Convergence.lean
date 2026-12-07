module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Renjie Ding, Dongling Wang, and Jun Zou, "Average block nonlinear Kaczmarz methods with adaptive
momentum for nonlinear systems of equations", arXiv:2603.26381 (v1),
https://arxiv.org/abs/2603.26381. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2603_26381.OneStepEstimates

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Exponential Convergence of ABNKAm and Safeguarded Hybrid ABNKAm

This module formalizes the finite-horizon, global, and regime-wise asymptotic exponential
convergence theorems for the ideal adaptive momentum scheme (`abnkamIdealSeq`) and the
safeguarded hybrid adaptive momentum scheme (`abnkamHybridSeq`), building on the one-step descent
estimates in `OneStepEstimates.lean`.

## Main declarations

- `NonlinearKaczmarz.abnkamIdealSeq_converges_upto`,
  `NonlinearKaczmarz.abnkamIdealSeq_converges`,
  `NonlinearKaczmarz.abnkamIdealSeq_converges_upto_of_blockKer`,
  `NonlinearKaczmarz.abnkamIdealSeq_converges_of_blockKer`: finite-horizon and global exponential
  convergence of the ideal adaptive momentum scheme with rate `q < d^2 < d < 1`.
- `NonlinearKaczmarz.abnkamHybridSeq_converges_upto`,
  `NonlinearKaczmarz.abnkamHybridSeq_converges`,
  `NonlinearKaczmarz.abnkamHybridSeq_converges_upto_of_blockKer`,
  `NonlinearKaczmarz.abnkamHybridSeq_converges_of_blockKer`,
  `NonlinearKaczmarz.abnkamHybridSeq_asymptotic_rates`,
  `NonlinearKaczmarz.abnkamHybridSeq_eq_abnkSeq_of_forall_fallback`: finite-horizon, global, and
  regime-wise asymptotic convergence of the safeguarded hybrid scheme and fallback degeneration to
  the momentum-free ABNK sequence.

## Source correspondence

- `ex_article.tex` (`arXiv:2603.26381v1`):
  - `Theorem 3.9` (`ex_article.tex:641–661`, and rate comparison on lines 732–739):
    `NonlinearKaczmarz.abnkamIdealSeq_converges_upto`,
    `NonlinearKaczmarz.abnkamIdealSeq_converges`,
    `NonlinearKaczmarz.abnkamIdealSeq_converges_upto_of_blockKer`,
    `NonlinearKaczmarz.abnkamIdealSeq_converges_of_blockKer`.
  - `Theorem 3.12` (`ex_article.tex:855–889`, and fallback discussion on lines 961–964):
    `NonlinearKaczmarz.abnkamHybridSeq_converges_upto`,
    `NonlinearKaczmarz.abnkamHybridSeq_converges`,
    `NonlinearKaczmarz.abnkamHybridSeq_converges_upto_of_blockKer`,
    `NonlinearKaczmarz.abnkamHybridSeq_converges_of_blockKer`,
    `NonlinearKaczmarz.abnkamHybridSeq_asymptotic_rates`,
    `NonlinearKaczmarz.abnkamHybridSeq_eq_abnkSeq_of_forall_fallback`.

## Formalization notes

- `Theorem 3.9` (`ex_article.tex:641–661`) and `Theorem 3.12` (`ex_article.tex:855–889`) apply
  the factor `1 / (1 + η^2)` from `Lemma 3.1` together with `κ(F'_{J_k}(x_k))` under
  `ker(F'(x_*)) ⊆ ker(F'(x))`, and `ex_article.tex:723–725` writes
  `(ker F'(x_k))ᗮ ⊆ (ker F'(x_*))ᗮ` alongside coercivity of `F'(x_k)` on
  `x_k - x_* ∈ (ker F'(x_*))ᗮ`. Full-Jacobian versions assume `ker(F'(x_*)) = ker(F'(x))`
  (giving both `(ker F'(x_k))ᗮ = (ker F'(x_*))ᗮ` and `R`-scaled coercivity), while block-kernel
  versions keep `ker(F'(x_*)) ⊆ ker(F'(x))` alongside `x_k - x_* ∈ (ker F'_{J_k}(x_k))ᗮ` and
  `κ(F'_{J_k}(x_k)) ≤ K`.
- In `Theorem 3.12` (`ex_article.tex:855–889`), the threshold constants from `Parameters.lean`
  (`epsZero`, `boundC1`, `boundC4Repaired`) and shifted coefficient `hybridCoeffA1` ensure
  `q < d^2 < 1` and `b_3 + ξ < 1`, condition `(C1)` is guarded by `F(x_k) ≠ 0` and `(C3)` by
  `isMomentumActive`, and `b_1` uses `γ` (correcting the `\delta` typo on lines 658, 696, 875,
  911, and 931 of `ex_article.tex`).
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2603_26381

namespace NonlinearKaczmarz

/-! ### 1. Exponential Convergence of the Ideal Adaptive Momentum Scheme -/
section IdealConvergence

variable {n m : ℕ}

private lemma one_le_fullBlockScale {m : ℕ} {θ η : ℝ} (hm : 0 < m) (hη : 0 < η) (hθ : 0 < θ) :
    1 ≤ fullBlockScale m θ η := by
  have hm1 : 0 ≤ (m : ℝ) - 1 := by
    have hcard : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [fullBlockScale_def]
  exact one_le_mul_of_one_le_of_one_le (by linarith [mul_nonneg hm1 hθ.le]) (by nlinarith)

private lemma abnkWorstRate_chain {η R K : ℝ}
    (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R) (hstrict : 0 < η ∨ 1 < R) (hK : 1 ≤ K) :
    abnkWorstRate η R ^ 2 < abnkWorstRate η R ∧
      abnkWorstRate η R ≤ abnkContractionRate η R K ∧ abnkWorstRate η R < 1 := by
  have hd := abnkWorstRate_bounds hη₀ hη hR hstrict
  refine ⟨by nlinarith [hd.1, hd.2], ?_, hd.2⟩
  rw [abnkWorstRate_def, abnkContractionRate_def]
  have h12η : 0 ≤ 1 - 2 * η := by linarith
  have hRK : R ≤ R * K ^ 2 := le_mul_of_one_le_right (by linarith) (by nlinarith)
  linarith [div_le_div_of_nonneg_left h12η (by linarith : 0 < R) hRK]

private lemma mem_balls_of_norm_sq_le_four_mul
    {x₀ x_star y : EuclideanSpace ℝ (Fin n)} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hx₀_q : x₀ ∈ Metric.ball x_star (δ₀ / 4))
    (hsub_ball : Metric.ball x_star (δ₀ / 2) ⊆ Metric.ball x₀ δ₀)
    (hle : ‖y - x_star‖ ^ 2 ≤ 4 * ‖x₀ - x_star‖ ^ 2) :
    y ∈ Metric.ball x_star (δ₀ / 2) ∧ y ∈ Metric.ball x₀ δ₀ := by
  have hy_half : y ∈ Metric.ball x_star (δ₀ / 2) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hx₀_lt : ‖x₀ - x_star‖ < δ₀ / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hx₀_q
    have hsq_lt : ‖y - x_star‖ ^ 2 < (δ₀ / 2) ^ 2 := by nlinarith [norm_nonneg (x₀ - x_star)]
    nlinarith [norm_nonneg (y - x_star)]
  exact ⟨hy_half, hsub_ball hy_half⟩

private lemma abnkamIdealStep_two_step_le
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ x_prev x x_star : EuclideanSpace ℝ (Fin n)}
    {δ₀ η θ R γ K β_max : ℝ}
    (h : LocalTangentialCone F D x₀ δ₀ η) (hθ_le : θ ≤ 1)
    (hx : x ∈ Metric.ball x₀ δ₀) (hxs : x_star ∈ Metric.ball x₀ δ₀) (hFxs : F x_star = 0)
    (hγ_pos : 0 < γ) (hγ_le1 : γ ≤ 1) (hΔ : abnkamDelta F θ x_prev x ≠ 0)
    (hβ : 0 < abnkamBeta F θ x_prev x ∧ abnkamBeta F θ x_prev x < β_max)
    (hsin : Real.sin (vecAngle (blockGrad F (greedyBlock F θ x) x) (x - x_prev)) ^ 2 ≤ γ)
    (hratio : (1 / (R * K ^ 2)) * ‖x - x_star‖ ^ 2 ≤
      blockResidualNormSq F (greedyBlock F θ x) x /
        ‖restrictRows (jacobianMatrix F x) (greedyBlock F θ x)‖ ^ 2) :
    ‖abnkamIdealStep F θ x_prev x - x_star‖ ^ 2 ≤
      idealCoeffB1 η R γ K β_max * ‖x - x_star‖ ^ 2 +
        idealCoeffB2 β_max * ‖x_prev - x_star‖ ^ 2 := by
  set β := abnkamBeta F θ x_prev x
  have hest := abnkamIdealStep_norm_sq_sub_le_sin h hθ_le hx hxs hFxs hΔ hβ.1.le hsin hγ_le1
  have h12ηγ : 0 ≤ (1 - 2 * η * γ) / γ ^ 2 :=
    div_nonneg (by nlinarith [h.η_nonneg, h.η_lt_half]) (sq_pos_of_pos hγ_pos).le
  have hmul_desc := mul_le_mul_of_nonneg_left hratio h12ηγ
  have hc_eq : ((1 - 2 * η * γ) / γ ^ 2) * ((1 / (R * K ^ 2)) * ‖x - x_star‖ ^ 2) =
      momentumGain η R γ K * ‖x - x_star‖ ^ 2 := by rw [momentumGain_def]; ring
  have hm1 : (1 + 3 * β + 2 * β ^ 2) * ‖x - x_star‖ ^ 2 ≤
      (1 + 3 * β_max + 2 * β_max ^ 2) * ‖x - x_star‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [hβ.1, hβ.2]) (sq_nonneg _)
  have hm2 : (2 * β ^ 2 + β) * ‖x_prev - x_star‖ ^ 2 ≤
      (2 * β_max ^ 2 + β_max) * ‖x_prev - x_star‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [hβ.1, hβ.2]) (sq_nonneg _)
  dsimp only at hest; rw [idealCoeffB1_def, idealCoeffB2_def]; linarith

private abbrev IdealConvPost
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ x_star : EuclideanSpace ℝ (Fin n)) (δ₀ η θ R γ K β_max : ℝ) (N : ℕ) : Prop :=
  (∀ k ≤ N + 1, abnkamIdealSeq F θ x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
      abnkamIdealSeq F θ x₀ k ∈ Metric.ball x₀ δ₀ ∧
      abnkamIdealSeq F θ x₀ k - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
    (∀ k, 1 ≤ k → k ≤ N →
      ‖abnkamIdealSeq F θ x₀ (k + 1) - x_star‖ ^ 2 ≤
        momentumRate (idealCoeffB1 η R γ K β_max) (idealCoeffB2 β_max) ^ k *
          (1 + momentumAux (idealCoeffB1 η R γ K β_max) (idealCoeffB2 β_max)) *
          ‖x₀ - x_star‖ ^ 2) ∧
    idealCoeffB1 η R γ K β_max + idealCoeffB2 β_max ≤
      momentumRate (idealCoeffB1 η R γ K β_max) (idealCoeffB2 β_max) ∧
    momentumRate (idealCoeffB1 η R γ K β_max) (idealCoeffB2 β_max) < abnkWorstRate η R ^ 2 ∧
    abnkWorstRate η R ^ 2 < abnkWorstRate η R ∧
    abnkWorstRate η R ≤ abnkContractionRate η R K ∧ abnkWorstRate η R < 1

private theorem abnkamIdealSeq_converges_core
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ R γ K β_max : ℝ} {N : ℕ}
    (h : StandingAssumptions F D x₀ δ₀ η)
    (hθ_le : θ ≤ 1) (hR : 1 ≤ R) (hstrict : 0 < η ∨ 1 < R)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap ≤ LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (hγ_gt : epsZero η R / 2 < γ) (hγ_lt : γ < epsZero η R)
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η R γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC2 η R γ K)
    (hΔ : ∀ j, 1 ≤ j → j ≤ N →
      abnkamDelta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ≠ 0)
    (hβ : ∀ j, 1 ≤ j → j ≤ N →
      0 < abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ∧
        abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) < β_max)
    (hsin : ∀ j, 1 ≤ j → j ≤ N →
      Real.sin (vecAngle
        (blockGrad F (greedyBlock F θ (abnkamIdealSeq F θ x₀ j)) (abnkamIdealSeq F θ x₀ j))
        (abnkamIdealSeq F θ x₀ j - abnkamIdealSeq F θ x₀ (j - 1))) ^ 2 ≤ γ)
    (hdesc : ∀ j, 1 ≤ j → j ≤ N →
      abnkamIdealSeq F θ x₀ j ∈ Metric.ball x_star (δ₀ / 2) →
      abnkamIdealSeq F θ x₀ j ∈ Metric.ball x₀ δ₀ →
      abnkamIdealSeq F θ x₀ j - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ →
      F (abnkamIdealSeq F θ x₀ j) ≠ 0 →
      (1 / (R * K ^ 2)) * ‖abnkamIdealSeq F θ x₀ j - x_star‖ ^ 2 ≤
        blockResidualNormSq F (greedyBlock F θ (abnkamIdealSeq F θ x₀ j))
          (abnkamIdealSeq F θ x₀ j) /
          ‖restrictRows (jacobianMatrix F (abnkamIdealSeq F θ x₀ j))
            (greedyBlock F θ (abnkamIdealSeq F θ x₀ j))‖ ^ 2) :
    IdealConvPost F x₀ x_star δ₀ η θ R γ K β_max N := by
  set x := abnkamIdealSeq F θ x₀; set E : ℕ → ℝ := fun k ↦ ‖x k - x_star‖ ^ 2
  set d := abnkWorstRate η R; set b₁ := idealCoeffB1 η R γ K β_max; set b₂ := idealCoeffB2 β_max
  set q := momentumRate b₁ b₂; set ξ := momentumAux b₁ b₂
  have hcoeff := ideal_coeff_properties h.η_nonneg h.η_lt_half hR hstrict hγ_gt hγ_lt
    hK_ge hK_lt hβ_pos hβ_lt
  rw [← idealCoeffB1_def η R γ K β_max, ← idealCoeffB2_def β_max] at hcoeff
  obtain ⟨hx₀_q, hsub_ball, hx₀_inv, hE1_le, hx₁_inv⟩ := init_balls_and_abnkStep h θ hxs hker
  have hE1_E0 : E 1 ≤ E 0 := by
    dsimp [E, x]; rw [abnkamIdealSeq_one, abnkamIdealSeq_zero]; exact hE1_le
  have hγ_lt1 : γ < 1 := hγ_lt.trans (epsZero_lt_one h.η_nonneg h.η_lt_half hR hstrict)
  have hγ_pos : 0 < γ := by linarith [epsZero_pos h.η_nonneg h.η_lt_half hR]
  have hmain : ∀ M ≤ N,
      (∀ k ≤ M + 1, x k ∈ Metric.ball x_star (δ₀ / 2) ∧ x k ∈ Metric.ball x₀ δ₀ ∧
        x k - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ j, 1 ≤ j → j ≤ M → E (j + 1) ≤ b₁ * E j + b₂ * E (j - 1)) := by
    intro M hMN; induction M with
    | zero =>
      refine ⟨fun k hk ↦ ?_, fun j hj1 hj0 ↦ False.elim (by omega)⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · dsimp [x]; rw [abnkamIdealSeq_zero]; exact hx₀_inv
      · dsimp [x]; rw [abnkamIdealSeq_one]; exact hx₁_inv
    | succ M ih =>
      have ihM := ih (Nat.le_of_succ_le hMN); have hM1_pos : 1 ≤ M + 1 := Nat.succ_pos M
      have ih_cur := ihM.1 (M + 1) le_rfl
      have hΔM : abnkamDelta F θ (x M) (x (M + 1)) ≠ 0 := hΔ (M + 1) hM1_pos hMN
      have hFM : F (x (M + 1)) ≠ 0 := (blockResidualNormSq_pos_of_abnkamDelta_ne_zero hθ_le hΔM).1
      have hrec_step : E (M + 2) ≤ b₁ * E (M + 1) + b₂ * E M := by
        dsimp [E, x]; rw [abnkamIdealSeq_add_two]
        exact abnkamIdealStep_two_step_le h.toLocalTangentialCone hθ_le ih_cur.2.1 hxs.1 hxs.2.1
          hγ_pos hγ_lt1.le hΔM (hβ (M + 1) hM1_pos hMN) (hsin (M + 1) hM1_pos hMN)
          (hdesc (M + 1) hM1_pos hMN ih_cur.1 ih_cur.2.1 ih_cur.2.2 hFM)
      have hrec_all : ∀ j, 1 ≤ j → j ≤ M + 1 → E (j + 1) ≤ b₁ * E j + b₂ * E (j - 1) := by
        intro j hj1 hjM; rcases Nat.eq_or_lt_of_le hjM with rfl | hlt
        · exact hrec_step
        · exact ihM.2 j hj1 (Nat.lt_succ_iff.mp hlt)
      have hbound_M1 := two_step_recurrence_bound_upto hE1_E0 (fun j _ ↦ sq_nonneg _)
        hcoeff.1.le hrec_all (M + 1) le_rfl
      have hq_nn : 0 ≤ q := momentumRate_nonneg hcoeff.1.le
      have hq_lt1 : q < 1 := hcoeff.2.2.1.trans hcoeff.2.2.2.1
      have hpow_le : q ^ (M + 1) ≤ q := by
        rw [pow_succ']; exact mul_le_of_le_one_right hq_nn (pow_le_one₀ hq_nn hq_lt1.le)
      have hE_le_4 : ‖x (M + 2) - x_star‖ ^ 2 ≤ 4 * ‖x₀ - x_star‖ ^ 2 := by
        have h1ξ_nn : 0 ≤ 1 + ξ := by linarith [momentumAux_nonneg (a₁ := b₁) hcoeff.1.le]
        have h1 : q ^ (M + 1) * (1 + ξ) ≤ 4 :=
          (mul_le_mul_of_nonneg_right hpow_le h1ξ_nn).trans hcoeff.2.2.2.2.le
        simpa [E, x] using hbound_M1.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
      have hballs := mem_balls_of_norm_sq_le_four_mul h.δ₀_pos hx₀_q hsub_ball hE_le_4
      have horthM2 : x (M + 2) - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ := by
        dsimp [x]; rw [abnkamIdealSeq_add_two]
        exact abnkamIdealStep_sub_mem_orthogonal_ker θ (ihM.1 M (Nat.le_succ M)).2.2
          ih_cur.2.2 (hker _ ih_cur.1)
      refine ⟨fun k hk ↦ ?_, hrec_all⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact ⟨hballs.1, hballs.2, horthM2⟩
      · exact ihM.1 k (Nat.lt_succ_iff.mp hlt)
  have hN := hmain N le_rfl
  have hd_chain := abnkWorstRate_chain h.η_nonneg h.η_lt_half hR hstrict hK_ge
  refine ⟨hN.1, fun k _ hkN ↦ ?_, add_le_momentumRate hcoeff.1.le hcoeff.2.1, hcoeff.2.2.1,
    hd_chain.1, hd_chain.2.1, hd_chain.2.2⟩
  simpa [E, x] using two_step_recurrence_bound_upto hE1_E0 (fun j _ ↦ sq_nonneg _)
    hcoeff.1.le hN.2 k hkN

/-- Finite-horizon exponential convergence of `abnkamIdealSeq` (full-Jacobian form): under
`StandingAssumptions`, `0 < m`, `0 < η`, `0 < θ ≤ 1`, `ker F'(x_*) = ker F'(x)` on
`B_{δ₀/2}(x_*)`, and conditions `(C1)–(C3)` up to horizon `N`, iterates up to `N + 1` stay in
`B_{δ₀/2}(x_*) ⊆ B_{δ₀}(x₀)` with `x_k - x_* ∈ (ker F'(x_*))ᗮ`, and `‖x_{k+1} - x_*‖^2` decays at
rate `q < d^2 < d ≤ abnkContractionRate η R K` with `d < 1`. -/
theorem abnkamIdealSeq_converges_upto
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ γ K β_max : ℝ} {N : ℕ}
    (h : StandingAssumptions F D x₀ δ₀ η)
    (hm : 0 < m) (hη_pos : 0 < η) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap = LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (hγ_gt : epsZero η (fullBlockScale m θ η) / 2 < γ)
    (hγ_lt : γ < epsZero η (fullBlockScale m θ η))
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η (fullBlockScale m θ η) γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC2 η (fullBlockScale m θ η) γ K)
    (hΔ : ∀ j, 1 ≤ j → j ≤ N →
      abnkamDelta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ≠ 0)
    (hC1 : ∀ j, 1 ≤ j → j ≤ N →
      rectCondNumber (jacobianMatrix F (abnkamIdealSeq F θ x₀ j)) ≤ K)
    (hC2 : ∀ j, 1 ≤ j → j ≤ N →
      0 < abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ∧
        abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) < β_max)
    (hC3 : ∀ j, 1 ≤ j → j ≤ N →
      Real.sin (vecAngle
        (blockGrad F (greedyBlock F θ (abnkamIdealSeq F θ x₀ j)) (abnkamIdealSeq F θ x₀ j))
        (abnkamIdealSeq F θ x₀ j - abnkamIdealSeq F θ x₀ (j - 1))) ^ 2 ≤ γ) :
    let R := fullBlockScale m θ η; let d := abnkWorstRate η R; let b₁ := idealCoeffB1 η R γ K β_max
    let b₂ := idealCoeffB2 β_max; let q := momentumRate b₁ b₂; let ξ := momentumAux b₁ b₂
    (∀ k ≤ N + 1, abnkamIdealSeq F θ x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
        abnkamIdealSeq F θ x₀ k ∈ Metric.ball x₀ δ₀ ∧
        abnkamIdealSeq F θ x₀ k - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ k, 1 ≤ k → k ≤ N →
        ‖abnkamIdealSeq F θ x₀ (k + 1) - x_star‖ ^ 2 ≤ q ^ k * (1 + ξ) * ‖x₀ - x_star‖ ^ 2) ∧
      b₁ + b₂ ≤ q ∧ q < d ^ 2 ∧ d ^ 2 < d ∧ d ≤ abnkContractionRate η R K ∧ d < 1 := by
  refine abnkamIdealSeq_converges_core h hθ_le (one_le_fullBlockScale hm hη_pos hθ_pos)
    (Or.inl hη_pos) hxs (fun x hx ↦ (hker x hx).le) hγ_gt hγ_lt hK_ge hK_lt hβ_pos hβ_lt
    hΔ hC2 hC3 fun j hj1 hjN hj_half hj_ball hj_orth hj_F ↦ ?_
  exact blockResidual_div_opNorm_sq_ge_full h.toLocalTangentialCone hθ_pos hθ_le
    hj_ball hxs.1 hj_F hxs.2.1 hj_orth (hker _ hj_half).symm.le (hC1 j hj1 hjN)

/-- Global exponential convergence of `abnkamIdealSeq` (full-Jacobian form): when `(C1)–(C3)` and
`abnkamDelta ≠ 0` hold for every `j ≥ 1`, the sequence remains in `B_{δ₀/2}(x_*) ⊆ B_{δ₀}(x₀)` and
converges exponentially to `x_*` at rate `q < d^2 < d ≤ abnkContractionRate η R K` with `d < 1`. -/
theorem abnkamIdealSeq_converges
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ γ K β_max : ℝ}
    (h : StandingAssumptions F D x₀ δ₀ η)
    (hm : 0 < m) (hη_pos : 0 < η) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap = LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (hγ_gt : epsZero η (fullBlockScale m θ η) / 2 < γ)
    (hγ_lt : γ < epsZero η (fullBlockScale m θ η))
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η (fullBlockScale m θ η) γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC2 η (fullBlockScale m θ η) γ K)
    (hΔ : ∀ j, 1 ≤ j →
      abnkamDelta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ≠ 0)
    (hC1 : ∀ j, 1 ≤ j → rectCondNumber (jacobianMatrix F (abnkamIdealSeq F θ x₀ j)) ≤ K)
    (hC2 : ∀ j, 1 ≤ j →
      0 < abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ∧
        abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) < β_max)
    (hC3 : ∀ j, 1 ≤ j →
      Real.sin (vecAngle
        (blockGrad F (greedyBlock F θ (abnkamIdealSeq F θ x₀ j)) (abnkamIdealSeq F θ x₀ j))
        (abnkamIdealSeq F θ x₀ j - abnkamIdealSeq F θ x₀ (j - 1))) ^ 2 ≤ γ) :
    let R := fullBlockScale m θ η; let d := abnkWorstRate η R; let b₁ := idealCoeffB1 η R γ K β_max
    let b₂ := idealCoeffB2 β_max; let q := momentumRate b₁ b₂; let ξ := momentumAux b₁ b₂
    (∀ k : ℕ, abnkamIdealSeq F θ x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
        abnkamIdealSeq F θ x₀ k ∈ Metric.ball x₀ δ₀ ∧
        abnkamIdealSeq F θ x₀ k - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ k : ℕ, 1 ≤ k →
        ‖abnkamIdealSeq F θ x₀ (k + 1) - x_star‖ ^ 2 ≤ q ^ k * (1 + ξ) * ‖x₀ - x_star‖ ^ 2) ∧
      b₁ + b₂ ≤ q ∧ q < d ^ 2 ∧ d ^ 2 < d ∧ d ≤ abnkContractionRate η R K ∧ d < 1 := by
  have hu := fun N ↦ abnkamIdealSeq_converges_upto (N := N) h hm hη_pos hθ_pos hθ_le hxs hker
    hγ_gt hγ_lt hK_ge hK_lt hβ_pos hβ_lt (fun j hj _ ↦ hΔ j hj) (fun j hj _ ↦ hC1 j hj)
    (fun j hj _ ↦ hC2 j hj) (fun j hj _ ↦ hC3 j hj)
  exact ⟨fun k ↦ (hu k).1 k (Nat.le_succ k), fun k hk1 ↦ (hu k).2.1 k hk1 le_rfl, (hu 0).2.2⟩

/-- Finite-horizon exponential convergence of `abnkamIdealSeq` (block-kernel form) with block-scale
factor `R = (1 + η) ^ 2` when `x_j - x_* ∈ (ker F'_{J_j}(x_j))ᗮ` and `κ(F'_{J_j}(x_j)) ≤ K`. -/
theorem abnkamIdealSeq_converges_upto_of_blockKer
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ γ K β_max : ℝ} {N : ℕ}
    (h : StandingAssumptions F D x₀ δ₀ η) (hη_pos : 0 < η) (hθ_le : θ ≤ 1)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap ≤ LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (hγ_gt : epsZero η ((1 + η) ^ 2) / 2 < γ) (hγ_lt : γ < epsZero η ((1 + η) ^ 2))
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η ((1 + η) ^ 2) γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC2 η ((1 + η) ^ 2) γ K)
    (horth_J : ∀ j, 1 ≤ j → j ≤ N →
      abnkamIdealSeq F θ x₀ j - x_star ∈
        (LinearMap.ker (restrictRows (jacobianMatrix F (abnkamIdealSeq F θ x₀ j))
          (greedyBlock F θ (abnkamIdealSeq F θ x₀ j))).toEuclideanLin)ᗮ)
    (hΔ : ∀ j, 1 ≤ j → j ≤ N →
      abnkamDelta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ≠ 0)
    (hC1 : ∀ j, 1 ≤ j → j ≤ N →
      rectCondNumber (restrictRows (jacobianMatrix F (abnkamIdealSeq F θ x₀ j))
        (greedyBlock F θ (abnkamIdealSeq F θ x₀ j))) ≤ K)
    (hC2 : ∀ j, 1 ≤ j → j ≤ N →
      0 < abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ∧
        abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) < β_max)
    (hC3 : ∀ j, 1 ≤ j → j ≤ N →
      Real.sin (vecAngle
        (blockGrad F (greedyBlock F θ (abnkamIdealSeq F θ x₀ j)) (abnkamIdealSeq F θ x₀ j))
        (abnkamIdealSeq F θ x₀ j - abnkamIdealSeq F θ x₀ (j - 1))) ^ 2 ≤ γ) :
    let R := (1 + η) ^ 2; let d := abnkWorstRate η R; let b₁ := idealCoeffB1 η R γ K β_max
    let b₂ := idealCoeffB2 β_max; let q := momentumRate b₁ b₂; let ξ := momentumAux b₁ b₂
    (∀ k ≤ N + 1, abnkamIdealSeq F θ x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
        abnkamIdealSeq F θ x₀ k ∈ Metric.ball x₀ δ₀ ∧
        abnkamIdealSeq F θ x₀ k - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ k, 1 ≤ k → k ≤ N →
        ‖abnkamIdealSeq F θ x₀ (k + 1) - x_star‖ ^ 2 ≤ q ^ k * (1 + ξ) * ‖x₀ - x_star‖ ^ 2) ∧
      b₁ + b₂ ≤ q ∧ q < d ^ 2 ∧ d ^ 2 < d ∧ d ≤ abnkContractionRate η R K ∧ d < 1 := by
  refine abnkamIdealSeq_converges_core h hθ_le (by nlinarith) (Or.inl hη_pos) hxs hker hγ_gt hγ_lt
    hK_ge hK_lt hβ_pos hβ_lt hΔ hC2 hC3 fun j hj1 hjN _ hj_ball _ _ ↦ ?_
  exact blockResidual_div_opNorm_sq_ge_blockKer h.toLocalTangentialCone θ hj_ball hxs.1 hxs.2.1
    (horth_J j hj1 hjN) (hC1 j hj1 hjN)

/-- Global exponential convergence of `abnkamIdealSeq` (block-kernel form) with block-scale factor
`R = (1 + η) ^ 2`. -/
theorem abnkamIdealSeq_converges_of_blockKer
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ γ K β_max : ℝ}
    (h : StandingAssumptions F D x₀ δ₀ η) (hη_pos : 0 < η) (hθ_le : θ ≤ 1)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap ≤ LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (hγ_gt : epsZero η ((1 + η) ^ 2) / 2 < γ) (hγ_lt : γ < epsZero η ((1 + η) ^ 2))
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η ((1 + η) ^ 2) γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC2 η ((1 + η) ^ 2) γ K)
    (horth_J : ∀ j, 1 ≤ j →
      abnkamIdealSeq F θ x₀ j - x_star ∈
        (LinearMap.ker (restrictRows (jacobianMatrix F (abnkamIdealSeq F θ x₀ j))
          (greedyBlock F θ (abnkamIdealSeq F θ x₀ j))).toEuclideanLin)ᗮ)
    (hΔ : ∀ j, 1 ≤ j →
      abnkamDelta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ≠ 0)
    (hC1 : ∀ j, 1 ≤ j →
      rectCondNumber (restrictRows (jacobianMatrix F (abnkamIdealSeq F θ x₀ j))
        (greedyBlock F θ (abnkamIdealSeq F θ x₀ j))) ≤ K)
    (hC2 : ∀ j, 1 ≤ j →
      0 < abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ∧
        abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) < β_max)
    (hC3 : ∀ j, 1 ≤ j →
      Real.sin (vecAngle
        (blockGrad F (greedyBlock F θ (abnkamIdealSeq F θ x₀ j)) (abnkamIdealSeq F θ x₀ j))
        (abnkamIdealSeq F θ x₀ j - abnkamIdealSeq F θ x₀ (j - 1))) ^ 2 ≤ γ) :
    let R := (1 + η) ^ 2; let d := abnkWorstRate η R; let b₁ := idealCoeffB1 η R γ K β_max
    let b₂ := idealCoeffB2 β_max; let q := momentumRate b₁ b₂; let ξ := momentumAux b₁ b₂
    (∀ k : ℕ, abnkamIdealSeq F θ x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
        abnkamIdealSeq F θ x₀ k ∈ Metric.ball x₀ δ₀ ∧
        abnkamIdealSeq F θ x₀ k - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ k : ℕ, 1 ≤ k →
        ‖abnkamIdealSeq F θ x₀ (k + 1) - x_star‖ ^ 2 ≤ q ^ k * (1 + ξ) * ‖x₀ - x_star‖ ^ 2) ∧
      b₁ + b₂ ≤ q ∧ q < d ^ 2 ∧ d ^ 2 < d ∧ d ≤ abnkContractionRate η R K ∧ d < 1 := by
  have hu := fun N ↦ abnkamIdealSeq_converges_upto_of_blockKer (N := N) h hη_pos hθ_le hxs hker
    hγ_gt hγ_lt hK_ge hK_lt hβ_pos hβ_lt (fun j hj _ ↦ horth_J j hj) (fun j hj _ ↦ hΔ j hj)
    (fun j hj _ ↦ hC1 j hj) (fun j hj _ ↦ hC2 j hj) (fun j hj _ ↦ hC3 j hj)
  exact ⟨fun k ↦ (hu k).1 k (Nat.le_succ k), fun k hk1 ↦ (hu k).2.1 k hk1 le_rfl, (hu 0).2.2⟩

end IdealConvergence

/-! ### 5. Convergence and Asymptotic Rates of the Safeguarded Hybrid Scheme -/

section HybridConvergence

variable {n m : ℕ}

private lemma hybrid_coeff_bounds {η R γ K β_max : ℝ}
    (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R) (hstrict : 0 < η ∨ 1 < R)
    (hγ_gt : epsZero η R / 2 < γ) (hγ_lt : γ < epsZero η R)
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η R γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC4Repaired η R γ K) :
    0 < idealCoeffB2 β_max ∧ 0 < abnkContractionRate η R K ∧
      hybridCoeffA1 η R γ K β_max + idealCoeffB2 β_max < 1 ∧
      momentumRate (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max) < abnkWorstRate η R ^ 2 ∧
      abnkWorstRate η R ^ 2 < 1 ∧
      momentumRate (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max) ≤
        abnkContractionRate η R K +
          momentumAux (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max) ∧
      abnkContractionRate η R K +
        momentumAux (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max) < 1 ∧
      momentumRate (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max) *
        (1 + momentumAux (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max)) < 2 ∧
      0 < momentumRate (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max) ∧
      0 ≤ momentumAux (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max) := by
  have hc := hybrid_coeff_properties hη₀ hη hR hstrict hγ_gt hγ_lt hK_ge hK_lt hβ_pos hβ_lt
  rw [← idealCoeffB1_def η R γ K β_max, ← abnkContractionRate_def η R K,
    ← hybridCoeffA1_def η R γ K β_max, ← idealCoeffB2_def β_max] at hc
  exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2, momentumRate_pos hc.1.le (Or.inr hc.1),
    momentumAux_nonneg hc.1.le⟩

private lemma hybridBoundFactor_le_four_of_lt {q b₃ ξ : ℝ} {k t : ℕ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hb₃ : 0 < b₃) (hξ₀ : 0 ≤ ξ) (hr₁ : b₃ + ξ < 1) :
    hybridBoundFactor q (b₃ + ξ) ξ k t ≤ 4 := by
  rw [hybridBoundFactor_def]
  have hp1 : q ^ (k - t) ≤ 1 := pow_le_one₀ hq₀.le hq₁.le
  have hp2 : (b₃ + ξ) ^ t ≤ 1 := pow_le_one₀ (by linarith) hr₁.le
  have hprod : q ^ (k - t) * (b₃ + ξ) ^ t ≤ 1 :=
    (mul_le_mul_of_nonneg_right hp1 (pow_nonneg (by linarith) _)).trans (by simpa using hp2)
  nlinarith [mul_le_mul hprod (by linarith : 1 + ξ ≤ 4) (by linarith) zero_le_one]

private lemma hybrid_step_bounds
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))} {x₀ x_star x_prev x : EuclideanSpace ℝ (Fin n)}
    {δ₀ η θ ε R γ K β_max : ℝ} (h : StandingAssumptions F D x₀ δ₀ η) (hθ_le : θ ≤ 1)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0) (hx_ball : x ∈ Metric.ball x₀ δ₀)
    (hx_orth : x - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ)
    (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1) (hb₃_nn : 0 ≤ abnkContractionRate η R K)
    (hsin : isMomentumActive F θ ε β_max x_prev x →
      Real.sin (vecAngle (blockGrad F (greedyBlock F θ x) x) (x - x_prev)) ^ 2 ≤ γ)
    (hdesc : F x ≠ 0 → (1 / (R * K ^ 2)) * ‖x - x_star‖ ^ 2 ≤
      blockResidualNormSq F (greedyBlock F θ x) x /
        ‖restrictRows (jacobianMatrix F x) (greedyBlock F θ x)‖ ^ 2) :
    (¬ isMomentumActive F θ ε β_max x_prev x →
      ‖abnkamHybridStep F θ ε β_max x_prev x - x_star‖ ^ 2 ≤
        abnkContractionRate η R K * ‖x - x_star‖ ^ 2) ∧
      (isMomentumActive F θ ε β_max x_prev x →
        ‖abnkamHybridStep F θ ε β_max x_prev x - x_star‖ ^ 2 ≤
          hybridCoeffA1 η R γ K β_max * ‖x - x_star‖ ^ 2 +
            idealCoeffB2 β_max * ‖x_prev - x_star‖ ^ 2) := by
  refine ⟨fun hnot ↦ ?_, fun hact ↦ ?_⟩
  · rw [abnkamHybridStep_of_neg hnot]
    rcases eq_or_ne (F x) 0 with hF0 | hFne
    · have hx_eq := eq_minNorm_of_apply_eq_zero_of_mem_orthogonal_ker h.toLocalTangentialCone
        hx_ball hxs.1 hF0 hxs.2 hx_orth
      rw [abnkStep_of_eq_zero hF0, hx_eq, sub_self, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg hb₃_nn (by norm_num)
    · exact abnkStep_norm_sq_sub_le_of_ratio h.toLocalTangentialCone hx_ball hxs.1 hxs.2
        (hdesc hFne)
  · have hΔM : abnkamDelta F θ x_prev x ≠ 0 := (abnkamDelta_pos_of_isMomentumActive hact).ne'
    have hβM := (isMomentumActive_def F θ ε β_max x_prev x).mp hact
    have hFM : F x ≠ 0 := (blockResidualNormSq_pos_of_abnkamDelta_ne_zero hθ_le hΔM).1
    have hideal := abnkamIdealStep_two_step_le h.toLocalTangentialCone hθ_le hx_ball hxs.1 hxs.2
      hγ_pos hγ_lt1.le hΔM hβM.2 (hsin hact) (hdesc hFM)
    have hb1_le : idealCoeffB1 η R γ K β_max * ‖x - x_star‖ ^ 2 ≤
        hybridCoeffA1 η R γ K β_max * ‖x - x_star‖ ^ 2 := by
      rw [hybridCoeffA1_def]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    rw [abnkamHybridStep_of_pos hact]; linarith

private abbrev HybridConvPost
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ x_star : EuclideanSpace ℝ (Fin n)) (δ₀ η θ ε R γ K β_max : ℝ) (N : ℕ) : Prop :=
  (∀ k ≤ N + 1, abnkamHybridSeq F θ ε β_max x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
      abnkamHybridSeq F θ ε β_max x₀ k ∈ Metric.ball x₀ δ₀ ∧
      abnkamHybridSeq F θ ε β_max x₀ k - x_star ∈
        (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
    (∀ k, 1 ≤ k → k ≤ N →
      ‖abnkamHybridSeq F θ ε β_max x₀ (k + 1) - x_star‖ ^ 2 ≤
        hybridBoundFactor (momentumRate (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max))
          (abnkContractionRate η R K +
            momentumAux (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max))
          (momentumAux (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max)) k
          (caseTwoCount (abnkamHybridIsFallback F θ ε β_max x₀) k) * ‖x₀ - x_star‖ ^ 2) ∧
    hybridCoeffA1 η R γ K β_max + idealCoeffB2 β_max ≤
      momentumRate (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max) ∧
    momentumRate (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max) < abnkWorstRate η R ^ 2 ∧
    abnkWorstRate η R ^ 2 < abnkWorstRate η R ∧ abnkWorstRate η R < 1 ∧
    abnkContractionRate η R K +
      momentumAux (hybridCoeffA1 η R γ K β_max) (idealCoeffB2 β_max) < 1

private theorem abnkamHybridSeq_converges_core
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ ε R γ K β_max : ℝ} {N : ℕ}
    (h : StandingAssumptions F D x₀ δ₀ η)
    (hθ_le : θ ≤ 1) (hR : 1 ≤ R) (hstrict : 0 < η ∨ 1 < R)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap ≤ LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (hγ_gt : epsZero η R / 2 < γ) (hγ_lt : γ < epsZero η R)
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η R γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC4Repaired η R γ K)
    (hsin : ∀ j, 1 ≤ j → j ≤ N →
      isMomentumActive F θ ε β_max
        (abnkamHybridSeq F θ ε β_max x₀ (j - 1)) (abnkamHybridSeq F θ ε β_max x₀ j) →
      Real.sin (vecAngle
        (blockGrad F (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))
          (abnkamHybridSeq F θ ε β_max x₀ j))
        (abnkamHybridSeq F θ ε β_max x₀ j - abnkamHybridSeq F θ ε β_max x₀ (j - 1))) ^ 2 ≤ γ)
    (hdesc : ∀ j, 1 ≤ j → j ≤ N →
      abnkamHybridSeq F θ ε β_max x₀ j ∈ Metric.ball x_star (δ₀ / 2) →
      abnkamHybridSeq F θ ε β_max x₀ j ∈ Metric.ball x₀ δ₀ →
      abnkamHybridSeq F θ ε β_max x₀ j - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ →
      F (abnkamHybridSeq F θ ε β_max x₀ j) ≠ 0 →
      (1 / (R * K ^ 2)) * ‖abnkamHybridSeq F θ ε β_max x₀ j - x_star‖ ^ 2 ≤
        blockResidualNormSq F (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))
          (abnkamHybridSeq F θ ε β_max x₀ j) /
          ‖restrictRows (jacobianMatrix F (abnkamHybridSeq F θ ε β_max x₀ j))
            (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))‖ ^ 2) :
    HybridConvPost F x₀ x_star δ₀ η θ ε R γ K β_max N := by
  set x := abnkamHybridSeq F θ ε β_max x₀; set isFB := abnkamHybridIsFallback F θ ε β_max x₀
  set E : ℕ → ℝ := fun k ↦ ‖x k - x_star‖ ^ 2
  set a₁ := hybridCoeffA1 η R γ K β_max; set b₂ := idealCoeffB2 β_max
  set b₃ := abnkContractionRate η R K; set q := momentumRate a₁ b₂; set ξ := momentumAux a₁ b₂
  have hcoeff := hybrid_coeff_bounds h.η_nonneg h.η_lt_half hR hstrict hγ_gt hγ_lt
    hK_ge hK_lt hβ_pos hβ_lt
  obtain ⟨hx₀_q, hsub_ball, hx₀_inv, hE1_le, hx₁_inv⟩ := init_balls_and_abnkStep h θ hxs hker
  have hE1_E0 : E 1 ≤ E 0 := by
    dsimp [E, x]; rw [abnkamHybridSeq_one, abnkamHybridSeq_zero]; exact hE1_le
  have hγ_lt1 : γ < 1 := hγ_lt.trans (epsZero_lt_one h.η_nonneg h.η_lt_half hR hstrict)
  have hγ_pos : 0 < γ := by linarith [epsZero_pos h.η_nonneg h.η_lt_half hR]
  have hmain : ∀ M ≤ N,
      (∀ k ≤ M + 1, x k ∈ Metric.ball x_star (δ₀ / 2) ∧ x k ∈ Metric.ball x₀ δ₀ ∧
        x k - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ j, 1 ≤ j → j ≤ M →
        (isFB j → E (j + 1) ≤ b₃ * E j) ∧ (¬ isFB j → E (j + 1) ≤ a₁ * E j + b₂ * E (j - 1))) := by
    intro M hMN; induction M with
    | zero =>
      refine ⟨fun k hk ↦ ?_, fun j hj1 hj0 ↦ False.elim (by omega)⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · dsimp [x]; rw [abnkamHybridSeq_zero]; exact hx₀_inv
      · dsimp [x]; rw [abnkamHybridSeq_one]; exact hx₁_inv
    | succ M ih =>
      have ihM := ih (Nat.le_of_succ_le hMN); have hM1_pos : 1 ≤ M + 1 := Nat.succ_pos M
      have ih_cur := ihM.1 (M + 1) le_rfl
      have hsb := hybrid_step_bounds h hθ_le ⟨hxs.1, hxs.2.1⟩ ih_cur.2.1 ih_cur.2.2
        hγ_pos hγ_lt1 hcoeff.2.1.le (hsin (M + 1) hM1_pos hMN)
        (hdesc (M + 1) hM1_pos hMN ih_cur.1 ih_cur.2.1 ih_cur.2.2)
      have hrec_all : ∀ j, 1 ≤ j → j ≤ M + 1 →
          (isFB j → E (j + 1) ≤ b₃ * E j) ∧
          (¬ isFB j → E (j + 1) ≤ a₁ * E j + b₂ * E (j - 1)) := by
        intro j hj1 hjM; rcases Nat.eq_or_lt_of_le hjM with rfl | hlt
        · refine ⟨fun hfb ↦ ?_, fun hnotfb ↦ ?_⟩
          · dsimp [E, x]; rw [abnkamHybridSeq_add_two]
            exact hsb.1 (by simpa [isFB, x, abnkamHybridIsFallback_def] using hfb)
          · have hact : isMomentumActive F θ ε β_max (x M) (x (M + 1)) := by
              rw [show isFB (M + 1) ↔ ¬ isMomentumActive F θ ε β_max (x M) (x (M + 1)) from
                abnkamHybridIsFallback_def F θ ε β_max x₀ (M + 1)] at hnotfb
              exact not_not.mp hnotfb
            dsimp [E, x]; rw [abnkamHybridSeq_add_two]; exact hsb.2 hact
        · exact ihM.2 j hj1 (Nat.lt_succ_iff.mp hlt)
      have hbound_M1 := hybrid_recurrence_bound_upto isFB hE1_E0 (fun j _ ↦ sq_nonneg _)
        hcoeff.1.le hcoeff.2.1.le hrec_all (M + 1) le_rfl
      have hfac_le_4 := hybridBoundFactor_le_four_of_lt (k := M + 1)
        (t := caseTwoCount isFB (M + 1)) hcoeff.2.2.2.2.2.2.2.2.1
        (hcoeff.2.2.2.1.trans hcoeff.2.2.2.2.1) hcoeff.2.1
        hcoeff.2.2.2.2.2.2.2.2.2 hcoeff.2.2.2.2.2.2.1
      have hE_le_4 : ‖x (M + 2) - x_star‖ ^ 2 ≤ 4 * ‖x₀ - x_star‖ ^ 2 := by
        simpa [E, x] using hbound_M1.trans (mul_le_mul_of_nonneg_right hfac_le_4 (sq_nonneg _))
      have hballs := mem_balls_of_norm_sq_le_four_mul h.δ₀_pos hx₀_q hsub_ball hE_le_4
      have horthM2 : x (M + 2) - x_star ∈ (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ := by
        dsimp [x]; rw [abnkamHybridSeq_add_two]
        exact abnkamHybridStep_sub_mem_orthogonal_ker θ ε β_max (ihM.1 M (Nat.le_succ M)).2.2
          ih_cur.2.2 (hker _ ih_cur.1)
      refine ⟨fun k hk ↦ ?_, hrec_all⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact ⟨hballs.1, hballs.2, horthM2⟩
      · exact ihM.1 k (Nat.lt_succ_iff.mp hlt)
  have hN := hmain N le_rfl
  have hd_chain := abnkWorstRate_chain h.η_nonneg h.η_lt_half hR hstrict hK_ge
  refine ⟨hN.1, fun k _ hkN ↦ ?_, add_le_momentumRate hcoeff.1.le hcoeff.2.2.1, hcoeff.2.2.2.1,
    hd_chain.1, hd_chain.2.2, hcoeff.2.2.2.2.2.2.1⟩
  simpa [E, x, isFB] using hybrid_recurrence_bound_upto isFB hE1_E0 (fun j _ ↦ sq_nonneg _)
    hcoeff.1.le hcoeff.2.1.le hN.2 k hkN

/-- Finite-horizon exponential convergence of `abnkamHybridSeq` (full-Jacobian form) under guarded
conditioning (`F (x_j) ≠ 0 → κ(F'(x_j)) ≤ K`) and guarded angle (`isMomentumActive → sin² θ_j ≤ γ`)
assumptions up to horizon `N`. -/
theorem abnkamHybridSeq_converges_upto
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ ε γ K β_max : ℝ} {N : ℕ}
    (h : StandingAssumptions F D x₀ δ₀ η)
    (hm : 0 < m) (hη_pos : 0 < η) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap = LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (hγ_gt : epsZero η (fullBlockScale m θ η) / 2 < γ)
    (hγ_lt : γ < epsZero η (fullBlockScale m θ η))
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η (fullBlockScale m θ η) γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC4Repaired η (fullBlockScale m θ η) γ K)
    (hC1 : ∀ j, 1 ≤ j → j ≤ N → F (abnkamHybridSeq F θ ε β_max x₀ j) ≠ 0 →
      rectCondNumber (jacobianMatrix F (abnkamHybridSeq F θ ε β_max x₀ j)) ≤ K)
    (hC3 : ∀ j, 1 ≤ j → j ≤ N →
      isMomentumActive F θ ε β_max
        (abnkamHybridSeq F θ ε β_max x₀ (j - 1)) (abnkamHybridSeq F θ ε β_max x₀ j) →
      Real.sin (vecAngle
        (blockGrad F (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))
          (abnkamHybridSeq F θ ε β_max x₀ j))
        (abnkamHybridSeq F θ ε β_max x₀ j - abnkamHybridSeq F θ ε β_max x₀ (j - 1))) ^ 2 ≤ γ) :
    let R := fullBlockScale m θ η; let d := abnkWorstRate η R; let a₁ := hybridCoeffA1 η R γ K β_max
    let b₂ := idealCoeffB2 β_max; let b₃ := abnkContractionRate η R K
    let q := momentumRate a₁ b₂; let ξ := momentumAux a₁ b₂
    (∀ k ≤ N + 1, abnkamHybridSeq F θ ε β_max x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
        abnkamHybridSeq F θ ε β_max x₀ k ∈ Metric.ball x₀ δ₀ ∧
        abnkamHybridSeq F θ ε β_max x₀ k - x_star ∈
          (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ k, 1 ≤ k → k ≤ N →
        ‖abnkamHybridSeq F θ ε β_max x₀ (k + 1) - x_star‖ ^ 2 ≤
          hybridBoundFactor q (b₃ + ξ) ξ k
            (caseTwoCount (abnkamHybridIsFallback F θ ε β_max x₀) k) * ‖x₀ - x_star‖ ^ 2) ∧
      a₁ + b₂ ≤ q ∧ q < d ^ 2 ∧ d ^ 2 < d ∧ d < 1 ∧ b₃ + ξ < 1 := by
  refine abnkamHybridSeq_converges_core h hθ_le (one_le_fullBlockScale hm hη_pos hθ_pos)
    (Or.inl hη_pos) hxs (fun x hx ↦ (hker x hx).le) hγ_gt hγ_lt hK_ge hK_lt hβ_pos hβ_lt hC3
    fun j hj1 hjN hj_half hj_ball hj_orth hj_F ↦ ?_
  exact blockResidual_div_opNorm_sq_ge_full h.toLocalTangentialCone hθ_pos hθ_le
    hj_ball hxs.1 hj_F hxs.2.1 hj_orth (hker _ hj_half).symm.le (hC1 j hj1 hjN hj_F)

/-- Global exponential convergence of `abnkamHybridSeq` (full-Jacobian form) with both `q < d^2 < 1`
and `b₃ + ξ < 1`. -/
theorem abnkamHybridSeq_converges
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ ε γ K β_max : ℝ}
    (h : StandingAssumptions F D x₀ δ₀ η)
    (hm : 0 < m) (hη_pos : 0 < η) (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap = LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (hγ_gt : epsZero η (fullBlockScale m θ η) / 2 < γ)
    (hγ_lt : γ < epsZero η (fullBlockScale m θ η))
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η (fullBlockScale m θ η) γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC4Repaired η (fullBlockScale m θ η) γ K)
    (hC1 : ∀ j, 1 ≤ j → F (abnkamHybridSeq F θ ε β_max x₀ j) ≠ 0 →
      rectCondNumber (jacobianMatrix F (abnkamHybridSeq F θ ε β_max x₀ j)) ≤ K)
    (hC3 : ∀ j, 1 ≤ j →
      isMomentumActive F θ ε β_max
        (abnkamHybridSeq F θ ε β_max x₀ (j - 1)) (abnkamHybridSeq F θ ε β_max x₀ j) →
      Real.sin (vecAngle
        (blockGrad F (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))
          (abnkamHybridSeq F θ ε β_max x₀ j))
        (abnkamHybridSeq F θ ε β_max x₀ j - abnkamHybridSeq F θ ε β_max x₀ (j - 1))) ^ 2 ≤ γ) :
    let R := fullBlockScale m θ η; let d := abnkWorstRate η R; let a₁ := hybridCoeffA1 η R γ K β_max
    let b₂ := idealCoeffB2 β_max; let b₃ := abnkContractionRate η R K
    let q := momentumRate a₁ b₂; let ξ := momentumAux a₁ b₂
    (∀ k : ℕ, abnkamHybridSeq F θ ε β_max x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
        abnkamHybridSeq F θ ε β_max x₀ k ∈ Metric.ball x₀ δ₀ ∧
        abnkamHybridSeq F θ ε β_max x₀ k - x_star ∈
          (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ k : ℕ, 1 ≤ k →
        ‖abnkamHybridSeq F θ ε β_max x₀ (k + 1) - x_star‖ ^ 2 ≤
          hybridBoundFactor q (b₃ + ξ) ξ k
            (caseTwoCount (abnkamHybridIsFallback F θ ε β_max x₀) k) * ‖x₀ - x_star‖ ^ 2) ∧
      a₁ + b₂ ≤ q ∧ q < d ^ 2 ∧ d ^ 2 < d ∧ d < 1 ∧ b₃ + ξ < 1 := by
  have hu := fun N ↦ abnkamHybridSeq_converges_upto (N := N) h hm hη_pos hθ_pos hθ_le hxs hker
    hγ_gt hγ_lt hK_ge hK_lt hβ_pos hβ_lt (fun j hj _ ↦ hC1 j hj) (fun j hj _ ↦ hC3 j hj)
  exact ⟨fun k ↦ (hu k).1 k (Nat.le_succ k), fun k hk1 ↦ (hu k).2.1 k hk1 le_rfl, (hu 0).2.2⟩

/-- Finite-horizon exponential convergence of `abnkamHybridSeq` (block-kernel form) with
block-scale factor `R = (1 + η) ^ 2`. -/
theorem abnkamHybridSeq_converges_upto_of_blockKer
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ ε γ K β_max : ℝ} {N : ℕ}
    (h : StandingAssumptions F D x₀ δ₀ η) (hη_pos : 0 < η) (hθ_le : θ ≤ 1)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap ≤ LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (hγ_gt : epsZero η ((1 + η) ^ 2) / 2 < γ) (hγ_lt : γ < epsZero η ((1 + η) ^ 2))
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η ((1 + η) ^ 2) γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC4Repaired η ((1 + η) ^ 2) γ K)
    (horth_J : ∀ j, 1 ≤ j → j ≤ N →
      abnkamHybridSeq F θ ε β_max x₀ j - x_star ∈
        (LinearMap.ker (restrictRows (jacobianMatrix F (abnkamHybridSeq F θ ε β_max x₀ j))
          (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))).toEuclideanLin)ᗮ)
    (hC1 : ∀ j, 1 ≤ j → j ≤ N → F (abnkamHybridSeq F θ ε β_max x₀ j) ≠ 0 →
      rectCondNumber (restrictRows (jacobianMatrix F (abnkamHybridSeq F θ ε β_max x₀ j))
        (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))) ≤ K)
    (hC3 : ∀ j, 1 ≤ j → j ≤ N →
      isMomentumActive F θ ε β_max
        (abnkamHybridSeq F θ ε β_max x₀ (j - 1)) (abnkamHybridSeq F θ ε β_max x₀ j) →
      Real.sin (vecAngle
        (blockGrad F (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))
          (abnkamHybridSeq F θ ε β_max x₀ j))
        (abnkamHybridSeq F θ ε β_max x₀ j - abnkamHybridSeq F θ ε β_max x₀ (j - 1))) ^ 2 ≤ γ) :
    let R := (1 + η) ^ 2; let d := abnkWorstRate η R
    let a₁ := hybridCoeffA1 η R γ K β_max; let b₂ := idealCoeffB2 β_max
    let b₃ := abnkContractionRate η R K; let q := momentumRate a₁ b₂
    let ξ := momentumAux a₁ b₂
    (∀ k ≤ N + 1, abnkamHybridSeq F θ ε β_max x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
        abnkamHybridSeq F θ ε β_max x₀ k ∈ Metric.ball x₀ δ₀ ∧
        abnkamHybridSeq F θ ε β_max x₀ k - x_star ∈
          (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ k, 1 ≤ k → k ≤ N →
        ‖abnkamHybridSeq F θ ε β_max x₀ (k + 1) - x_star‖ ^ 2 ≤
          hybridBoundFactor q (b₃ + ξ) ξ k
            (caseTwoCount (abnkamHybridIsFallback F θ ε β_max x₀) k) * ‖x₀ - x_star‖ ^ 2) ∧
      a₁ + b₂ ≤ q ∧ q < d ^ 2 ∧ d ^ 2 < d ∧ d < 1 ∧ b₃ + ξ < 1 := by
  refine abnkamHybridSeq_converges_core h hθ_le (by nlinarith) (Or.inl hη_pos) hxs hker
    hγ_gt hγ_lt hK_ge hK_lt hβ_pos hβ_lt hC3 fun j hj1 hjN _ hj_ball _ hj_F ↦ ?_
  exact blockResidual_div_opNorm_sq_ge_blockKer h.toLocalTangentialCone θ hj_ball hxs.1 hxs.2.1
    (horth_J j hj1 hjN) (hC1 j hj1 hjN hj_F)

/-- Global exponential convergence of `abnkamHybridSeq` (block-kernel form) with block-scale factor
`R = (1 + η) ^ 2`. -/
theorem abnkamHybridSeq_converges_of_blockKer
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {D : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ x_star : EuclideanSpace ℝ (Fin n)} {δ₀ η θ ε γ K β_max : ℝ}
    (h : StandingAssumptions F D x₀ δ₀ η) (hη_pos : 0 < η) (hθ_le : θ ≤ 1)
    (hxs : x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖)
    (hker : ∀ x ∈ Metric.ball x_star (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F x_star).toLinearMap ≤ LinearMap.ker (fderiv ℝ F x).toLinearMap)
    (hγ_gt : epsZero η ((1 + η) ^ 2) / 2 < γ) (hγ_lt : γ < epsZero η ((1 + η) ^ 2))
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η ((1 + η) ^ 2) γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC4Repaired η ((1 + η) ^ 2) γ K)
    (horth_J : ∀ j, 1 ≤ j →
      abnkamHybridSeq F θ ε β_max x₀ j - x_star ∈
        (LinearMap.ker (restrictRows (jacobianMatrix F (abnkamHybridSeq F θ ε β_max x₀ j))
          (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))).toEuclideanLin)ᗮ)
    (hC1 : ∀ j, 1 ≤ j → F (abnkamHybridSeq F θ ε β_max x₀ j) ≠ 0 →
      rectCondNumber (restrictRows (jacobianMatrix F (abnkamHybridSeq F θ ε β_max x₀ j))
        (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))) ≤ K)
    (hC3 : ∀ j, 1 ≤ j →
      isMomentumActive F θ ε β_max
        (abnkamHybridSeq F θ ε β_max x₀ (j - 1)) (abnkamHybridSeq F θ ε β_max x₀ j) →
      Real.sin (vecAngle
        (blockGrad F (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))
          (abnkamHybridSeq F θ ε β_max x₀ j))
        (abnkamHybridSeq F θ ε β_max x₀ j - abnkamHybridSeq F θ ε β_max x₀ (j - 1))) ^ 2 ≤ γ) :
    let R := (1 + η) ^ 2; let d := abnkWorstRate η R
    let a₁ := hybridCoeffA1 η R γ K β_max; let b₂ := idealCoeffB2 β_max
    let b₃ := abnkContractionRate η R K; let q := momentumRate a₁ b₂
    let ξ := momentumAux a₁ b₂
    (∀ k : ℕ, abnkamHybridSeq F θ ε β_max x₀ k ∈ Metric.ball x_star (δ₀ / 2) ∧
        abnkamHybridSeq F θ ε β_max x₀ k ∈ Metric.ball x₀ δ₀ ∧
        abnkamHybridSeq F θ ε β_max x₀ k - x_star ∈
          (LinearMap.ker (fderiv ℝ F x_star).toLinearMap)ᗮ) ∧
      (∀ k : ℕ, 1 ≤ k →
        ‖abnkamHybridSeq F θ ε β_max x₀ (k + 1) - x_star‖ ^ 2 ≤
          hybridBoundFactor q (b₃ + ξ) ξ k
            (caseTwoCount (abnkamHybridIsFallback F θ ε β_max x₀) k) * ‖x₀ - x_star‖ ^ 2) ∧
      a₁ + b₂ ≤ q ∧ q < d ^ 2 ∧ d ^ 2 < d ∧ d < 1 ∧ b₃ + ξ < 1 := by
  have hu := fun N ↦ abnkamHybridSeq_converges_upto_of_blockKer (N := N) h hη_pos hθ_le hxs hker
    hγ_gt hγ_lt hK_ge hK_lt hβ_pos hβ_lt (fun j hj _ ↦ horth_J j hj)
    (fun j hj _ ↦ hC1 j hj) (fun j hj _ ↦ hC3 j hj)
  exact ⟨fun k ↦ (hu k).1 k (Nat.le_succ k), fun k hk1 ↦ (hu k).2.1 k hk1 le_rfl, (hu 0).2.2⟩

/-- Regime-wise per-step geometric bounds and eventual upper bounds on the hybrid convergence
factor `Q(k, t_k) = hybridBoundFactor q (b₃ + ξ) ξ k (t_k)` across the vanishing-fallback
regime (`t_k / k → 0`), the minority-fallback regime (`2 * t_k ≤ k`), and `t_k ≤ k`. -/
theorem abnkamHybridSeq_asymptotic_rates
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (θ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {η R γ K β_max : ℝ}
    (hη₀ : 0 ≤ η) (hη : η < 1 / 2) (hR : 1 ≤ R) (hstrict : 0 < η ∨ 1 < R)
    (hγ_gt : epsZero η R / 2 < γ) (hγ_lt : γ < epsZero η R)
    (hK_ge : 1 ≤ K) (hK_lt : K < boundC1 η R γ)
    (hβ_pos : 0 < β_max) (hβ_lt : β_max < boundC4Repaired η R γ K) :
    let d := abnkWorstRate η R; let a₁ := hybridCoeffA1 η R γ K β_max
    let b₂ := idealCoeffB2 β_max; let b₃ := abnkContractionRate η R K
    let q := momentumRate a₁ b₂; let ξ := momentumAux a₁ b₂
    let t := caseTwoCount (abnkamHybridIsFallback F θ ε β_max x₀)
    let Q := fun k ↦ hybridBoundFactor q (b₃ + ξ) ξ k (t k)
    (Filter.Tendsto (fun k : ℕ ↦ (t k : ℝ) / k) Filter.atTop (nhds 0) →
        Filter.Tendsto (fun k : ℕ ↦ (Q k) ^ ((k : ℝ)⁻¹)) Filter.atTop (nhds q) ∧
          (∀ᶠ k in Filter.atTop, (Q k) ^ ((k : ℝ)⁻¹) < d ^ 2)) ∧
      (∀ᶠ k in Filter.atTop, Q k ≤ q) ∧ Real.sqrt (q * (b₃ + ξ)) < d ∧
      (∀ k : ℕ, 2 * t k ≤ k → Q k ≤ (Real.sqrt (q * (b₃ + ξ))) ^ k * (1 + ξ)) ∧
      (∀ᶠ k in Filter.atTop, Q k ≤ Real.sqrt (q * (b₃ + ξ))) ∧ b₃ + ξ < 1 ∧
      (∀ k : ℕ, Q k ≤ (b₃ + ξ) ^ k * (1 + ξ)) ∧
      (∀ᶠ k in Filter.atTop, Q k ≤ b₃ + ξ) ∧ Filter.Tendsto Q Filter.atTop (nhds 0) := by
  have hc := hybrid_coeff_bounds hη₀ hη hR hstrict hγ_gt hγ_lt hK_ge hK_lt hβ_pos hβ_lt
  have hd := abnkWorstRate_bounds hη₀ hη hR hstrict
  set a₁ := hybridCoeffA1 η R γ K β_max; set b₂ := idealCoeffB2 β_max
  set b₃ := abnkContractionRate η R K; set q := momentumRate a₁ b₂; set ξ := momentumAux a₁ b₂
  set t := caseTwoCount (abnkamHybridIsFallback F θ ε β_max x₀)
  have hq₀ := hc.2.2.2.2.2.2.2.2.1; have hξ₀ := hc.2.2.2.2.2.2.2.2.2
  have hr₀ : 0 < b₃ + ξ := by linarith [hc.2.1, hξ₀]
  have hq₁ : q < 1 := hc.2.2.2.1.trans hc.2.2.2.2.1
  have hr₁ : b₃ + ξ < 1 := hc.2.2.2.2.2.2.1
  have ht := caseTwoCount_le (abnkamHybridIsFallback F θ ε β_max x₀)
  have hsp : 0 < Real.sqrt (q * (b₃ + ξ)) := Real.sqrt_pos.mpr (mul_pos hq₀ hr₀)
  refine ⟨fun hlim ↦ ?_, eventually_hybridBoundFactor_le hq₀.le hq₁ hr₀.le hr₁ hξ₀ ht hq₀,
    sqrt_mul_lt_of_lt_sq hq₀.le hc.2.2.2.1 hd.1 hr₀.le hr₁, fun k h2t ↦ ?_,
    eventually_hybridBoundFactor_le hq₀.le hq₁ hr₀.le hr₁ hξ₀ ht hsp, hr₁, fun k ↦ ?_,
    eventually_hybridBoundFactor_le hq₀.le hq₁ hr₀.le hr₁ hξ₀ ht hr₀,
    hybridBoundFactor_tendsto_zero hq₀.le hq₁ hr₀.le hr₁ hξ₀ ht⟩
  · have htend := tendsto_hybridBoundFactor_rpow_inv hq₀ hr₀ hξ₀ ht hlim
    exact ⟨htend, htend.eventually (Iio_mem_nhds hc.2.2.2.1)⟩
  · dsimp only; rw [hybridBoundFactor_def]
    exact mul_le_mul_of_nonneg_right
      (pow_sub_mul_pow_le_sqrt_pow hq₀.le hc.2.2.2.2.2.1 h2t) (by linarith)
  · dsimp only; rw [hybridBoundFactor_def]
    exact mul_le_mul_of_nonneg_right
      (pow_sub_mul_pow_le_right_pow hq₀.le hc.2.2.2.2.2.1 (ht k)) (by linarith)

/-- When every step `k ≥ 1` of `abnkamHybridSeq` takes the fallback branch, the safeguarded hybrid
sequence coincides identically with the momentum-free sequence `abnkSeq`. -/
theorem abnkamHybridSeq_eq_abnkSeq_of_forall_fallback
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {θ ε β_max : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hfb : ∀ k, 1 ≤ k → abnkamHybridIsFallback F θ ε β_max x₀ k) :
    ∀ k : ℕ, abnkamHybridSeq F θ ε β_max x₀ k = abnkSeq F θ x₀ k := by
  intro k; induction k with
  | zero => rw [abnkamHybridSeq_zero, abnkSeq_zero]
  | succ k ih =>
    cases k with
    | zero => rw [abnkamHybridSeq_one, abnkSeq_succ, abnkSeq_zero]
    | succ k =>
      have hnot : ¬ isMomentumActive F θ ε β_max
          (abnkamHybridSeq F θ ε β_max x₀ k) (abnkamHybridSeq F θ ε β_max x₀ (k + 1)) := by
        simpa [abnkamHybridIsFallback_def] using hfb (k + 1) (Nat.succ_pos k)
      rw [show k + 1 + 1 = k + 2 from rfl, abnkamHybridSeq_add_two,
        abnkamHybridStep_of_neg hnot, ih]
      exact (abnkSeq_succ F θ x₀ (k + 1)).symm

end HybridConvergence

/-! ### 6. Non-Vacuity Witnesses on Euclidean Carriers -/

section NonVacuity

private lemma rectCondNumber_le_of_bounds {n m : ℕ} [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A ≠ 0) {c_min c_max : ℝ} (hcmin : 0 < c_min)
    (hlow : ∀ v : EuclideanSpace ℝ (Fin n), c_min * ‖v‖ ≤ ‖A.toEuclideanLin v‖)
    (hupp : ∀ v : EuclideanSpace ℝ (Fin n), ‖A.toEuclideanLin v‖ ≤ c_max * ‖v‖) :
    rectCondNumber A ≤ c_max / c_min := by
  have hcmax : 0 ≤ c_max := by
    have hlo := hlow (EuclideanSpace.single 0 1)
    have hup := hupp (EuclideanSpace.single 0 1)
    have hpos :
        0 < ‖(EuclideanSpace.single (0 : Fin n) (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ := by
      simp
    nlinarith
  have hnorm_le : ‖A‖ ≤ c_max := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hcmax fun v ↦ by simpa using hupp v
  have hrank : 0 < A.rank := by
    by_contra hle
    have hr0 : A.rank = 0 := Nat.eq_zero_of_not_pos hle
    have hlin0 : A.toEuclideanLin = 0 := by
      rw [Matrix.rank_eq_finrank_range_toEuclideanLin] at hr0
      exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr0)
    apply hA
    ext i j
    have hv := congr_arg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i)
      (congr_fun (congr_arg DFunLike.coe hlin0) (EuclideanSpace.single j 1))
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hv
  have hsmin : c_min ≤ A.minPosSingularValue := by
    rw [Matrix.minPosSingularValue_def]
    have hlt : A.rank - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [finrank_euclideanSpace_fin]
      have hle := Matrix.rank_le_width A
      omega
    let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨A.rank - 1, hlt⟩
    let v := A.toEuclideanLin.rightSingularBasis idx
    have hv_norm : ‖v‖ = 1 := A.toEuclideanLin.rightSingularBasis.orthonormal.1 idx
    have hv_app : ‖A.toEuclideanLin v‖ = A.toEuclideanLin.singularValues (A.rank - 1) :=
      A.toEuclideanLin.norm_apply_rightSingularBasis idx
    have hlo := hlow v
    rw [hv_norm, mul_one, hv_app] at hlo
    exact hlo
  rw [rectCondNumber_def]
  exact div_le_div₀ (by linarith) hnorm_le hcmin hsmin

/-- Joint non-vacuity witness on `ℝ²` (`F(x) = x`, `x₀ = (1, 1 / 2)`) demonstrating that all
hypotheses of both `abnkSeq_converges` (`Lemma 3.11`) and `abnkamHybridSeq_converges`
(`Theorem 3.12`) hold simultaneously for all `k : ℕ`. -/
theorem nonvacuity_abnkSeq_and_abnkamHybridSeq_converges :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ z
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 7
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
    let x_star : EuclideanSpace ℝ (Fin 2) := 0
    let δ₀ : ℝ := 5
    let η : ℝ := 1 / 10
    let θ : ℝ := 1
    let ε : ℝ := 1 / 100
    let R := fullBlockScale 2 θ η
    let γ : ℝ := 3 / 5
    let K : ℝ := 1
    let β_max := boundC4Repaired η R γ K / 2
    StandingAssumptions F D x₀ δ₀ η ∧
      (x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
        ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖) ∧
      (∀ x ∈ Metric.ball x_star (δ₀ / 2),
        LinearMap.ker (fderiv ℝ F x_star).toLinearMap =
          LinearMap.ker (fderiv ℝ F x).toLinearMap) ∧
      epsZero η R / 2 < γ ∧ γ < epsZero η R ∧
      1 ≤ K ∧ K < boundC1 η R γ ∧
      0 < β_max ∧ β_max < boundC4Repaired η R γ K ∧
      (∀ j, 1 ≤ j → F (abnkamHybridSeq F θ ε β_max x₀ j) ≠ 0 →
        rectCondNumber (jacobianMatrix F (abnkamHybridSeq F θ ε β_max x₀ j)) ≤ K) ∧
      (∀ j, 1 ≤ j →
        isMomentumActive F θ ε β_max
          (abnkamHybridSeq F θ ε β_max x₀ (j - 1)) (abnkamHybridSeq F θ ε β_max x₀ j) →
        Real.sin (vecAngle
          (blockGrad F (greedyBlock F θ (abnkamHybridSeq F θ ε β_max x₀ j))
            (abnkamHybridSeq F θ ε β_max x₀ j))
          (abnkamHybridSeq F θ ε β_max x₀ j -
            abnkamHybridSeq F θ ε β_max x₀ (j - 1))) ^ 2 ≤ γ) := by
  dsimp only
  set F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ z
  set D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 7
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 2]
  set δ₀ : ℝ := 5; set η : ℝ := 1 / 10; set θ : ℝ := 1; set ε : ℝ := 1 / 100
  set R := fullBlockScale 2 θ η; set γ : ℝ := 3 / 5; set K : ℝ := 1
  have hfderiv : ∀ z : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ F z = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun z ↦ (hasFDerivAt_id z).fderiv
  have hx₀_sq : ‖x₀‖ ^ 2 = 5 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [x₀, Fin.sum_univ_two]; norm_num
  have hx₀_lt : ‖x₀‖ < 5 / 4 := by nlinarith [norm_nonneg x₀]
  have h_sa : StandingAssumptions F D x₀ δ₀ η :=
    { isClosed_D := Metric.isClosed_closedBall, isBounded_D := Metric.isBounded_closedBall
      x₀_mem_D := by rw [Metric.mem_closedBall, dist_zero_right]; linarith
      differentiableOn_D := differentiable_id.differentiableOn, δ₀_pos := by norm_num [δ₀]
      ball_subset_D := fun z hz ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hz; rw [Metric.mem_closedBall, dist_zero_right]
        have : ‖z‖ ≤ ‖z - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (z - x₀) x₀
        linarith
      η_nonneg := by norm_num [η], η_lt_half := by norm_num [η]
      tangentialCone := fun i ↦ ⟨0, le_rfl, by norm_num [η], fun u _ y _ ↦ by
        rw [hfderiv u]; simp [F]⟩
      exists_zero := ⟨0, by rw [Metric.mem_ball, dist_zero_left]; linarith, rfl⟩
      exists_nonzero_grad := ⟨0, by rw [Metric.mem_ball, dist_zero_left]; linarith,
        fun i hzero ↦ by
          have h1 := inner_compGrad_eq_fderiv F 0 i (EuclideanSpace.single i 1)
          rw [hzero, inner_zero_left, hfderiv 0] at h1; simp at h1⟩ }
  have hR : 1 ≤ R := by
    rw [show R = fullBlockScale 2 θ η from rfl, fullBlockScale_def]; norm_num [θ, η]
  have he_gt : 1 / Real.sqrt 2 < epsZero η R :=
    one_div_sqrt_two_lt_epsZero (by norm_num [η]) (by norm_num [η]) hR
  have he_lt1 : epsZero η R < 1 :=
    epsZero_lt_one (by norm_num [η]) (by norm_num [η]) hR (Or.inl (by norm_num [η]))
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hγ_gt : epsZero η R / 2 < γ := by
    have hhalf : epsZero η R / 2 < 1 / 2 := div_lt_div_of_pos_right he_lt1 (by norm_num)
    linarith
  have hγ_lt : γ < epsZero η R :=
    calc γ = 3 / 5 := rfl
      _ < 2 / 3 := by norm_num
      _ < 1 / Real.sqrt 2 := by rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
      _ < epsZero η R := he_gt
  have hK_lt : K < boundC1 η R γ := by
    simpa [K] using
      one_lt_boundC1 (by norm_num [η]) (by norm_num [η]) hR (by norm_num [γ]) hγ_lt
  have hC4_pos : 0 < boundC4Repaired η R γ K := boundC4Repaired_pos (by norm_num [η])
    (by norm_num [η]) hR (Or.inl (by norm_num [η])) (by norm_num [γ]) hγ_lt le_rfl hK_lt
  set β_max := boundC4Repaired η R γ K / 2
  have hcond_one :
      ∀ z : EuclideanSpace ℝ (Fin 2), rectCondNumber (jacobianMatrix F z) ≤ 1 := by
    intro z
    have hne : jacobianMatrix F z ≠ 0 := by
      intro h0
      have h1 : (jacobianMatrix F z).toEuclideanLin (EuclideanSpace.single 0 1) = 0 := by
        rw [h0]; simp
      rw [toEuclideanLin_jacobianMatrix, hfderiv z] at h1
      simpa using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h1
    exact (rectCondNumber_le_of_bounds (jacobianMatrix F z) hne zero_lt_one
      (fun v ↦ by rw [toEuclideanLin_jacobianMatrix, hfderiv z, one_mul]; simp)
      (fun v ↦ by rw [toEuclideanLin_jacobianMatrix, hfderiv z, one_mul]; simp)).trans
        (by norm_num)
  have hseq1 : abnkamHybridSeq F θ ε β_max x₀ 1 = WithLp.toLp 2 ![0, 1 / 2] := by
    rw [abnkamHybridSeq_one, abnkStep_def]
    have hJ0 : greedyBlock F 1 x₀ = {0} := by
      ext i; rw [mem_greedyBlock_iff, Finset.mem_singleton]; fin_cases i
      · refine ⟨fun _ ↦ rfl, fun _ j ↦ ?_⟩; fin_cases j; · simp [F, x₀]
        · simp [F, x₀]; norm_num
      · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
        have h0 := h 0; simp [F, x₀] at h0; norm_num at h0
    have hg0 : blockGrad F {0} x₀ = WithLp.toLp 2 ![1, 0] := by
      rw [blockGrad_def, Finset.sum_singleton]; apply ext_inner_right ℝ; intro v
      rw [inner_smul_left, inner_compGrad_eq_fderiv, hfderiv x₀,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp [F, x₀, Fin.sum_univ_two, dotProduct]
    have hgn : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    have hR0 : blockResidualNormSq F {0} x₀ = 1 := by
      rw [blockResidualNormSq_def, Finset.sum_singleton]; simp [F, x₀]
    rw [show θ = 1 from rfl, hJ0, hR0, hg0, hgn, div_one, one_smul]
    ext i; fin_cases i <;> simp [x₀]
  have hJ1 : greedyBlock F 1 (WithLp.toLp 2 ![0, 1 / 2] : EuclideanSpace ℝ (Fin 2)) = {1} := by
    ext i; rw [mem_greedyBlock_iff, Finset.mem_singleton]; fin_cases i
    · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩; have h1 := h 1; simp [F] at h1
    · exact ⟨fun _ ↦ rfl, fun _ m ↦ by fin_cases m <;> simp [F]⟩
  have hg1 : blockGrad F {1} (WithLp.toLp 2 ![0, 1 / 2] : EuclideanSpace ℝ (Fin 2)) =
      WithLp.toLp 2 ![0, 1 / 2] := by
    rw [blockGrad_def, Finset.sum_singleton]; apply ext_inner_right ℝ; intro v
    rw [inner_smul_left, inner_compGrad_eq_fderiv, hfderiv _,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [F, Fin.sum_univ_two, dotProduct]; ring
  have hR0_zero : blockResidualNormSq F (greedyBlock F θ (0 : EuclideanSpace ℝ (Fin 2))) 0 = 0 :=
    by simp [blockResidualNormSq_def, F]
  have hna1 : ¬ isMomentumActive F θ ε β_max
      (abnkamHybridSeq F θ ε β_max x₀ 0) (abnkamHybridSeq F θ ε β_max x₀ 1) := by
    intro hact
    have hinner : ⟪WithLp.toLp 2 ![0, 1 / 2] - x₀,
        blockGrad F (greedyBlock F 1 (WithLp.toLp 2 ![0, 1 / 2]))
          (WithLp.toLp 2 ![0, 1 / 2])⟫_ℝ = 0 := by
      rw [hJ1, hg1, EuclideanSpace.inner_eq_star_dotProduct]
      simp [x₀, Fin.sum_univ_two, dotProduct]
    have hβ0 : abnkamBeta F θ (abnkamHybridSeq F θ ε β_max x₀ 0)
        (abnkamHybridSeq F θ ε β_max x₀ 1) = 0 := by
      rw [abnkamBeta_def, abnkamHybridSeq_zero, hseq1, show θ = 1 from rfl, hinner, zero_mul,
        zero_div]
    rw [isMomentumActive_def] at hact
    have hpos := hact.2.1; rw [hβ0] at hpos; exact lt_irrefl 0 hpos
  have hseq2 : abnkamHybridSeq F θ ε β_max x₀ 2 = 0 := by
    change abnkamHybridSeq F θ ε β_max x₀ (0 + 2) = 0
    rw [abnkamHybridSeq_add_two, abnkamHybridStep_of_neg hna1, hseq1, abnkStep_def]
    have hgn1 : ‖(WithLp.toLp 2 ![0, 1 / 2] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 / 4 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num
    have hR1 : blockResidualNormSq F {1}
        (WithLp.toLp 2 ![0, 1 / 2] : EuclideanSpace ℝ (Fin 2)) = 1 / 4 := by
      rw [blockResidualNormSq_def, Finset.sum_singleton]; simp [F]; norm_num
    rw [show θ = 1 from rfl, hJ1, hR1, hg1, hgn1, div_self (by norm_num), one_smul, sub_self]
  have hzero : ∀ t, 2 ≤ t → abnkamHybridSeq F θ ε β_max x₀ t = 0 := by
    intro t ht; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ht
    induction r with
    | zero => exact hseq2
    | succ r ihr =>
      have ihr' := ihr (by omega)
      rw [show r + 1 + 2 = (r + 1) + 2 from rfl, abnkamHybridSeq_add_two]
      have hna : ¬ isMomentumActive F θ ε β_max (abnkamHybridSeq F θ ε β_max x₀ (r + 1))
          (abnkamHybridSeq F θ ε β_max x₀ (r + 2)) := fun hact ↦ by
        have hβ0 : abnkamBeta F θ (abnkamHybridSeq F θ ε β_max x₀ (r + 1))
            (abnkamHybridSeq F θ ε β_max x₀ (r + 2)) = 0 := by
          rw [ihr', abnkamBeta_def, hR0_zero, mul_zero, zero_div]
        rw [isMomentumActive_def] at hact
        have hpos := hact.2.1; rw [hβ0] at hpos; exact lt_irrefl 0 hpos
      rw [abnkamHybridStep_of_neg hna, ihr', abnkStep_of_eq_zero rfl]
  have hnot_act : ∀ j, 1 ≤ j → ¬ isMomentumActive F θ ε β_max
      (abnkamHybridSeq F θ ε β_max x₀ (j - 1)) (abnkamHybridSeq F θ ε β_max x₀ j) := by
    intro j hj; rcases j with _ | _ | k
    · omega
    · exact hna1
    · intro hact
      have hβ0 : abnkamBeta F θ (abnkamHybridSeq F θ ε β_max x₀ (k + 1))
          (abnkamHybridSeq F θ ε β_max x₀ (k + 2)) = 0 := by
        rw [hzero (k + 2) (by omega), abnkamBeta_def, hR0_zero, mul_zero, zero_div]
      rw [isMomentumActive_def] at hact; have hpos := hact.2.1
      change 0 < abnkamBeta F θ (abnkamHybridSeq F θ ε β_max x₀ (k + 1))
        (abnkamHybridSeq F θ ε β_max x₀ (k + 2)) at hpos
      rw [hβ0] at hpos; exact lt_irrefl 0 hpos
  refine ⟨h_sa, ⟨by rw [Metric.mem_ball, dist_zero_left]; linarith, rfl,
    fun z _ hz ↦ by have hz0 : z = 0 := hz; rw [hz0]⟩,
    fun x _ ↦ by rw [hfderiv 0, hfderiv x],
    hγ_gt, hγ_lt, le_rfl, hK_lt, half_pos hC4_pos, half_lt_self hC4_pos,
    fun j _ _ ↦ hcond_one _, fun j hj hact ↦ absurd hact (hnot_act j hj)⟩

private lemma nonvacuity_nonlinear_sa :
    let c : ℝ := 1 / 1000
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![z 0 - c * (z 0) ^ 2, z 1]
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 10
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 1000]
    (∀ z v : EuclideanSpace ℝ (Fin 2),
      (fderiv ℝ F z v) 0 = (1 - 2 * c * z 0) * v 0 ∧ (fderiv ℝ F z v) 1 = v 1) ∧
    StandingAssumptions F D x₀ 8 (1 / 10) ∧
    ((0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball x₀ 8 ∧ F 0 = 0 ∧
      ∀ z ∈ Metric.ball x₀ 8, F z = 0 → ‖(0 : EuclideanSpace ℝ (Fin 2)) - x₀‖ ≤ ‖z - x₀‖) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (8 / 2),
      LinearMap.ker (fderiv ℝ F 0).toLinearMap = LinearMap.ker (fderiv ℝ F x).toLinearMap) := by
  dsimp only; set c : ℝ := 1 / 1000; set δ₀ : ℝ := 8; set η : ℝ := 1 / 10
  set F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ WithLp.toLp 2 ![z 0 - c * (z 0) ^ 2, z 1]
  set D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 10
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 1000]
  let L : EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ (!![1 - 2 * c * z 0, 0; 0, (1 : ℝ)]).toEuclideanLin.toContinuousLinearMap
  have hF_hasDeriv : ∀ z : EuclideanSpace ℝ (Fin 2), HasFDerivAt F (L z) z := by
    intro z; rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]; intro i; fin_cases i
    · change HasFDerivWithinAt (fun x ↦ F x 0)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 ∘L L z) Set.univ z
      have hp0 : HasFDerivAt (fun f : EuclideanSpace ℝ (Fin 2) ↦ f 0)
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) z := PiLp.hasFDerivAt_apply 2 z 0
      have h0 : HasFDerivAt (fun f : EuclideanSpace ℝ (Fin 2) ↦ f 0 - c * f 0 ^ 2)
          ((1 - 2 * c * z 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0) z := by
        convert (hp0.sub ((hp0.pow 2).const_smul c)) using 1
        ext v; simp [PiLp.proj_apply]; ring
      have hL0 : PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 ∘L L z =
          (1 - 2 * c * z 0) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 0 := by
        ext v; simp [L, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, PiLp.proj_apply]
      rw [hL0]; exact h0.hasFDerivWithinAt
    · change HasFDerivWithinAt (fun x ↦ F x 1)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1 ∘L L z) Set.univ z
      have hL1 : PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1 ∘L L z =
          PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) 1 := by
        ext v; simp [L, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two, PiLp.proj_apply]
      rw [hL1]; exact (PiLp.hasFDerivAt_apply 2 z 1).hasFDerivWithinAt
  have hfderiv_apply : ∀ z v : EuclideanSpace ℝ (Fin 2), (fderiv ℝ F z v) 0 =
      (1 - 2 * c * z 0) * v 0 ∧ (fderiv ℝ F z v) 1 = v 1 := fun z v ↦ by
    rw [(hF_hasDeriv z).fderiv]; simp [L, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hx₀_sq : ‖x₀‖ ^ 2 = 1 + 1 / 1000 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [x₀, Fin.sum_univ_two]
  have hx₀_lt2 : ‖x₀‖ < 2 := by nlinarith [hx₀_sq, norm_nonneg x₀]
  have hnorm_coord0 : ∀ z : EuclideanSpace ℝ (Fin 2), |z 0| ≤ ‖z‖ := fun z ↦ by
    simpa using PiLp.norm_apply_le z 0
  have hcoord_lt10 : ∀ w ∈ Metric.ball x₀ δ₀, |w 0| < 10 := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at hw; have := hnorm_coord0 w
    have : ‖w‖ ≤ ‖w - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (w - x₀) x₀
    linarith
  have h_sa : StandingAssumptions F D x₀ δ₀ η :=
    { isClosed_D := Metric.isClosed_closedBall, isBounded_D := Metric.isBounded_closedBall
      x₀_mem_D := by rw [Metric.mem_closedBall, dist_zero_right]; linarith
      differentiableOn_D := fun z _ ↦ (hF_hasDeriv z).differentiableAt.differentiableWithinAt
      δ₀_pos := by norm_num [δ₀]
      ball_subset_D := fun z hz ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hz; rw [Metric.mem_closedBall, dist_zero_right]
        have : ‖z‖ ≤ ‖z - x₀‖ + ‖x₀‖ := by simpa using norm_add_le (z - x₀) x₀
        linarith
      η_nonneg := by norm_num [η], η_lt_half := by norm_num [η]
      tangentialCone := by
        intro i; fin_cases i
        · refine ⟨η, by norm_num [η], le_rfl, fun u hu y hy ↦ ?_⟩
          change |F u 0 - F y 0 - (fderiv ℝ F u (u - y)) 0| ≤ η * |F u 0 - F y 0|
          have hu_b := abs_lt.mp (hcoord_lt10 u hu); have hy_b := abs_lt.mp (hcoord_lt10 y hy)
          have hder := (hfderiv_apply u (u - y)).1
          have hFu : F u 0 = u 0 - c * (u 0) ^ 2 := rfl
          have hFy : F y 0 = y 0 - c * (y 0) ^ 2 := rfl
          rw [hFu, hFy, hder, PiLp.sub_apply]
          have hlhs : u 0 - c * u 0 ^ 2 - (y 0 - c * y 0 ^ 2) -
              (1 - 2 * c * u 0) * (u 0 - y 0) = c * (u 0 - y 0) * (u 0 - y 0) := by ring
          have hrhs : u 0 - c * u 0 ^ 2 - (y 0 - c * y 0 ^ 2) =
              (u 0 - y 0) * (1 - c * (u 0 + y 0)) := by ring
          rw [hlhs, hrhs, abs_mul, abs_mul, abs_mul]
          have hdiff : |u 0 - y 0| < 20 := by rw [abs_lt]; constructor <;> linarith
          have hfac : 0 < 1 - c * (u 0 + y 0) := by norm_num [c]; linarith
          rw [abs_of_pos (by norm_num [c] : 0 < c), abs_of_pos hfac]
          have : c * |u 0 - y 0| ≤ η * (1 - c * (u 0 + y 0)) := by norm_num [c, η]; linarith
          nlinarith [abs_nonneg (u 0 - y 0)]
        · refine ⟨0, le_rfl, by norm_num [η], fun u _ y _ ↦ ?_⟩
          change |F u 1 - F y 1 - (fderiv ℝ F u (u - y)) 1| ≤ 0 * |F u 1 - F y 1|
          have hder := (hfderiv_apply u (u - y)).2
          have hFu : F u 1 = u 1 := rfl; have hFy : F y 1 = y 1 := rfl
          rw [hFu, hFy, hder]; simp [PiLp.sub_apply]
      exists_zero := ⟨0, by rw [Metric.mem_ball, dist_zero_left]; linarith,
        by ext i; fin_cases i <;> simp [F]⟩
      exists_nonzero_grad := ⟨0, by rw [Metric.mem_ball, dist_zero_left]; linarith,
        fun i hzero ↦ by
          fin_cases i
          · change compGrad F 0 0 = 0 at hzero
            have h1 := inner_compGrad_eq_fderiv F 0 0 (EuclideanSpace.single 0 1)
            rw [hzero, inner_zero_left] at h1
            have h0 := (hfderiv_apply 0 (EuclideanSpace.single 0 1)).1; simp at h0 h1; linarith
          · change compGrad F 0 1 = 0 at hzero
            have h1 := inner_compGrad_eq_fderiv F 0 1 (EuclideanSpace.single 1 1)
            rw [hzero, inner_zero_left] at h1
            have h1' := (hfderiv_apply 0 (EuclideanSpace.single 1 1)).2
            simp at h1 h1'; linarith⟩ }
  have hxs : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball x₀ δ₀ ∧ F 0 = 0 ∧
      ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖(0 : EuclideanSpace ℝ (Fin 2)) - x₀‖ ≤ ‖z - x₀‖ := by
    refine ⟨by rw [Metric.mem_ball, dist_zero_left]; linarith,
      by ext i; fin_cases i <;> simp [F], fun z hz hFz ↦ ?_⟩
    have hz_le := hcoord_lt10 z hz
    have hz0 : z 0 - c * (z 0) ^ 2 = 0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hFz
    have hz1 : z 1 = 0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hFz
    have hfac : 1 - c * z 0 ≠ 0 := by have := (abs_lt.mp hz_le).2; norm_num [c]; linarith
    have hz0_eq : z 0 = 0 :=
      (mul_eq_zero.mp (by linarith : z 0 * (1 - c * z 0) = 0)).resolve_right hfac
    have hz_eq0 : z = 0 := by ext i; fin_cases i <;> assumption
    rw [hz_eq0]
  have hker : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (δ₀ / 2),
      LinearMap.ker (fderiv ℝ F 0).toLinearMap = LinearMap.ker (fderiv ℝ F x).toLinearMap := by
    intro x hx; rw [Metric.mem_ball, dist_zero_right] at hx
    have hx_le : |x 0| < 4 := by have := hnorm_coord0 x; linarith
    have hx_pos : 1 - 2 * c * x 0 ≠ 0 := by have := (abs_lt.mp hx_le).2; norm_num [c]; linarith
    ext v; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    constructor <;> intro hv
    · have h0 : v 0 = 0 := by
        have h := (hfderiv_apply 0 v).1; rw [hv] at h; simpa using h.symm
      have h1 : v 1 = 0 := by
        have h := (hfderiv_apply 0 v).2; rw [hv] at h; simpa using h.symm
      ext i; fin_cases i
      · change (fderiv ℝ F x v) 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0
        rw [(hfderiv_apply x v).1, h0, mul_zero]; rfl
      · change (fderiv ℝ F x v) 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1
        rw [(hfderiv_apply x v).2, h1]; rfl
    · have h0 := (hfderiv_apply x v).1; have h1 := (hfderiv_apply x v).2
      rw [hv] at h0 h1; simp only [PiLp.zero_apply] at h0 h1
      have hv0 : v 0 = 0 := (mul_eq_zero.mp h0.symm).resolve_left hx_pos
      ext i; fin_cases i
      · change (fderiv ℝ F 0 v) 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0
        rw [(hfderiv_apply 0 v).1, hv0, mul_zero]; rfl
      · change (fderiv ℝ F 0 v) 1 = (0 : EuclideanSpace ℝ (Fin 2)) 1
        rw [(hfderiv_apply 0 v).2, h1.symm]; rfl
  exact ⟨hfderiv_apply, h_sa, hxs, hker⟩

private lemma nonvacuity_nonlinear_params :
    let R := fullBlockScale 2 (1 / 2) (1 / 10)
    let γ : ℝ := 3 / 5; let K : ℝ := 11 / 10; let β_max : ℝ := 1 / 50
    epsZero (1 / 10) R / 2 < γ ∧ γ < epsZero (1 / 10) R ∧
      K < boundC1 (1 / 10) R γ ∧ β_max < boundC2 (1 / 10) R γ K := by
  dsimp only; set η : ℝ := 1 / 10; set θ : ℝ := 1 / 2; set R := fullBlockScale 2 θ η
  set γ : ℝ := 3 / 5; set K : ℝ := 11 / 10; set β_max : ℝ := 1 / 50
  have hR_val : R = 363 / 200 := by
    rw [show R = fullBlockScale 2 θ η from rfl, fullBlockScale_def]; norm_num [θ, η]
  have hR_ge : 1 ≤ R := by rw [hR_val]; norm_num
  have he_gt : 1 / Real.sqrt 2 < epsZero η R :=
    one_div_sqrt_two_lt_epsZero (by norm_num [η]) (by norm_num [η]) hR_ge
  have he_lt1 : epsZero η R < 1 :=
    epsZero_lt_one (by norm_num [η]) (by norm_num [η]) hR_ge (Or.inl (by norm_num [η]))
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hγ_gt : epsZero η R / 2 < γ := by
    have hhalf : epsZero η R / 2 < 1 / 2 := div_lt_div_of_pos_right he_lt1 (by norm_num)
    linarith
  have hγ_lt : γ < epsZero η R :=
    calc γ = 3 / 5 := rfl
      _ < 2 / 3 := by norm_num
      _ < 1 / Real.sqrt 2 := by rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
      _ < epsZero η R := he_gt
  have hK_lt : K < boundC1 η R γ := by
    rw [boundC1_def, hR_val]
    have h1 : (11 / 10 : ℝ) ^ 2 < ((1 - 2 * η * γ) * (363 / 200)) /
        (((1 - 2 * η) * (2 * (363 / 200) - 1 + 2 * η)) * γ ^ 2) := by norm_num [η, γ]
    rw [show K = Real.sqrt (K ^ 2) from (Real.sqrt_sq (by norm_num [K])).symm]
    exact Real.sqrt_lt_sqrt (by norm_num [K]) (by simpa [K] using h1)
  have hβ_lt : β_max < boundC2 η R γ K := by
    rw [boundC2_def]; refine lt_min ?_ ?_
    · have hsq : (205 / 100 : ℝ) <
          Real.sqrt ((1 + 3 * abnkWorstRate η R ^ 2) ^ 2 + 8 * (1 + abnkWorstRate η R ^ 2) *
            (abnkWorstRate η R ^ 4 + abnkWorstRate η R ^ 2 * momentumGain η R γ K -
              abnkWorstRate η R ^ 2)) := by
        rw [show (205 / 100 : ℝ) = Real.sqrt ((205 / 100 : ℝ) ^ 2) from
          (Real.sqrt_sq (by norm_num)).symm]
        refine Real.sqrt_lt_sqrt (by norm_num) ?_
        rw [abnkWorstRate_def, momentumGain_def, hR_val]; norm_num [η, γ, K]
      rw [lt_div_iff₀ (by rw [abnkWorstRate_def, hR_val]; norm_num [η])]
      rw [abnkWorstRate_def, hR_val] at hsq ⊢; norm_num [η, β_max] at hsq ⊢; linarith
    · have hsq : (104 / 100 : ℝ) < Real.sqrt (1 + momentumGain η R γ K) := by
        rw [show (104 / 100 : ℝ) = Real.sqrt ((104 / 100 : ℝ) ^ 2) from
          (Real.sqrt_sq (by norm_num)).symm]
        refine Real.sqrt_lt_sqrt (by norm_num) ?_
        rw [momentumGain_def, hR_val]; norm_num [η, γ, K]
      rw [lt_div_iff₀ (by norm_num)]; norm_num [β_max]; linarith
  exact ⟨hγ_gt, hγ_lt, hK_lt, hβ_lt⟩

/-- Joint non-vacuity witness on a genuine **nonlinear** system in `ℝ²`
(`F(x) = (x₀ - x₀² / 1000, x₁)`, `x₀ = (1, 1 / 1000)`, `θ = 1 / 2`) demonstrating that all
hypotheses of `abnkamIdealSeq_converges_upto` (`Theorem 3.9`, `N = 1`) hold simultaneously AND
that `isMomentumActive` holds at step `j = 1` (so the safeguarded hybrid scheme also activates
the two-step momentum branch). -/
theorem nonvacuity_abnkamIdealSeq_converges_upto_nonlinear :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ WithLp.toLp 2 ![z 0 - (1 / 1000 : ℝ) * (z 0) ^ 2, z 1]
    let D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 10
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 1000]
    let x_star : EuclideanSpace ℝ (Fin 2) := 0; let δ₀ : ℝ := 8; let η : ℝ := 1 / 10
    let θ : ℝ := 1 / 2; let R := fullBlockScale 2 θ η; let γ : ℝ := 3 / 5
    let K : ℝ := 11 / 10; let β_max : ℝ := 1 / 50; let ε : ℝ := 1 / 10 ^ 8
    StandingAssumptions F D x₀ δ₀ η ∧
      (x_star ∈ Metric.ball x₀ δ₀ ∧ F x_star = 0 ∧
        ∀ z ∈ Metric.ball x₀ δ₀, F z = 0 → ‖x_star - x₀‖ ≤ ‖z - x₀‖) ∧
      (∀ x ∈ Metric.ball x_star (δ₀ / 2),
        LinearMap.ker (fderiv ℝ F x_star).toLinearMap =
          LinearMap.ker (fderiv ℝ F x).toLinearMap) ∧
      epsZero η R / 2 < γ ∧ γ < epsZero η R ∧ 1 ≤ K ∧ K < boundC1 η R γ ∧
      0 < β_max ∧ β_max < boundC2 η R γ K ∧
      (∀ j, 1 ≤ j → j ≤ 1 →
        abnkamDelta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ≠ 0) ∧
      (∀ j, 1 ≤ j → j ≤ 1 →
        rectCondNumber (jacobianMatrix F (abnkamIdealSeq F θ x₀ j)) ≤ K) ∧
      (∀ j, 1 ≤ j → j ≤ 1 →
        0 < abnkamBeta F θ (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) ∧
          abnkamBeta F θ
            (abnkamIdealSeq F θ x₀ (j - 1)) (abnkamIdealSeq F θ x₀ j) < β_max) ∧
      (∀ j, 1 ≤ j → j ≤ 1 →
        Real.sin (vecAngle
          (blockGrad F (greedyBlock F θ (abnkamIdealSeq F θ x₀ j)) (abnkamIdealSeq F θ x₀ j))
          (abnkamIdealSeq F θ x₀ j - abnkamIdealSeq F θ x₀ (j - 1))) ^ 2 ≤ γ) ∧
      isMomentumActive F θ ε β_max
        (abnkamIdealSeq F θ x₀ 0) (abnkamIdealSeq F θ x₀ 1) := by
  dsimp only; set c : ℝ := 1 / 1000; set δ₀ : ℝ := 8; set η : ℝ := 1 / 10
  set θ : ℝ := 1 / 2
  set F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun z ↦ WithLp.toLp 2 ![z 0 - c * (z 0) ^ 2, z 1]
  set D : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 10
  set x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1 / 1000]
  set R := fullBlockScale 2 θ η; set γ : ℝ := 3 / 5; set K : ℝ := 11 / 10
  set β_max : ℝ := 1 / 50; set ε : ℝ := 1 / 10 ^ 8
  obtain ⟨hfderiv_apply, h_sa, hxs, hker⟩ := nonvacuity_nonlinear_sa
  obtain ⟨hγ_gt, hγ_lt, hK_lt, hβ_lt⟩ := nonvacuity_nonlinear_params
  have hJ0 : greedyBlock F θ x₀ = {0} := by
    ext i; rw [mem_greedyBlock_iff, Finset.mem_singleton]; fin_cases i
    · exact ⟨fun _ ↦ rfl, fun _ j ↦ by fin_cases j <;> simp [F, x₀, c, θ] <;> norm_num⟩
    · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (by decide)⟩
      have h0 := h 0; simp [F, x₀, c, θ] at h0; norm_num at h0
  have hg0 : blockGrad F {0} x₀ = WithLp.toLp 2 ![499 / 500 * (999 / 1000), 0] := by
    rw [blockGrad_def, Finset.sum_singleton]; apply ext_inner_right ℝ; intro v
    rw [inner_smul_left, inner_compGrad_eq_fderiv, (hfderiv_apply x₀ v).1,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [F, x₀, c, Fin.sum_univ_two, dotProduct]; ring
  have hx1_eq : abnkamIdealSeq F θ x₀ 1 = WithLp.toLp 2 ![-1 / 998, 1 / 1000] := by
    rw [abnkamIdealSeq_one, abnkStep_def, hJ0, hg0]
    have hR0 : blockResidualNormSq F {0} x₀ = (999 / 1000 : ℝ) ^ 2 := by
      rw [blockResidualNormSq_def, Finset.sum_singleton]; simp [F, x₀, c]; norm_num
    have hgn0 : ‖(WithLp.toLp 2 ![499 / 500 * (999 / 1000), 0] :
        EuclideanSpace ℝ (Fin 2))‖ ^ 2 = (499 / 500 * (999 / 1000)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    rw [hR0, hgn0]; ext i; fin_cases i; · simp [x₀]; norm_num
    · simp [x₀]
  set x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 998, 1 / 1000]
  have hJ1 : greedyBlock F θ x₁ = {0, 1} := by
    ext i; rw [mem_greedyBlock_iff]
    refine ⟨fun _ ↦ by fin_cases i <;> decide, fun _ j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp [F, x₁, c, θ] <;> norm_num
  have hFx1_0 : F x₁ 0 = -1 / 998 - 1 / (1000 * 998 ^ 2) := by simp [F, x₁, c]; norm_num
  have hFx1_1 : F x₁ 1 = 1 / 1000 := by simp [F, x₁]
  have ha1 : 1 - 2 * c * x₁ 0 = 499001 / 499000 := by simp [x₁, c]; norm_num
  have hg1 : blockGrad F {0, 1} x₁ = WithLp.toLp 2 ![F x₁ 0 * (499001 / 499000), 1 / 1000] := by
    rw [blockGrad_def, Finset.sum_pair (by decide)]; apply ext_inner_right ℝ; intro v
    rw [inner_add_left, inner_smul_left, inner_smul_left, inner_compGrad_eq_fderiv,
      inner_compGrad_eq_fderiv, (hfderiv_apply x₁ v).1, (hfderiv_apply x₁ v).2, ha1, hFx1_1,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_two, dotProduct]; ring
  set g10 : ℝ := F x₁ 0 * (499001 / 499000)
  have hg10_bounds : -1 / 990 < g10 ∧ g10 < -1 / 998 := by
    rw [show g10 = F x₁ 0 * (499001 / 499000) from rfl, hFx1_0]; constructor <;> norm_num
  have hv_eq : x₁ - x₀ = WithLp.toLp 2 ![-999 / 998, 0] := by
    ext i; fin_cases i; · simp [x₁, x₀]; norm_num
    · simp [x₁, x₀]
  have hinner_1 :
      ⟪x₁ - x₀, blockGrad F (greedyBlock F θ x₁) x₁⟫_ℝ = (-999 / 998) * g10 := by
    rw [hJ1, hg1, hv_eq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_two, dotProduct, g10]; ring
  have hinner_1_bounds :
      (1 / 1000 : ℝ) < ⟪x₁ - x₀, blockGrad F (greedyBlock F θ x₁) x₁⟫_ℝ ∧
      ⟪x₁ - x₀, blockGrad F (greedyBlock F θ x₁) x₁⟫_ℝ < 11 / 10000 := by
    rw [hinner_1]; constructor <;> nlinarith [hg10_bounds.1, hg10_bounds.2]
  have hg_sq : ‖(WithLp.toLp 2 ![g10, 1 / 1000] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      g10 ^ 2 + (1 / 1000) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hv_sq : ‖(WithLp.toLp 2 ![-999 / 998, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      (999 / 998) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]; norm_num
  have hΔ_eq : abnkamDelta F θ x₀ x₁ = (1 / 1000) ^ 2 * (999 / 998) ^ 2 := by
    rw [abnkamDelta_def, gramDet_def, hJ1, hg1, hv_eq, real_inner_comm]
    have hi : ⟪(WithLp.toLp 2 ![-999 / 998, 0] : EuclideanSpace ℝ (Fin 2)),
        WithLp.toLp 2 ![g10, 1 / 1000]⟫_ℝ = (-999 / 998) * g10 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [Fin.sum_univ_two, dotProduct]; ring
    rw [hg_sq, hv_sq, hi]; ring
  have hΔ_ge : ε ≤ abnkamDelta F θ x₀ x₁ := by rw [hΔ_eq]; norm_num [ε]
  have hΔ_ne : abnkamDelta F θ x₀ x₁ ≠ 0 :=
    by linarith [show (0 : ℝ) < ε by norm_num [ε]]
  have hR1_bounds : 1 / 500000 ≤ blockResidualNormSq F (greedyBlock F θ x₁) x₁ ∧
      blockResidualNormSq F (greedyBlock F θ x₁) x₁ ≤ 1 / 400000 := by
    rw [hJ1, blockResidualNormSq_def, Finset.sum_pair (by decide), hFx1_0, hFx1_1]
    constructor <;> norm_num
  have hβ_pos : 0 < abnkamBeta F θ x₀ x₁ := by
    rw [abnkamBeta_def]
    exact div_pos (mul_pos (by linarith [hinner_1_bounds.1]) (by linarith [hR1_bounds.1]))
      (by linarith [hΔ_ge, show (0 : ℝ) < ε by norm_num [ε]])
  have hβ_lt' : abnkamBeta F θ x₀ x₁ < β_max := by
    rw [abnkamBeta_def, hΔ_eq]
    have hnum : ⟪x₁ - x₀, blockGrad F (greedyBlock F θ x₁) x₁⟫_ℝ *
        blockResidualNormSq F (greedyBlock F θ x₁) x₁ < (11 / 10000) * (1 / 400000) := by
      nlinarith [hinner_1_bounds.1, hinner_1_bounds.2, hR1_bounds.1, hR1_bounds.2]
    rw [div_lt_iff₀ (by positivity)]; norm_num [β_max] at hnum ⊢; linarith
  have hcond_1 : rectCondNumber (jacobianMatrix F x₁) ≤ K := by
    have hne : jacobianMatrix F x₁ ≠ 0 := by
      intro h0
      have h1 : (jacobianMatrix F x₁).toEuclideanLin (EuclideanSpace.single 0 1) = 0 := by
        rw [h0]; simp
      rw [toEuclideanLin_jacobianMatrix] at h1
      have h2 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h1
      rw [(hfderiv_apply x₁ (EuclideanSpace.single 0 1)).1, ha1] at h2; norm_num at h2
    have hlin_app : ∀ v : EuclideanSpace ℝ (Fin 2),
        ((jacobianMatrix F x₁).toEuclideanLin v) 0 = (499001 / 499000) * v 0 ∧
        ((jacobianMatrix F x₁).toEuclideanLin v) 1 = v 1 := fun v ↦ by
      rw [toEuclideanLin_jacobianMatrix]
      have h0 := (hfderiv_apply x₁ v).1; have h1 := (hfderiv_apply x₁ v).2
      change (fderiv ℝ F x₁ v) 0 = (1 - 2 * c * x₁ 0) * v 0 at h0
      change (fderiv ℝ F x₁ v) 1 = v 1 at h1
      exact ⟨h0.trans (by rw [ha1]), h1⟩
    have hlow : ∀ v : EuclideanSpace ℝ (Fin 2),
        (1 : ℝ) * ‖v‖ ≤ ‖(jacobianMatrix F x₁).toEuclideanLin v‖ := fun v ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg v) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, (hlin_app v).1,
        (hlin_app v).2]
      simp only [Real.norm_eq_abs, sq_abs]
      have h0 : v 0 ^ 2 ≤ ((499001 / 499000 : ℝ) * v 0) ^ 2 := by
        rw [mul_pow]; exact le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
      exact add_le_add h0 le_rfl
    have hupp : ∀ v : EuclideanSpace ℝ (Fin 2),
        ‖(jacobianMatrix F x₁).toEuclideanLin v‖ ≤ K * ‖v‖ := fun v ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num [K]) (norm_nonneg v)), mul_pow,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two,
        (hlin_app v).1, (hlin_app v).2]
      simp only [Real.norm_eq_abs, sq_abs]
      have h0 : ((499001 / 499000 : ℝ) * v 0) ^ 2 ≤ K ^ 2 * v 0 ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num [K]) (sq_nonneg _)
      have h1 : v 1 ^ 2 ≤ K ^ 2 * v 1 ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by norm_num [K])
      rw [mul_add]; exact add_le_add h0 h1
    simpa using rectCondNumber_le_of_bounds (jacobianMatrix F x₁) hne zero_lt_one hlow hupp
  have hsin_1 :
      Real.sin (vecAngle (blockGrad F (greedyBlock F θ x₁) x₁) (x₁ - x₀)) ^ 2 ≤ γ := by
    have hΔ_g : gramDet (blockGrad F (greedyBlock F θ x₁) x₁) (x₁ - x₀) ≠ 0 := by
      rw [← abnkamDelta_def]; exact hΔ_ne
    have hg1' : blockGrad F {0, 1} x₁ = WithLp.toLp 2 ![g10, 1 / 1000] := hg1
    rw [sin_sq_vecAngle hΔ_g, ← abnkamDelta_def, hΔ_eq, hJ1, hg1', hv_eq, hg_sq, hv_sq,
      div_le_iff₀ (by positivity)]
    have hle : (1 / 998 : ℝ) ≤ -g10 := by linarith [hg10_bounds.2]
    have hg10_sq : (1 / 998 : ℝ) ^ 2 ≤ g10 ^ 2 := by
      calc (1 / 998 : ℝ) ^ 2 ≤ (-g10) ^ 2 := sq_le_sq' (by linarith) hle
        _ = g10 ^ 2 := neg_sq g10
    have h1 : (1 / 1000 : ℝ) ^ 2 ≤ γ * (g10 ^ 2 + (1 / 1000) ^ 2) := by
      rw [show (γ : ℝ) = 3 / 5 from rfl]; linarith
    calc (1 / 1000 : ℝ) ^ 2 * (999 / 998) ^ 2
        ≤ γ * (g10 ^ 2 + (1 / 1000) ^ 2) * (999 / 998) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = γ * ((g10 ^ 2 + (1 / 1000) ^ 2) * (999 / 998) ^ 2) := by ring
  refine ⟨h_sa, hxs, hker, hγ_gt, hγ_lt, (by norm_num [K]), hK_lt, by norm_num [β_max], hβ_lt,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro j _ _; obtain rfl : j = 1 := by omega
    rw [show (1 - 1 : ℕ) = 0 from rfl, abnkamIdealSeq_zero, hx1_eq]; exact hΔ_ne
  · intro j _ _; obtain rfl : j = 1 := by omega
    rw [hx1_eq]; exact hcond_1
  · intro j _ _; obtain rfl : j = 1 := by omega
    rw [show (1 - 1 : ℕ) = 0 from rfl, abnkamIdealSeq_zero, hx1_eq]; exact ⟨hβ_pos, hβ_lt'⟩
  · intro j _ _; obtain rfl : j = 1 := by omega
    rw [show (1 - 1 : ℕ) = 0 from rfl, abnkamIdealSeq_zero, hx1_eq]; exact hsin_1
  · rw [isMomentumActive_def, abnkamIdealSeq_zero, hx1_eq]
    exact ⟨hΔ_ge.trans (le_abs_self _), hβ_pos, hβ_lt'⟩

end NonVacuity

end NonlinearKaczmarz

end Papers.arxiv_2603_26381
