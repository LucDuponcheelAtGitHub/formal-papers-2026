module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "OptMuon: Closed-Loop
   Orthogonalized Momentum Methods for Stochastic Optimization with Zero-Noise Optimality",
   arXiv:2606.08783 (v2), https://arxiv.org/abs/2606.08783. Original paper copyright (c) 2026
   Ganzhao Yuan, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2606_08783.OptMuonACumulative

import Papers.arxiv_2606_08783.ScalarBounds

/-!
# Second-Moment Tracking-Error Bound (`lemma:U:square:MuonA`) for OptMuon-A

Formalization of `lemma:U:square:MuonA` for OptMuon-A (`q = 1 / 2`) from Section 5.1 and
Appendix C of Ganzhao Yuan, *OptMuon: Closed-Loop Orthogonalized Momentum Methods for Stochastic
Optimization with Zero-Noise Optimality* (`arXiv:2606.08783`, v1), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_08783.optMuonA_U_sq_expect_le`: second-moment bound
  $\mathbb{E}\bigl[\bigl(\sum_{t=1}^T \bar{\gamma}_t \|S_t\|_F^2\bigr)^2\bigr] \le
  C_u \ln^2(e + T)$.

## Source correspondence

* `lemma:U:square:MuonA` (`main.tex:676-678`, proof at `main.tex:1429-1506`):
  `optMuonA_U_sq_expect_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_08783

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

private lemma sum_Icc_sq_eq_sum_sq_add_two_sum_prefix (w : ℕ → ℝ) (T : ℕ) :
    (∑ t ∈ Icc 1 T, w t) ^ 2 =
      ∑ t ∈ Icc 1 T, w t ^ 2 + 2 * ∑ t ∈ Icc 1 T, (∑ i ∈ Icc 1 (t - 1), w i) * w t := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp : k + 1 ∉ Icc 1 k),
      Finset.sum_insert (by simp : k + 1 ∉ Icc 1 k),
      Finset.sum_insert (by simp : k + 1 ∉ Icc 1 k), Nat.add_sub_cancel, add_sq, ih]; ring

/-- Lemma `lemma:U:square:MuonA`:
$\mathbb{E}\bigl[\bigl(\sum_{t=1}^T \bar{\gamma}_t \|S_t\|_F^2\bigr)^2\bigr] \le
C_u \ln^2(e + T)$ for all $T \in \mathbb{N}$. -/
theorem optMuonA_U_sq_expect_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {𝒟 : Measure Ξ} [IsProbabilityMeasure 𝒟] {m n : ℕ}
    {f : Matrix (Fin m) (Fin n) ℝ → ℝ}
    {gradf : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {sgrad : Matrix (Fin m) (Fin n) ℝ → Ξ → Matrix (Fin m) (Fin n) ℝ}
    {orth : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin n) ℝ}
    {L : ℝ} (θ : ℝ) {σ hG : ℝ} (hsmooth : TauCeti.HasLipschitzGrad L f gradf)
    (horth : IsPolarOrth orth) (X₁ : Matrix (Fin m) (Fin n) ℝ) {ξ : ℕ → Ω → Ξ}
    (hsgrad_meas : Measurable (Function.uncurry sgrad))
    (hVar : IsUnbiasedBoundedVar 𝒟 gradf sgrad σ) (hBG : IsBoundedStochGrad 𝒟 sgrad hG)
    (hIID : IsIIDSampleSeq μ 𝒟 ξ) (T : ℕ) :
    ∫ ω, (∑ t ∈ Icc 1 T, optMuonAGammaBar sgrad orth θ X₁ ξ t ω *
        ‖optMuonAS gradf sgrad orth θ X₁ ξ t ω‖ ^ 2) ^ 2 ∂μ ≤
      optMuonACu n L θ hG * Real.log (Real.exp 1 + T) ^ 2 := by
  set ℱ := sampleFiltration ξ hIID.measurable; set ϖ := Real.sqrt (1 + hG ^ 2)
  set δ := (n : ℝ) * L ^ 2 * θ ^ 2; set U := optMuonAU gradf sgrad orth θ X₁ ξ
  have hhG : 0 < hG := (isBoundedStochGrad_iff.mp hBG).1
  have hgrad_meas : Measurable gradf :=
    measurable_of_continuous_frob_matrix hsmooth.continuous_grad
  have hgrad_bdd := norm_gradf_le_of_boundedStochGrad hsgrad_meas hVar hBG
  let α := optMuonAAlpha sgrad orth θ X₁ ξ; let S := optMuonAS gradf sgrad orth θ X₁ ξ
  let γbar := optMuonAGammaBar sgrad orth θ X₁ ξ
  let w : ℕ → Ω → ℝ := fun t ω ↦ γbar t ω * ‖S t ω‖ ^ 2
  have hU_nonneg : ∀ t, t ≤ T → ∀ᵐ ω ∂μ, 0 ≤ U t ω := fun t _ ↦ Filter.Eventually.of_forall
    fun ω ↦ by
      dsimp only [U]; rw [optMuonAU_apply]
      exact Finset.sum_nonneg fun i hi ↦ mul_nonneg
        (optMuonAGammaBar_pos sgrad orth θ X₁ ξ (Finset.mem_Icc.mp hi).1 ω).le (sq_nonneg _)
  have hU_meas : ∀ t, t ≤ T → StronglyMeasurable[ℱ t] (U t) := fun t _ ↦
    stronglyMeasurable_optMuonAU hgrad_meas hsgrad_meas horth.measurable θ X₁ hIID.measurable t
  have hU_le : ∀ t, 1 ≤ t → t ≤ T → ∀ᵐ ω ∂μ, U (t - 1) ω ≤ U T ω := fun t _ htT ↦
    Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [U]; rw [optMuonAU_apply, optMuonAU_apply]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc_right (by omega)) fun i hi _ ↦ mul_nonneg
          (optMuonAGammaBar_pos sgrad orth θ X₁ ξ (Finset.mem_Icc.mp hi).1 ω).le (sq_nonneg _)
  have hUT_bdd : ∃ CW, 0 ≤ CW ∧ ∀ᵐ ω ∂μ, U T ω ≤ CW := by
    refine ⟨(T : ℝ) * (4 * ϖ ^ 4), by positivity, ?_⟩
    filter_upwards [ae_forall_Icc_norm_optMuonAG_le orth θ X₁ hBG hIID T] with ω hG_all
    have hpre := optMuonA_prelim_bounds_pathwise sgrad orth θ hhG X₁ ξ T ω hG_all hgrad_bdd
    have hsum : U T ω ≤ ∑ _ ∈ Icc 1 T, 4 * ϖ ^ 4 := by
      dsimp only [U]; rw [optMuonAU_apply]; refine Finset.sum_le_sum fun i hi ↦ ?_
      have hgb := (hpre.2.2.1 i hi).2.1.trans (optMuonAAlpha_le_one _ _ _ _ _ i ω)
      have hS := (pow_le_pow_left₀ (norm_nonneg _)
        (hpre.2.2.2.2.1 i (Finset.mem_Icc.mp hi).2) 2).trans_eq (show (2 * ϖ ^ 2) ^ 2 =
          4 * ϖ ^ 4 by ring)
      exact (mul_le_mul hgb hS (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel] using hsum
  have hUT_int := integrable_optMuonAU θ hgrad_meas horth X₁ hsgrad_meas hVar hBG hIID T
  have hU_exp : ∫ ω, U T ω ∂μ ≤ optMuonACc n L θ hG * Real.log (Real.exp 1 + T) := by
    have h := optMuonA_sum_gammaBar_S_sq_expect_le θ hsmooth horth X₁ hsgrad_meas hVar hBG hIID T
    dsimp only [U]; simp only [optMuonAU_apply]
    exact h.1.trans h.2
  have hWB := optMuonA_weighted_sum_B_expect_le θ hsmooth horth X₁ hsgrad_meas hVar hBG hIID T
    U hU_nonneg hU_meas hU_le hUT_bdd
  have hlogG := optMuonA_one_le_log_exp_add (sq_nonneg hG)
  have hae_pw : (fun ω ↦ U T ω ^ 2) ≤ᵐ[μ] fun ω ↦
      (4 * ϖ ^ 4 + 24 * ϖ ^ 4 * Real.log (Real.exp 1 + hG ^ 2)) * U T ω +
        2 * ∑ t ∈ Icc 1 T, U (t - 1) ω * optMuonAB gradf sgrad orth L θ hG X₁ ξ t ω := by
    filter_upwards [ae_forall_Icc_norm_optMuonAG_le orth θ X₁ hBG hIID T] with ω hG_all
    have hpre := optMuonA_prelim_bounds_pathwise sgrad orth θ hhG X₁ ξ T ω hG_all hgrad_bdd
    have hS_sq : ∀ t ≤ T, ‖S t ω‖ ^ 2 ≤ 4 * ϖ ^ 4 := fun t ht ↦
      (pow_le_pow_left₀ (norm_nonneg _) (hpre.2.2.2.2.1 t ht) 2).trans_eq (by ring)
    have hw_nn : ∀ t ∈ Icc 1 T, 0 ≤ w t ω := fun t ht ↦
      mul_nonneg (hpre.2.2.1 t ht).1.le (sq_nonneg _)
    have hw_ub : ∀ t ∈ Icc 1 T, w t ω ≤ 4 * ϖ ^ 4 := fun t ht ↦
      (mul_le_mul ((hpre.2.2.1 t ht).2.1.trans (optMuonAAlpha_le_one _ _ _ _ _ t ω))
        (hS_sq t (Finset.mem_Icc.mp ht).2) (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hsq_id := sum_Icc_sq_eq_sum_sq_add_two_sum_prefix (fun t ↦ w t ω) T
    have hdiag : ∑ t ∈ Icc 1 T, w t ω ^ 2 ≤ 4 * ϖ ^ 4 * U T ω := by
      have h := Finset.sum_le_sum fun t ht ↦
        (show w t ω ^ 2 ≤ 4 * ϖ ^ 4 * w t ω by nlinarith [hw_nn t ht, hw_ub t ht])
      rw [← Finset.mul_sum] at h; simpa only [U, optMuonAU_apply, w, γbar, S] using h
    have hcross_step : ∀ t ∈ Icc 1 T, U (t - 1) ω * w t ω ≤
        (U (t - 1) ω * (1 - α t ω)) * (‖S (t - 1) ω‖ ^ 2 - ‖S t ω‖ ^ 2) +
          U (t - 1) ω * optMuonAB gradf sgrad orth L θ hG X₁ ξ t ω := fun t ht ↦ by
      rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
      have hgb := optMuonAGammaBar_le_alpha sgrad orth θ X₁ ξ ht1 ω
      have hr := optMuonA_tracking_recursion_pathwise sgrad orth θ ht1 hhG hsmooth horth X₁ ξ ω
        (fun i hi ↦ hG_all i (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans htT⟩)) hgrad_bdd
      have hU0 : 0 ≤ U (t - 1) ω := by
        dsimp only [U]; rw [optMuonAU_apply]
        exact Finset.sum_nonneg fun i hi ↦ hw_nn i (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans ((Nat.sub_le t 1).trans htT)⟩)
      have hwt : w t ω ≤ (1 - α t ω) * (‖S (t - 1) ω‖ ^ 2 - ‖S t ω‖ ^ 2) +
          optMuonAB gradf sgrad orth L θ hG X₁ ξ t ω := by
        have := mul_le_mul_of_nonneg_right hgb (sq_nonneg ‖S t ω‖); linarith
      nlinarith [mul_le_mul_of_nonneg_left hwt hU0]
    have hparts := sum_Icc_mul_sub_sq_eq (fun t ↦ U (t - 1) ω * (1 - α t ω)) (fun t ↦ ‖S t ω‖) T
    simp only [Nat.add_sub_cancel] at hparts
    have hU0_eq : U 0 ω = 0 := by simp [U]
    have hU_nn : 0 ≤ U T ω := by
      dsimp only [U]; rw [optMuonAU_apply]; exact Finset.sum_nonneg fun i hi ↦ hw_nn i hi
    have hlast_nn : 0 ≤ U T ω * (1 - α (T + 1) ω) * ‖S T ω‖ ^ 2 :=
      mul_nonneg (mul_nonneg hU_nn (sub_nonneg.mpr (optMuonAAlpha_le_one _ _ _ _ _ (T + 1) ω)))
        (sq_nonneg _)
    have hdiff_le : ∑ t ∈ Icc 1 T,
        (U t ω * (1 - α (t + 1) ω) - U (t - 1) ω * (1 - α t ω)) * ‖S t ω‖ ^ 2 ≤
        (4 * ϖ ^ 4 + 8 * ϖ ^ 4 * Real.log (Real.exp 1 + hG ^ 2)) * U T ω := by
      have hterm : ∀ t ∈ Icc 1 T,
          (U t ω * (1 - α (t + 1) ω) - U (t - 1) ω * (1 - α t ω)) * ‖S t ω‖ ^ 2 ≤
          4 * ϖ ^ 4 * w t ω + 4 * ϖ ^ 4 * U T ω * max 0 (α t ω - α (t + 1) ω) := fun t ht ↦ by
        rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
        have hIcc : Icc 1 t = insert t (Icc 1 (t - 1)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hUt_sub : U t ω - U (t - 1) ω = w t ω := by
          dsimp only [U]; simp only [optMuonAU_apply, hIcc,
            Finset.sum_insert (by simp; omega : t ∉ Icc 1 (t - 1))]; ring
        have hUt_le : U (t - 1) ω ≤ U T ω := by
          dsimp only [U]; rw [optMuonAU_apply, optMuonAU_apply]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Icc_subset_Icc_right (by omega)) fun i hi _ ↦ hw_nn i hi
        have hU0 : 0 ≤ U (t - 1) ω := by
          dsimp only [U]; rw [optMuonAU_apply]
          exact Finset.sum_nonneg fun i hi ↦ hw_nn i (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hi).1,
              (Finset.mem_Icc.mp hi).2.trans ((Nat.sub_le t 1).trans htT)⟩)
        have hcoef : U t ω * (1 - α (t + 1) ω) - U (t - 1) ω * (1 - α t ω) ≤
            w t ω + U T ω * max 0 (α t ω - α (t + 1) ω) := by
          have hid : U t ω * (1 - α (t + 1) ω) - U (t - 1) ω * (1 - α t ω) =
              (U t ω - U (t - 1) ω) * (1 - α (t + 1) ω) +
              U (t - 1) ω * (α t ω - α (t + 1) ω) := by ring
          rw [hid, hUt_sub]
          have hA1 := mul_le_of_le_one_right (hw_nn t ht)
            (by linarith [optMuonAAlpha_pos sgrad orth θ X₁ ξ (t + 1) ω] : 1 - α (t + 1) ω ≤ 1)
          have hA2 : U (t - 1) ω * (α t ω - α (t + 1) ω) ≤
              U T ω * max 0 (α t ω - α (t + 1) ω) :=
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hU0).trans
              (mul_le_mul_of_nonneg_right hUt_le (le_max_left _ _))
          linarith
        linarith [mul_le_mul hcoef (hS_sq t htT) (sq_nonneg _)
          (add_nonneg (hw_nn t ht) (mul_nonneg hU_nn (le_max_left _ _)))]
      have hposPart := optMuonA_sum_posPart_alpha_sub_le sgrad orth θ X₁ ξ T ω hG_all
      have hsum1 := (Finset.sum_le_sum hterm).trans_eq Finset.sum_add_distrib
      have hsum_w : ∑ t ∈ Icc 1 T, 4 * ϖ ^ 4 * w t ω = 4 * ϖ ^ 4 * U T ω := by
        rw [← Finset.mul_sum]; simp only [U, optMuonAU_apply, w, γbar, S]
      have hsum_m : ∑ t ∈ Icc 1 T, 4 * ϖ ^ 4 * U T ω * max 0 (α t ω - α (t + 1) ω) ≤
          4 * ϖ ^ 4 * U T ω * (2 * Real.log (Real.exp 1 + hG ^ 2)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hposPart (mul_nonneg (by positivity) hU_nn)
      linarith
    have hsum_cross := (Finset.sum_le_sum hcross_step).trans_eq Finset.sum_add_distrib
    rw [hU0_eq, zero_mul, zero_mul] at hparts
    have hU_eq : U T ω = ∑ t ∈ Icc 1 T, w t ω := optMuonAU_apply ..
    rw [← hU_eq] at hsq_id
    have heq_prefix : ∑ t ∈ Icc 1 T, (∑ i ∈ Icc 1 (t - 1), w i ω) * w t ω =
        ∑ t ∈ Icc 1 T, U (t - 1) ω * w t ω :=
      Finset.sum_congr rfl fun t _ ↦ by simp only [U, optMuonAU_apply, w, γbar, S]
    have h8 : 8 * ϖ ^ 4 * U T ω ≤ 8 * ϖ ^ 4 * Real.log (Real.exp 1 + hG ^ 2) * U T ω := by
      nlinarith [show 0 ≤ ϖ ^ 4 * U T ω by positivity]
    linarith
  have hUT_sq_int : Integrable (fun ω ↦ U T ω ^ 2) μ := by
    rcases hUT_bdd with ⟨CW, _, hle⟩
    refine optMuonA_integrable_of_sm_nonneg_bdd
      (((hU_meas T le_rfl).mono (ℱ.le T)).pow 2) (CW ^ 2) ?_
    filter_upwards [hU_nonneg T le_rfl, hle] with ω h0 hc
    exact ⟨sq_nonneg _, pow_le_pow_left₀ h0 hc 2⟩
  have hrhs_int := (hUT_int.const_mul
    (4 * ϖ ^ 4 + 24 * ϖ ^ 4 * Real.log (Real.exp 1 + hG ^ 2))).add (hWB.1.const_mul 2)
  have hint := (integral_mono_ae hUT_sq_int hrhs_int hae_pw).trans_eq (by
    change ∫ ω, ((fun ω' ↦ (4 * ϖ ^ 4 + 24 * ϖ ^ 4 * Real.log (Real.exp 1 + hG ^ 2)) * U T ω') ω +
      (fun ω' ↦ 2 * ∑ t ∈ Icc 1 T, U (t - 1) ω' *
        optMuonAB gradf sgrad orth L θ hG X₁ ξ t ω') ω) ∂μ = _
    rw [integral_add (hUT_int.const_mul _) (hWB.1.const_mul 2), integral_const_mul,
      integral_const_mul])
  have hlogT := optMuonA_one_le_log_exp_add (Nat.cast_nonneg T)
  have hlogT_nn : 0 ≤ Real.log (Real.exp 1 + T) := hlogT.trans' zero_le_one
  have hlogT_sq : Real.log (Real.exp 1 + T) ≤ Real.log (Real.exp 1 + T) ^ 2 := by nlinarith
  have hϖ_ge1 : 1 ≤ ϖ := Real.le_sqrt_of_sq_le (by linarith [sq_nonneg hG])
  have hϖ4 : (1 + hG ^ 2) ^ 2 ≤ ϖ ^ 5 := by
    rw [show (1 + hG ^ 2) ^ 2 = ϖ ^ 4 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]]
    exact pow_le_pow_right₀ hϖ_ge1 (by omega)
  have hCc := optMuonACc_nonneg n L θ hhG.le
  have hCe : (32 * (1 + hG ^ 2) ^ 2 + 16 * ϖ ^ 5 + 6 * δ) * Real.log (Real.exp 1 + hG ^ 2) ≤
      optMuonACe n L θ hG := by
    rw [optMuonACe_apply]; dsimp only [ϖ, δ] at *
    have hϖ5_nn : 0 ≤ Real.sqrt (1 + hG ^ 2) ^ 5 := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hT1 : (4 * ϖ ^ 4 + 24 * ϖ ^ 4 * Real.log (Real.exp 1 + hG ^ 2)) * ∫ ω, U T ω ∂μ ≤
      36 * ϖ ^ 4 * Real.log (Real.exp 1 + hG ^ 2) * optMuonACc n L θ hG *
        Real.log (Real.exp 1 + T) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hU_exp
      (by positivity : 0 ≤ 4 * ϖ ^ 4 + 24 * ϖ ^ 4 * Real.log (Real.exp 1 + hG ^ 2))
    have h2 : 4 * ϖ ^ 4 + 24 * ϖ ^ 4 * Real.log (Real.exp 1 + hG ^ 2) ≤
        36 * ϖ ^ 4 * Real.log (Real.exp 1 + hG ^ 2) := by
      nlinarith [show 0 ≤ ϖ ^ 4 by positivity]
    have hA := mul_le_mul_of_nonneg_right h2 (mul_nonneg hCc hlogT_nn)
    have hB := mul_le_mul_of_nonneg_left hlogT_sq
      (mul_nonneg (by positivity : 0 ≤ 36 * ϖ ^ 4 * Real.log (Real.exp 1 + hG ^ 2)) hCc)
    linarith
  have hT2 : ∫ ω, ∑ t ∈ Icc 1 T, U (t - 1) ω * optMuonAB gradf sgrad orth L θ hG X₁ ξ t ω ∂μ ≤
      optMuonACe n L θ hG * optMuonACc n L θ hG * Real.log (Real.exp 1 + T) ^ 2 := by
    have hUT_nn : 0 ≤ ∫ ω, U T ω ∂μ := integral_nonneg_of_ae (hU_nonneg T le_rfl)
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCe hlogT_nn) hUT_nn
    have h2 := mul_le_mul_of_nonneg_left hU_exp
      (mul_nonneg (optMuonACe_nonneg n L θ hhG.le) hlogT_nn)
    linarith [hWB.2]
  have hgoal : ∫ ω, U T ω ^ 2 ∂μ ≤ optMuonACu n L θ hG * Real.log (Real.exp 1 + T) ^ 2 := by
    rw [optMuonACu_apply]; dsimp only [ϖ] at *; linarith
  simpa only [U, optMuonAU_apply] using hgoal

end Papers.arxiv_2606_08783
