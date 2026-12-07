module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Xinchen Du, Sen Na,
   "Inference of Online Newton Methods with Nesterov's Accelerated Sketching", arXiv:2604.23436
   (v2), https://arxiv.org/abs/2604.23436. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23436.CovarianceBiasVariance

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Covariance Approximation Error Bounds (Lemmas B.14 and B.12)

This module formalizes **Lemma B.14** (`\label{appen:A4:lem5}`, `appendix.tex:1787–1792`, proof
`appendix.tex:1803–1861`) and **Lemma B.12** (`\label{appen:A4:lem4}`, `appendix.tex:1613–1618`,
proof `appendix.tex:1783–1799`) for Wang–Du–Na (`arXiv:2604.23436v2`), proved under standard Lean
axioms.

1. **Lemma B.14 (`lemma_noise_approx_error_sq`)**: bounds the second moment of the residual
   martingale noise $\hat{\boldsymbol{\theta}}_k = \boldsymbol{\theta}_k -
   \tilde{\boldsymbol{\theta}}_k$ by
   $C (\mathbb{E}[\|x_k - x^\star\|^2] + \mathbb{E}[\|B_k - B^\star\|^2])$ using the pointwise
   random marginal operator perturbation bound `\eqref{equ:89'}` and independence of the step-$k$
   innovation $(\xi_k, S_k)$ from $\mathcal{F}_{k-1}$.
2. **Lemma B.12 (`lemma_cov_approx_error_bound`)**: combines Lemma B.14 with Lemma 4.5, the
   Hilbert-space martingale-difference Pythagorean identity, and the $p = 3$ transition product-sum
   bound to prove
   $\mathbb{E}[\|\frac{1}{t}\sum_{i=1}^t \hat{\mathcal{L}}_{1,i}\hat{\mathcal{L}}_{1,i}^\top\|]
   \le \frac{1}{t}\sum_{i=1}^t \mathbb{E}[\|\hat{\mathcal{L}}_{1,i}\|^2] \le C \varphi_t$,
   together with the matrix outer-product integrability helper `integrable_covTermL1Hat_vecMulVec`.

## Source correspondence

- Appendix B.13 (`appendix.tex`, lines 1787–1792, 1803–1861, `\label{appen:A4:lem5}`):
  `lemma_noise_approx_error_sq`.
- Appendix B.10 / B.12 (`appendix.tex`, lines 1613–1618, 1783–1799, `\label{appen:A4:lem4}`):
  `integrable_covTermL1Hat_vecMulVec`, `lemma_cov_approx_error_bound`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2604_23436

/-! ### 1. Private Algebraic, Martingale-Difference, and Transition-Product Helpers -/

section PrivateHelpers

private lemma integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp_rw [Finset.sum_empty]; exact integrable_zero α E μ
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum' s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma continuous_vecMulVec_ofLp {d : ℕ} :
    Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ Matrix.vecMulVec v.ofLp v.ofLp) :=
  continuous_pi fun p ↦ continuous_pi fun q ↦
    ((continuous_apply p).comp (PiLp.continuous_ofLp 2 _)).mul
      ((continuous_apply q).comp (PiLp.continuous_ofLp 2 _))

private lemma opNorm_vecMulVec_le {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.vecMulVec v.ofLp v.ofLp‖ ≤ ‖v‖ ^ 2 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun u ↦ ?_
  have hmul : (Matrix.vecMulVec v.ofLp v.ofLp).toEuclideanLin u = ⟪v, u⟫_ℝ • v := by
    apply WithLp.ofLp_injective 2
    ext i
    change (Matrix.vecMulVec v.ofLp v.ofLp *ᵥ u.ofLp) i = ⟪v, u⟫_ℝ * v.ofLp i
    simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  change ‖(Matrix.vecMulVec v.ofLp v.ofLp).toEuclideanLin u‖ ≤ ‖v‖ ^ 2 * ‖u‖
  rw [hmul, norm_smul, Real.norm_eq_abs]
  nlinarith [abs_real_inner_le_norm v u, norm_nonneg v]

private lemma isMartingaleDifference_clm {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure[m0] Ω} {ℱ : Filtration ℕ m0} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {d : ℕ → Ω → E} (hd : IsMartingaleDifference d ℱ P)
    (L : ℕ → E →L[ℝ] E) :
    IsMartingaleDifference (fun k ω ↦ L k (d k ω)) ℱ P := by
  refine isMartingaleDifference_iff.mpr ⟨fun k ↦ (L k).continuous.comp_stronglyMeasurable
      (hd.stronglyMeasurable_succ k),
    fun k ↦ (L k).integrable_comp (hd.integrable k), fun k ↦ ?_⟩
  have hcomm := (L k).comp_condExp_comm (m := ℱ k) (hd.integrable k)
  filter_upwards [hcomm, hd.condExp_ae_eq_zero k] with ω hω h0
  change P[fun ω' ↦ L k (d k ω') | ℱ k] ω = 0
  have h1 : P[(L k) ∘ d k | ℱ k] ω = L k (P[d k | ℱ k] ω) := hω.symm
  simpa only [Function.comp_def, Pi.zero_apply, h0, map_zero] using h1

private lemma newtonNoise_sub_stationary_eq {Ω Ξ : Type*} {d s τ : ℕ}
    {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Ω → Ξ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ} {k : ℕ} {ω : Ω}
    (hB : IsUnit (B k ω)) (hg : g k ω = gradient (fun u ↦ F u (ξ k ω)) (x k ω)) :
    newtonNoise μ_S τ f x g B S k ω - stationaryNewtonNoise μ_S τ H F xStar ξ S k ω =
      (((1 - sketchExpectedMarginalOp μ_S τ (B k ω)) * (B k ω)⁻¹).toEuclideanLin
          (gradient f (x k ω))) -
        (((1 - sketchMarginalOpOfTuple μ_S τ (B k ω) (fun j ↦ S k j ω)) *
            (B k ω)⁻¹).toEuclideanLin
          (gradient (fun u ↦ F u (ξ k ω)) (x k ω) -
            gradient (fun u ↦ F u (ξ k ω)) xStar)) -
        (((1 - sketchMarginalOpOfTuple μ_S τ (B k ω) (fun j ↦ S k j ω)) * (B k ω)⁻¹ -
            (1 - sketchMarginalOpOfTuple μ_S τ (H xStar) (fun j ↦ S k j ω)) *
              (H xStar)⁻¹).toEuclideanLin
          (gradient (fun u ↦ F u (ξ k ω)) xStar)) := by
  rw [newtonNoise_eq_simplified hB, stationaryNewtonNoise_def, hg]
  set K := sketchExpectedMarginalOp μ_S τ (B k ω)
  set Kt := sketchMarginalOpOfTuple μ_S τ (B k ω) (fun j ↦ S k j ω)
  set Kts := sketchMarginalOpOfTuple μ_S τ (H xStar) (fun j ↦ S k j ω)
  set gf := gradient f (x k ω)
  set gk := gradient (fun u ↦ F u (ξ k ω)) (x k ω)
  set gs := gradient (fun u ↦ F u (ξ k ω)) xStar
  have h1 : ((Kt - K) * (B k ω)⁻¹).toEuclideanLin gf +
      ((1 - Kt) * (B k ω)⁻¹).toEuclideanLin gf =
      ((1 - K) * (B k ω)⁻¹).toEuclideanLin gf := by
    rw [← LinearMap.add_apply, ← map_add, ← Matrix.add_mul]
    congr 2; rw [add_comm, sub_add_sub_cancel]
  have hsub1 : ((1 - Kt) * (B k ω)⁻¹).toEuclideanLin (gk - gf) =
      ((1 - Kt) * (B k ω)⁻¹).toEuclideanLin gk - ((1 - Kt) * (B k ω)⁻¹).toEuclideanLin gf :=
    map_sub _ gk gf
  have hsub2 : ((1 - Kt) * (B k ω)⁻¹).toEuclideanLin (gk - gs) =
      ((1 - Kt) * (B k ω)⁻¹).toEuclideanLin gk - ((1 - Kt) * (B k ω)⁻¹).toEuclideanLin gs :=
    map_sub _ gk gs
  have hsub3 : ((1 - Kt) * (B k ω)⁻¹ - (1 - Kts) * (H xStar)⁻¹).toEuclideanLin gs =
      ((1 - Kt) * (B k ω)⁻¹).toEuclideanLin gs -
        ((1 - Kts) * (H xStar)⁻¹).toEuclideanLin gs := by
    rw [map_sub, LinearMap.sub_apply]
  rw [hsub1, hsub2, hsub3]
  have hre : -(((1 - Kt) * (B k ω)⁻¹).toEuclideanLin gk -
        ((1 - Kt) * (B k ω)⁻¹).toEuclideanLin gf) +
      ((Kt - K) * (B k ω)⁻¹).toEuclideanLin gf -
      -(((1 - Kts) * (H xStar)⁻¹).toEuclideanLin gs) =
      (((Kt - K) * (B k ω)⁻¹).toEuclideanLin gf + ((1 - Kt) * (B k ω)⁻¹).toEuclideanLin gf) -
        ((1 - Kt) * (B k ω)⁻¹).toEuclideanLin gk +
        ((1 - Kts) * (H xStar)⁻¹).toEuclideanLin gs := by abel
  rw [hre, h1]; abel

private lemma integrable_sketchCondSum_sq_pi {d s τ : ℕ}
    {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)} [IsProbabilityMeasure μ_S]
    (hS_int2 : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ (‖M‖ * ‖M.pinv‖) ^ (2 : ℝ)) μ_S) :
    let π := Measure.pi (fun _ : Fin τ ↦ μ_S)
    Measurable (fun S_tup : Fin τ → Matrix (Fin d) (Fin s) ℝ ↦
        (1 + ∑ j : Fin τ, ‖S_tup j‖ * ‖(S_tup j).pinv‖) ^ 2) ∧
      Integrable (fun S_tup : Fin τ → Matrix (Fin d) (Fin s) ℝ ↦
        (1 + ∑ j : Fin τ, ‖S_tup j‖ * ‖(S_tup j).pinv‖) ^ 2) π := by
  intro π
  have hcond_m : Measurable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ ‖M‖ * ‖M.pinv‖) :=
    continuous_norm.measurable.mul (continuous_norm.measurable.comp Matrix.measurable_pinv)
  have hf_m : Measurable (fun S_tup : Fin τ → Matrix (Fin d) (Fin s) ℝ ↦
      (1 + ∑ j : Fin τ, ‖S_tup j‖ * ‖(S_tup j).pinv‖) ^ 2) :=
    (measurable_const.add
      (Finset.measurable_sum Finset.univ fun j _ ↦
        hcond_m.comp (measurable_pi_apply j))).pow_const 2
  refine ⟨hf_m, ?_⟩
  have hS_sq : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ (‖M‖ * ‖M.pinv‖) ^ 2) μ_S := by
    simpa only [Real.rpow_two] using hS_int2
  have hdom_int : Integrable (fun S_tup : Fin τ → Matrix (Fin d) (Fin s) ℝ ↦
      (2 : ℝ) + (2 * (τ : ℝ)) * ∑ j : Fin τ, (‖S_tup j‖ * ‖(S_tup j).pinv‖) ^ 2) π := by
    refine (integrable_const (2 : ℝ)).add <|
      (integrable_finset_sum' Finset.univ fun j _ ↦ ?_).const_mul (2 * (τ : ℝ))
    exact (measurePreserving_eval (fun _ : Fin τ ↦ μ_S) j).integrable_comp_of_integrable hS_sq
  refine hdom_int.mono' hf_m.aestronglyMeasurable (Eventually.of_forall fun S_tup ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hcs := sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin τ))
    (fun _ ↦ (1 : ℝ)) (fun j : Fin τ ↦ ‖S_tup j‖ * ‖(S_tup j).pinv‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hcs
  set s0 := ∑ j : Fin τ, ‖S_tup j‖ * ‖(S_tup j).pinv‖
  have h1 : (1 + s0) ^ 2 ≤ 2 + 2 * s0 ^ 2 := by nlinarith [sq_nonneg (s0 - 1)]
  nlinarith

private lemma stepTransProd_sq_stepSize_cube_sum_bound {d : ℕ} {C_φ φ lam_m lam_M : ℝ}
    (hC : 0 < C_φ) (hφ0 : 0 < φ) (hφ1 : φ < 1) (hlam_pos : 0 < lam_m) (hlam_le : lam_m ≤ lam_M)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.IsSymm)
    (hlo : lam_m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ R)
    (hhi : R ≤ lam_M • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    ∃ M > 0, ∀ m : ℕ,
      (1 / stepSize C_φ φ m) *
        ∑ k ∈ Finset.range (m + 1),
          ‖stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)‖ ^ 2 *
            (stepSize C_φ φ k) ^ 3 ≤
        M * stepSize C_φ φ m := by
  let a : ℕ → ℝ := stepSize C_φ φ
  obtain ⟨j₀, C_P, hCP_pos, hj₀, hsplit⟩ :=
    exists_stepTransProd_split_bound hC hφ0 hR hlo hhi hlam_le
  have hj₀_m : ∀ l ≥ j₀, a l * lam_m ≤ 1 := fun l hl ↦ by
    have := hj₀ l hl
    have := stepSize_nonneg (φ := φ) hC.le l
    nlinarith
  obtain ⟨M₀, hM₀_pos, hM₀⟩ :=
    exists_scalarStepProd_pow_bound (p := (1 : ℝ)) hC hφ0 hφ1 hlam_pos hj₀_m
  obtain ⟨M_na, hMna_pos, hMna⟩ :=
    na_product_sum_bound (m := 2) (p := (3 : ℝ)) hC hφ0 hφ1 hlam_pos (by omega) (by norm_num)
  have hanti : Antitone a := stepSize_antitone hC.le hφ0.le
  have ha_le_C : ∀ k, a k ≤ C_φ := fun k ↦
    (hanti (Nat.zero_le k)).trans_eq (by simp [a, stepSize_def])
  set C_pref : ℝ := (j₀ : ℝ) * C_P ^ 2 * M₀ ^ 2 * C_φ ^ 3
  set M_tot : ℝ := C_pref + C_P ^ 2 * M_na
  have hMtot_pos : 0 < M_tot := by
    have : 0 ≤ C_pref := by dsimp [C_pref]; positivity
    dsimp [M_tot]; positivity
  refine ⟨M_tot, hMtot_pos, fun m ↦ ?_⟩
  have hsum_split :
      ∑ k ∈ Finset.range (m + 1), ‖stepTransProd a R (m + 1) (k + 1)‖ ^ 2 * (a k) ^ 3 =
        (∑ k ∈ (Finset.range (m + 1)).filter (· < j₀),
            ‖stepTransProd a R (m + 1) (k + 1)‖ ^ 2 * (a k) ^ 3) +
          (∑ k ∈ (Finset.range (m + 1)).filter (fun k ↦ ¬ k < j₀),
            ‖stepTransProd a R (m + 1) (k + 1)‖ ^ 2 * (a k) ^ 3) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hpart1 :
      ∑ k ∈ (Finset.range (m + 1)).filter (· < j₀),
          ‖stepTransProd a R (m + 1) (k + 1)‖ ^ 2 * (a k) ^ 3 ≤
        C_pref * (a m) ^ 2 := by
    have hterm : ∀ k ∈ (Finset.range (m + 1)).filter (· < j₀),
        ‖stepTransProd a R (m + 1) (k + 1)‖ ^ 2 * (a k) ^ 3 ≤
          (C_P ^ 2 * M₀ ^ 2 * C_φ ^ 3) * (a m) ^ 2 := fun k hk ↦ by
      have hkm : k + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp
        (Finset.mem_filter.mp hk).1))
      have hkj : k + 1 ≤ j₀ := (Finset.mem_filter.mp hk).2
      have hbd1 := hsplit (k + 1) (m + 1) hkm
      rw [max_eq_right hkj, ← scalarStepProd_def] at hbd1
      have hsp_nn : 0 ≤ scalarStepProd a lam_m j₀ (m + 1) := by
        by_cases hjm : j₀ ≤ m + 1
        · exact scalarStepProd_nonneg fun l hl ↦ hj₀_m l (Finset.mem_Ico.mp hl).1
        · rw [scalarStepProd_of_ge _ _ (Nat.le_of_not_ge hjm)]; exact zero_le_one
      have hsp_le : scalarStepProd a lam_m j₀ (m + 1) ≤ M₀ * a m := by
        have h1 := hM₀ (m + 1)
        rw [Real.rpow_one] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (hanti (Nat.le_succ m)) hM₀_pos.le)
      have hnorm_le : ‖stepTransProd a R (m + 1) (k + 1)‖ ≤ C_P * (M₀ * a m) :=
        hbd1.trans (mul_le_mul_of_nonneg_left hsp_le hCP_pos.le)
      have hnorm_sq : ‖stepTransProd a R (m + 1) (k + 1)‖ ^ 2 ≤ C_P ^ 2 * M₀ ^ 2 * (a m) ^ 2 := by
        have hsq := (sq_le_sq₀ (norm_nonneg _) (by
          have := stepSize_nonneg (φ := φ) hC.le m; positivity)).mpr hnorm_le
        linarith only [hsq, show (C_P * (M₀ * a m)) ^ 2 = C_P ^ 2 * M₀ ^ 2 * (a m) ^ 2 by ring]
      have hak3 : (a k) ^ 3 ≤ C_φ ^ 3 :=
        pow_le_pow_left₀ (stepSize_nonneg hC.le k) (ha_le_C k) 3
      calc ‖stepTransProd a R (m + 1) (k + 1)‖ ^ 2 * (a k) ^ 3
          ≤ (C_P ^ 2 * M₀ ^ 2 * (a m) ^ 2) * C_φ ^ 3 :=
            mul_le_mul hnorm_sq hak3 (pow_nonneg (stepSize_nonneg hC.le k) 3) (by positivity)
        _ = (C_P ^ 2 * M₀ ^ 2 * C_φ ^ 3) * (a m) ^ 2 := by ring
    have hcard : ((Finset.range (m + 1)).filter (· < j₀)).card ≤ j₀ := by
      calc ((Finset.range (m + 1)).filter (· < j₀)).card
          ≤ (Finset.range j₀).card := Finset.card_le_card fun k hk ↦
            Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        _ = j₀ := Finset.card_range j₀
    calc ∑ k ∈ (Finset.range (m + 1)).filter (· < j₀),
            ‖stepTransProd a R (m + 1) (k + 1)‖ ^ 2 * (a k) ^ 3
        ≤ ∑ _k ∈ (Finset.range (m + 1)).filter (· < j₀),
            (C_P ^ 2 * M₀ ^ 2 * C_φ ^ 3) * (a m) ^ 2 := Finset.sum_le_sum hterm
      _ = (((Finset.range (m + 1)).filter (· < j₀)).card : ℝ) *
            ((C_P ^ 2 * M₀ ^ 2 * C_φ ^ 3) * (a m) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (j₀ : ℝ) * ((C_P ^ 2 * M₀ ^ 2 * C_φ ^ 3) * (a m) ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = C_pref * (a m) ^ 2 := by dsimp [C_pref]; ring
  have hpart2 :
      ∑ k ∈ (Finset.range (m + 1)).filter (fun k ↦ ¬ k < j₀),
          ‖stepTransProd a R (m + 1) (k + 1)‖ ^ 2 * (a k) ^ 3 ≤
        C_P ^ 2 * M_na * (a m) ^ 2 := by
    have hterm : ∀ k ∈ (Finset.range (m + 1)).filter (fun k ↦ ¬ k < j₀),
        ‖stepTransProd a R (m + 1) (k + 1)‖ ^ 2 * (a k) ^ 3 ≤
          C_P ^ 2 * ((∏ l ∈ Finset.Ico (k + 1) (m + 1), |1 - a l * lam_m| ^ 2) *
            (a k) ^ (3 : ℝ)) := fun k hk ↦ by
      have hkm : k + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp
        (Finset.mem_filter.mp hk).1))
      have hjk : j₀ ≤ k + 1 := (Nat.not_lt.mp (Finset.mem_filter.mp hk).2).trans (Nat.le_succ k)
      have hbd1 := hsplit (k + 1) (m + 1) hkm
      rw [max_eq_left hjk] at hbd1
      have hprod_eq : ∏ l ∈ Finset.Ico (k + 1) (m + 1), (1 - a l * lam_m) =
          ∏ l ∈ Finset.Ico (k + 1) (m + 1), |1 - a l * lam_m| :=
        Finset.prod_congr rfl fun l hl ↦
          (abs_of_nonneg (sub_nonneg.mpr (hj₀_m l (hjk.trans (Finset.mem_Ico.mp hl).1)))).symm
      rw [hprod_eq] at hbd1
      have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCP_pos.le
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))).mpr hbd1
      rw [mul_pow, ← Finset.prod_pow] at hsq
      have hak_rpow : (a k) ^ (3 : ℝ) = (a k) ^ 3 := by
        simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num] using
          Real.rpow_natCast (a k) 3
      rw [hak_rpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hsq (pow_nonneg (stepSize_nonneg hC.le k) 3)
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun k ↦ ¬ k < j₀) (Finset.range (m + 1)))
      (f := fun k ↦ (∏ l ∈ Finset.Ico (k + 1) (m + 1), |1 - a l * lam_m| ^ 2) * (a k) ^ (3 : ℝ))
      (fun k _ _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
        (Real.rpow_nonneg (stepSize_nonneg hC.le k) 3))
    have hna_m := hMna m
    have hrpow2 : (a m) ^ ((3 : ℝ) - 1) = (a m) ^ 2 := by
      norm_num [Real.rpow_two]
    rw [hrpow2] at hna_m
    calc ∑ k ∈ (Finset.range (m + 1)).filter (fun k ↦ ¬ k < j₀),
            ‖stepTransProd a R (m + 1) (k + 1)‖ ^ 2 * (a k) ^ 3
        ≤ ∑ k ∈ (Finset.range (m + 1)).filter (fun k ↦ ¬ k < j₀),
            C_P ^ 2 * ((∏ l ∈ Finset.Ico (k + 1) (m + 1), |1 - a l * lam_m| ^ 2) *
              (a k) ^ (3 : ℝ)) := Finset.sum_le_sum hterm
      _ = C_P ^ 2 * ∑ k ∈ (Finset.range (m + 1)).filter (fun k ↦ ¬ k < j₀),
            (∏ l ∈ Finset.Ico (k + 1) (m + 1), |1 - a l * lam_m| ^ 2) * (a k) ^ (3 : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ C_P ^ 2 * ∑ k ∈ (Finset.range (m + 1)),
            (∏ l ∈ Finset.Ico (k + 1) (m + 1), |1 - a l * lam_m| ^ 2) * (a k) ^ (3 : ℝ) :=
          mul_le_mul_of_nonneg_left hsub (sq_nonneg C_P)
      _ ≤ C_P ^ 2 * (M_na * (a m) ^ 2) := mul_le_mul_of_nonneg_left hna_m (sq_nonneg C_P)
      _ = C_P ^ 2 * M_na * (a m) ^ 2 := by ring
  have hsum_le :
      ∑ k ∈ Finset.range (m + 1), ‖stepTransProd a R (m + 1) (k + 1)‖ ^ 2 * (a k) ^ 3 ≤
        M_tot * (a m) ^ 2 := by
    rw [hsum_split]; dsimp [M_tot]; linarith
  have ham_pos : 0 < a m := stepSize_pos hC m
  calc (1 / a m) * ∑ k ∈ Finset.range (m + 1),
          ‖stepTransProd a R (m + 1) (k + 1)‖ ^ 2 * (a k) ^ 3
      ≤ (1 / a m) * (M_tot * (a m) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr ham_pos.le)
    _ = M_tot * a m := by field_simp [ham_pos.ne']

private lemma noise_approx_pointwise_sq_le {d : ℕ}
    {K Kt Kts Bk Bstar : Matrix (Fin d) (Fin d) ℝ}
    {θ gf gk gs : EuclideanSpace ℝ (Fin d)}
    {dx S_sum γ_H Υ_H c_K C_rand : ℝ}
    (hγH : 0 < γ_H) (hΥH : 0 < Υ_H) (hcK : 0 < c_K) (hCrand : 0 < C_rand)
    (hdx : 0 ≤ dx) (hS_nn : 0 ≤ S_sum)
    (hdecomp : θ = ((1 - K) * Bk⁻¹).toEuclideanLin gf -
      ((1 - Kt) * Bk⁻¹).toEuclideanLin (gk - gs) -
      ((1 - Kt) * Bk⁻¹ - (1 - Kts) * Bstar⁻¹).toEuclideanLin gs)
    (h1K : ‖(1 : Matrix (Fin d) (Fin d) ℝ) - K‖ ≤ c_K)
    (h1Kt : ‖(1 : Matrix (Fin d) (Fin d) ℝ) - Kt‖ ≤ c_K)
    (hBk_inv : ‖Bk⁻¹‖ ≤ 1 / γ_H) (hBstar_inv : ‖Bstar⁻¹‖ ≤ 1 / γ_H)
    (hinv_diff : ‖Bk⁻¹ - Bstar⁻¹‖ ≤ (1 / γ_H ^ 2) * ‖Bk - Bstar‖)
    (hKt_diff : ‖Kt - Kts‖ ≤ C_rand * ‖Bk - Bstar‖ * (1 + S_sum))
    (hgf : ‖gf‖ ≤ Υ_H * dx) (hgs_diff : ‖gk - gs‖ ≤ Υ_H * dx) :
    ‖θ‖ ^ 2 ≤
      (2 * (2 * (c_K * Υ_H / γ_H)) ^ 2) * dx ^ 2 +
      (2 * (c_K / γ_H ^ 2 + C_rand / γ_H) ^ 2) *
        (‖Bk - Bstar‖ ^ 2 * (‖gs‖ ^ 2 * (1 + S_sum) ^ 2)) := by
  have hI : ‖((1 - K) * Bk⁻¹).toEuclideanLin gf‖ ≤ (c_K * Υ_H / γ_H) * dx := by
    refine (((1 - K) * Bk⁻¹).l2_opNorm_mulVec gf).trans ?_
    have hmat : ‖(1 - K) * Bk⁻¹‖ ≤ c_K / γ_H :=
      (norm_mul_le _ _).trans <|
        (mul_le_mul h1K hBk_inv (norm_nonneg _) hcK.le).trans_eq (by ring)
    exact (mul_le_mul hmat hgf (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hII : ‖((1 - Kt) * Bk⁻¹).toEuclideanLin (gk - gs)‖ ≤ (c_K * Υ_H / γ_H) * dx := by
    refine (((1 - Kt) * Bk⁻¹).l2_opNorm_mulVec (gk - gs)).trans ?_
    have hmat : ‖(1 - Kt) * Bk⁻¹‖ ≤ c_K / γ_H :=
      (norm_mul_le _ _).trans <|
        (mul_le_mul h1Kt hBk_inv (norm_nonneg _) hcK.le).trans_eq (by ring)
    exact (mul_le_mul hmat hgs_diff (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hmat_diff : ‖(1 - Kt) * Bk⁻¹ - (1 - Kts) * Bstar⁻¹‖ ≤
      (c_K / γ_H ^ 2 + C_rand / γ_H) * ‖Bk - Bstar‖ * (1 + S_sum) := by
    have halg : (1 - Kt) * Bk⁻¹ - (1 - Kts) * Bstar⁻¹ =
        (1 - Kt) * (Bk⁻¹ - Bstar⁻¹) - (Kt - Kts) * Bstar⁻¹ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul]; abel
    rw [halg]
    have ht1 : ‖(1 - Kt) * (Bk⁻¹ - Bstar⁻¹)‖ ≤ (c_K / γ_H ^ 2) * ‖Bk - Bstar‖ :=
      (norm_mul_le _ _).trans <|
        (mul_le_mul h1Kt hinv_diff (norm_nonneg _) hcK.le).trans_eq (by ring)
    have ht2 : ‖(Kt - Kts) * Bstar⁻¹‖ ≤ (C_rand / γ_H) * ‖Bk - Bstar‖ * (1 + S_sum) :=
      (norm_mul_le _ _).trans <|
        (mul_le_mul hKt_diff hBstar_inv (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h1_le : (c_K / γ_H ^ 2) * ‖Bk - Bstar‖ ≤
        (c_K / γ_H ^ 2) * ‖Bk - Bstar‖ * (1 + S_sum) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hIII : ‖((1 - Kt) * Bk⁻¹ - (1 - Kts) * Bstar⁻¹).toEuclideanLin gs‖ ≤
      (c_K / γ_H ^ 2 + C_rand / γ_H) * ‖Bk - Bstar‖ * (1 + S_sum) * ‖gs‖ :=
    (((1 - Kt) * Bk⁻¹ - (1 - Kts) * Bstar⁻¹).l2_opNorm_mulVec gs).trans
      (mul_le_mul_of_nonneg_right hmat_diff (norm_nonneg _))
  have hnorm : ‖θ‖ ≤ (2 * (c_K * Υ_H / γ_H)) * dx +
      (c_K / γ_H ^ 2 + C_rand / γ_H) * ‖Bk - Bstar‖ * (1 + S_sum) * ‖gs‖ := by
    rw [hdecomp]
    have htri := (norm_sub_le (((1 - K) * Bk⁻¹).toEuclideanLin gf -
        ((1 - Kt) * Bk⁻¹).toEuclideanLin (gk - gs))
      (((1 - Kt) * Bk⁻¹ - (1 - Kts) * Bstar⁻¹).toEuclideanLin gs)).trans
      (add_le_add (norm_sub_le (((1 - K) * Bk⁻¹).toEuclideanLin gf)
        (((1 - Kt) * Bk⁻¹).toEuclideanLin (gk - gs))) le_rfl)
    linarith
  set p := (2 * (c_K * Υ_H / γ_H)) * dx
  set q := (c_K / γ_H ^ 2 + C_rand / γ_H) * ‖Bk - Bstar‖ * (1 + S_sum) * ‖gs‖
  have hp_nn : 0 ≤ p := by dsimp [p]; positivity
  have hq_nn : 0 ≤ q := by dsimp [q]; positivity
  have hsq1 : ‖θ‖ ^ 2 ≤ (p + q) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg hp_nn hq_nn)).mpr hnorm
  have hsq2 : (p + q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := by nlinarith [sq_nonneg (p - q)]
  have hp2 : 2 * p ^ 2 = (2 * (2 * (c_K * Υ_H / γ_H)) ^ 2) * dx ^ 2 := by dsimp [p]; ring
  have hq2 : 2 * q ^ 2 = (2 * (c_K / γ_H ^ 2 + C_rand / γ_H) ^ 2) *
      (‖Bk - Bstar‖ ^ 2 * (‖gs‖ ^ 2 * (1 + S_sum) ^ 2)) := by dsimp [q]; ring
  linarith

private lemma covTermL1Hat_second_moment_le {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    {P : Measure[m0] Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0} {C_φ φ C_θ M_tr : ℝ}
    (hCφ : 0 < C_φ) (hCθ : 0 < C_θ) {R : Matrix (Fin d) (Fin d) ℝ}
    {θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hMD_hat : IsMartingaleDifference θ_hat ℱ P)
    (hθ_int : ∀ k, Integrable (fun ω ↦ ‖θ_hat k ω‖ ^ 2) P)
    (hθ_rate : ∀ k, ∫ ω, ‖θ_hat k ω‖ ^ 2 ∂P ≤ C_θ * stepSize C_φ φ k)
    (hMtr_bd : ∀ m : ℕ, (1 / stepSize C_φ φ m) * ∑ k ∈ Finset.range (m + 1),
      ‖stepTransProd (stepSize C_φ φ) R (m + 1) (k + 1)‖ ^ 2 * (stepSize C_φ φ k) ^ 3 ≤
      M_tr * stepSize C_φ φ m)
    {L_hat : Ω → EuclideanSpace ℝ (Fin d)} {i : ℕ} (hi : 1 ≤ i)
    (hL_eq : L_hat = fun ω ↦ (1 / Real.sqrt (stepSize C_φ φ (i - 1))) •
      ∑ k ∈ Finset.range i, stepSize C_φ φ k •
        (stepTransProd (stepSize C_φ φ) R i (k + 1)).toEuclideanLin (θ_hat k ω)) :
    StronglyMeasurable[m0] L_hat ∧
      Integrable (fun ω ↦ ‖L_hat ω‖ ^ 2) P ∧
      ∫ ω, ‖L_hat ω‖ ^ 2 ∂P ≤ (C_θ * M_tr) * stepSize C_φ φ (i - 1) := by
  let a : ℕ → ℝ := stepSize C_φ φ
  let L : ℕ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun k ↦ (a k • stepTransProd a R i (k + 1)).toEuclideanLin.toContinuousLinearMap
  let D : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ L k (θ_hat k ω)
  have hMD_D : IsMartingaleDifference D ℱ P := isMartingaleDifference_clm hMD_hat L
  have hD_L2 : ∀ k, MemLp (D k) 2 P := fun k ↦ by
    have hθ_L2 : MemLp (θ_hat k) 2 P :=
      (memLp_two_iff_integrable_sq_norm
        ((hMD_hat.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable).mpr
        (hθ_int k)
    exact (L k).comp_memLp' hθ_L2
  have hcov_eq : L_hat = fun ω ↦ (1 / Real.sqrt (a (i - 1))) • martingaleSum D i ω := by
    rw [hL_eq]
    funext ω
    rw [martingaleSum_def]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change a k • (stepTransProd a R i (k + 1)).toEuclideanLin (θ_hat k ω) =
      (a k • stepTransProd a R i (k + 1)).toEuclideanLin (θ_hat k ω)
    rw [map_smul, LinearMap.smul_apply]
  have hsum_eq : martingaleSum D i = fun ω ↦ ∑ k ∈ Finset.range i, D k ω :=
    funext fun ω ↦ martingaleSum_def D i ω
  have hcov_sm : StronglyMeasurable[m0] L_hat := by
    rw [hcov_eq, hsum_eq]
    exact (Finset.stronglyMeasurable_fun_sum (Finset.range i) fun k _ ↦
      (hMD_D.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).const_smul
        (1 / Real.sqrt (a (i - 1)))
  have hsum_L2 : MemLp (martingaleSum D i) 2 P := by
    rw [hsum_eq]; exact memLp_finsetSum (Finset.range i) fun k _ ↦ hD_L2 k
  have hcov_L2 : MemLp L_hat 2 P := by
    rw [hcov_eq]; exact hsum_L2.const_smul (1 / Real.sqrt (a (i - 1)))
  have hcov_sq_int : Integrable (fun ω ↦ ‖L_hat ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hcov_sm.aestronglyMeasurable).mp hcov_L2
  refine ⟨hcov_sm, hcov_sq_int, ?_⟩
  have hnorm_sq : ∀ ω, ‖L_hat ω‖ ^ 2 = (1 / a (i - 1)) * ‖martingaleSum D i ω‖ ^ 2 := fun ω ↦ by
    rw [hcov_eq, norm_smul, mul_pow,
      Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)), _root_.one_div_pow,
      Real.sq_sqrt (stepSize_nonneg hCφ.le (i - 1))]
  simp_rw [hnorm_sq]
  rw [integral_const_mul, hMD_D.integral_norm_martingaleSum_sq_eq hD_L2 i]
  have hterm_le : ∀ k ∈ Finset.range i, ∫ ω, ‖D k ω‖ ^ 2 ∂P ≤
      C_θ * (‖stepTransProd a R i (k + 1)‖ ^ 2 * (a k) ^ 3) := fun k _ ↦ by
    have hDk_int : Integrable (fun ω ↦ ‖D k ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm
        ((hMD_D.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable).mp (hD_L2 k)
    have hpt : ∀ ω, ‖D k ω‖ ^ 2 ≤ ((a k) ^ 2 * ‖stepTransProd a R i (k + 1)‖ ^ 2) *
        ‖θ_hat k ω‖ ^ 2 := fun ω ↦ by
      have h1 : ‖D k ω‖ ≤ a k * ‖stepTransProd a R i (k + 1)‖ * ‖θ_hat k ω‖ := by
        change ‖(a k • stepTransProd a R i (k + 1)).toEuclideanLin (θ_hat k ω)‖ ≤ _
        rw [map_smul, LinearMap.smul_apply, norm_smul,
          Real.norm_of_nonneg (stepSize_nonneg hCφ.le k), mul_assoc]
        exact mul_le_mul_of_nonneg_left ((stepTransProd a R i (k + 1)).l2_opNorm_mulVec _)
          (stepSize_nonneg hCφ.le k)
      calc ‖D k ω‖ ^ 2
          ≤ (a k * ‖stepTransProd a R i (k + 1)‖ * ‖θ_hat k ω‖) ^ 2 :=
            (sq_le_sq₀ (norm_nonneg _) (by
              have := stepSize_nonneg (φ := φ) hCφ.le k; positivity)).mpr h1
        _ = ((a k) ^ 2 * ‖stepTransProd a R i (k + 1)‖ ^ 2) * ‖θ_hat k ω‖ ^ 2 := by ring
    calc ∫ ω, ‖D k ω‖ ^ 2 ∂P
        ≤ ∫ ω, ((a k) ^ 2 * ‖stepTransProd a R i (k + 1)‖ ^ 2) * ‖θ_hat k ω‖ ^ 2 ∂P :=
          integral_mono hDk_int ((hθ_int k).const_mul _) hpt
      _ = ((a k) ^ 2 * ‖stepTransProd a R i (k + 1)‖ ^ 2) * ∫ ω, ‖θ_hat k ω‖ ^ 2 ∂P :=
          integral_const_mul _ _
      _ ≤ ((a k) ^ 2 * ‖stepTransProd a R i (k + 1)‖ ^ 2) * (C_θ * a k) :=
          mul_le_mul_of_nonneg_left (hθ_rate k) (by positivity)
      _ = C_θ * (‖stepTransProd a R i (k + 1)‖ ^ 2 * (a k) ^ 3) := by ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  rw [Nat.succ_sub_one]
  calc (1 / a m) * ∑ k ∈ Finset.range (m + 1), ∫ ω, ‖D k ω‖ ^ 2 ∂P
      ≤ (1 / a m) * ∑ k ∈ Finset.range (m + 1),
          C_θ * (‖stepTransProd a R (m + 1) (k + 1)‖ ^ 2 * (a k) ^ 3) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le)
          (one_div_nonneg.mpr (stepSize_nonneg hCφ.le m))
    _ = C_θ * ((1 / a m) * ∑ k ∈ Finset.range (m + 1),
          ‖stepTransProd a R (m + 1) (k + 1)‖ ^ 2 * (a k) ^ 3) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ C_θ * (M_tr * a m) := mul_le_mul_of_nonneg_left (hMtr_bd m) hCθ.le
    _ = (C_θ * M_tr) * a m := by ring

end PrivateHelpers

/-! ### 2. Lemma B.14 (`\label{appen:A4:lem5}`): Residual Noise Approximation Error -/

section LemmaB14

/-- **Lemma B.14 (`\label{appen:A4:lem5}`, `appendix.tex:1787–1792, 1803–1861`)**:
under the hypotheses of Theorem 4.5 / Lemma 4.5, the residual martingale noise
$\hat{\boldsymbol{\theta}}_k = \boldsymbol{\theta}_k - \tilde{\boldsymbol{\theta}}_k$ is
square-integrable and satisfies
$\mathbb{E}[\|\hat{\boldsymbol{\theta}}_k\|^2] \le C (\mathbb{E}[\|x_k - x^\star\|^2] +
\mathbb{E}[\|B_k - B^\star\|^2])$ uniformly in $k$. -/
theorem lemma_noise_approx_error_sq {Ω Ξ : Type*} {m0 : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {d s τ : ℕ} {P : Measure[m0] Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {μ_ξ : Measure Ξ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ}
    {γ_H Υ_H Υ_L C_g1 C_g2 C_H1 C_H2 γ_S Υ_S C_φ φ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    {ξ : ℕ → Ω → Ξ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 4 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 2)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∃ C > 0, ∀ k,
      Integrable (fun ω ↦ ‖newtonNoise μ_S τ f x g B S k ω -
        stationaryNewtonNoise μ_S τ H F xStar ξ S k ω‖ ^ 2) P ∧
      ∫ ω, ‖newtonNoise μ_S τ f x g B S k ω -
        stationaryNewtonNoise μ_S τ H F xStar ξ S k ω‖ ^ 2 ∂P ≤
        C * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P + ∫ ω, ‖B k ω - H xStar‖ ^ 2 ∂P) := by
  have : IsProbabilityMeasure μ_ξ := hModel.1
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hf := hModel.2.1.1
  have hγH : 0 < γ_H := hf.1
  have hΥH : 0 < Υ_H := hγH.trans hf.2.1
  have hγS : 0 < γ_S := hSketch.2.1
  obtain ⟨hB₀s, hSketch1, hZstar_lo, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    lemma45_resOp_and_sketch_props hModel hxStar hGrad hHess hSketch htraj hB₀ hCφ hφ1 hφ2
      hx0 hτ hτ_cond
  have hH_est : ∀ t ω, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H_est t ω ∧
      H_est t ω ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    fun t ω ↦ (hModel.hessianEst_bounds t ω).2
  have hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t) := fun t ↦ (hHess.2.2.2 t).2.1.measurable
  have hx_meas : ∀ t, Measurable[ℱ t] (x t) := fun t ↦
    htraj.measurable_iterate (fun i ↦ (hGrad.2.2.2 i).2.1.measurable) hH_meas
      (fun i j ↦ (hSketch.2.2.2.2.2.2 i).2.2.1 j) t
  have hB_meas : ∀ t, Measurable[ℱ t] (B t) := fun t ↦ htraj.measurable_hessianAvg hH_meas t
  have hB_bounds : ∀ k ω, (B k ω).IsSymm ∧ γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B k ω ∧
      B k ω ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ∧ (B k ω).PosDef ∧ IsUnit (B k ω) ∧
      ‖B k ω‖ ≤ Υ_H ∧ ‖(B k ω)⁻¹‖ ≤ 1 / γ_H ∧
      ‖(B k ω)⁻¹ - (H xStar)⁻¹‖ ≤ (1 / γ_H ^ 2) * ‖B k ω - H xStar‖ := fun k ω ↦ by
    have hb := hessianAvg_bounds hγH hf.2.1.le hB₀s hB₀ (fun i ↦ hModel.hessianEst_bounds i ω) k
    rw [← htraj.2.1 k ω] at hb
    exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
      hb.2.2.2.2.2.2.2 (H xStar) (hf.2.2.2.2.1 xStar).1⟩
  have hInt_c : Integrable (fun M : Matrix (Fin d) (Fin s) ℝ ↦ ‖M‖ * ‖M.pinv‖) μ_S := by
    simpa only [Real.rpow_one] using hSketch1.2.2.2.2.1
  have hΥ_c : (∫ M : Matrix (Fin d) (Fin s) ℝ, ‖M‖ * ‖M.pinv‖ ∂μ_S) ≤ 1 + Υ_S := by
    simpa only [Real.rpow_one] using hSketch1.2.2.2.2.2.1
  obtain ⟨C_rand, hCrand_pos, hCrand_bd⟩ :=
    norm_sketchMarginalOpOfTuple_sub_le hγH hγS hSketch1.2.2.1 hInt_c hΥ_c τ
  let π : Measure (Fin τ → Matrix (Fin d) (Fin s) ℝ) := Measure.pi (fun _ : Fin τ ↦ μ_S)
  have hS_pi := integrable_sketchCondSum_sq_pi (τ := τ) hSketch.2.2.2.2.1
  have hg_L2 := hModel.memLp_two_grad_xStar hGrad (by norm_num) htraj.1
  have hf1_m : Measurable (fun z : Ξ ↦ ‖gradient (fun u ↦ F u z) xStar‖ ^ 2) :=
    (hModel.2.2.1.comp ((measurable_const (a := xStar)).prodMk measurable_id)).norm.pow_const 2
  have hf1_int : Integrable (fun z : Ξ ↦ ‖gradient (fun u ↦ F u z) xStar‖ ^ 2) μ_ξ :=
    (memLp_two_iff_integrable_sq_norm hg_L2.aestronglyMeasurable).mp hg_L2
  let f₁ : Ξ → ℝ := fun z ↦ ‖gradient (fun u ↦ F u z) xStar‖ ^ 2
  let f₂ : (Fin τ → Matrix (Fin d) (Fin s) ℝ) → ℝ :=
    fun S_tup ↦ (1 + ∑ j : Fin τ, ‖S_tup j‖ * ‖(S_tup j).pinv‖) ^ 2
  let Φ : Ξ × (Fin τ → Matrix (Fin d) (Fin s) ℝ) → ℝ := fun p ↦ f₁ p.1 * f₂ p.2
  have hΦ_m : Measurable Φ := (hf1_m.comp measurable_fst).mul (hS_pi.1.comp measurable_snd)
  have hΦ_int : Integrable Φ (μ_ξ.prod π) := hf1_int.mul_prod hS_pi.2
  set C_V : ℝ := (∫ z, f₁ z ∂μ_ξ) * (∫ S_tup, f₂ S_tup ∂π)
  have hCV_nn : 0 ≤ C_V :=
    mul_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
  set c_K : ℝ := 1 + sketchOpBound γ_S τ
  have hcK_pos : 0 < c_K := by linarith [sketchOpBound_nonneg γ_S τ]
  set A₁ : ℝ := 2 * (c_K * Υ_H / γ_H)
  set A₃ : ℝ := c_K / γ_H ^ 2 + C_rand / γ_H
  have hA1_pos : 0 < A₁ := by dsimp [A₁]; positivity
  have hA3_pos : 0 < A₃ := by dsimp [A₃]; positivity
  set C_tot : ℝ := max (2 * A₁ ^ 2) (2 * A₃ ^ 2 * C_V)
  have hCtot_pos : 0 < C_tot := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hMD_newton := isMartingaleDifference_newtonNoise hf hGrad hSketch hx_meas hB_meas hH_meas
    (fun k ↦ Eventually.of_forall fun ω ↦ (hB_bounds k ω).1)
    (fun k ↦ Eventually.of_forall fun ω ↦ (hB_bounds k ω).2.1)
  have hMD_stat := (isMartingaleDifference_stationaryNewtonNoise hModel hSketch hxStar hZstar_lo).1
  refine ⟨C_tot, hCtot_pos, fun k ↦ ?_⟩
  let θ_hat : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ newtonNoise μ_S τ f x g B S k ω - stationaryNewtonNoise μ_S τ H F xStar ξ S k ω
  have hθ_sm : StronglyMeasurable[m0] θ_hat :=
    ((hMD_newton.stronglyMeasurable_succ k).sub (hMD_stat.stronglyMeasurable_succ k)).mono
      (ℱ.le (k + 1))
  let U : Ω → ℝ := fun ω ↦ ‖B k ω - H xStar‖ ^ 2
  have hU_m : Measurable[ℱ k] U := by
    let _ : MeasurableSpace Ω := ℱ k
    exact (measurable_mat_sub (hB_meas k) measurable_const).norm.pow_const 2
  have hU_m0 : Measurable[m0] U := hU_m.mono (ℱ.le k) le_rfl
  have hU_int : Integrable U P := by
    refine (integrable_const ((Υ_H + ‖H xStar‖) ^ 2)).mono' hU_m0.aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
      ((norm_sub_le _ _).trans (add_le_add (hB_bounds k ω).2.2.2.2.2.1 le_rfl))
  let pair : Ω → Ξ × (Fin τ → Matrix (Fin d) (Fin s) ℝ) :=
    fun ω ↦ (ξ k ω, fun j : Fin τ ↦ S k j ω)
  have hpair_m0 : Measurable[m0] pair :=
    ((hModel.2.2.2.2.2.2 k).1.mono (ℱ.le (k + 1)) le_rfl).prodMk
      (Measurable.of_eval fun j ↦ ((hSketch.2.2.2.2.2.2 k).2.2.1 j).mono (ℱ.le (k + 1)) le_rfl)
  let V : Ω → ℝ := fun ω ↦ Φ (pair ω)
  have hV_m0 : Measurable[m0] V := hΦ_m.comp hpair_m0
  obtain ⟨hlaw_k, hind_k⟩ := hModel.law_and_indep_innovation hSketch k
  have hV_int : Integrable V P := by
    have hi := hΦ_int
    rw [← hlaw_k] at hi
    exact (integrable_map_measure hΦ_m.aestronglyMeasurable hpair_m0.aemeasurable).mp hi
  have hV_eq : ∫ ω, V ω ∂P = C_V := by
    change ∫ ω, Φ (pair ω) ∂P = C_V
    rw [← integral_map hpair_m0.aemeasurable hΦ_m.aestronglyMeasurable, hlaw_k]
    exact integral_prod_mul f₁ f₂
  have hUV_indep : U ⟂ᵢ[P] V := by
    have hle_V : MeasurableSpace.comap V inferInstance ≤
        MeasurableSpace.comap pair inferInstance := by
      change MeasurableSpace.comap (Φ ∘ pair) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_iff_comap_le.mp hΦ_m)
    exact (indep_of_indep_of_le_right (indep_of_indep_of_le_left hind_k hle_V)
      (measurable_iff_comap_le.mp hU_m)).symm
  have hUV_int : Integrable (fun ω ↦ U ω * V ω) P := hUV_indep.integrable_mul hU_int hV_int
  have hUV_eq : ∫ ω, U ω * V ω ∂P = (∫ ω, U ω ∂P) * C_V := by
    rw [hUV_indep.integral_fun_mul_eq_mul_integral hU_m0.aestronglyMeasurable
      hV_m0.aestronglyMeasurable, hV_eq]
  have hx4_int := (integrable_iterate_pow_four_and_objGap_sq hf hxStar hGrad hSketch htraj hB₀
    hH_est hH_meas hx0 k).1
  have hx2_int : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) P := by
    refine ((integrable_const (1 : ℝ)).add hx4_int).mono'
      ((((hx_meas k).mono (ℱ.le k) le_rfl).sub measurable_const).norm.pow_const
        2).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
    nlinarith [sq_nonneg (‖x k ω - xStar‖ ^ 2 - 1)]
  have hpt_ae : ∀ᵐ ω ∂P, ‖θ_hat ω‖ ^ 2 ≤
      (2 * A₁ ^ 2) * ‖x k ω - xStar‖ ^ 2 + (2 * A₃ ^ 2) * (U ω * V ω) := by
    filter_upwards [(hSketch.2.2.2.2.2.2 k).2.2.2.2] with ω hZ_k
    have hb := hB_bounds k ω
    have hg_eq := (hModel.2.2.2.2.2.2 k).2.2.2.2.1 ω
    have hdecomp := newtonNoise_sub_stationary_eq (μ_S := μ_S) (τ := τ) (f := f) (H := H)
      (F := F) (xStar := xStar) (ξ := ξ) (x := x) (g := g) (B := B) (S := S) hb.2.2.2.2.1 hg_eq
    set S_sum := ∑ j : Fin τ, ‖S k j ω‖ * ‖(S k j ω).pinv‖
    have hS_nn : 0 ≤ S_sum := Finset.sum_nonneg fun _ _ ↦ by positivity
    have h1K : ‖(1 : Matrix (Fin d) (Fin d) ℝ) - sketchExpectedMarginalOp μ_S τ (B k ω)‖ ≤ c_K :=
      (norm_sub_le _ _).trans <| add_le_add Matrix.l2_opNorm_one_le <|
        (norm_sketchExpectedMarginalOp_le hb.1 hγS hZ_k τ).trans_eq (sketchOpBound_def γ_S τ).symm
    have h1Kt : ‖(1 : Matrix (Fin d) (Fin d) ℝ) -
        sketchMarginalOpOfTuple μ_S τ (B k ω) (fun j ↦ S k j ω)‖ ≤ c_K :=
      (norm_sub_le _ _).trans <| add_le_add Matrix.l2_opNorm_one_le <|
        (norm_sketchMarginalOpOfTuple_le hb.1 hγS hZ_k τ _).trans_eq (sketchOpBound_def γ_S τ).symm
    have hgf : ‖gradient f (x k ω)‖ ≤ Υ_H * ‖x k ω - xStar‖ := by
      have h1 := gradient_lipschitz hf xStar (x k ω)
      rwa [hxStar, sub_zero] at h1
    have hgs_diff : ‖gradient (fun u ↦ F u (ξ k ω)) (x k ω) -
        gradient (fun u ↦ F u (ξ k ω)) xStar‖ ≤ Υ_H * ‖x k ω - xStar‖ :=
      hModel.2.1.gradient_realization_lipschitz (ξ k ω) xStar (x k ω)
    have hKt_diff : ‖sketchMarginalOpOfTuple μ_S τ (B k ω) (fun j ↦ S k j ω) -
        sketchMarginalOpOfTuple μ_S τ (H xStar) (fun j ↦ S k j ω)‖ ≤
        C_rand * ‖B k ω - H xStar‖ * (1 + S_sum) :=
      hCrand_bd (B k ω) (H xStar) hb.1 (hf.2.2.2.1.2 xStar).2 hb.2.1 (hf.2.2.2.2.1 xStar).1
        hZ_k hZstar_lo (fun j ↦ S k j ω)
    have hBstar_inv : ‖(H xStar)⁻¹‖ ≤ 1 / γ_H :=
      norm_inv_le_of_smul_one_le hγH (hf.2.2.2.2.1 xStar).1
    exact noise_approx_pointwise_sq_le hγH hΥH hcK_pos hCrand_pos (norm_nonneg _) hS_nn
      hdecomp h1K h1Kt hb.2.2.2.2.2.2.1 hBstar_inv hb.2.2.2.2.2.2.2 hKt_diff hgf hgs_diff
  have hdom_int : Integrable (fun ω ↦ (2 * A₁ ^ 2) * ‖x k ω - xStar‖ ^ 2 +
      (2 * A₃ ^ 2) * (U ω * V ω)) P :=
    (hx2_int.const_mul _).add (hUV_int.const_mul _)
  have hθ2_int : Integrable (fun ω ↦ ‖θ_hat ω‖ ^ 2) P :=
    hdom_int.mono' (hθ_sm.norm.pow 2).aestronglyMeasurable (by
      filter_upwards [hpt_ae] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
  refine ⟨hθ2_int, ?_⟩
  have hint_le := integral_mono_ae hθ2_int hdom_int hpt_ae
  rw [integral_add (hx2_int.const_mul _) (hUV_int.const_mul _),
    integral_const_mul, integral_const_mul, hUV_eq] at hint_le
  have hx_nn : 0 ≤ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ ∫ ω, ‖B k ω - H xStar‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hc1 : 2 * A₁ ^ 2 ≤ C_tot := le_max_left _ _
  have hc2 : 2 * A₃ ^ 2 * C_V ≤ C_tot := le_max_right _ _
  calc ∫ ω, ‖θ_hat ω‖ ^ 2 ∂P
      ≤ (2 * A₁ ^ 2) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P +
          (2 * A₃ ^ 2 * C_V) * ∫ ω, ‖B k ω - H xStar‖ ^ 2 ∂P := by
        linarith only [hint_le]
    _ ≤ C_tot * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P + C_tot * ∫ ω, ‖B k ω - H xStar‖ ^ 2 ∂P :=
        add_le_add (mul_le_mul_of_nonneg_right hc1 hx_nn) (mul_le_mul_of_nonneg_right hc2 hB_nn)
    _ = C_tot * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P + ∫ ω, ‖B k ω - H xStar‖ ^ 2 ∂P) := by ring

end LemmaB14

/-! ### 3. Lemma B.12 (`\label{appen:A4:lem4}`): Covariance Approximation Error Bound -/

section LemmaB12

/-- **Lemma B.12 (`\label{appen:A4:lem4}`, `appendix.tex:1613–1618, 1783–1799`)**:
under the hypotheses of Theorem 4.5 / Lemma 4.5, each residual covariance term
$\hat{\mathcal{L}}_{1,i}$ is square-integrable and
$\mathbb{E}[\|\frac{1}{t}\sum_{i=1}^t \hat{\mathcal{L}}_{1,i}\hat{\mathcal{L}}_{1,i}^\top\|]
\le \frac{1}{t}\sum_{i=1}^t \mathbb{E}[\|\hat{\mathcal{L}}_{1,i}\|^2] \le C \varphi_t$
for all $t \ge 1$. -/
theorem lemma_cov_approx_error_bound {Ω Ξ : Type*} {m0 : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {d s τ : ℕ} {P : Measure[m0] Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {μ_ξ : Measure Ξ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ}
    {γ_H Υ_H Υ_L C_g1 C_g2 C_H1 C_H2 γ_S Υ_S C_φ φ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    {ξ : ℕ → Ω → Ξ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 4 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 2)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    ∃ C > 0,
      (∀ i ≥ 1, Integrable (fun ω ↦ ‖covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω‖ ^ 2) P) ∧
      ∀ t : ℕ, 1 ≤ t →
        ∫ ω, ‖(1 / (t : ℝ)) •
          ∑ i ∈ Finset.Icc 1 t,
            Matrix.vecMulVec (covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω).ofLp
              (covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω).ofLp‖ ∂P ≤
          (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
            ∫ ω, ‖covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω‖ ^ 2 ∂P ∧
        (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
          ∫ ω, ‖covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω‖ ^ 2 ∂P ≤
          C * stepSize C_φ φ t := by
  have : IsProbabilityMeasure μ_ξ := hModel.1
  have : IsProbabilityMeasure μ_S := hSketch.1
  have hf := hModel.2.1.1
  have hγH : 0 < γ_H := hf.1
  have hφ0 : 0 < φ := by linarith
  obtain ⟨hB₀s, _, hZstar_lo, _, _, hR_symm, hlam_gt, hlam_le, hR_lo, hR_hi, _, _, _, _, _⟩ :=
    lemma45_resOp_and_sketch_props hModel hxStar hGrad hHess hSketch htraj hB₀ hCφ hφ1 hφ2
      hx0 hτ hτ_cond
  have hH_est : ∀ t ω, γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ H_est t ω ∧
      H_est t ω ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    fun t ω ↦ (hModel.hessianEst_bounds t ω).2
  have hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t) := fun t ↦ (hHess.2.2.2 t).2.1.measurable
  have hx_meas : ∀ t, Measurable[ℱ t] (x t) := fun t ↦
    htraj.measurable_iterate (fun i ↦ (hGrad.2.2.2 i).2.1.measurable) hH_meas
      (fun i j ↦ (hSketch.2.2.2.2.2.2 i).2.2.1 j) t
  have hB_meas : ∀ t, Measurable[ℱ t] (B t) := fun t ↦ htraj.measurable_hessianAvg hH_meas t
  have hMD_newton := isMartingaleDifference_newtonNoise hf hGrad hSketch hx_meas hB_meas hH_meas
    (fun k ↦ Eventually.of_forall fun ω ↦ by
      rw [htraj.2.1 k ω]
      exact (hessianAvg_bounds hγH hf.2.1.le hB₀s hB₀
        (fun i ↦ hModel.hessianEst_bounds i ω) k).1)
    (fun k ↦ Eventually.of_forall fun ω ↦ by
      rw [htraj.2.1 k ω]
      exact (hessianAvg_bounds hγH hf.2.1.le hB₀s hB₀
        (fun i ↦ hModel.hessianEst_bounds i ω) k).2.1)
  have hMD_stat := (isMartingaleDifference_stationaryNewtonNoise hModel hSketch hxStar hZstar_lo).1
  let θ_hat : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun k ω ↦ newtonNoise μ_S τ f x g B S k ω - stationaryNewtonNoise μ_S τ H F xStar ξ S k ω
  have hMD_hat : IsMartingaleDifference θ_hat ℱ P := by
    have heq : θ_hat = fun k ω ↦ newtonNoise μ_S τ f x g B S k ω +
        -(stationaryNewtonNoise μ_S τ H F xStar ξ S k ω) := by
      ext k ω; dsimp [θ_hat]; exact sub_eq_add_neg _ _
    rw [heq]; exact hMD_newton.add hMD_stat.neg
  obtain ⟨C_hat, hChat_pos, hhat_sq⟩ :=
    lemma_noise_approx_error_sq hModel hxStar hGrad hHess hSketch htraj hB₀ hCφ hφ1 hφ2
      hx0 hτ hτ_cond
  obtain ⟨M_x, hMx_pos, hMx_bd⟩ := second_moment_iterate_rate hf hxStar hGrad hSketch htraj hB₀
    hH_est hH_meas hCφ hφ0 hφ2 hx0 hτ hτ_cond
  obtain ⟨M_B, hMB_pos, hMB_bd⟩ := second_moment_hessianAvg_rate hf hxStar hGrad hHess hSketch
    htraj hB₀ hH_est hCφ hφ1 hφ2 hx0 hτ hτ_cond
  set C_θ : ℝ := C_hat * (M_x + M_B)
  have hCθ_pos : 0 < C_θ := mul_pos hChat_pos (add_pos hMx_pos hMB_pos)
  have hθ_rate : ∀ k, ∫ ω, ‖θ_hat k ω‖ ^ 2 ∂P ≤ C_θ * stepSize C_φ φ k := fun k ↦
    ((hhat_sq k).2).trans <| (mul_le_mul_of_nonneg_left
      (add_le_add (hMx_bd k) (hMB_bd k)) hChat_pos.le).trans_eq (by dsimp [C_θ]; ring)
  let R : Matrix (Fin d) (Fin d) ℝ := 1 - sketchExpectedMarginalOp μ_S τ (H xStar)
  let a : ℕ → ℝ := stepSize C_φ φ
  obtain ⟨M_tr, hMtr_pos, hMtr_bd⟩ := stepTransProd_sq_stepSize_cube_sum_bound hCφ hφ0 hφ2
    (by linarith : 0 < limitingResidualMinEig μ_S τ (H xStar)) hlam_le hR_symm hR_lo hR_hi
  obtain ⟨C_avg, hCavg_pos, hCavg_bd⟩ := avg_stepSize_le hCφ hφ0 hφ2
  have hL_props : ∀ i : ℕ, 1 ≤ i →
      StronglyMeasurable[m0] (covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i) ∧
      Integrable (fun ω ↦ ‖covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω‖ ^ 2) P ∧
      ∫ ω, ‖covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω‖ ^ 2 ∂P ≤
        (C_θ * M_tr) * a (i - 1) := fun i hi ↦
    covTermL1Hat_second_moment_le hCφ hCθ_pos hMD_hat (fun k ↦ (hhat_sq k).1) hθ_rate hMtr_bd hi
      (funext fun ω ↦ covTermL1Hat_def μ_S τ f H F xStar C_φ φ ξ x g B S i ω)
  refine ⟨C_θ * M_tr * C_avg, by positivity, fun i hi ↦ (hL_props i hi).2.1, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have h1 : ∫ ω, ‖(1 / (t : ℝ)) •
        ∑ i ∈ Finset.Icc 1 t,
          Matrix.vecMulVec (covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω).ofLp
            (covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω).ofLp‖ ∂P ≤
      (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
        ∫ ω, ‖covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω‖ ^ 2 ∂P := by
    have hsm_avg : StronglyMeasurable[m0] (fun ω ↦ ‖(1 / (t : ℝ)) •
        ∑ i ∈ Finset.Icc 1 t,
          Matrix.vecMulVec (covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω).ofLp
            (covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω).ofLp‖) :=
      ((Finset.stronglyMeasurable_fun_sum (Finset.Icc 1 t) fun i hi ↦
        continuous_vecMulVec_ofLp.comp_stronglyMeasurable
          (hL_props i (Finset.mem_Icc.mp hi).1).1).const_smul (1 / (t : ℝ))).norm
    have hpt : ∀ ω, ‖(1 / (t : ℝ)) •
          ∑ i ∈ Finset.Icc 1 t,
            Matrix.vecMulVec (covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω).ofLp
              (covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω).ofLp‖ ≤
        (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
          ‖covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω‖ ^ 2 := fun ω ↦ by
      rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr ht_pos.le)]
      refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr ht_pos.le)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ opNorm_vecMulVec_le _)
    have hrhs_int : Integrable (fun ω ↦ (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
        ‖covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω‖ ^ 2) P :=
      (integrable_finset_sum' (Finset.Icc 1 t) fun i hi ↦
        (hL_props i (Finset.mem_Icc.mp hi).1).2.1).const_mul _
    have hlhs_int : Integrable (fun ω ↦ ‖(1 / (t : ℝ)) •
        ∑ i ∈ Finset.Icc 1 t,
          Matrix.vecMulVec (covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω).ofLp
            (covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω).ofLp‖) P :=
      hrhs_int.mono' hsm_avg.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt ω)
    exact (integral_mono hlhs_int hrhs_int hpt).trans_eq <| by
      rw [integral_const_mul, integral_finset_sum' _ fun i hi ↦
        (hL_props i (Finset.mem_Icc.mp hi).1).2.1]
  have h2 : (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
        ∫ ω, ‖covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω‖ ^ 2 ∂P ≤
      (C_θ * M_tr * C_avg) * stepSize C_φ φ t := by
    have hsum_Icc : ∑ i ∈ Finset.Icc 1 t, a (i - 1) = ∑ m ∈ Finset.range t, a m := by
      refine Finset.sum_nbij' (fun i ↦ i - 1) (fun m ↦ m + 1) ?_ ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi; exact Finset.mem_range.mpr (by omega)
      · intro m hm; rw [Finset.mem_range] at hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i hi; rw [Finset.mem_Icc] at hi; omega
      · intro m _; omega
      · intro i _; rfl
    calc (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t,
            ∫ ω, ‖covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω‖ ^ 2 ∂P
        ≤ (1 / (t : ℝ)) * ∑ i ∈ Finset.Icc 1 t, (C_θ * M_tr) * a (i - 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦
            (hL_props i (Finset.mem_Icc.mp hi).1).2.2) (one_div_nonneg.mpr ht_pos.le)
      _ = (C_θ * M_tr) * ((1 / (t : ℝ)) * ∑ m ∈ Finset.range t, a m) := by
          rw [← Finset.mul_sum, hsum_Icc]; ring
      _ ≤ (C_θ * M_tr) * (C_avg * stepSize C_φ φ t) :=
          mul_le_mul_of_nonneg_left (hCavg_bd t ht) (by positivity)
      _ = (C_θ * M_tr * C_avg) * stepSize C_φ φ t := by ring
  exact ⟨h1, h2⟩

/-- Outer-product integrability helper for $\hat{\mathcal{L}}_{1,i} \hat{\mathcal{L}}_{1,i}^\top$
(`appendix.tex:1616, 1622`). -/
theorem integrable_covTermL1Hat_vecMulVec {Ω Ξ : Type*} {m0 : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {d s τ : ℕ} {P : Measure[m0] Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {μ_ξ : Measure Ξ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
    {HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ}
    {γ_H Υ_H Υ_L C_g1 C_g2 C_H1 C_H2 γ_S Υ_S C_φ φ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {B₀ : Matrix (Fin d) (Fin d) ℝ}
    {ξ : ℕ → Ω → Ξ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ}
    {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g 4 C_g1 C_g2)
    (hHess : HessNoiseMomentBound P ℱ H xStar x H_est 4 C_H1 C_H2)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 2)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀ : γ_H • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B₀ ∧ B₀ ≤ Υ_H • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 4) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H))
    (i : ℕ) :
    Integrable (fun ω ↦
      Matrix.vecMulVec (covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω).ofLp
        (covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S i ω).ofLp) P := by
  cases i with
  | zero =>
    have h0 : (fun ω ↦ Matrix.vecMulVec (covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S 0 ω).ofLp
        (covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S 0 ω).ofLp) = 0 := by
      ext ω p q
      simp [covTermL1Hat_def]
    rw [h0]; exact integrable_zero _ _ _
  | succ m =>
    have : IsProbabilityMeasure μ_S := hSketch.1
    have hf := hModel.2.1.1
    obtain ⟨hB₀s, _, hZstar_lo, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
      lemma45_resOp_and_sketch_props hModel hxStar hGrad hHess hSketch htraj hB₀ hCφ hφ1 hφ2
        hx0 hτ hτ_cond
    have hH_meas : ∀ t, Measurable[ℱ (t + 1)] (H_est t) := fun t ↦ (hHess.2.2.2 t).2.1.measurable
    have hx_meas : ∀ t, Measurable[ℱ t] (x t) := fun t ↦
      htraj.measurable_iterate (fun j ↦ (hGrad.2.2.2 j).2.1.measurable) hH_meas
        (fun j r ↦ (hSketch.2.2.2.2.2.2 j).2.2.1 r) t
    have hB_meas : ∀ t, Measurable[ℱ t] (B t) := fun t ↦ htraj.measurable_hessianAvg hH_meas t
    have hMD_newton := isMartingaleDifference_newtonNoise hf hGrad hSketch hx_meas hB_meas hH_meas
      (fun k ↦ Eventually.of_forall fun ω ↦ by
        rw [htraj.2.1 k ω]
        exact (hessianAvg_bounds hf.1 hf.2.1.le hB₀s hB₀
          (fun j ↦ hModel.hessianEst_bounds j ω) k).1)
      (fun k ↦ Eventually.of_forall fun ω ↦ by
        rw [htraj.2.1 k ω]
        exact (hessianAvg_bounds hf.1 hf.2.1.le hB₀s hB₀
          (fun j ↦ hModel.hessianEst_bounds j ω) k).2.1)
    have hMD_stat :=
      (isMartingaleDifference_stationaryNewtonNoise hModel hSketch hxStar hZstar_lo).1
    have hsm : StronglyMeasurable[m0]
        (covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S (m + 1)) := by
      rw [show covTermL1Hat μ_S τ f H F xStar C_φ φ ξ x g B S (m + 1) =
          fun ω ↦ (1 / Real.sqrt (stepSize C_φ φ m)) •
            ∑ k ∈ Finset.range (m + 1), stepSize C_φ φ k •
              (stepTransProd (stepSize C_φ φ)
                (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) (m + 1) (k + 1)).toEuclideanLin
                (newtonNoise μ_S τ f x g B S k ω -
                  stationaryNewtonNoise μ_S τ H F xStar ξ S k ω) from
        funext fun ω ↦ by rw [covTermL1Hat_def]; simp]
      exact (Finset.stronglyMeasurable_fun_sum (Finset.range (m + 1)) fun k _ ↦
        (((stepTransProd (stepSize C_φ φ)
            (1 - sketchExpectedMarginalOp μ_S τ (H xStar)) (m + 1) (k + 1)
            ).toEuclideanLin.toContinuousLinearMap.continuous.comp_stronglyMeasurable
          (((hMD_newton.stronglyMeasurable_succ k).sub
            (hMD_stat.stronglyMeasurable_succ k)).mono (ℱ.le (k + 1)))).const_smul
              (stepSize C_φ φ k))).const_smul (1 / Real.sqrt (stepSize C_φ φ m))
    obtain ⟨_, _, hsq_int, _⟩ := lemma_cov_approx_error_bound hModel hxStar hGrad hHess hSketch
      htraj hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond
    exact (hsq_int (m + 1) (Nat.succ_pos m)).mono'
      (continuous_vecMulVec_ofLp.comp_stronglyMeasurable hsm).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ opNorm_vecMulVec_le _)

end LemmaB12

end Papers.arxiv_2604_23436
