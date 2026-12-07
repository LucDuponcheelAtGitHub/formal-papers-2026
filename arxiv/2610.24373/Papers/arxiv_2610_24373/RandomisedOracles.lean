module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Ali Farzin, Yuen-Man Pun, Philipp
   Braun, Iman Shames, "Spherical-Design Oracles for Zeroth-Order Optimisation: Deterministic,
   Variance-Free Gradient Estimation", arXiv:2610.24373v1, https://arxiv.org/abs/2610.24373v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.VectorBallSmoothing
public import Papers.arxiv_2610_24373.Moments
public import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Error Analysis of Randomised Gaussian and Unit-Sphere Gradient Oracles

Section 5.1 and Appendix A of
`arXiv:2610.24373v1`: Gaussian/sphere moments & batch variance reduction, Propositions 7–10
(`prop_rand_error_G_*`, `prop_rand_error_S_*`), and Remark 4 (`rem_variance_floor_iid`,
`rademacher_variance_floor` over `TauCeti.Probability.rademacherMeasure`).
-/

public section

noncomputable section

open Finset MeasureTheory Metric ProbabilityTheory Set TauCeti TauCeti.Probability
open NonsmoothOptimization (uniformSphereBatchMeasure uniformSphereBatchMeasure_def
  integral_empiricalAvg_uniformSphereBatchMeasure integral_norm_sub_mean_sq_eq
  integral_norm_empiricalAvg_sub_mean_sq_uniformSphereBatchMeasure integral_norm_sub_mean_sq_le)
open scoped ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_24373

/-! ### 1. Second-Moment Vector Identities and i.i.d. Empirical-Average Variance Reduction -/

section MomentsAndBatch

private lemma integrable_inner_smul_stdGaussian {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪a, u⟫ • u)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  ((integrable_norm_pow_stdGaussian d 2).const_mul ‖a‖).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun u ↦ by
      rw [norm_smul, Real.norm_eq_abs, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm a u) (norm_nonneg u))

private lemma integrable_inner_sq_stdGaussian {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪a, u⟫ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  ((integrable_norm_pow_stdGaussian d 2).const_mul (‖a‖ ^ 2)).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a u) 2)

/-- Gaussian matrix-vector second-moment identity `\mathbb{E}[\langle a, u\rangle u] = a`. -/
theorem integral_inner_smul_stdGaussian {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    ∫ u : EuclideanSpace ℝ (Fin d), ⟪a, u⟫ • u ∂stdGaussian (EuclideanSpace ℝ (Fin d)) = a := by
  refine ext_inner_left ℝ fun b ↦ ?_
  rw [← integral_inner (integrable_inner_smul_stdGaussian a) b]
  have hsub : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪a + b, u⟫ ^ 2 - ⟪a, u⟫ ^ 2)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    (integrable_inner_sq_stdGaussian (a + b)).sub (integrable_inner_sq_stdGaussian a)
  simp_rw [show ∀ u : EuclideanSpace ℝ (Fin d), ⟪b, ⟪a, u⟫ • u⟫ =
      (2 : ℝ)⁻¹ * (⟪a + b, u⟫ ^ 2 - ⟪a, u⟫ ^ 2 - ⟪b, u⟫ ^ 2) from fun u ↦ by
    rw [real_inner_smul_right, inner_add_left]; ring]
  rw [integral_const_mul, integral_sub hsub (integrable_inner_sq_stdGaussian b),
    integral_sub (integrable_inner_sq_stdGaussian (a + b)) (integrable_inner_sq_stdGaussian a),
    integral_inner_sq_stdGaussian, integral_inner_sq_stdGaussian, integral_inner_sq_stdGaussian,
    norm_add_sq_real, real_inner_comm b a]; ring

private lemma sphere_integrable_of_cont {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    {g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → G} (hg : Continuous g) :
    Integrable g (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Uniform-sphere second-moment identity `\mathbb{E}[\langle a, v\rangle v] = d^{-1} a`. -/
theorem integral_inner_smul_uniformSphereMeasure {d : ℕ} (hd : 1 ≤ d)
    (a : EuclideanSpace ℝ (Fin d)) :
    ∫ v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ⟪a, (v : EuclideanSpace ℝ (Fin d))⟫ • (v : EuclideanSpace ℝ (Fin d))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = (d : ℝ)⁻¹ • a := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine (eq_inv_smul_iff₀ hd_ne).mpr (ext_inner_left ℝ fun b ↦ ?_)
  rw [real_inner_smul_right, ← integral_inner (sphere_integrable_of_cont (by fun_prop)) b,
    show (fun v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪b, ⟪a, (v : EuclideanSpace ℝ (Fin d))⟫ • (v : EuclideanSpace ℝ (Fin d))⟫) =
      fun v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪a, (v : EuclideanSpace ℝ (Fin d))⟫ * ⟪b, (v : EuclideanSpace ℝ (Fin d))⟫ from
      funext fun v ↦ by rw [real_inner_smul_right, mul_comm],
    integral_inner_mul_inner_uniformSphereMeasure a b, finrank_euclideanSpace_fin,
    real_inner_comm b a]
  field_simp [hd_ne]

private lemma integral_empiricalAvg_pi {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {d m : ℕ} (hm : 1 ≤ m)
    {Y : α → EuclideanSpace ℝ (Fin d)} (hY : Integrable Y ν) :
    ∫ u : Fin m → α, (m : ℝ)⁻¹ • ∑ j : Fin m, Y (u j) ∂Measure.pi (fun _ : Fin m ↦ ν) =
      ∫ x : α, Y x ∂ν := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmp (j : Fin m) := measurePreserving_eval (fun _ : Fin m ↦ ν) j
  have hev (j : Fin m) :
      ∫ u : Fin m → α, Y (u j) ∂Measure.pi (fun _ : Fin m ↦ ν) = ∫ x : α, Y x ∂ν :=
    (integral_map (measurable_pi_apply j).aemeasurable
      (by rw [(hmp j).map_eq]; exact hY.aestronglyMeasurable)).symm.trans (by rw [(hmp j).map_eq])
  rw [integral_smul, integral_finsetSum _ fun j _ ↦ by
    simpa only [Function.comp_def] using (hmp j).integrable_comp_of_integrable hY]
  simp_rw [hev, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hm_ne, one_smul]

private lemma integral_norm_sub_const_sq_eq {Ω H : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : Ω → H} (hX : MemLp X 2 ν) (a : H) :
    ∫ ω : Ω, ‖X ω - a‖ ^ 2 ∂ν =
      (∫ ω : Ω, ‖X ω - ∫ ω' : Ω, X ω' ∂ν‖ ^ 2 ∂ν) + ‖(∫ ω : Ω, X ω ∂ν) - a‖ ^ 2 := by
  have hvar := integral_norm_sub_mean_sq_eq (hX.sub (memLp_const a))
  simp [integral_sub (hX.integrable one_le_two) (integrable_const a),
    sub_sub_sub_cancel_right] at hvar; linarith

private lemma integral_norm_sum_mean_zero_sq_pi {α H : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {ξ : α → H} (hξ : MemLp ξ 2 ν) (hξ_mean : ∫ u, ξ u ∂ν = 0) (m : ℕ) :
    ∫ u : Fin m → α, ‖∑ j : Fin m, ξ (u j)‖ ^ 2 ∂Measure.pi (fun _ : Fin m ↦ ν) =
      (m : ℝ) * ∫ x : α, ‖ξ x‖ ^ 2 ∂ν := by
  induction m with
  | zero => simp
  | succ m ih =>
    let μm := Measure.pi (fun _ : Fin m ↦ ν)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0).symm
    let S : (Fin m → α) → H := fun w ↦ ∑ j : Fin m, ξ (w j)
    have hS_lp : MemLp S 2 μm := memLp_finsetSum Finset.univ fun j _ ↦
      hξ.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m ↦ ν) j)
    have hprod : MemLp (fun p : α × (Fin m → α) ↦ ξ p.1 + S p.2) 2 (ν.prod μm) :=
      (hξ.comp_measurePreserving measurePreserving_fst).add
        (hS_lp.comp_measurePreserving measurePreserving_snd)
    rw [← hmp.integral_comp e.symm.measurableEmbedding
        (fun u : Fin (m + 1) → α ↦ ‖∑ j : Fin (m + 1), ξ (u j)‖ ^ 2),
      show (fun p : α × (Fin m → α) ↦ ‖∑ j : Fin (m + 1), ξ (e.symm p j)‖ ^ 2) =
        fun p ↦ ‖ξ p.1 + S p.2‖ ^ 2 from funext fun ⟨u, w⟩ ↦ by simp [e, S, Fin.sum_univ_succ],
      integral_prod_symm _ hprod.norm.integrable_sq]
    simp_rw [fun w : Fin m → α ↦ by simpa only [sub_neg_eq_add, hξ_mean, sub_zero, zero_add,
      zero_sub, norm_neg] using integral_norm_sub_const_sq_eq hξ (-S w)]
    rw [integral_add (integrable_const _) hS_lp.norm.integrable_sq, integral_const, probReal_univ,
      one_smul, ih, Nat.cast_add, Nat.cast_one]; ring

private lemma integral_norm_empiricalAvg_sub_mean_sq_pi {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {d m : ℕ} (hm : 1 ≤ m)
    {Y : α → EuclideanSpace ℝ (Fin d)} (hY : MemLp Y 2 ν) :
    ∫ u : Fin m → α, ‖((m : ℝ)⁻¹ • ∑ j : Fin m, Y (u j)) - ∫ x : α, Y x ∂ν‖ ^ 2
        ∂Measure.pi (fun _ : Fin m ↦ ν) =
      (m : ℝ)⁻¹ * ∫ x : α, ‖Y x - ∫ x' : α, Y x' ∂ν‖ ^ 2 ∂ν := by
  set μY := ∫ x : α, Y x ∂ν; let Z : α → EuclideanSpace ℝ (Fin d) := fun x ↦ Y x - μY
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hZ : MemLp Z 2 ν := hY.sub (memLp_const μY)
  have hZ_mean : ∫ x : α, Z x ∂ν = 0 := by
    simp [Z, μY, integral_sub (hY.integrable one_le_two) (integrable_const _)]
  have hdiff (u : Fin m → α) :
      ((m : ℝ)⁻¹ • ∑ j : Fin m, Y (u j)) - μY = (m : ℝ)⁻¹ • ∑ j : Fin m, Z (u j) := by
    simp [Z, Finset.sum_sub_distrib, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, hm_ne]
  simp_rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)), mul_pow]
  rw [integral_const_mul, integral_norm_sum_mean_zero_sq_pi hZ hZ_mean m, ← mul_assoc]
  congr 1; field_simp [hm_ne]

/-- Unbiasedness of empirical mini-batch averages over `m` i.i.d. standard Gaussian draws. -/
theorem integral_empiricalAvg_gaussianBatchMeasure {d m : ℕ} (hm : 1 ≤ m)
    {Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hY : Integrable Y (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∫ u : Fin m → EuclideanSpace ℝ (Fin d), ((m : ℝ)⁻¹ • ∑ j : Fin m, Y (u j))
        ∂gaussianBatchMeasure d m =
      ∫ v : EuclideanSpace ℝ (Fin d), Y v ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
  gaussianBatchMeasure_def d m ▸ integral_empiricalAvg_pi hm hY

/-- `1 / m` variance-reduction identity for empirical mini-batch Gaussian averages. -/
theorem integral_norm_empiricalAvg_sub_mean_sq_gaussianBatchMeasure {d m : ℕ} (hm : 1 ≤ m)
    {Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hY : MemLp Y 2 (stdGaussian (EuclideanSpace ℝ (Fin d)))) :
    ∫ u : Fin m → EuclideanSpace ℝ (Fin d), ‖((m : ℝ)⁻¹ • ∑ j : Fin m, Y (u j)) -
          ∫ v : EuclideanSpace ℝ (Fin d), Y v ∂stdGaussian (EuclideanSpace ℝ (Fin d))‖ ^ 2
        ∂gaussianBatchMeasure d m =
      (m : ℝ)⁻¹ * ∫ v : EuclideanSpace ℝ (Fin d), ‖Y v -
          ∫ v' : EuclideanSpace ℝ (Fin d), Y v' ∂stdGaussian (EuclideanSpace ℝ (Fin d))‖ ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
  gaussianBatchMeasure_def d m ▸ integral_norm_empiricalAvg_sub_mean_sq_pi hm hY

end MomentsAndBatch

/-! ### 2. General `L²` Bias–Variance, Reverse Triangle, and Shared RMSE Helpers -/

section L2Helpers

private lemma real_sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb, Real.sqrt_nonneg a,
      Real.sqrt_nonneg b]⟩

private lemma l2_reverse_triangle_sub_mean {Ω H : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} [IsProbabilityMeasure ν]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y A B : Ω → H} (hY : MemLp Y 2 ν) (hA : MemLp A 2 ν) (hB : MemLp B 2 ν)
    (hsum : ∀ ω, Y ω = A ω + B ω) :
    Real.sqrt (∫ ω, ‖A ω - ∫ ω', A ω' ∂ν‖ ^ 2 ∂ν) -
        Real.sqrt (∫ ω, ‖B ω - ∫ ω', B ω' ∂ν‖ ^ 2 ∂ν) ≤
      Real.sqrt (∫ ω, ‖Y ω - ∫ ω', Y ω' ∂ν‖ ^ 2 ∂ν) := by
  let c (X : Ω → H) : Ω → H := fun ω ↦ X ω - ∫ ω', X ω' ∂ν
  have hc {X : Ω → H} (hX : MemLp X 2 ν) : MemLp (c X) 2 ν := hX.sub (memLp_const _)
  have he {X : Ω → H} (hX : MemLp X 2 ν) :
      (eLpNorm X 2 ν).toReal = Real.sqrt (∫ ω : Ω, ‖X ω‖ ^ 2 ∂ν) := by
    rw [hX.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.toReal_ofReal
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
  have hint : ∫ ω, Y ω ∂ν = (∫ ω, A ω ∂ν) + ∫ ω, B ω ∂ν := by
    rw [show Y = fun ω ↦ A ω + B ω from funext hsum,
      integral_add (hA.integrable one_le_two) (hB.integrable one_le_two)]
  have hAc : c A = c Y - c B := by
    ext ω; simp only [c, Pi.sub_apply, hsum ω, hint, add_sub_add_comm, add_sub_cancel_right]
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨(hc hY).eLpNorm_ne_top, (hc hB).eLpNorm_ne_top⟩)
    (hAc ▸ eLpNorm_sub_le (μ := ν) (f := c Y) (g := c B) (p := 2) (by norm_num))
  rw [ENNReal.toReal_add (hc hY).eLpNorm_ne_top (hc hB).eLpNorm_ne_top,
    he (hc hA), he (hc hY), he (hc hB)] at hreal; linarith

private lemma centralDiff_sq_le (a b r : ℝ) (hab : |a - b| ≤ r) :
    a ^ 2 ≤ 2 * b ^ 2 + 2 * r ^ 2 := by
  have hsq : (a - b) ^ 2 ≤ r ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hab 2
  nlinarith [sq_nonneg (2 * b - a)]

private lemma oracle_avg_bounds {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {d m : ℕ} (hm : 1 ≤ m)
    {Y A B : α → EuclideanSpace ℝ (Fin d)} (hA : MemLp A 2 ν) (hB : MemLp B 2 ν)
    (hsum : ∀ v, Y v = A v + B v) {G : (Fin m → α) → EuclideanSpace ℝ (Fin d)}
    (hG : G = fun u ↦ (m : ℝ)⁻¹ • ∑ j : Fin m, Y (u j)) {g0 : EuclideanSpace ℝ (Fin d)}
    (B0 v1 v2 sA sB : ℝ) (hv1 : 0 ≤ v1) (hv2 : 0 ≤ v2) (hsA : 0 ≤ sA) (hsB : 0 ≤ sB)
    (hmean_A : ∫ v, A v ∂ν = g0) (hbias_B : ∫ v, ‖B v‖ ∂ν ≤ B0)
    (hY_sq : ∫ v, ‖Y v‖ ^ 2 ∂ν ≤ v1 + v2) (hA_sq : ∫ v, ‖A v‖ ^ 2 ∂ν = sA ^ 2 + ‖g0‖ ^ 2)
    (hB_sq : ∫ v, ‖B v‖ ^ 2 ∂ν ≤ sB ^ 2) :
    let μπ := Measure.pi (fun _ : Fin m ↦ ν); let gBar := ∫ u, G u ∂μπ
    let rmse := Real.sqrt (∫ u, ‖G u - g0‖ ^ 2 ∂μπ)
    (‖gBar - g0‖ ≤ B0 ∧ ∫ u, ‖G u - gBar‖ ^ 2 ∂μπ ≤ (m : ℝ)⁻¹ * (v1 + v2)) ∧
      (rmse ≤ B0 + Real.sqrt ((m : ℝ)⁻¹ * (v1 + v2)) ∧
        rmse ≤ Real.sqrt ((m : ℝ)⁻¹ * v1) + B0 + Real.sqrt ((m : ℝ)⁻¹ * v2) ∧
        (Real.sqrt (m : ℝ))⁻¹ * max (sA - sB) 0 ≤ rmse ∧
        (2 * sB ≤ sA → (1 / 2 : ℝ) * (sA / Real.sqrt (m : ℝ)) ≤ rmse)) := by
  intro μπ gBar rmse
  have hY : MemLp Y 2 ν := (funext hsum : Y = fun v ↦ A v + B v) ▸ hA.add hB
  have hgBar : gBar = ∫ v, Y v ∂ν := by
    dsimp only [gBar]; rw [hG]; exact integral_empiricalAvg_pi hm (hY.integrable one_le_two)
  have hbiasG : ‖gBar - g0‖ ≤ B0 := by
    rw [hgBar, show (∫ v, Y v ∂ν) - g0 = ∫ v, B v ∂ν by
      rw [show Y = fun v ↦ A v + B v from funext hsum, integral_add
        (hA.integrable one_le_two) (hB.integrable one_le_two), hmean_A, add_sub_cancel_left]]
    exact (norm_integral_le_integral_norm B).trans hbias_B
  set varEst := ∫ u, ‖G u - gBar‖ ^ 2 ∂μπ
  have hred : varEst = (m : ℝ)⁻¹ * ∫ v, ‖Y v - ∫ v', Y v' ∂ν‖ ^ 2 ∂ν := by
    dsimp only [varEst]; rw [hgBar, hG]; exact integral_norm_empiricalAvg_sub_mean_sq_pi hm hY
  have hG_lp : MemLp G 2 μπ := by
    rw [hG]; simpa only [Pi.smul_def, Function.comp_def] using (memLp_finsetSum Finset.univ
      fun j : Fin m ↦ fun _ ↦ hY.comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin m ↦ ν) j)).const_smul (m : ℝ)⁻¹
  have hbv := integral_norm_sub_const_sq_eq hG_lp g0
  have hvarG : varEst ≤ (m : ℝ)⁻¹ * (v1 + v2) := hred ▸ mul_le_mul_of_nonneg_left
    ((integral_norm_sub_mean_sq_le hY).trans hY_sq) (inv_nonneg.mpr (Nat.cast_nonneg m))
  have h1 : rmse ≤ Real.sqrt varEst + ‖gBar - g0‖ := by
    dsimp only [rmse, varEst, gBar]; rw [hbv]
    simpa [Real.sqrt_sq (norm_nonneg _)] using real_sqrt_add_le
      (integral_nonneg fun u ↦ sq_nonneg ‖G u - gBar‖) (sq_nonneg ‖gBar - g0‖)
  have hrev' : sA - sB ≤ Real.sqrt (∫ v, ‖Y v - ∫ v', Y v' ∂ν‖ ^ 2 ∂ν) := by
    have hA_var : Real.sqrt (∫ v, ‖A v - ∫ v', A v' ∂ν‖ ^ 2 ∂ν) = sA := by
      rw [integral_norm_sub_mean_sq_eq hA, hmean_A, hA_sq, add_sub_cancel_right, Real.sqrt_sq hsA]
    have hB_var : Real.sqrt (∫ v, ‖B v - ∫ v', B v' ∂ν‖ ^ 2 ∂ν) ≤ sB :=
      (Real.sqrt_le_sqrt ((integral_norm_sub_mean_sq_le hB).trans hB_sq)).trans_eq
        (Real.sqrt_sq hsB)
    linarith [l2_reverse_triangle_sub_mean hY hA hB hsum]
  have hlow : (Real.sqrt (m : ℝ))⁻¹ * max (sA - sB) 0 ≤ rmse :=
    ((mul_le_mul_of_nonneg_left (max_le hrev' (Real.sqrt_nonneg _))
      (inv_nonneg.mpr (Real.sqrt_nonneg (m : ℝ)))).trans_eq (show _ = Real.sqrt varEst by
        rw [hred, Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg m)), Real.sqrt_inv])).trans
      (Real.sqrt_le_sqrt (by rw [hbv]; exact le_add_of_nonneg_right (sq_nonneg _)))
  refine ⟨⟨hbiasG, hvarG⟩, by linarith [Real.sqrt_le_sqrt hvarG], ?_, hlow, fun hc ↦ ?_⟩
  · have h3 := real_sqrt_add_le (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) hv1)
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) hv2)
    rw [mul_add] at hvarG; linarith [Real.sqrt_le_sqrt hvarG]
  · exact le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left (le_max_of_le_left (by linarith) :
      (1 / 2 : ℝ) * sA ≤ max (sA - sB) 0) (inv_nonneg.mpr (Real.sqrt_nonneg (m : ℝ)))).trans hlow)

end L2Helpers

/-! ### 3. Gaussian Oracle Bias, Variance, and RMSE Bounds (Propositions 7 and 9) -/

section GaussianOracleBounds

private lemma gaussian_oracle_bounds {d m p : ℕ} (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {μ M₃ : ℝ} (hμ : 0 < μ) (hM₃ : ∀ y : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 3 f y‖ ≤ M₃)
    (x : EuclideanSpace ℝ (Fin d)) :
    let D := (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ((d : ℝ) + 6)
    let gBar := ∫ u, gaussianOracle f μ x u ∂gaussianBatchMeasure d m
    let rmse := Real.sqrt (∫ u, ‖gaussianOracle f μ x u - gradient f x‖ ^ 2
      ∂gaussianBatchMeasure d m)
    (‖gBar - gradient f x‖ ≤ (μ ^ 2 / 6) * (d : ℝ) * ((d : ℝ) + 2) * M₃ ∧
      ∫ u, ‖gaussianOracle f μ x u - gBar‖ ^ 2 ∂gaussianBatchMeasure d m ≤
        (m : ℝ)⁻¹ * (2 * ((d : ℝ) + 2) * ‖gradient f x‖ ^ 2 +
          (μ ^ 4 / 18) * (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ((d : ℝ) + 6) * M₃ ^ 2)) ∧
      ((rmse ≤ (μ ^ 2 / 6) * (d : ℝ) * ((d : ℝ) + 2) * M₃ +
          Real.sqrt ((m : ℝ)⁻¹ * (2 * ((d : ℝ) + 2) * ‖gradient f x‖ ^ 2 +
            (μ ^ 4 / 18) * D * M₃ ^ 2))) ∧
        (rmse ≤ Real.sqrt (2 * ((d : ℝ) + 2) / (m : ℝ)) * ‖gradient f x‖ +
          (μ ^ 2 / 6) * (d : ℝ) * ((d : ℝ) + 2) * M₃ +
          (μ ^ 2 / (3 * Real.sqrt 2)) * Real.sqrt (D / (m : ℝ)) * M₃) ∧
        ((Real.sqrt (m : ℝ))⁻¹ * max (Real.sqrt ((d : ℝ) + 1) * ‖gradient f x‖ -
            (μ ^ 2 / 6) * M₃ * Real.sqrt D) 0 ≤ rmse) ∧
        (μ ^ 2 * M₃ * Real.sqrt D ≤ 3 * Real.sqrt ((d : ℝ) + 1) * ‖gradient f x‖ →
          (1 / 2 : ℝ) * Real.sqrt (((d : ℝ) + 1) / (m : ℝ)) * ‖gradient f x‖ ≤ rmse)) := by
  intro D gBar rmse; let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
  set Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun u ↦ centralDiff f μ x u • u
  set A : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun u ↦ ⟪gradient f x, u⟫ • u
  set B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ (centralDiff f μ x u - ⟪gradient f x, u⟫) • u
  have hfc := hf.contDiff_of_le hp; have hf_cont := hfc.continuous
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ x)
  have hcd (u : EuclideanSpace ℝ (Fin d)) := centralDiff_sub_inner_le hfc x u hμ fun _ _ ↦ hM₃ _
  have hB_cont : Continuous B := (((by simp_rw [centralDiff_def]; fun_prop :
    Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ centralDiff f μ x u).sub
      (continuous_const.inner continuous_id)).smul continuous_id)
  have hint_in : Integrable (fun u ↦ ⟪gradient f x, u⟫ ^ 2 * ‖u‖ ^ 2) γ :=
    ((integrable_norm_pow_stdGaussian d 4).const_mul (‖gradient f x‖ ^ 2)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), ← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (gradient f x) u) 2
        nlinarith [sq_nonneg ‖u‖])
  have hA : MemLp A 2 γ := (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
    (by simpa [A, norm_smul, Real.norm_eq_abs, mul_pow] using hint_in)
  have hB_norm (u : EuclideanSpace ℝ (Fin d)) : ‖B u‖ ≤ (μ ^ 2 / 6) * M₃ * ‖u‖ ^ 4 := by
    rw [show ‖B u‖ = |centralDiff f μ x u - ⟪gradient f x, u⟫| * ‖u‖ by simp [B, norm_smul]]
    nlinarith [hcd u, norm_nonneg u]
  have hB : MemLp B 2 γ := (memLp_two_iff_integrable_sq_norm hB_cont.aestronglyMeasurable).mpr
    (((integrable_norm_pow_stdGaussian d 8).const_mul (((μ ^ 2 / 6) * M₃) ^ 2)).mono'
      (hB_cont.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (pow_le_pow_left₀ (norm_nonneg _) (hB_norm u) 2).trans_eq (by ring)))
  have hsum : ∀ u, Y u = A u + B u := fun u ↦ by
    dsimp only [Y, A, B]; rw [← add_smul, add_sub_cancel]
  have hY : MemLp Y 2 γ := (funext hsum : Y = fun u ↦ A u + B u) ▸ hA.add hB
  have hbias_B : ∫ u, ‖B u‖ ∂γ ≤ (μ ^ 2 / 6) * (d : ℝ) * ((d : ℝ) + 2) * M₃ := by
    have h2 := integral_mono (hB.integrable one_le_two).norm
      ((integrable_norm_pow_stdGaussian d 4).const_mul ((μ ^ 2 / 6) * M₃)) hB_norm
    rw [integral_const_mul, integral_norm_pow_four_stdGaussian] at h2; linarith
  have hY_sq_le : ∫ u, ‖Y u‖ ^ 2 ∂γ ≤
      2 * ((d : ℝ) + 2) * ‖gradient f x‖ ^ 2 + (μ ^ 4 / 18) * D * M₃ ^ 2 := by
    have h2 := integral_mono hY.norm.integrable_sq ((hint_in.const_mul 2).add
      ((integrable_norm_pow_stdGaussian d 8).const_mul ((μ ^ 4 / 18) * M₃ ^ 2))) fun u ↦ by
      have := centralDiff_sq_le _ _ _ (hcd u)
      rw [show ‖Y u‖ ^ 2 = (centralDiff f μ x u) ^ 2 * ‖u‖ ^ 2 by simp [Y, norm_smul, mul_pow]]
      change _ ≤ 2 * (⟪gradient f x, u⟫ ^ 2 * ‖u‖ ^ 2) + ((μ ^ 4 / 18) * M₃ ^ 2) * ‖u‖ ^ 8
      nlinarith [sq_nonneg ‖u‖, show ((μ ^ 2 / 6) * M₃ * ‖u‖ ^ 3) ^ 2 * ‖u‖ ^ 2 =
        (μ ^ 4 / 36) * M₃ ^ 2 * ‖u‖ ^ 8 by ring]
    simp only [Pi.add_apply] at h2
    rw [integral_add (hint_in.const_mul 2) ((integrable_norm_pow_stdGaussian d 8).const_mul _),
      integral_const_mul, integral_const_mul, integral_inner_sq_mul_norm_sq_stdGaussian,
      integral_norm_pow_eight_stdGaussian] at h2; dsimp only [D]; linarith
  have hA_sq_eq : ∫ u, ‖A u‖ ^ 2 ∂γ =
      (Real.sqrt ((d : ℝ) + 1) * ‖gradient f x‖) ^ 2 + ‖gradient f x‖ ^ 2 := by
    simp_rw [show ∀ u, ‖A u‖ ^ 2 = ⟪gradient f x, u⟫ ^ 2 * ‖u‖ ^ 2 from
      fun u ↦ by simp [A, norm_smul, mul_pow]]
    rw [integral_inner_sq_mul_norm_sq_stdGaussian, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hB_sq_le : ∫ u, ‖B u‖ ^ 2 ∂γ ≤ ((μ ^ 2 / 6) * M₃ * Real.sqrt D) ^ 2 := by
    have h2 := integral_mono hB.norm.integrable_sq
      ((integrable_norm_pow_stdGaussian d 8).const_mul (((μ ^ 2 / 6) * M₃) ^ 2)) fun u ↦
        (pow_le_pow_left₀ (norm_nonneg _) (hB_norm u) 2).trans_eq (by ring)
    rw [integral_const_mul, integral_norm_pow_eight_stdGaussian] at h2
    exact h2.trans_eq (by dsimp only [D]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ D)])
  have hres := oracle_avg_bounds hm hA hB hsum (funext fun u ↦ gaussianOracle_def f μ x u)
    ((μ ^ 2 / 6) * (d : ℝ) * ((d : ℝ) + 2) * M₃) (2 * ((d : ℝ) + 2) * ‖gradient f x‖ ^ 2)
    ((μ ^ 4 / 18) * D * M₃ ^ 2) (Real.sqrt ((d : ℝ) + 1) * ‖gradient f x‖)
    ((μ ^ 2 / 6) * M₃ * Real.sqrt D) (by positivity) (by positivity) (by positivity)
    (by positivity) (integral_inner_smul_stdGaussian (gradient f x)) hbias_B hY_sq_le
    hA_sq_eq hB_sq_le
  dsimp only [gBar, rmse]; rw [gaussianBatchMeasure_def]
  refine ⟨⟨hres.1.1, hres.1.2.trans_eq (by dsimp only [D]; ring)⟩, hres.2.1,
    hres.2.2.1.trans_eq ?_, hres.2.2.2.1, fun hc ↦ (hres.2.2.2.2 (by linarith)).trans_eq' ?_⟩
  · rw [show (m : ℝ)⁻¹ * (2 * ((d : ℝ) + 2) * ‖gradient f x‖ ^ 2) =
        (2 * ((d : ℝ) + 2) / (m : ℝ)) * ‖gradient f x‖ ^ 2 by ring,
      show (m : ℝ)⁻¹ * ((μ ^ 4 / 18) * D * M₃ ^ 2) =
        ((μ ^ 2 * M₃) ^ 2 / (3 ^ 2 * 2)) * (D / (m : ℝ)) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]; ring
  · rw [Real.sqrt_div (by positivity)]; ring

/-- Bias and variance bounds for the central-difference Gaussian gradient oracle with `m ≥ 1`
i.i.d. `\mathcal{N}(0, I_d)` draws under bounded third derivatives on `\mathbb{R}^d`. -/
theorem prop_rand_error_G_i_ii {d m p : ℕ} (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {μ M₃ : ℝ} (hμ : 0 < μ) (hM₃ : ∀ y : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 3 f y‖ ≤ M₃)
    (x : EuclideanSpace ℝ (Fin d)) :
    let gBar := ∫ u, gaussianOracle f μ x u ∂gaussianBatchMeasure d m
    ‖gBar - gradient f x‖ ≤ (μ ^ 2 / 6) * (d : ℝ) * ((d : ℝ) + 2) * M₃ ∧
      ∫ u, ‖gaussianOracle f μ x u - gBar‖ ^ 2 ∂gaussianBatchMeasure d m ≤
        (m : ℝ)⁻¹ * (2 * ((d : ℝ) + 2) * ‖gradient f x‖ ^ 2 +
          (μ ^ 4 / 18) * (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ((d : ℝ) + 6) * M₃ ^ 2) :=
  (gaussian_oracle_bounds hm hf hp hμ hM₃ x).1

/-- Upper and lower root-mean-square error bounds for the central-difference Gaussian gradient
oracle with `m ≥ 1` i.i.d. `\mathcal{N}(0, I_d)` draws. -/
theorem prop_rand_error_G_iii_iv {d m p : ℕ} (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {μ M₃ : ℝ} (hμ : 0 < μ) (hM₃ : ∀ y : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 3 f y‖ ≤ M₃)
    (x : EuclideanSpace ℝ (Fin d)) :
    let rmse := Real.sqrt (∫ u, ‖gaussianOracle f μ x u - gradient f x‖ ^ 2
      ∂gaussianBatchMeasure d m)
    let D := (d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ((d : ℝ) + 6)
    (rmse ≤ (μ ^ 2 / 6) * (d : ℝ) * ((d : ℝ) + 2) * M₃ +
        Real.sqrt ((m : ℝ)⁻¹ * (2 * ((d : ℝ) + 2) * ‖gradient f x‖ ^ 2 +
          (μ ^ 4 / 18) * D * M₃ ^ 2))) ∧
      (rmse ≤ Real.sqrt (2 * ((d : ℝ) + 2) / (m : ℝ)) * ‖gradient f x‖ +
        (μ ^ 2 / 6) * (d : ℝ) * ((d : ℝ) + 2) * M₃ +
        (μ ^ 2 / (3 * Real.sqrt 2)) * Real.sqrt (D / (m : ℝ)) * M₃) ∧
      ((Real.sqrt (m : ℝ))⁻¹ *
          max (Real.sqrt ((d : ℝ) + 1) * ‖gradient f x‖ - (μ ^ 2 / 6) * M₃ * Real.sqrt D) 0 ≤
        rmse) ∧
      (μ ^ 2 * M₃ * Real.sqrt D ≤ 3 * Real.sqrt ((d : ℝ) + 1) * ‖gradient f x‖ →
        (1 / 2 : ℝ) * Real.sqrt (((d : ℝ) + 1) / (m : ℝ)) * ‖gradient f x‖ ≤ rmse) :=
  (gaussian_oracle_bounds hm hf hp hμ hM₃ x).2

/-- Quotient-form half-bound for the Gaussian gradient oracle under explicit small-radius
condition on `\mu^2`. -/
theorem prop_rand_error_G_iii_iv_of_le_div {d m p : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {μ M₃ : ℝ} (hμ : 0 < μ) (hM₃_pos : 0 < M₃)
    (hM₃ : ∀ y : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 3 f y‖ ≤ M₃)
    (x : EuclideanSpace ℝ (Fin d))
    (hdiv : μ ^ 2 ≤ 3 * Real.sqrt ((d : ℝ) + 1) * ‖gradient f x‖ /
      (M₃ * Real.sqrt ((d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ((d : ℝ) + 6)))) :
    (1 / 2 : ℝ) * Real.sqrt (((d : ℝ) + 1) / (m : ℝ)) * ‖gradient f x‖ ≤
      Real.sqrt (∫ u, ‖gaussianOracle f μ x u - gradient f x‖ ^ 2
        ∂gaussianBatchMeasure d m) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hcond := (le_div_iff₀ (mul_pos hM₃_pos (Real.sqrt_pos.mpr (by positivity)))).mp hdiv
  rw [← mul_assoc] at hcond; exact (prop_rand_error_G_iii_iv hm hf hp hμ hM₃ x).2.2.2 hcond

end GaussianOracleBounds

/-! ### 4. Unit-Sphere Oracle Bias, Variance, and RMSE Bounds (Propositions 8 and 10) -/

section SphereOracleBounds

private lemma sphere_oracle_bounds {d m p : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ r μ : ℝ} (hμ : 0 < μ)
    (hx : x ∈ smoothRegion f x₀ Δ₀ r) (hfin : HasFiniteDerivBounds f x₀ Δ₀ (r + μ) 3) :
    let M₃ := derivBound f x₀ Δ₀ (r + μ) 3
    let gBar := ∫ u, sphereOracle f μ x u ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m
    let rmse := Real.sqrt (∫ u, ‖sphereOracle f μ x u - gradient f x‖ ^ 2
      ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m)
    (‖gBar - gradient f x‖ ≤ ((d : ℝ) * μ ^ 2 / 6) * M₃ ∧
      ∫ u, ‖sphereOracle f μ x u - gBar‖ ^ 2
          ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m ≤
        (m : ℝ)⁻¹ * (2 * (d : ℝ) * ‖gradient f x‖ ^ 2 +
          ((d : ℝ) ^ 2 * μ ^ 4 / 18) * M₃ ^ 2)) ∧
      ((rmse ≤ ((d : ℝ) * μ ^ 2 / 6) * M₃ +
          Real.sqrt ((m : ℝ)⁻¹ * (2 * (d : ℝ) * ‖gradient f x‖ ^ 2 +
            ((d : ℝ) ^ 2 * μ ^ 4 / 18) * M₃ ^ 2))) ∧
        (rmse ≤ Real.sqrt (2 * (d : ℝ) / (m : ℝ)) * ‖gradient f x‖ +
          ((d : ℝ) * μ ^ 2 / 6) * M₃ +
          ((d : ℝ) * μ ^ 2 / (3 * Real.sqrt 2 * Real.sqrt (m : ℝ))) * M₃) ∧
        ((Real.sqrt (m : ℝ))⁻¹ * max (Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖ -
            ((d : ℝ) * μ ^ 2 / 6) * M₃) 0 ≤ rmse) ∧
        (μ ^ 2 * (d : ℝ) * M₃ ≤ 3 * Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖ →
          (1 / 2 : ℝ) * Real.sqrt (((d : ℝ) - 1) / (m : ℝ)) * ‖gradient f x‖ ≤ rmse)) := by
  intro M₃ gBar rmse; let σ := uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; infer_instance
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hfc := hf.contDiff_of_le hp; have hf_cont := hfc.continuous
  have hM₃_nn : 0 ≤ M₃ := derivBound_nonneg f x₀ Δ₀ (r + μ) 3
  let Y (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : EuclideanSpace ℝ (Fin d) :=
    (d : ℝ) • (centralDiff f μ x (v : EuclideanSpace ℝ (Fin d)) • (v : EuclideanSpace ℝ (Fin d)))
  let A (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : EuclideanSpace ℝ (Fin d) :=
    (d : ℝ) • (⟪gradient f x, (v : EuclideanSpace ℝ (Fin d))⟫ • (v : EuclideanSpace ℝ (Fin d)))
  let B (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : EuclideanSpace ℝ (Fin d) :=
    (d : ℝ) • ((centralDiff f μ x (v : EuclideanSpace ℝ (Fin d)) -
      ⟪gradient f x, (v : EuclideanSpace ℝ (Fin d))⟫) • (v : EuclideanSpace ℝ (Fin d)))
  have hmem {g : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)}
      (hg : Continuous g) : MemLp g 2 σ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr
      (sphere_integrable_of_cont (by fun_prop))
  have hA : MemLp A 2 σ := hmem (by fun_prop)
  have hB : MemLp B 2 σ := hmem ((((by simp_rw [centralDiff_def]; fun_prop :
    Continuous fun v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      centralDiff f μ x (v : EuclideanSpace ℝ (Fin d))).sub
    (continuous_const.inner continuous_subtype_val)).smul continuous_subtype_val).const_smul
    (d : ℝ))
  have hsum : ∀ v, Y v = A v + B v := fun v ↦ by
    dsimp only [Y, A, B]; rw [← smul_add, ← add_smul, add_sub_cancel]
  have hY : MemLp Y 2 σ := (funext hsum : Y = fun v ↦ A v + B v) ▸ hA.add hB
  have hpt (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      |centralDiff f μ x (v : EuclideanSpace ℝ (Fin d)) -
          ⟪gradient f x, (v : EuclideanSpace ℝ (Fin d))⟫| ≤ (μ ^ 2 / 6) * M₃ := by
    have hv1 : ‖(v : EuclideanSpace ℝ (Fin d))‖ = 1 := norm_eq_of_mem_sphere v
    simpa [hv1] using centralDiff_sub_inner_le hfc x (v : EuclideanSpace ℝ (Fin d)) hμ fun s hs ↦
      norm_iteratedFDeriv_le_derivBound hfin (by norm_num) (le_refl 3)
        (add_mem_smoothRegion_add hx (by
          rw [norm_smul, Real.norm_eq_abs, hv1, mul_one]; exact (abs_lt.mpr hs).le))
  have hB_norm (v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      ‖B v‖ ≤ ((d : ℝ) * μ ^ 2 / 6) * M₃ := by
    rw [show ‖B v‖ = (d : ℝ) * |centralDiff f μ x (v : EuclideanSpace ℝ (Fin d)) -
        ⟪gradient f x, (v : EuclideanSpace ℝ (Fin d))⟫| by
      simp [B, norm_smul, norm_eq_of_mem_sphere v]]
    exact (mul_le_mul_of_nonneg_left (hpt v) hd_pos.le).trans_eq (by ring)
  have hmean_A : ∫ v, A v ∂σ = gradient f x := by
    dsimp only [A]; rw [integral_smul, integral_inner_smul_uniformSphereMeasure hd,
      smul_inv_smul₀ hd_ne]
  have hbias_B : ∫ v, ‖B v‖ ∂σ ≤ ((d : ℝ) * μ ^ 2 / 6) * M₃ := by
    simpa [integral_const, probReal_univ] using
      integral_mono (hB.integrable one_le_two).norm (integrable_const _) hB_norm
  have hY_sq_le : ∫ v, ‖Y v‖ ^ 2 ∂σ ≤
      2 * (d : ℝ) * ‖gradient f x‖ ^ 2 + ((d : ℝ) ^ 2 * μ ^ 4 / 18) * M₃ ^ 2 := by
    have hint_in : Integrable (fun v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪gradient f x, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2) σ :=
      sphere_integrable_of_cont (by fun_prop)
    have h2 := integral_mono hY.norm.integrable_sq ((hint_in.const_mul (2 * (d : ℝ) ^ 2)).add
      (integrable_const (((d : ℝ) ^ 2 * μ ^ 4 / 18) * M₃ ^ 2))) fun v ↦ by
      have := centralDiff_sq_le _ _ _ (hpt v)
      rw [show ‖Y v‖ ^ 2 = (d : ℝ) ^ 2 * (centralDiff f μ x (v : EuclideanSpace ℝ (Fin d))) ^ 2 by
        simp [Y, norm_smul, norm_eq_of_mem_sphere v, mul_pow]]
      change _ ≤ 2 * (d : ℝ) ^ 2 * ⟪gradient f x, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2 +
        ((d : ℝ) ^ 2 * μ ^ 4 / 18) * M₃ ^ 2
      nlinarith [sq_nonneg (d : ℝ)]
    simp only [Pi.add_apply] at h2
    rw [integral_add (hint_in.const_mul (2 * (d : ℝ) ^ 2)) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_inner_sq_uniformSphereMeasure] at h2; exact h2.trans_eq (by field_simp [hd_ne])
  have hA_sq_eq : ∫ v, ‖A v‖ ^ 2 ∂σ =
      (Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖) ^ 2 + ‖gradient f x‖ ^ 2 := by
    simp_rw [show ∀ v : sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ‖A v‖ ^ 2 =
      (d : ℝ) ^ 2 * ⟪gradient f x, (v : EuclideanSpace ℝ (Fin d))⟫ ^ 2 from
      fun v ↦ by simp [A, norm_smul, norm_eq_of_mem_sphere v, mul_pow]]
    rw [integral_const_mul, integral_inner_sq_uniformSphereMeasure, mul_pow,
      Real.sq_sqrt (sub_nonneg.mpr (by exact_mod_cast hd))]; field_simp [hd_ne]; ring
  have hB_sq_le : ∫ v, ‖B v‖ ^ 2 ∂σ ≤ (((d : ℝ) * μ ^ 2 / 6) * M₃) ^ 2 := by
    simpa [integral_const, probReal_univ] using integral_mono hB.norm.integrable_sq
      (integrable_const _) (fun v ↦ pow_le_pow_left₀ (norm_nonneg _) (hB_norm v) 2)
  have hs_eq : sphereOracle f μ x = fun u : Fin m → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (m : ℝ)⁻¹ • ∑ j : Fin m, Y (u j) := by
    ext1 u; rw [sphereOracle_def, div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
  have hres := oracle_avg_bounds hm hA hB hsum hs_eq (((d : ℝ) * μ ^ 2 / 6) * M₃)
    (2 * (d : ℝ) * ‖gradient f x‖ ^ 2) (((d : ℝ) ^ 2 * μ ^ 4 / 18) * M₃ ^ 2)
    (Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖) (((d : ℝ) * μ ^ 2 / 6) * M₃)
    (by positivity) (by positivity) (by positivity) (by positivity)
    hmean_A hbias_B hY_sq_le hA_sq_eq hB_sq_le
  dsimp only [gBar, rmse]; rw [uniformSphereBatchMeasure_def]
  refine ⟨hres.1, hres.2.1, hres.2.2.1.trans_eq ?_, hres.2.2.2.1,
    fun hc ↦ (hres.2.2.2.2 (by linarith)).trans_eq' ?_⟩
  · rw [show (m : ℝ)⁻¹ * (2 * (d : ℝ) * ‖gradient f x‖ ^ 2) =
        (2 * (d : ℝ) / (m : ℝ)) * ‖gradient f x‖ ^ 2 by ring,
      show (m : ℝ)⁻¹ * (((d : ℝ) ^ 2 * μ ^ 4 / 18) * M₃ ^ 2) =
        ((d : ℝ) * μ ^ 2 * M₃) ^ 2 / (3 ^ 2 * 2 * (m : ℝ)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]; ring
  · rw [Real.sqrt_div (sub_nonneg.mpr (by exact_mod_cast hd))]; ring

/-- Bias and variance bounds for the central-difference unit-sphere gradient oracle on
`smoothRegion f x₀ Δ₀ r` using third-derivative bound `M₃(x₀, Δ₀, r + μ)`. -/
theorem prop_rand_error_S_i_ii_of_region {d m p : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ r μ : ℝ} (hμ : 0 < μ)
    (hx : x ∈ smoothRegion f x₀ Δ₀ r) (hfin : HasFiniteDerivBounds f x₀ Δ₀ (r + μ) 3) :
    let M₃ := derivBound f x₀ Δ₀ (r + μ) 3
    let gBar := ∫ u, sphereOracle f μ x u ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m
    ‖gBar - gradient f x‖ ≤ ((d : ℝ) * μ ^ 2 / 6) * M₃ ∧
      ∫ u, ‖sphereOracle f μ x u - gBar‖ ^ 2
          ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m ≤
        (m : ℝ)⁻¹ * (2 * (d : ℝ) * ‖gradient f x‖ ^ 2 +
          ((d : ℝ) ^ 2 * μ ^ 4 / 18) * M₃ ^ 2) :=
  (sphere_oracle_bounds hd hm hf hp hμ hx hfin).1

/-- Bias and variance bounds for the central-difference unit-sphere gradient oracle on
`sublevelSet f x₀ Δ₀` (`r = 0`). -/
theorem prop_rand_error_S_i_ii_sublevel {d m p : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ μ : ℝ} (hμ : 0 < μ)
    (hx : x ∈ sublevelSet f x₀ Δ₀) (hfin : HasFiniteDerivBounds f x₀ Δ₀ μ 3) :
    let gBar :=
      ∫ u, sphereOracle f μ x u ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m
    ‖gBar - gradient f x‖ ≤ ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ μ 3 ∧
      ∫ u, ‖sphereOracle f μ x u - gBar‖ ^ 2
          ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m ≤
        (m : ℝ)⁻¹ * (2 * (d : ℝ) * ‖gradient f x‖ ^ 2 +
          ((d : ℝ) ^ 2 * μ ^ 4 / 18) * (derivBound f x₀ Δ₀ μ 3) ^ 2) := by
  have h := prop_rand_error_S_i_ii_of_region hd hm hf hp hμ
    (sublevelSet_subset_smoothRegion (le_refl 0) hx) (by simpa only [zero_add] using hfin)
  dsimp only at h; simpa only [zero_add] using h

/-- Bias and variance bounds for the central-difference unit-sphere gradient oracle on
`smoothRegion f x₀ Δ₀ μ` using `M₃(x₀, Δ₀, 2 * μ)`. -/
theorem prop_rand_error_S_i_ii {d m p : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ μ : ℝ} (hμ : 0 < μ)
    (hx : x ∈ smoothRegion f x₀ Δ₀ μ) (hfin : HasFiniteDerivBounds f x₀ Δ₀ (2 * μ) 3) :
    let gBar :=
      ∫ u, sphereOracle f μ x u ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m
    ‖gBar - gradient f x‖ ≤ ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ (2 * μ) 3 ∧
      ∫ u, ‖sphereOracle f μ x u - gBar‖ ^ 2
          ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m ≤
        (m : ℝ)⁻¹ * (2 * (d : ℝ) * ‖gradient f x‖ ^ 2 +
          ((d : ℝ) ^ 2 * μ ^ 4 / 18) * (derivBound f x₀ Δ₀ (2 * μ) 3) ^ 2) := by
  have h := prop_rand_error_S_i_ii_of_region hd hm hf hp hμ hx
    (by simpa only [two_mul] using hfin)
  dsimp only at h; simpa only [two_mul] using h

/-- Upper and lower root-mean-square error bounds for the unit-sphere gradient oracle on
`smoothRegion f x₀ Δ₀ r`. -/
theorem prop_rand_error_S_iii_iv_of_region {d m p : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ r μ : ℝ} (hμ : 0 < μ)
    (hx : x ∈ smoothRegion f x₀ Δ₀ r) (hfin : HasFiniteDerivBounds f x₀ Δ₀ (r + μ) 3) :
    let M₃ := derivBound f x₀ Δ₀ (r + μ) 3
    let rmse := Real.sqrt (∫ u, ‖sphereOracle f μ x u - gradient f x‖ ^ 2
      ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m)
    (rmse ≤ ((d : ℝ) * μ ^ 2 / 6) * M₃ +
        Real.sqrt ((m : ℝ)⁻¹ * (2 * (d : ℝ) * ‖gradient f x‖ ^ 2 +
          ((d : ℝ) ^ 2 * μ ^ 4 / 18) * M₃ ^ 2))) ∧
      (rmse ≤ Real.sqrt (2 * (d : ℝ) / (m : ℝ)) * ‖gradient f x‖ +
        ((d : ℝ) * μ ^ 2 / 6) * M₃ +
        ((d : ℝ) * μ ^ 2 / (3 * Real.sqrt 2 * Real.sqrt (m : ℝ))) * M₃) ∧
      ((Real.sqrt (m : ℝ))⁻¹ *
          max (Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖ - ((d : ℝ) * μ ^ 2 / 6) * M₃) 0 ≤
        rmse) ∧
      (μ ^ 2 * (d : ℝ) * M₃ ≤ 3 * Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖ →
        (1 / 2 : ℝ) * Real.sqrt (((d : ℝ) - 1) / (m : ℝ)) * ‖gradient f x‖ ≤ rmse) :=
  (sphere_oracle_bounds hd hm hf hp hμ hx hfin).2

/-- Upper and lower root-mean-square error bounds for the unit-sphere gradient oracle on
`sublevelSet f x₀ Δ₀` (`r = 0`). -/
theorem prop_rand_error_S_iii_iv_sublevel {d m p : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ μ : ℝ} (hμ : 0 < μ)
    (hx : x ∈ sublevelSet f x₀ Δ₀) (hfin : HasFiniteDerivBounds f x₀ Δ₀ μ 3) :
    let rmse := Real.sqrt (∫ u, ‖sphereOracle f μ x u - gradient f x‖ ^ 2
      ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m)
    (rmse ≤ ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ μ 3 +
        Real.sqrt ((m : ℝ)⁻¹ * (2 * (d : ℝ) * ‖gradient f x‖ ^ 2 +
          ((d : ℝ) ^ 2 * μ ^ 4 / 18) * (derivBound f x₀ Δ₀ μ 3) ^ 2))) ∧
      (rmse ≤ Real.sqrt (2 * (d : ℝ) / (m : ℝ)) * ‖gradient f x‖ +
        ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ μ 3 +
        ((d : ℝ) * μ ^ 2 / (3 * Real.sqrt 2 * Real.sqrt (m : ℝ))) *
          derivBound f x₀ Δ₀ μ 3) ∧
      ((Real.sqrt (m : ℝ))⁻¹ * max (Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖ -
          ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ μ 3) 0 ≤ rmse) ∧
      (μ ^ 2 * (d : ℝ) * derivBound f x₀ Δ₀ μ 3 ≤
          3 * Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖ →
        (1 / 2 : ℝ) * Real.sqrt (((d : ℝ) - 1) / (m : ℝ)) * ‖gradient f x‖ ≤ rmse) := by
  have h := prop_rand_error_S_iii_iv_of_region hd hm hf hp hμ
    (sublevelSet_subset_smoothRegion (le_refl 0) hx) (by simpa only [zero_add] using hfin)
  dsimp only at h; simpa only [zero_add] using h

/-- Upper and lower root-mean-square error bounds for the unit-sphere gradient oracle on
`smoothRegion f x₀ Δ₀ μ` using `M₃(x₀, Δ₀, 2 * μ)`. -/
theorem prop_rand_error_S_iii_iv {d m p : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ μ : ℝ} (hμ : 0 < μ)
    (hx : x ∈ smoothRegion f x₀ Δ₀ μ) (hfin : HasFiniteDerivBounds f x₀ Δ₀ (2 * μ) 3) :
    let rmse := Real.sqrt (∫ u, ‖sphereOracle f μ x u - gradient f x‖ ^ 2
      ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m)
    (rmse ≤ ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ (2 * μ) 3 +
        Real.sqrt ((m : ℝ)⁻¹ * (2 * (d : ℝ) * ‖gradient f x‖ ^ 2 +
          ((d : ℝ) ^ 2 * μ ^ 4 / 18) * (derivBound f x₀ Δ₀ (2 * μ) 3) ^ 2))) ∧
      (rmse ≤ Real.sqrt (2 * (d : ℝ) / (m : ℝ)) * ‖gradient f x‖ +
        ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ (2 * μ) 3 +
        ((d : ℝ) * μ ^ 2 / (3 * Real.sqrt 2 * Real.sqrt (m : ℝ))) *
          derivBound f x₀ Δ₀ (2 * μ) 3) ∧
      ((Real.sqrt (m : ℝ))⁻¹ * max (Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖ -
          ((d : ℝ) * μ ^ 2 / 6) * derivBound f x₀ Δ₀ (2 * μ) 3) 0 ≤ rmse) ∧
      (μ ^ 2 * (d : ℝ) * derivBound f x₀ Δ₀ (2 * μ) 3 ≤
          3 * Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖ →
        (1 / 2 : ℝ) * Real.sqrt (((d : ℝ) - 1) / (m : ℝ)) * ‖gradient f x‖ ≤ rmse) := by
  have h := prop_rand_error_S_iii_iv_of_region hd hm hf hp hμ hx
    (by simpa only [two_mul] using hfin)
  dsimp only at h; simpa only [two_mul] using h

/-- Quotient-form half-bound for the unit-sphere gradient oracle on `smoothRegion f x₀ Δ₀ r`
under an explicit small-radius bound on `\mu^2`. -/
theorem prop_rand_error_S_iii_iv_of_region_of_le_div {d m p : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ r μ : ℝ} (hμ : 0 < μ)
    (hx : x ∈ smoothRegion f x₀ Δ₀ r) (hfin : HasFiniteDerivBounds f x₀ Δ₀ (r + μ) 3)
    (hM₃_pos : 0 < derivBound f x₀ Δ₀ (r + μ) 3)
    (hdiv : μ ^ 2 ≤ 3 * Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖ /
      ((d : ℝ) * derivBound f x₀ Δ₀ (r + μ) 3)) :
    (1 / 2 : ℝ) * Real.sqrt (((d : ℝ) - 1) / (m : ℝ)) * ‖gradient f x‖ ≤
      Real.sqrt (∫ u, ‖sphereOracle f μ x u - gradient f x‖ ^ 2
        ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hcond := (le_div_iff₀ (mul_pos hd_pos hM₃_pos)).mp hdiv; rw [← mul_assoc] at hcond
  exact (prop_rand_error_S_iii_iv_of_region hd hm hf hp hμ hx hfin).2.2.2 hcond

/-- Quotient-form half-bound for the unit-sphere gradient oracle on `smoothRegion f x₀ Δ₀ μ`
under an explicit small-radius bound on `\mu^2`. -/
theorem prop_rand_error_S_iii_iv_of_le_div {d m p : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSmoothObjective p L f) (hp : 3 ≤ p)
    {x₀ x : EuclideanSpace ℝ (Fin d)} {Δ₀ μ : ℝ} (hμ : 0 < μ)
    (hx : x ∈ smoothRegion f x₀ Δ₀ μ) (hfin : HasFiniteDerivBounds f x₀ Δ₀ (2 * μ) 3)
    (hM₃_pos : 0 < derivBound f x₀ Δ₀ (2 * μ) 3)
    (hdiv : μ ^ 2 ≤ 3 * Real.sqrt ((d : ℝ) - 1) * ‖gradient f x‖ /
      ((d : ℝ) * derivBound f x₀ Δ₀ (2 * μ) 3)) :
    (1 / 2 : ℝ) * Real.sqrt (((d : ℝ) - 1) / (m : ℝ)) * ‖gradient f x‖ ≤
      Real.sqrt (∫ u, ‖sphereOracle f μ x u - gradient f x‖ ^ 2
        ∂uniformSphereBatchMeasure (EuclideanSpace ℝ (Fin d)) m) :=
  prop_rand_error_S_iii_iv_of_region_of_le_div hd hm hf hp hμ hx
    (by simpa only [two_mul] using hfin) (by simpa only [two_mul] using hM₃_pos)
    (by simpa only [two_mul] using hdiv)

end SphereOracleBounds

/-! ### 5. Intrinsic i.i.d. Variance Floor and Rademacher Optimality (Remark 4) -/

section VarianceFloor

private lemma integrable_pow_le_four {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀]
    (h4 : Integrable (fun t : ℝ ↦ t ^ 4) ν₀) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun t : ℝ ↦ t ^ k) ν₀ := by
  refine ((integrable_const (1 : ℝ)).add h4).mono' (by fun_prop) (Filter.Eventually.of_forall
    fun t ↦ ?_)
  have h4' : |t| ^ 4 = t ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs]; ring
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow]
  rcases le_or_gt |t| 1 with hle | hgt
  · linarith [pow_le_one₀ (n := k) (abs_nonneg t) hle, show 0 ≤ t ^ 4 by positivity]
  · linarith [pow_le_pow_right₀ hgt.le hk]

private lemma integral_pi_pow_prod {d : ℕ} {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀]
    (h4 : Integrable (fun t : ℝ ↦ t ^ 4) ν₀) {e : Fin d → ℕ} (he : ∀ s, e s ≤ 4) :
    Integrable (fun w : Fin d → ℝ ↦ ∏ s : Fin d, (w s) ^ (e s)) (Measure.pi fun _ ↦ ν₀) ∧
      ∫ w : Fin d → ℝ, ∏ s : Fin d, (w s) ^ (e s) ∂Measure.pi (fun _ ↦ ν₀) =
        ∏ s : Fin d, ∫ t : ℝ, t ^ (e s) ∂ν₀ :=
  ⟨MeasureTheory.Integrable.fintype_prod (fun s ↦ integrable_pow_le_four h4 (he s)),
    MeasureTheory.integral_fintype_prod_eq_prod (fun s (t : ℝ) ↦ t ^ (e s))⟩

private lemma integral_pi_mul_eq {d : ℕ} {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀]
    (h4 : Integrable (fun t : ℝ ↦ t ^ 4) ν₀) (hmean : ∫ t : ℝ, t ∂ν₀ = 0)
    (hvar : ∫ t : ℝ, t ^ 2 ∂ν₀ = 1) (j k : Fin d) :
    Integrable (fun w : Fin d → ℝ ↦ w j * w k) (Measure.pi fun _ ↦ ν₀) ∧
      ∫ w : Fin d → ℝ, w j * w k ∂Measure.pi (fun _ ↦ ν₀) = if j = k then 1 else 0 := by
  let e : Fin d → ℕ := fun s ↦ (if s = j then 1 else 0) + (if s = k then 1 else 0)
  have hprod (w : Fin d → ℝ) : w j * w k = ∏ s : Fin d, (w s) ^ (e s) := by
    simp only [e, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
      Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have hp := integral_pi_pow_prod h4 (e := e) fun s ↦ by dsimp only [e]; split_ifs <;> omega
  simp_rw [← hprod] at hp; refine ⟨hp.1, hp.2.trans ?_⟩
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]; rw [Finset.prod_eq_single j (fun s _ hs ↦ by simp [e, hs])
      (fun h ↦ (h (Finset.mem_univ j)).elim)]; simpa [e] using hvar
  · rw [ite_eq_right_iff.mpr fun h ↦ (hjk h).elim]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [e, hjk, hmean])

private lemma integral_pi_mul_mul_sq_eq {d : ℕ} {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀]
    (h4 : Integrable (fun t : ℝ ↦ t ^ 4) ν₀) (hmean : ∫ t : ℝ, t ∂ν₀ = 0)
    (hvar : ∫ t : ℝ, t ^ 2 ∂ν₀ = 1) {κ : ℝ} (hkurt : ∫ t : ℝ, t ^ 4 ∂ν₀ = κ)
    (j k i : Fin d) :
    Integrable (fun w : Fin d → ℝ ↦ w j * w k * (w i) ^ 2) (Measure.pi fun _ ↦ ν₀) ∧
      ∫ w : Fin d → ℝ, w j * w k * (w i) ^ 2 ∂Measure.pi (fun _ ↦ ν₀) =
        if j = k then (if i = j then κ else 1) else 0 := by
  let e : Fin d → ℕ :=
    fun s ↦ (if s = j then 1 else 0) + (if s = k then 1 else 0) + (if s = i then 2 else 0)
  have hprod (w : Fin d → ℝ) : w j * w k * (w i) ^ 2 = ∏ s : Fin d, (w s) ^ (e s) := by
    simp only [e, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
      Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have hp := integral_pi_pow_prod h4 (e := e) fun s ↦ by dsimp only [e]; split_ifs <;> omega
  simp_rw [← hprod] at hp; refine ⟨hp.1, hp.2.trans ?_⟩
  by_cases hjk : j = k
  · subst hjk; simp only [↓reduceIte]; by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; rw [Finset.prod_eq_single i
        (fun s _ hs ↦ by simp [e, hs]) (fun h ↦ (h (Finset.mem_univ i)).elim)]
      simpa [e] using hkurt
    · simp only [hij, ↓reduceIte]; refine Finset.prod_eq_one fun s _ ↦ ?_
      by_cases hsj : s = j <;> by_cases hsi : s = i <;> simp [e, hsj, hsi, hij, Ne.symm hij, hvar]
  · simp only [hjk, ↓reduceIte]; by_cases hji : j = i
    · subst hji; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [e, Ne.symm hjk, hmean])
    · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [e, hjk, hji, hmean])

/-- For an i.i.d. direction distribution with zero-mean, unit-variance entries and fourth moment
`κ`, we have `1 ≤ κ` and linearised MSE `((d + κ - 2) / m) * ‖a‖^2`. -/
theorem rem_variance_floor_iid {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {ν₀ : Measure ℝ}
    [IsProbabilityMeasure ν₀] (h4 : Integrable (fun t : ℝ ↦ t ^ 4) ν₀)
    (hmean : ∫ t : ℝ, t ∂ν₀ = 0) (hvar : ∫ t : ℝ, t ^ 2 ∂ν₀ = 1)
    {κ : ℝ} (hkurt : ∫ t : ℝ, t ^ 4 ∂ν₀ = κ) (a : EuclideanSpace ℝ (Fin d)) :
    1 ≤ κ ∧
      ∫ u : Fin m → EuclideanSpace ℝ (Fin d),
          ‖(m : ℝ)⁻¹ • ∑ j : Fin m, ⟪a, u j⟫ • u j - a‖ ^ 2
          ∂Measure.pi (fun _ : Fin m ↦
            (Measure.pi fun _ : Fin d ↦ ν₀).map (EuclideanSpace.equiv (Fin d) ℝ).symm) =
        (((d : ℝ) + κ - 2) / (m : ℝ)) * ‖a‖ ^ 2 := by
  have h1κ : 1 ≤ κ := by
    have h0 : 0 ≤ ∫ t : ℝ, (t ^ 2 - 1) ^ 2 ∂ν₀ := integral_nonneg fun _ ↦ sq_nonneg _
    have h2 := integrable_pow_le_four h4 (by norm_num : 2 ≤ 4)
    have hsub : Integrable (fun t : ℝ ↦ t ^ 4 - 2 * t ^ 2) ν₀ := h4.sub (h2.const_mul 2)
    rw [show (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) = fun t ↦ t ^ 4 - 2 * t ^ 2 + 1 from
        funext fun t ↦ by ring, integral_add hsub (integrable_const 1),
      integral_sub h4 (h2.const_mul 2), integral_const_mul, integral_const, probReal_univ,
      smul_eq_mul, one_mul, hkurt, hvar] at h0; linarith
  refine ⟨h1κ, ?_⟩
  let φ : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm
  have hφ : Measurable φ := (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable
  let ν_pi := Measure.pi (fun _ : Fin d ↦ ν₀); let ν := ν_pi.map φ
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  let Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun v ↦ ⟪a, v⟫ • v
  have hYc : Continuous Y := by dsimp only [Y]; fun_prop
  have hinner (w : Fin d → ℝ) : ⟪a, φ w⟫ = ∑ k : Fin d, a k * w k := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hY_exp (w : Fin d → ℝ) : ‖Y (φ w)‖ ^ 2 =
      ∑ j : Fin d, ∑ k : Fin d, ∑ i : Fin d, (a j * a k) * (w j * w k * (w i) ^ 2) := by
    rw [show ‖Y (φ w)‖ ^ 2 = ⟪a, φ w⟫ ^ 2 * ‖φ w‖ ^ 2 by simp [Y, norm_smul, mul_pow],
      hinner, EuclideanSpace.real_norm_sq_eq, sq, Finset.sum_mul_sum, Finset.sum_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun i _ ↦ by change (a j * w j * (a k * w k)) * w i ^ 2 = _; ring
  have hint4 := integral_pi_mul_mul_sq_eq (d := d) h4 hmean hvar hkurt
  have hint2 := integral_pi_mul_eq (d := d) h4 hmean hvar
  have hY_sq_int : Integrable (fun w : Fin d → ℝ ↦ ‖Y (φ w)‖ ^ 2) ν_pi := by
    simp_rw [hY_exp]; exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun i _ ↦ (hint4 j k i).1.const_mul _
  have hY_lp : MemLp Y 2 ν := (memLp_two_iff_integrable_sq_norm hYc.aestronglyMeasurable).mpr
    ((integrable_map_measure ((continuous_norm.comp hYc).pow 2).aestronglyMeasurable
      hφ.aemeasurable).mpr hY_sq_int)
  have hY_mean : ∫ v : EuclideanSpace ℝ (Fin d), Y v ∂ν = a := by
    ext i; have hc := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      (hY_lp.integrable one_le_two)
    change ∫ v, (Y v) i ∂ν = (∫ v, Y v ∂ν) i at hc
    rw [← hc, show ν = ν_pi.map φ from rfl, integral_map (f := fun v ↦ (Y v) i) hφ.aemeasurable
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hYc).aestronglyMeasurable]
    simp_rw [show ∀ w : Fin d → ℝ, (Y (φ w)) i = ∑ k : Fin d, a k * (w k * w i) from fun w ↦ by
      change ⟪a, φ w⟫ * (φ w) i = _; rw [hinner, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by change (a k * w k) * w i = _; ring]
    rw [integral_finsetSum _ fun k _ ↦ (hint2 k i).1.const_mul _]
    simp_rw [integral_const_mul, (hint2 _ _).2]; simp
  have hY_norm_sq : ∫ v : EuclideanSpace ℝ (Fin d), ‖Y v‖ ^ 2 ∂ν =
      ((d : ℝ) + κ - 1) * ‖a‖ ^ 2 := by
    rw [show ν = ν_pi.map φ from rfl, integral_map (f := fun v ↦ ‖Y v‖ ^ 2) hφ.aemeasurable
      (hYc.norm.pow 2).aestronglyMeasurable]
    change ∫ w, ‖Y (φ w)‖ ^ 2 ∂ν_pi = _; simp_rw [hY_exp]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun i _ ↦ (hint4 j k i).1.const_mul _]
    have hrow (j : Fin d) :
        ∫ w, (∑ k : Fin d, ∑ i : Fin d, (a j * a k) * (w j * w k * (w i) ^ 2)) ∂ν_pi =
          a j ^ 2 * ((d : ℝ) + κ - 1) := by
      rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun i _ ↦
          (hint4 j k i).1.const_mul _, Finset.sum_congr rfl fun k _ ↦
          integral_finsetSum _ fun i _ ↦ (hint4 j k i).1.const_mul _]
      simp_rw [integral_const_mul, (hint4 j _ _).2]
      simp [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne',
        Finset.card_erase_of_mem (Finset.mem_univ j), Nat.cast_sub hd, sq]; ring
    rw [Finset.sum_congr rfl fun j _ ↦ hrow j, ← Finset.sum_mul,
      ← EuclideanSpace.real_norm_sq_eq]; ring
  have hbatch := integral_norm_empiricalAvg_sub_mean_sq_pi hm hY_lp
  have hv := integral_norm_sub_mean_sq_eq hY_lp; rw [hY_mean] at hv hbatch; rw [hY_norm_sq] at hv
  change ∫ u : Fin m → EuclideanSpace ℝ (Fin d), ‖(m : ℝ)⁻¹ • ∑ j : Fin m, Y (u j) - a‖ ^ 2
      ∂Measure.pi (fun _ : Fin m ↦ ν) = _
  rw [hbatch, show ∫ v, ‖Y v - a‖ ^ 2 ∂ν = ((d : ℝ) + κ - 2) * ‖a‖ ^ 2 by linarith]; ring

/-- Under i.i.d. Rademacher (`±1`, fourth moment `1`) coordinate draws, the linearised
`m`-sample gradient estimator achieves mean-square error `((d - 1) / m) * ‖a‖^2`. -/
theorem rademacher_variance_floor {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (a : EuclideanSpace ℝ (Fin d)) :
    ∫ u : Fin m → EuclideanSpace ℝ (Fin d),
        ‖(m : ℝ)⁻¹ • ∑ j : Fin m, ⟪a, u j⟫ • u j - a‖ ^ 2
        ∂Measure.pi (fun _ : Fin m ↦
          (Measure.pi fun _ : Fin d ↦ rademacherMeasure).map
            (EuclideanSpace.equiv (Fin d) ℝ).symm) =
      (((d : ℝ) - 1) / (m : ℝ)) * ‖a‖ ^ 2 := by
  simpa only [show (d : ℝ) + 1 - 2 = (d : ℝ) - 1 by ring] using
    (rem_variance_floor_iid hd hm (κ := 1) (integrable_pow_rademacherMeasure 4)
      integral_id_rademacherMeasure
      (by rw [integral_pow_rademacherMeasure, ite_eq_left_iff]; exact fun h ↦ absurd ⟨1, rfl⟩ h)
      (by rw [integral_pow_rademacherMeasure, ite_eq_left_iff]; exact fun h ↦ absurd ⟨2, rfl⟩ h)
      a).2

private lemma integrable_pow_four_of_eight {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀]
    (h8 : Integrable (fun t : ℝ ↦ t ^ 8) ν₀) :
    Integrable (fun t : ℝ ↦ t ^ 4) ν₀ := by
  refine ((integrable_const (1 : ℝ)).add h8).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have h8' : |t| ^ 8 = t ^ 8 := by rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, sq_abs]; ring
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow]
  rcases le_or_gt |t| 1 with hle | hgt
  · linarith [pow_le_one₀ (n := 4) (abs_nonneg t) hle, show 0 ≤ t ^ 8 by positivity]
  · linarith [pow_le_pow_right₀ hgt.le (by norm_num : 4 ≤ 8)]

private lemma finset_sum_pow_four_le {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ i ∈ s, g i) ^ 4 ≤ (8 : ℝ) ^ s.card * ∑ i ∈ s, g i ^ 4 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha0 : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, g i := Finset.sum_nonneg fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hq0 : 0 ≤ ∑ i ∈ s, g i ^ 4 :=
      Finset.sum_nonneg fun i hi ↦ pow_nonneg (hg i (Finset.mem_insert_of_mem hi)) 4
    have ih' := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hpair : (g a + ∑ i ∈ s, g i) ^ 4 ≤ 8 * (g a ^ 4 + (∑ i ∈ s, g i) ^ 4) := by
      nlinarith [sq_nonneg (g a - ∑ i ∈ s, g i), sq_nonneg (g a + ∑ i ∈ s, g i)]
    have h1 : (1 : ℝ) ≤ (8 : ℝ) ^ s.card := one_le_pow₀ (by norm_num)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      pow_succ' (8 : ℝ)]
    calc (g a + ∑ i ∈ s, g i) ^ 4
      _ ≤ 8 * (g a ^ 4 + (∑ i ∈ s, g i) ^ 4) := hpair
      _ ≤ 8 * (g a ^ 4 + (8 : ℝ) ^ s.card * ∑ i ∈ s, g i ^ 4) := by linarith
      _ ≤ 8 * (8 : ℝ) ^ s.card * (g a ^ 4 + ∑ i ∈ s, g i ^ 4) := by
        nlinarith [pow_nonneg ha0 4]

private lemma integrable_norm_pow_eight_pi_map {d : ℕ} {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀]
    (h8 : Integrable (fun t : ℝ ↦ t ^ 8) ν₀) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 8)
      ((Measure.pi fun _ : Fin d ↦ ν₀).map (EuclideanSpace.equiv (Fin d) ℝ).symm) := by
  let φ : (Fin d → ℝ) ≃ EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm
  have hφ : Measurable φ := (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable
  let ν_pi := Measure.pi (fun _ : Fin d ↦ ν₀)
  refine (integrable_map_measure (continuous_norm.pow 8).aestronglyMeasurable
    hφ.aemeasurable).mpr ?_
  have hint_coord (i : Fin d) : Integrable (fun w : Fin d → ℝ ↦ w i ^ 8) ν_pi :=
    (measurePreserving_eval (fun _ : Fin d ↦ ν₀) i).integrable_comp_of_integrable h8
  refine ((integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i).const_mul ((8 : ℝ) ^ d)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun w ↦ ?_)
  simp only [Function.comp_apply, Pi.pow_apply, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 8)]
  rw [show ‖φ w‖ ^ 8 = (‖φ w‖ ^ 2) ^ 4 by ring, EuclideanSpace.real_norm_sq_eq]
  have hsum4 :=
    finset_sum_pow_four_le Finset.univ (fun i : Fin d ↦ w i ^ 2) fun i _ ↦ sq_nonneg (w i)
  simp only [Finset.card_univ, Fintype.card_fin, ← pow_mul] at hsum4
  exact hsum4

/-- For an i.i.d. direction distribution with zero-mean, unit-variance entries, finite eighth
moment, and kurtosis `κ`, the central-difference gradient estimator MSE converges as `μ → 0⁺`
to the asymptotic variance floor `((d + κ - 2) / m) * ‖∇f(x)‖^2`. -/
theorem rem_variance_floor_iid_tendsto {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 3 f) {M₃ : ℝ}
    (hM₃ : ∀ y : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 3 f y‖ ≤ M₃)
    {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀]
    (h8 : Integrable (fun t : ℝ ↦ t ^ 8) ν₀)
    (hmean : ∫ t : ℝ, t ∂ν₀ = 0) (hvar : ∫ t : ℝ, t ^ 2 ∂ν₀ = 1)
    {κ : ℝ} (hkurt : ∫ t : ℝ, t ^ 4 ∂ν₀ = κ) (x : EuclideanSpace ℝ (Fin d)) :
    let ν := (Measure.pi fun _ : Fin d ↦ ν₀).map (EuclideanSpace.equiv (Fin d) ℝ).symm
    Filter.Tendsto
      (fun μ : ℝ ↦ ∫ u : Fin m → EuclideanSpace ℝ (Fin d),
        ‖(m : ℝ)⁻¹ • ∑ j : Fin m, centralDiff f μ x (u j) • u j - gradient f x‖ ^ 2
        ∂Measure.pi (fun _ : Fin m ↦ ν))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((((d : ℝ) + κ - 2) / (m : ℝ)) * ‖gradient f x‖ ^ 2)) := by
  intro ν
  have hφ : Measurable (EuclideanSpace.equiv (Fin d) ℝ).symm :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  let μπ := Measure.pi (fun _ : Fin m ↦ ν)
  have h4 : Integrable (fun t : ℝ ↦ t ^ 4) ν₀ := integrable_pow_four_of_eight h8
  have h8_ν : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 8) ν :=
    integrable_norm_pow_eight_pi_map h8
  have h4_ν : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 4) ν := by
    refine ((integrable_const (1 : ℝ)).add h8_ν).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [Pi.add_apply, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4)]
    rcases le_or_gt ‖v‖ 1 with hle | hgt
    · linarith [pow_le_one₀ (n := 4) (norm_nonneg v) hle, show 0 ≤ ‖v‖ ^ 8 by positivity]
    · linarith [pow_le_pow_right₀ hgt.le (by norm_num : 4 ≤ 8)]
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ x)
  let Y : ℝ → (Fin m → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun μ u ↦ (m : ℝ)⁻¹ • ∑ j : Fin m, centralDiff f μ x (u j) • u j - gradient f x
  let Y₀ : (Fin m → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ (m : ℝ)⁻¹ • ∑ j : Fin m, ⟪gradient f x, u j⟫ • u j - gradient f x
  let W : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun u ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, ‖u j‖ ^ 4
  have hW_lp : MemLp W 2 μπ := by
    have hnorm4 : MemLp (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ 4) 2 ν :=
      (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
        (by simpa only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 4), ← pow_mul] using h8_ν)
    have hcoord (j : Fin m) :
        MemLp (fun u : Fin m → EuclideanSpace ℝ (Fin d) ↦ ‖u j‖ ^ 4) 2 μπ :=
      hnorm4.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m ↦ ν) j)
    simpa only [W, Pi.mul_def] using
      (memLp_finsetSum Finset.univ fun j _ ↦ hcoord j).const_mul (m : ℝ)⁻¹
  have hW_sq_int : Integrable (fun u ↦ W u ^ 2) μπ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hW_lp.norm.integrable_sq
  have hY₀_lp : MemLp Y₀ 2 μπ := by
    have hterm_ν : MemLp (fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪gradient f x, v⟫ • v) 2 ν := by
      refine (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr ?_
      refine (h4_ν.const_mul (‖gradient f x‖ ^ 2)).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, Real.norm_eq_abs, mul_pow,
        show ‖v‖ ^ 4 = ‖v‖ ^ 2 * ‖v‖ ^ 2 by ring, ← mul_assoc]
      have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (gradient f x) v) 2
      rw [mul_pow] at h1
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hcoord (j : Fin m) :
        MemLp (fun u : Fin m → EuclideanSpace ℝ (Fin d) ↦ ⟪gradient f x, u j⟫ • u j) 2 μπ :=
      hterm_ν.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m ↦ ν) j)
    convert ((memLp_finsetSum Finset.univ fun j _ ↦ hcoord j).const_smul (m : ℝ)⁻¹).sub
      (memLp_const (gradient f x))
  have hdiff_bound {μ : ℝ} (hμ : 0 < μ) (u : Fin m → EuclideanSpace ℝ (Fin d)) :
      ‖Y μ u - Y₀ u‖ ≤ ((μ ^ 2 / 6) * M₃) * W u := by
    have hsub : Y μ u - Y₀ u =
        (m : ℝ)⁻¹ • ∑ j : Fin m, (centralDiff f μ x (u j) - ⟪gradient f x, u j⟫) • u j := by
      simp only [Y, Y₀, sub_sub_sub_cancel_right, ← smul_sub, ← Finset.sum_sub_distrib, ← sub_smul]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _)
      (inv_nonneg.mpr (Nat.cast_nonneg m))).trans ?_
    have hterm (j : Fin m) :
        ‖(centralDiff f μ x (u j) - ⟪gradient f x, u j⟫) • u j‖ ≤
          ((μ ^ 2 / 6) * M₃) * ‖u j‖ ^ 4 := by
      rw [norm_smul, Real.norm_eq_abs]
      have hcd := centralDiff_sub_inner_le hf x (u j) hμ fun _ _ ↦ hM₃ _
      nlinarith [norm_nonneg (u j), show ‖u j‖ ^ 4 = ‖u j‖ ^ 3 * ‖u j‖ by ring]
    calc (m : ℝ)⁻¹ * ∑ j : Fin m, ‖(centralDiff f μ x (u j) - ⟪gradient f x, u j⟫) • u j‖
      _ ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, ((μ ^ 2 / 6) * M₃) * ‖u j‖ ^ 4 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j)
          (inv_nonneg.mpr (Nat.cast_nonneg m))
      _ = ((μ ^ 2 / 6) * M₃) * W u := by simp only [W, ← Finset.mul_sum]; ring
  have hcross_int : Integrable (fun u ↦ 2 * ‖Y₀ u‖ * W u) μπ := by
    refine (hY₀_lp.norm.integrable_sq.add hW_lp.norm.integrable_sq).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun u ↦ ?_)
    have hW_nn : 0 ≤ W u := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
      (Finset.sum_nonneg fun j _ ↦ pow_nonneg (norm_nonneg _) 4)
    simp only [Pi.add_apply, Real.norm_eq_abs, sq_abs]
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (‖Y₀ u‖ - W u)]
  have h_eq := (rem_variance_floor_iid hd hm h4 hmean hvar hkurt (gradient f x)).2
  rw [← h_eq]
  change Filter.Tendsto (fun μ : ℝ ↦ ∫ u, ‖Y μ u‖ ^ 2 ∂μπ) (𝓝[>] (0 : ℝ))
    (𝓝 (∫ u, ‖Y₀ u‖ ^ 2 ∂μπ))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero'
    (g := fun μ : ℝ ↦
      ((μ ^ 2 / 6) * M₃) * (∫ u, 2 * ‖Y₀ u‖ * W u ∂μπ) +
        ((μ ^ 2 / 6) * M₃) ^ 2 * (∫ u, W u ^ 2 ∂μπ))
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
    set c : ℝ := (μ ^ 2 / 6) * M₃
    have hc_nn : 0 ≤ c := by positivity
    have hW_nn (u) : 0 ≤ W u := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m))
      (Finset.sum_nonneg fun j _ ↦ pow_nonneg (norm_nonneg _) 4)
    have hY_cont : Continuous (Y μ) := by
      dsimp only [Y]
      have hf_cont := hf.continuous
      simp_rw [centralDiff_def]
      fun_prop
    have hY_sq_int : Integrable (fun u ↦ ‖Y μ u‖ ^ 2) μπ := by
      refine ((hY₀_lp.norm.integrable_sq.const_mul 2).add
        (hW_sq_int.const_mul (2 * c ^ 2))).mono'
        (hY_cont.norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
      have h1 : ‖Y μ u‖ ≤ ‖Y₀ u‖ + c * W u := by
        dsimp only [c]; linarith [norm_sub_norm_le (Y μ u) (Y₀ u), hdiff_bound hμ u]
      simp only [Pi.add_apply, Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (Y μ u), norm_nonneg (Y₀ u), mul_nonneg hc_nn (hW_nn u),
        sq_nonneg (‖Y₀ u‖ - c * W u)]
    rw [← integral_sub hY_sq_int hY₀_lp.norm.integrable_sq]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : Integrable (fun u ↦ c * (2 * ‖Y₀ u‖ * W u) + c ^ 2 * W u ^ 2) μπ :=
      (hcross_int.const_mul c).add (hW_sq_int.const_mul (c ^ 2))
    refine (integral_mono (hY_sq_int.sub hY₀_lp.norm.integrable_sq).norm hpt fun u ↦ ?_).trans_eq ?_
    · have hbd := hdiff_bound hμ u
      have h1 : ‖Y μ u‖ - ‖Y₀ u‖ ≤ c * W u := (norm_sub_norm_le _ _).trans hbd
      have h2 : ‖Y₀ u‖ - ‖Y μ u‖ ≤ c * W u :=
        (norm_sub_norm_le _ _).trans (by rw [norm_sub_rev]; exact hbd)
      have habs : |‖Y μ u‖ - ‖Y₀ u‖| ≤ c * W u := abs_le.mpr ⟨by linarith, h1⟩
      have hsum : ‖Y μ u‖ + ‖Y₀ u‖ ≤ 2 * ‖Y₀ u‖ + c * W u := by linarith
      simp only [Pi.sub_apply, Real.norm_eq_abs]
      rw [show ‖Y μ u‖ ^ 2 - ‖Y₀ u‖ ^ 2 =
        (‖Y μ u‖ - ‖Y₀ u‖) * (‖Y μ u‖ + ‖Y₀ u‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      calc |‖Y μ u‖ - ‖Y₀ u‖| * (‖Y μ u‖ + ‖Y₀ u‖)
        _ ≤ (c * W u) * (2 * ‖Y₀ u‖ + c * W u) :=
          mul_le_mul habs hsum (add_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg hc_nn (hW_nn u))
        _ = c * (2 * ‖Y₀ u‖ * W u) + c ^ 2 * W u ^ 2 := by ring
    · rw [integral_add (hcross_int.const_mul c) (hW_sq_int.const_mul (c ^ 2)),
        integral_const_mul, integral_const_mul]
  · have hc_tendsto : Filter.Tendsto (fun μ : ℝ ↦ (μ ^ 2 / 6) * M₃) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using (((continuous_pow 2 : Continuous fun μ : ℝ ↦ μ ^ 2).div_const 6).mul_const
          M₃).tendsto 0)
    simpa using (hc_tendsto.mul_const (∫ u, 2 * ‖Y₀ u‖ * W u ∂μπ)).add
      ((hc_tendsto.pow 2).mul_const (∫ u, W u ^ 2 ∂μπ))

/-- Under i.i.d. Rademacher (`±1`, kurtosis `κ = 1`) coordinate draws, the central-difference
gradient estimator MSE converges as `μ → 0⁺` to the minimum variance floor
`((d - 1) / m) * ‖∇f(x)‖^2`. -/
theorem rademacher_variance_floor_tendsto {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 3 f) {M₃ : ℝ}
    (hM₃ : ∀ y : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 3 f y‖ ≤ M₃)
    (x : EuclideanSpace ℝ (Fin d)) :
    let ν := (Measure.pi fun _ : Fin d ↦ rademacherMeasure).map
      (EuclideanSpace.equiv (Fin d) ℝ).symm
    Filter.Tendsto
      (fun μ : ℝ ↦ ∫ u : Fin m → EuclideanSpace ℝ (Fin d),
        ‖(m : ℝ)⁻¹ • ∑ j : Fin m, centralDiff f μ x (u j) • u j - gradient f x‖ ^ 2
        ∂Measure.pi (fun _ : Fin m ↦ ν))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((((d : ℝ) - 1) / (m : ℝ)) * ‖gradient f x‖ ^ 2)) := by
  simpa only [show (d : ℝ) + 1 - 2 = (d : ℝ) - 1 by ring] using
    rem_variance_floor_iid_tendsto hd hm hf hM₃ (κ := 1) (integrable_pow_rademacherMeasure 8)
      integral_id_rademacherMeasure
      (by rw [integral_pow_rademacherMeasure, ite_eq_left_iff]; exact fun h ↦ absurd ⟨1, rfl⟩ h)
      (by rw [integral_pow_rademacherMeasure, ite_eq_left_iff]; exact fun h ↦ absurd ⟨2, rfl⟩ h)
      x

end VarianceFloor

end Papers.arxiv_2610_24373

end
