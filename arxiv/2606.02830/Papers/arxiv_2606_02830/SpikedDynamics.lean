module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Fazla, Abolfazl Hashemi, "Mitigating
   Spurious Correlations with Memorization-Guided Dataset De-Biasing", arXiv:2606.02830 (v1),
   https://arxiv.org/abs/2606.02830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SpikedSampleCovariance.PopulationCovariance
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2606_02830.NTKDecomposition
public import Papers.arxiv_2606_02830.ProblemSetting

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Homogeneous Spiked Covariance NTK Gradient Flow Dynamics

This module formalizes Theorem 1 (`sec/dist_feats.tex`) and Appendix Section A.1
(`appendix/sec_a.tex`) of Fazla and Hashemi (`arXiv:2606.02830v1`):

- **Subnetwork NTK ODE & Gradient-Flow Bridge**: `hasDerivAt_expectedSublogit_of_ode` and
  `hasDerivAt_subLogit_of_decomposedGradientFlow`.
- **Homogeneous Spiked Model (Section A.1 & Main Theorem 1)**:
  `IsHomoSpikedKernel` (`assum:homo_spike`), `hasDerivAt_expected_homo_sublogits`
  (`thm:homo_velocity`), `hasDerivAt_expected_homo_margins` & `simplicity_bias_iff_homo`
  (`cor:homo_bias_condition`), `exists_time_homo_margin_and_loss_divergence` (`thm:thm_1` /
  `thm:homo_loss_divergence`), exact zero-variance second derivative & linearized acceleration
  `homoLinearizedAccel` (`thm:homo_acceleration`), and `homo_majority_deceleration` /
  `homo_minority_accel_iff` / `homo_relative_saturation_strength` (`cor:homo_accel_dynamics`).

Note on linearization (Theorem 2): `thm:homo_acceleration` analyzes the paper's linearized
acceleration operator replacing `σ'(-yᵢ hᵢ(0))` by `σ'(0) = 1/4` (Eq. (22)), while
`hasDerivAt_expected_homo_velocity_at_zeroInit` proves that for zero-variance initialization
(`h₀ = 0` a.e.), this formula agrees with the exact second time derivative.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Gradient InnerProductSpace Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2606_02830

/-! ### 1. Subnetwork Expected Logit Differentiation and Gradient-Flow Bridge -/

section SubnetworkODE

/-- General differentiation under the expectation for a subnetwork logit trajectory
`sub : Ω → ℝ → ℝ` driven by the total logit `h : Fin n → Ω → ℝ → ℝ` through subnetwork kernel row
`Ksub : Fin n → ℝ`. -/
theorem hasDerivAt_expectedSublogit_of_ode {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (sub : Ω → ℝ → ℝ) (h : Fin n → Ω → ℝ → ℝ)
    (Ksub y : Fin n → ℝ) {t₀ r : ℝ} (hr : 0 < r)
    (h_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun ω ↦ sub ω t) P)
    (h_measi : ∀ i, AEStronglyMeasurable (fun ω ↦ h i ω t₀) P)
    (h_int : Integrable (fun ω ↦ sub ω t₀) P)
    (h_ode : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball t₀ r,
      HasDerivAt (sub ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Ksub i * logisticLossDeriv (y i) (h i ω t)) t) :
    HasDerivAt (fun t ↦ ∫ ω, sub ω t ∂P)
      (-(n : ℝ)⁻¹ * ∑ i : Fin n, Ksub i * ∫ ω, logisticLossDeriv (y i) (h i ω t₀) ∂P) t₀ := by
  let B : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, |Ksub i| * |y i|
  let F' : ℝ → Ω → ℝ := fun t ω ↦
    -(n : ℝ)⁻¹ * ∑ i : Fin n, Ksub i * logisticLossDeriv (y i) (h i ω t)
  have hterm_meas : ∀ i : Fin n,
      AEStronglyMeasurable (fun ω ↦ Ksub i * logisticLossDeriv (y i) (h i ω t₀)) P := by
    intro i
    have hcont : Continuous fun u : ℝ ↦ -y i * Real.sigmoid (-y i * u) :=
      continuous_const.mul (_root_.continuous_sigmoid.comp (continuous_const.mul continuous_id))
    exact (hcont.measurable.comp_aemeasurable (h_measi i).aemeasurable).aestronglyMeasurable
      |>.const_mul (Ksub i)
  have hsum_meas : AEStronglyMeasurable
      (fun ω ↦ ∑ i : Fin n, Ksub i * logisticLossDeriv (y i) (h i ω t₀)) P := by
    rw [show (fun ω ↦ ∑ i : Fin n, Ksub i * logisticLossDeriv (y i) (h i ω t₀)) =
        ∑ i : Fin n, (fun ω ↦ Ksub i * logisticLossDeriv (y i) (h i ω t₀)) from by ext ω; simp]
    exact Finset.aestronglyMeasurable_sum _ fun i _ ↦ hterm_meas i
  have h_bound : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball t₀ r, ‖F' t ω‖ ≤ B := by
    refine .of_forall fun ω t _ ↦ ?_
    rw [Real.norm_eq_abs]
    dsimp only [F', B]
    rw [abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
    calc |∑ i : Fin n, Ksub i * logisticLossDeriv (y i) (h i ω t)|
        ≤ ∑ i : Fin n, |Ksub i * logisticLossDeriv (y i) (h i ω t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |Ksub i| * |logisticLossDeriv (y i) (h i ω t)| := by simp_rw [abs_mul]
      _ ≤ ∑ i : Fin n, |Ksub i| * |y i| :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (abs_logisticLossDeriv_le _ _) (abs_nonneg _)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (F := fun t ω ↦ sub ω t) (F' := F') (x₀ := t₀) (bound := fun _ ↦ B)
    (s := Metric.ball t₀ r) (Metric.ball_mem_nhds t₀ hr)
    h_meas h_int (hsum_meas.const_mul (-(n : ℝ)⁻¹)) h_bound (integrable_const B) h_ode).2
  have hterm_int : ∀ i : Fin n,
      Integrable (fun ω ↦ Ksub i * logisticLossDeriv (y i) (h i ω t₀)) P := by
    intro i
    refine Integrable.of_bound (hterm_meas i) (|Ksub i| * |y i|) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_logisticLossDeriv_le _ _) (abs_nonneg _)
  refine hmain.congr_deriv ?_
  dsimp only [F']
  rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ ↦ hterm_int i]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]

/-- Under gradient flow of `decomposedLogit` over `WithLp 2 (E × F)`, each subnetwork logit
`hc (projC x₀) (w t).fst` and `hs (projS x₀) (w t).snd` obeys its own NTK ODE driven by
total-logit loss gradients. -/
theorem hasDerivAt_subLogit_of_decomposedGradientFlow {X Xc Xs E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {n : ℕ} (projC : X → Xc) (projS : X → Xs) (hc : Xc → E → ℝ) (hs : Xs → F → ℝ)
    (x : Fin n → X) (y : Fin n → ℝ) (w : ℝ → WithLp 2 (E × F)) {t : ℝ}
    (hw : HasDerivAt w
      (-gradient (ermLoss logisticLoss (decomposedLogit projC projS hc hs) x y) (w t)) t)
    (x₀ : X) (hhc₀ : DifferentiableAt ℝ (hc (projC x₀)) (w t).fst)
    (hhs₀ : DifferentiableAt ℝ (hs (projS x₀)) (w t).snd)
    (hhci : ∀ i, DifferentiableAt ℝ (hc (projC (x i))) (w t).fst)
    (hhsi : ∀ i, DifferentiableAt ℝ (hs (projS (x i))) (w t).snd) :
    HasDerivAt (fun s ↦ hc (projC x₀) (w s).fst)
      (-(n : ℝ)⁻¹ * ∑ i : Fin n, empiricalNTK hc (w t).fst (projC x₀) (projC (x i)) *
        logisticLossDeriv (y i) (decomposedLogit projC projS hc hs (x i) (w t))) t ∧
    HasDerivAt (fun s ↦ hs (projS x₀) (w s).snd)
      (-(n : ℝ)⁻¹ * ∑ i : Fin n, empiricalNTK hs (w t).snd (projS x₀) (projS (x i)) *
        logisticLossDeriv (y i) (decomposedLogit projC projS hc hs (x i) (w t))) t := by
  let h := decomposedLogit projC projS hc hs
  have hgrad : gradient (ermLoss logisticLoss h x y) (w t) = (n : ℝ)⁻¹ • ∑ i : Fin n,
      logisticLossDeriv (y i) (h (x i) (w t)) •
        WithLp.toLp 2 (gradient (hc (projC (x i))) (w t).fst,
          gradient (hs (projS (x i))) (w t).snd) := by
    rw [gradient_ermLoss logisticLoss h x y (w t)
      (fun i ↦ hasDerivAt_logisticLoss (y i) (h (x i) (w t)))
      (fun i ↦ (hasGradientAt_decomposedLogit projC projS hc hs (x i) (w t)
        (hhci i) (hhsi i)).differentiableAt)]
    refine congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [(hasGradientAt_decomposedLogit projC projS hc hs (x i) (w t)
      (hhci i) (hhsi i)).gradient]
  have hwfst : HasDerivAt (fun s ↦ (w s).fst)
      (-(n : ℝ)⁻¹ • ∑ i : Fin n, logisticLossDeriv (y i) (h (x i) (w t)) •
        gradient (hc (projC (x i))) (w t).fst) t := by
    have hcomp := (WithLp.fstL 2 ℝ E F).hasFDerivAt.comp_hasDerivAt t hw
    refine hcomp.congr_deriv ?_
    rw [map_neg, hgrad, map_smul, map_sum, neg_smul]
    simp only [map_smul, WithLp.fstL_apply]
    rfl
  have hwsnd : HasDerivAt (fun s ↦ (w s).snd)
      (-(n : ℝ)⁻¹ • ∑ i : Fin n, logisticLossDeriv (y i) (h (x i) (w t)) •
        gradient (hs (projS (x i))) (w t).snd) t := by
    have hcomp := (WithLp.sndL 2 ℝ E F).hasFDerivAt.comp_hasDerivAt t hw
    refine hcomp.congr_deriv ?_
    rw [map_neg, hgrad, map_smul, map_sum, neg_smul]
    simp only [map_smul, WithLp.sndL_apply]
    rfl
  constructor
  · have hccomp := hhc₀.hasFDerivAt.comp_hasDerivAt t hwfst
    refine hccomp.congr_deriv ?_
    rw [hhc₀.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
    simp only [real_inner_smul_right, inner_sum, empiricalNTK_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  · have hscomp := hhs₀.hasFDerivAt.comp_hasDerivAt t hwsnd
    refine hscomp.congr_deriv ?_
    rw [hhs₀.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
    simp only [real_inner_smul_right, inner_sum, empiricalNTK_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- If `f 0 = 0` and `HasDerivAt f d 0` with `0 < d`, then `f` is strictly positive on an open
interval `(0, T)`. -/
lemma exists_pos_of_hasDerivAt_zero_pos {f : ℝ → ℝ} {d : ℝ} (hf0 : f 0 = 0)
    (hd : HasDerivAt f d 0) (hd_pos : 0 < d) :
    ∃ T > 0, ∀ t ∈ Set.Ioo 0 T, 0 < f t := by
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * (f (0 + t) - f 0) :=
    hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hd_pos)
  rcases Metric.mem_nhdsWithin_iff.mp hmem with ⟨T, hT, hball⟩
  refine ⟨T, hT, fun t ht ↦ ?_⟩
  have hmem' : t ∈ Metric.ball (0 : ℝ) T ∩ Set.Ioi 0 :=
    ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2, ht.1⟩
  have hslope : 0 < t⁻¹ * f t := by
    have hraw := hball hmem'
    simpa [hf0, zero_add] using hraw
  simpa [mul_inv_cancel_left₀ ht.1.ne'] using mul_pos ht.1 hslope

/-- If `f 0 = 0` and `HasDerivAt f d 0` with `d < 0`, then `f` is strictly negative on an open
interval `(0, T)`. -/
lemma exists_neg_of_hasDerivAt_zero_neg {f : ℝ → ℝ} {d : ℝ} (hf0 : f 0 = 0)
    (hd : HasDerivAt f d 0) (hd_neg : d < 0) :
    ∃ T > 0, ∀ t ∈ Set.Ioo 0 T, f t < 0 := by
  obtain ⟨T, hT, hpos⟩ := exists_pos_of_hasDerivAt_zero_pos (f := fun t ↦ -f t) (d := -d)
    (by simp [hf0]) hd.neg (neg_pos.mpr hd_neg)
  exact ⟨T, hT, fun t ht ↦ neg_pos.mp (hpos t ht)⟩

end SubnetworkODE

/-! ### 2. Homogeneous Spiked Model (`assum:homo_spike` through `cor:homo_accel_dynamics`) -/

section HomogeneousSpiked

/-- **Assumption 4 (`assum:homo_spike`)**: uniform rank-1 spiked NTK decomposition
`K_c(j, i) = βc * y_j * y_i` and `K_s(j, i) = βs * a_j * a_i` with `βc, βs > 0`. -/
@[expose] def IsHomoSpikedKernel {n : ℕ} (Kc Ks : Fin n → Fin n → ℝ) (y a : Fin n → ℝ)
    (βc βs : ℝ) : Prop :=
  0 < βc ∧ 0 < βs ∧
    (∀ j i, Kc j i = βc * y j * y i) ∧
    (∀ j i, Ks j i = βs * a j * a i)

/-- Unfolding lemma for `IsHomoSpikedKernel`. -/
lemma isHomoSpikedKernel_def {n : ℕ} (Kc Ks : Fin n → Fin n → ℝ) (y a : Fin n → ℝ)
    (βc βs : ℝ) :
    IsHomoSpikedKernel Kc Ks y a βc βs = (0 < βc ∧ 0 < βs ∧
      (∀ j i, Kc j i = βc * y j * y i) ∧ (∀ j i, Ks j i = βs * a j * a i)) := by rfl

/-- Characterization of `IsHomoSpikedKernel`. -/
@[simp, grind =]
lemma isHomoSpikedKernel_iff {n : ℕ} (Kc Ks : Fin n → Fin n → ℝ) (y a : Fin n → ℝ)
    (βc βs : ℝ) :
    IsHomoSpikedKernel Kc Ks y a βc βs ↔ 0 < βc ∧ 0 < βs ∧
      (∀ j i, Kc j i = βc * y j * y i) ∧ (∀ j i, Ks j i = βs * a j * a i) := by exact Iff.rfl

/-- Under `IsHomoSpikedKernel`, the combined kernel matrix equals `twoSpikeNTK y a βc βs`. -/
theorem homoSpikedKernel_sum_eq_twoSpikeNTK {n : ℕ} {Kc Ks : Fin n → Fin n → ℝ}
    {y a : Fin n → ℝ} {βc βs : ℝ} (hk : IsHomoSpikedKernel Kc Ks y a βc βs) :
    (Matrix.of fun j i ↦ Kc j i + Ks j i) = twoSpikeNTK y a βc βs := by
  ext j i
  simp [twoSpikeNTK_apply, hk.2.2.1 j i, hk.2.2.2 j i]

/-- Expected margin `m̄_t(x_j) = E_{W₀}[y_j * h_j(t)]`. -/
@[expose] noncomputable def expectedMargin {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (h : Fin n → Ω → ℝ → ℝ) (y : Fin n → ℝ) (j : Fin n) (t : ℝ) : ℝ :=
  ∫ ω, y j * h j ω t ∂P

/-- Unfolding lemma for `expectedMargin`. -/
lemma expectedMargin_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (h : Fin n → Ω → ℝ → ℝ) (y : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    expectedMargin P h y j t = ∫ ω, y j * h j ω t ∂P := by rfl

/-- `expectedMargin` factors out the deterministic label `y j`. -/
lemma expectedMargin_eq_mul_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (h : Fin n → Ω → ℝ → ℝ) (y : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    expectedMargin P h y j t = y j * ∫ ω, h j ω t ∂P := by
  simp only [expectedMargin_def, integral_const_mul]

/-- Under integrable `SymmetricLogitInit`, the expected initial margin equals zero. -/
lemma expectedMargin_zero_eq_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (h : Fin n → Ω → ℝ → ℝ) (y : Fin n → ℝ) (j : Fin n)
    (hsym : SymmetricLogitInit P (fun ω ↦ h j ω 0))
    (h_int : Integrable (fun ω ↦ h j ω 0) P) :
    expectedMargin P h y j 0 = 0 := by
  rw [expectedMargin_eq_mul_integral, hsym.integral_eq_zero h_int, mul_zero]

/-- **Theorem 0 (`thm:homo_velocity`, Appendix A.1)**: initial expected subnetwork and total logit
velocities under the homogeneous spiked NTK model. -/
theorem hasDerivAt_expected_homo_sublogits {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hc hs : Fin n → Ω → ℝ → ℝ)
    (Kc Ks : Fin n → Fin n → ℝ) (y a : Fin n → ℝ) {α βc βs r : ℝ} (hr : 0 < r)
    (hdata : IsSpuriousDataset n y a α) (hkern : IsHomoSpikedKernel Kc Ks y a βc βs)
    (hsym : ∀ i, SymmetricLogitInit P (fun ω ↦ hc i ω 0 + hs i ω 0))
    (h_measc : ∀ j, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hc j ω t) P)
    (h_meass : ∀ j, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hs j ω t) P)
    (h_intc : ∀ j, Integrable (fun ω ↦ hc j ω 0) P)
    (h_ints : ∀ j, Integrable (fun ω ↦ hs j ω 0) P)
    (h_odec : ∀ j, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hc j ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Kc j i * logisticLossDeriv (y i) (hc i ω t + hs i ω t)) t)
    (h_odes : ∀ j, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hs j ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Ks j i * logisticLossDeriv (y i) (hc i ω t + hs i ω t)) t) :
    ∀ j : Fin n,
      HasDerivAt (fun t ↦ ∫ ω, hc j ω t ∂P) (βc / 2 * y j) 0 ∧
      HasDerivAt (fun t ↦ ∫ ω, hs j ω t ∂P) (βs * (2 * α - 1) / 2 * a j) 0 ∧
      HasDerivAt (fun t ↦ ∫ ω, (hc j ω t + hs j ω t) ∂P)
        (βc / 2 * y j + βs * (2 * α - 1) / 2 * a j) 0 := by
  intro j
  have hmeasi : ∀ i, AEStronglyMeasurable (fun ω ↦ hc i ω 0 + hs i ω 0) P := fun i ↦
    (h_intc i).aestronglyMeasurable.add (h_ints i).aestronglyMeasurable
  have hinit : ∀ i : Fin n,
      ∫ ω, logisticLossDeriv (y i) (hc i ω 0 + hs i ω 0) ∂P = -(1 / 2) * y i :=
    fun i ↦ expected_init_grad_eq P (hsym i) (y i)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hdata.1
  have hdc_raw := hasDerivAt_expectedSublogit_of_ode P (hc j)
    (fun i ω t ↦ hc i ω t + hs i ω t) (Kc j) y hr (h_measc j) hmeasi (h_intc j) (h_odec j)
  have hdc : HasDerivAt (fun t ↦ ∫ ω, hc j ω t ∂P) (βc / 2 * y j) 0 := by
    refine hdc_raw.congr_deriv ?_
    simp_rw [hinit, hkern.2.2.1 j]
    have hsum : ∑ i : Fin n, βc * y j * y i * (-(1 / 2) * y i) =
        -(βc / 2 * y j) * ∑ i : Fin n, y i * y i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    have hyy : ∑ i : Fin n, y i * y i = (n : ℝ) := by simp_rw [hdata.2.1.mul_self]; simp
    rw [hyy]
    field_simp [hn_pos.ne']
  have hds_raw := hasDerivAt_expectedSublogit_of_ode P (hs j)
    (fun i ω t ↦ hc i ω t + hs i ω t) (Ks j) y hr (h_meass j) hmeasi (h_ints j) (h_odes j)
  have hds : HasDerivAt (fun t ↦ ∫ ω, hs j ω t ∂P) (βs * (2 * α - 1) / 2 * a j) 0 := by
    refine hds_raw.congr_deriv ?_
    simp_rw [hinit, hkern.2.2.2 j]
    have hsum : ∑ i : Fin n, βs * a j * a i * (-(1 / 2) * y i) =
        -(βs / 2 * a j) * ∑ i : Fin n, a i * y i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, sum_spurious_mul_label_eq hdata]
    field_simp [hn_pos.ne']
  have hmeas_sum : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hc j ω t + hs j ω t) P :=
    (h_measc j).and (h_meass j) |>.mono fun _ ht ↦ ht.1.add ht.2
  have hode_sum : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (fun s ↦ hc j ω s + hs j ω s)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, (Kc j i + Ks j i) *
          logisticLossDeriv (y i) (hc i ω t + hs i ω t)) t := by
    filter_upwards [h_odec j, h_odes j] with ω hωc hωs t ht
    refine ((hωc t ht).add (hωs t ht)).congr_deriv ?_
    simp_rw [add_mul, Finset.sum_add_distrib, mul_add]
  have hdsum_raw := hasDerivAt_expectedSublogit_of_ode P (fun ω s ↦ hc j ω s + hs j ω s)
    (fun i ω t ↦ hc i ω t + hs i ω t) (fun i ↦ Kc j i + Ks j i) y hr
    hmeas_sum hmeasi ((h_intc j).add (h_ints j)) hode_sum
  refine ⟨hdc, hds, hdsum_raw.congr_deriv ?_⟩
  simp_rw [hinit, hkern.2.2.1 j, hkern.2.2.2 j, add_mul, Finset.sum_add_distrib]
  have hc_eval : ∑ i : Fin n, βc * y j * y i * (-(1 / 2) * y i) =
      -(βc / 2 * y j * (n : ℝ)) := by
    calc ∑ i : Fin n, βc * y j * y i * (-(1 / 2) * y i)
        = -(βc / 2 * y j) * ∑ i : Fin n, y i * y i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = -(βc / 2 * y j * (n : ℝ)) := by simp_rw [hdata.2.1.mul_self]; simp
  have hs_eval : ∑ i : Fin n, βs * a j * a i * (-(1 / 2) * y i) =
      -(βs * (2 * α - 1) / 2 * a j * (n : ℝ)) := by
    calc ∑ i : Fin n, βs * a j * a i * (-(1 / 2) * y i)
        = -(βs / 2 * a j) * ∑ i : Fin n, a i * y i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = -(βs / 2 * a j) * ((n : ℝ) * (2 * α - 1)) := by rw [sum_spurious_mul_label_eq hdata]
      _ = -(βs * (2 * α - 1) / 2 * a j * (n : ℝ)) := by ring
  rw [hc_eval, hs_eval]
  field_simp [hn_pos.ne']
  ring

/-- **Corollary 1 (`cor:homo_bias_condition`, growth rates)**: expected core margin initial
growth rate `R_c = βc / 2` and expected spurious margin initial growth rate
`R_s = βs * (2 * α - 1) / 2`. -/
theorem hasDerivAt_expected_homo_margins {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hc hs : Fin n → Ω → ℝ → ℝ)
    (Kc Ks : Fin n → Fin n → ℝ) (y a : Fin n → ℝ) {α βc βs r : ℝ} (hr : 0 < r)
    (hdata : IsSpuriousDataset n y a α) (hkern : IsHomoSpikedKernel Kc Ks y a βc βs)
    (hsym : ∀ i, SymmetricLogitInit P (fun ω ↦ hc i ω 0 + hs i ω 0))
    (h_measc : ∀ j, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hc j ω t) P)
    (h_meass : ∀ j, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hs j ω t) P)
    (h_intc : ∀ j, Integrable (fun ω ↦ hc j ω 0) P)
    (h_ints : ∀ j, Integrable (fun ω ↦ hs j ω 0) P)
    (h_odec : ∀ j, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hc j ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Kc j i * logisticLossDeriv (y i) (hc i ω t + hs i ω t)) t)
    (h_odes : ∀ j, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hs j ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Ks j i * logisticLossDeriv (y i) (hc i ω t + hs i ω t)) t) :
    ∀ j : Fin n,
      HasDerivAt (fun t ↦ expectedMargin P hc y j t) (βc / 2) 0 ∧
      HasDerivAt (fun t ↦ expectedMargin P hs a j t) (βs * (2 * α - 1) / 2) 0 := by
  have hvel := hasDerivAt_expected_homo_sublogits P hc hs Kc Ks y a hr hdata hkern hsym
    h_measc h_meass h_intc h_ints h_odec h_odes
  intro j
  rcases hvel j with ⟨hdc, hds, _⟩
  constructor
  · have hm := hdc.const_mul (y j)
    simp only [← expectedMargin_eq_mul_integral] at hm
    refine hm.congr_deriv ?_
    calc y j * (βc / 2 * y j) = βc / 2 * (y j * y j) := by ring
      _ = βc / 2 := by rw [hdata.2.1.mul_self j, mul_one]
  · have hm := hds.const_mul (a j)
    simp only [← expectedMargin_eq_mul_integral] at hm
    refine hm.congr_deriv ?_
    calc a j * (βs * (2 * α - 1) / 2 * a j) = βs * (2 * α - 1) / 2 * (a j * a j) := by ring
      _ = βs * (2 * α - 1) / 2 := by rw [hdata.2.2.1.mul_self j, mul_one]

/-- **Corollary 1 (`cor:homo_bias_condition`, iff)**: simplicity bias `R_s > R_c` holds iff
`βs * (2 * α - 1) > βc`. -/
@[simp]
theorem simplicity_bias_iff_homo (βc βs α : ℝ) :
    βs * (2 * α - 1) / 2 > βc / 2 ↔ βs * (2 * α - 1) > βc := by
  constructor <;> intro h <;> linarith

/-- **Main Theorem 1 (`thm:thm_1` in `sec/dist_feats.tex` & `thm:homo_loss_divergence` in
Appendix A.1)**: under `βs * (2 * α - 1) > βc`, there exists `T > 0` such that on `(0, T)`,
every majority sample has positive expected margin and loss `< log 2`, while every minority sample
has negative expected margin and loss `> log 2`. -/
theorem exists_time_homo_margin_and_loss_divergence {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (hc hs : Fin n → Ω → ℝ → ℝ)
    (Kc Ks : Fin n → Fin n → ℝ) (y a : Fin n → ℝ) {α βc βs r : ℝ} (hr : 0 < r)
    (hdata : IsSpuriousDataset n y a α) (hkern : IsHomoSpikedKernel Kc Ks y a βc βs)
    (hbias : βs * (2 * α - 1) > βc)
    (hsym : ∀ i, SymmetricLogitInit P (fun ω ↦ hc i ω 0 + hs i ω 0))
    (h_measc : ∀ j, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hc j ω t) P)
    (h_meass : ∀ j, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ hs j ω t) P)
    (h_intc : ∀ j, Integrable (fun ω ↦ hc j ω 0) P)
    (h_ints : ∀ j, Integrable (fun ω ↦ hs j ω 0) P)
    (h_odec : ∀ j, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hc j ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Kc j i * logisticLossDeriv (y i) (hc i ω t + hs i ω t)) t)
    (h_odes : ∀ j, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (hs j ω)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, Ks j i * logisticLossDeriv (y i) (hc i ω t + hs i ω t)) t) :
    ∃ T > 0, ∀ t ∈ Set.Ioo 0 T,
      (∀ j ∈ majorityGroup y a,
        0 < expectedMargin P (fun k ω s ↦ hc k ω s + hs k ω s) y j t ∧
        marginLoss (expectedMargin P (fun k ω s ↦ hc k ω s + hs k ω s) y j t) < Real.log 2) ∧
      (∀ j ∈ minorityGroup y a,
        expectedMargin P (fun k ω s ↦ hc k ω s + hs k ω s) y j t < 0 ∧
        Real.log 2 < marginLoss (expectedMargin P (fun k ω s ↦ hc k ω s + hs k ω s) y j t)) := by
  let h := fun k ω s ↦ hc k ω s + hs k ω s
  have hvel := hasDerivAt_expected_homo_sublogits P hc hs Kc Ks y a hr hdata hkern hsym
    h_measc h_meass h_intc h_ints h_odec h_odes
  have hT_sample : ∀ j : Fin n, ∃ Tj > 0, ∀ t ∈ Set.Ioo 0 Tj,
      (j ∈ majorityGroup y a → 0 < expectedMargin P h y j t) ∧
      (j ∈ minorityGroup y a → expectedMargin P h y j t < 0) := by
    intro j
    have hm0 : expectedMargin P h y j 0 = 0 :=
    expectedMargin_zero_eq_zero P h y j (hsym j) ((h_intc j).add (h_ints j))
    have hmd : HasDerivAt (fun t ↦ expectedMargin P h y j t)
        (βc / 2 + βs * (2 * α - 1) / 2 * (y j * a j)) 0 := by
      have hd := (hvel j).2.2.const_mul (y j)
      rw [show (fun t ↦ y j * ∫ ω, (hc j ω t + hs j ω t) ∂P) =
          fun t ↦ expectedMargin P h y j t from
        funext fun t ↦ (expectedMargin_eq_mul_integral P h y j t).symm] at hd
      refine hd.congr_deriv ?_
      calc y j * (βc / 2 * y j + βs * (2 * α - 1) / 2 * a j)
          = βc / 2 * (y j * y j) + βs * (2 * α - 1) / 2 * (y j * a j) := by ring
        _ = βc / 2 + βs * (2 * α - 1) / 2 * (y j * a j) := by rw [hdata.2.1.mul_self j, mul_one]
    have hdisj : j ∈ majorityGroup y a ∨ j ∈ minorityGroup y a := by
      rw [← Finset.mem_union, majorityGroup_union_minorityGroup hdata.2.1 hdata.2.2.1]
      exact Finset.mem_univ j
    rcases hdisj with hmaj | hmin
    · have hya : y j * a j = 1 :=
        (hdata.2.1.mul_eq_one_iff hdata.2.2.1 j).mpr ((mem_majorityGroup_iff y a j).mp hmaj)
      rw [hya, mul_one] at hmd
      have hdpos : 0 < βc / 2 + βs * (2 * α - 1) / 2 := by
        linarith [hkern.1, hkern.2.1, hdata.two_mul_alpha_sub_one_pos]
      obtain ⟨Tj, hTj, hpos⟩ := exists_pos_of_hasDerivAt_zero_pos hm0 hmd hdpos
      refine ⟨Tj, hTj, fun t ht ↦ ⟨fun _ ↦ hpos t ht, fun hmin ↦ ?_⟩⟩
      exfalso
      exact Finset.disjoint_left.mp (majorityGroup_disjoint hdata.2.2.1) hmaj hmin
    · have hya : y j * a j = -1 :=
        (hdata.2.1.mul_eq_neg_one_iff hdata.2.2.1 j).mpr ((mem_minorityGroup_iff y a j).mp hmin)
      rw [hya, mul_neg_one] at hmd
      have hdneg : βc / 2 + -(βs * (2 * α - 1) / 2) < 0 := by linarith
      obtain ⟨Tj, hTj, hneg⟩ := exists_neg_of_hasDerivAt_zero_neg hm0 hmd hdneg
      refine ⟨Tj, hTj, fun t ht ↦ ⟨fun hmaj ↦ ?_, fun _ ↦ hneg t ht⟩⟩
      exfalso
      exact Finset.disjoint_left.mp (majorityGroup_disjoint hdata.2.2.1) hmaj hmin
  choose Tj hTj_pos hTj_prop using hT_sample
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hdata.1
  let T : ℝ := Finset.univ.inf' Finset.univ_nonempty Tj
  have hT_pos : 0 < T := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hTj_pos j
  refine ⟨T, hT_pos, fun t ht ↦ ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩⟩
  · have ht_j : t ∈ Set.Ioo 0 (Tj j) :=
      ⟨ht.1, lt_of_lt_of_le ht.2 (Finset.inf'_le Tj (Finset.mem_univ j))⟩
    have hm := (hTj_prop j t ht_j).1 hj
    exact ⟨hm, marginLoss_lt_log_two_iff.mpr hm⟩
  · have ht_j : t ∈ Set.Ioo 0 (Tj j) :=
      ⟨ht.1, lt_of_lt_of_le ht.2 (Finset.inf'_le Tj (Finset.mem_univ j))⟩
    have hm := (hTj_prop j t ht_j).2 hj
    exact ⟨hm, marginLoss_gt_log_two_iff.mpr hm⟩

/-! ### 3. Initial Acceleration & Saturation (`thm:homo_acceleration`, `cor:homo_accel_dynamics`) -/

/-- Exact chain rule identity for the time derivative of `logisticLossDeriv`
(`appendix/sec_a.tex:194`):
`d/dt g_i(t) = σ(-y_i h_i(t)) * (1 - σ(-y_i h_i(t))) * dh_i/dt` when `y_i ^ 2 = 1`. -/
theorem hasDerivAt_logisticLossDeriv_comp {y : ℝ} (hy : y ^ 2 = 1) {h : ℝ → ℝ} {v t : ℝ}
    (hh : HasDerivAt h v t) :
    HasDerivAt (fun s ↦ logisticLossDeriv y (h s))
      (Real.sigmoid (-y * h t) * (1 - Real.sigmoid (-y * h t)) * v) t := by
  have harg : HasDerivAt (fun s ↦ -y * h s) (-y * v) t := hh.const_mul (-y)
  have hcomp := (Real.hasDerivAt_sigmoid (-y * h t)).comp t harg
  refine (hcomp.const_mul (-y)).congr_deriv ?_
  calc (-y) * (Real.sigmoid (-y * h t) * (1 - Real.sigmoid (-y * h t)) * (-y * v))
      = y ^ 2 * (Real.sigmoid (-y * h t) * (1 - Real.sigmoid (-y * h t)) * v) := by ring
    _ = Real.sigmoid (-y * h t) * (1 - Real.sigmoid (-y * h t)) * v := by rw [hy, one_mul]

/-- Global `1 / 4` bound on `|σ z * (1 - σ z)|`. -/
lemma abs_sigmoid_mul_one_sub_le (z : ℝ) :
    |Real.sigmoid z * (1 - Real.sigmoid z)| ≤ 1 / 4 := by
  have h0 : 0 ≤ Real.sigmoid z := Real.sigmoid_nonneg z
  have h1 : Real.sigmoid z ≤ 1 := Real.sigmoid_le_one z
  have hnn : 0 ≤ Real.sigmoid z * (1 - Real.sigmoid z) := mul_nonneg h0 (sub_nonneg.mpr h1)
  rw [abs_of_nonneg hnn]
  nlinarith [sq_nonneg (Real.sigmoid z - 1 / 2)]

/-- Linearized initial logit acceleration `-(1 / (4 * n)) * K *ᵥ (-(n)⁻¹ * K *ᵥ (-y / 2))`
`= -(1 / (8 * n ^ 2)) • (K *ᵥ (K *ᵥ y))` (Eqs. (22)–(23)). -/
@[expose] noncomputable def homoLinearizedAccel {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) : Fin n → ℝ :=
  -((1 / (4 * (n : ℝ))) • (K *ᵥ ((1 / (2 * (n : ℝ))) • (K *ᵥ y))))

/-- Subnetwork core linearized initial acceleration `-(1 / (4 * n)) * K_c *ᵥ v₀`
(`appendix/sec_a.tex:228`). -/
@[expose] noncomputable def homoLinearizedAccelC {n : ℕ} (Kc Ks : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) : Fin n → ℝ :=
  -((1 / (4 * (n : ℝ))) • (Kc *ᵥ ((1 / (2 * (n : ℝ))) • ((Kc + Ks) *ᵥ y))))

/-- Unfolding lemma for `homoLinearizedAccelC`. -/
lemma homoLinearizedAccelC_def {n : ℕ} (Kc Ks : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    homoLinearizedAccelC Kc Ks y =
      -((1 / (4 * (n : ℝ))) • (Kc *ᵥ ((1 / (2 * (n : ℝ))) • ((Kc + Ks) *ᵥ y)))) := by rfl

/-- Subnetwork spurious linearized initial acceleration `-(1 / (4 * n)) * K_s *ᵥ v₀`
(`appendix/sec_a.tex:228`). -/
@[expose] noncomputable def homoLinearizedAccelS {n : ℕ} (Kc Ks : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) : Fin n → ℝ :=
  -((1 / (4 * (n : ℝ))) • (Ks *ᵥ ((1 / (2 * (n : ℝ))) • ((Kc + Ks) *ᵥ y))))

/-- Unfolding lemma for `homoLinearizedAccelS`. -/
lemma homoLinearizedAccelS_def {n : ℕ} (Kc Ks : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    homoLinearizedAccelS Kc Ks y =
      -((1 / (4 * (n : ℝ))) • (Ks *ᵥ ((1 / (2 * (n : ℝ))) • ((Kc + Ks) *ᵥ y)))) := by rfl

/-- The linearized subnetwork accelerations sum to the total linearized acceleration. -/
lemma homoLinearizedAccel_eq_add {n : ℕ} (Kc Ks : Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) :
    homoLinearizedAccel (Kc + Ks) y =
      homoLinearizedAccelC Kc Ks y + homoLinearizedAccelS Kc Ks y := by
  simp only [homoLinearizedAccel, homoLinearizedAccelC, homoLinearizedAccelS, Matrix.add_mulVec,
    smul_add, neg_add]

/-- **Theorem 2 (`thm:homo_acceleration`, core subnetwork)**: closed-form core linearized initial
acceleration `-(1 / 8) * (βc ^ 2 + βc * βs * (2 * α - 1) ^ 2) * y j`. -/
theorem homoLinearizedAccelC_eq {n : ℕ} {y a : Fin n → ℝ} {α βc βs : ℝ}
    (hdata : IsSpuriousDataset n y a α) (j : Fin n) :
    homoLinearizedAccelC (βc • Matrix.vecMulVec y y) (βs • Matrix.vecMulVec a a) y j =
      -(1 / 8) * (βc ^ 2 + βc * βs * (2 * α - 1) ^ 2) * y j := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hdata.1
  have hyy : ∑ i : Fin n, y i * y i = (n : ℝ) := by simp_rw [hdata.2.1.mul_self]; simp
  have hay : ∑ i : Fin n, a i * y i = (n : ℝ) * (2 * α - 1) := sum_spurious_mul_label_eq hdata
  have hsum : βc • Matrix.vecMulVec y y + βs • Matrix.vecMulVec a a = twoSpikeNTK y a βc βs := rfl
  rw [homoLinearizedAccelC, hsum, twoSpikeNTK_mulVec_label hdata]
  have hKc_y : (βc • Matrix.vecMulVec y y) *ᵥ y = ((n : ℝ) * βc) • y := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Pi.smul_apply]
    calc ∑ i : Fin n, βc * (y k * y i) * y i
        = βc * y k * ∑ i : Fin n, y i * y i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ((n : ℝ) * βc) * y k := by rw [hyy]; ring
  have hKc_a : (βc • Matrix.vecMulVec y y) *ᵥ a = ((n : ℝ) * βc * (2 * α - 1)) • y := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Pi.smul_apply]
    calc ∑ i : Fin n, βc * (y k * y i) * a i
        = βc * y k * ∑ i : Fin n, a i * y i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ((n : ℝ) * βc * (2 * α - 1)) * y k := by rw [hay]; ring
  rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    hKc_y, hKc_a]
  simp only [Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp [hn_pos.ne']
  ring

/-- **Theorem 2 (`thm:homo_acceleration`, spurious subnetwork)**: closed-form spurious linearized
initial acceleration `-(1 / 8) * (2 * α - 1) * (βc * βs + βs ^ 2) * a j`. -/
theorem homoLinearizedAccelS_eq {n : ℕ} {y a : Fin n → ℝ} {α βc βs : ℝ}
    (hdata : IsSpuriousDataset n y a α) (j : Fin n) :
    homoLinearizedAccelS (βc • Matrix.vecMulVec y y) (βs • Matrix.vecMulVec a a) y j =
      -(1 / 8) * (2 * α - 1) * (βc * βs + βs ^ 2) * a j := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hdata.1
  have haa : ∑ i : Fin n, a i * a i = (n : ℝ) := by simp_rw [hdata.2.2.1.mul_self]; simp
  have hay : ∑ i : Fin n, a i * y i = (n : ℝ) * (2 * α - 1) := sum_spurious_mul_label_eq hdata
  have hsum : βc • Matrix.vecMulVec y y + βs • Matrix.vecMulVec a a = twoSpikeNTK y a βc βs := rfl
  rw [homoLinearizedAccelS, hsum, twoSpikeNTK_mulVec_label hdata]
  have hKs_y : (βs • Matrix.vecMulVec a a) *ᵥ y = ((n : ℝ) * βs * (2 * α - 1)) • a := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Pi.smul_apply]
    calc ∑ i : Fin n, βs * (a k * a i) * y i
        = βs * a k * ∑ i : Fin n, a i * y i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ((n : ℝ) * βs * (2 * α - 1)) * a k := by rw [hay]; ring
  have hKs_a : (βs • Matrix.vecMulVec a a) *ᵥ a = ((n : ℝ) * βs) • a := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Pi.smul_apply]
    calc ∑ i : Fin n, βs * (a k * a i) * a i
        = βs * a k * ∑ i : Fin n, a i * a i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ((n : ℝ) * βs) * a k := by rw [haa]; ring
  rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    hKs_y, hKs_a]
  simp only [Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp [hn_pos.ne']
  ring

/-- **Theorem 2 (`thm:homo_acceleration`, total logit)**: closed-form total linearized initial
acceleration `-(1 / 8) * ((βc ^ 2 + βc * βs * (2 * α - 1) ^ 2) * y j +
(2 * α - 1) * (βc * βs + βs ^ 2) * a j)`. -/
theorem homoLinearizedAccel_eq {n : ℕ} {y a : Fin n → ℝ} {α βc βs : ℝ}
    (hdata : IsSpuriousDataset n y a α) (j : Fin n) :
    homoLinearizedAccel (twoSpikeNTK y a βc βs) y j =
      -(1 / 8) * ((βc ^ 2 + βc * βs * (2 * α - 1) ^ 2) * y j +
        (2 * α - 1) * (βc * βs + βs ^ 2) * a j) := by
  have hsum : twoSpikeNTK y a βc βs =
      βc • Matrix.vecMulVec y y + βs • Matrix.vecMulVec a a := rfl
  rw [hsum, homoLinearizedAccel_eq_add]
  simp only [Pi.add_apply, homoLinearizedAccelC_eq hdata j, homoLinearizedAccelS_eq hdata j]
  ring

/-- **Exact second time derivative at zero-variance initialization**: when `h i ω 0 = 0` `P`-a.e.,
differentiating the instantaneous expected velocity `(d/dt E[h_j(t)])` at `t = 0` equals
`homoLinearizedAccel (twoSpikeNTK y a βc βs) y j` with zero linearization gap. -/
theorem hasDerivAt_expected_homo_velocity_at_zeroInit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ} (h : Fin n → Ω → ℝ → ℝ)
    (Kc Ks : Fin n → Fin n → ℝ) (y a : Fin n → ℝ) {α βc βs r : ℝ} (hr : 0 < r)
    (hdata : IsSpuriousDataset n y a α) (hkern : IsHomoSpikedKernel Kc Ks y a βc βs)
    (hzero : ∀ i, ∀ᵐ ω ∂P, h i ω 0 = 0)
    (h_meas : ∀ i, ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (fun ω ↦ h i ω t) P)
    (h_ode : ∀ i, ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r,
      HasDerivAt (h i ω)
        (-(n : ℝ)⁻¹ * ∑ k : Fin n, (Kc i k + Ks i k) * logisticLossDeriv (y k) (h k ω t)) t) :
    ∀ j : Fin n,
      HasDerivAt
        (fun t ↦ -(n : ℝ)⁻¹ * ∑ i : Fin n, (Kc j i + Ks j i) *
          ∫ ω, logisticLossDeriv (y i) (h i ω t) ∂P)
        (homoLinearizedAccel (twoSpikeNTK y a βc βs) y j) 0 := by
  let Kmat : Matrix (Fin n) (Fin n) ℝ := twoSpikeNTK y a βc βs
  have hKeq : ∀ j i, Kc j i + Ks j i = Kmat j i := fun j i ↦ by
    simp [Kmat, twoSpikeNTK_apply, hkern.2.2.1 j i, hkern.2.2.2 j i]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hdata.1
  have hdg : ∀ i : Fin n, HasDerivAt (fun t ↦ ∫ ω, logisticLossDeriv (y i) (h i ω t) ∂P)
      ((1 / 4) * ((1 / (2 * (n : ℝ))) * (Kmat *ᵥ y) i)) 0 := by
    intro i
    let F : ℝ → Ω → ℝ := fun t ω ↦ logisticLossDeriv (y i) (h i ω t)
    let F' : ℝ → Ω → ℝ := fun t ω ↦
      Real.sigmoid (-y i * h i ω t) * (1 - Real.sigmoid (-y i * h i ω t)) *
        (-(n : ℝ)⁻¹ * ∑ k : Fin n, Kmat i k * logisticLossDeriv (y k) (h k ω t))
    let B : ℝ := (1 / 4) * ((n : ℝ)⁻¹ * ∑ k : Fin n, |Kmat i k| * |y k|)
    have hF_meas : ∀ᶠ t in 𝓝 0, AEStronglyMeasurable (F t) P := by
      filter_upwards [h_meas i] with t ht
      have hcont : Continuous fun u : ℝ ↦ -y i * Real.sigmoid (-y i * u) :=
        continuous_const.mul (_root_.continuous_sigmoid.comp (continuous_const.mul continuous_id))
      exact (hcont.measurable.comp_aemeasurable ht.aemeasurable).aestronglyMeasurable
    have hF_int : Integrable (F 0) P := by
      have hm_h0 : AEStronglyMeasurable (fun ω ↦ h i ω 0) P :=
        aestronglyMeasurable_const.congr (by filter_upwards [hzero i] with ω hω; exact hω.symm)
      have hm0 : AEStronglyMeasurable (F 0) P := by
        have hcont : Continuous fun u : ℝ ↦ -y i * Real.sigmoid (-y i * u) :=
          continuous_const.mul (_root_.continuous_sigmoid.comp (continuous_const.mul continuous_id))
        exact (hcont.measurable.comp_aemeasurable hm_h0.aemeasurable).aestronglyMeasurable
      exact Integrable.of_bound hm0 |y i| (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_logisticLossDeriv_le _ _)
    have hae : F' 0 =ᵐ[P] fun _ ↦ (1 / 4) * ((1 / (2 * (n : ℝ))) * (Kmat *ᵥ y) i) := by
      have h_all : ∀ᵐ ω ∂P, ∀ k, h k ω 0 = 0 := ae_all_iff.mpr hzero
      filter_upwards [h_all] with ω hω
      dsimp only [F']
      simp only [hω, mul_zero, Real.sigmoid_zero, logisticLossDeriv_zero]
      have hsum : ∑ k : Fin n, Kmat i k * (-y k / 2) = -((Kmat *ᵥ y) i / 2) := by
        simp only [Matrix.mulVec, dotProduct]
        rw [← neg_div, ← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum]
      ring
    have hF'_meas : AEStronglyMeasurable (F' 0) P := aestronglyMeasurable_const.congr hae.symm
    have h_bound : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r, ‖F' t ω‖ ≤ B := by
      refine .of_forall fun ω t _ ↦ ?_
      rw [Real.norm_eq_abs]
      dsimp only [F', B]
      rw [abs_mul]
      refine mul_le_mul (abs_sigmoid_mul_one_sub_le _) ?_ (abs_nonneg _) (by positivity)
      rw [abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
      calc |∑ k : Fin n, Kmat i k * logisticLossDeriv (y k) (h k ω t)|
          ≤ ∑ k : Fin n, |Kmat i k * logisticLossDeriv (y k) (h k ω t)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k : Fin n, |Kmat i k| * |logisticLossDeriv (y k) (h k ω t)| := by simp_rw [abs_mul]
        _ ≤ ∑ k : Fin n, |Kmat i k| * |y k| :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (abs_logisticLossDeriv_le _ _) (abs_nonneg _)
    have h_diff : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball 0 r, HasDerivAt (fun s ↦ F s ω) (F' t ω) t := by
      filter_upwards [h_ode i] with ω hω t ht
      have hd := hasDerivAt_logisticLossDeriv_comp (hdata.2.1.sq_eq_one i) (hω t ht)
      refine hd.congr_deriv ?_
      simp only [F', hKeq]
    have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
      (F := F) (F' := F') (x₀ := 0) (bound := fun _ ↦ B)
      (s := Metric.ball 0 r) (Metric.ball_mem_nhds 0 hr)
      hF_meas hF_int hF'_meas h_bound (integrable_const B) h_diff).2
    refine hmain.congr_deriv ?_
    rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, one_mul]
  intro j
  have hsum : HasDerivAt
      (fun t ↦ ∑ i : Fin n, (Kc j i + Ks j i) * ∫ ω, logisticLossDeriv (y i) (h i ω t) ∂P)
      (∑ i : Fin n, (Kc j i + Ks j i) * ((1 / 4) * ((1 / (2 * (n : ℝ))) * (Kmat *ᵥ y) i)))
      0 := by
    convert HasDerivAt.sum (u := (Finset.univ : Finset (Fin n))) fun i _ ↦
      (hdg i).const_mul (Kc j i + Ks j i) using 1
    ext t; simp
  refine (hsum.const_mul (-(n : ℝ)⁻¹)).congr_deriv ?_
  simp only [homoLinearizedAccel, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, hKeq]
  rw [neg_mul, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Corollary 2 (`cor:homo_accel_dynamics`)**: margin acceleration `A_j = y_j * a_{0,j}` for
the homogeneous spiked model. -/
@[expose] noncomputable def homoMarginAccel {n : ℕ} (y a : Fin n → ℝ) (βc βs : ℝ) (j : Fin n) :
    ℝ :=
  y j * homoLinearizedAccel (twoSpikeNTK y a βc βs) y j

/-- Unfolding lemma for `homoMarginAccel`. -/
lemma homoMarginAccel_def {n : ℕ} (y a : Fin n → ℝ) (βc βs : ℝ) (j : Fin n) :
    homoMarginAccel y a βc βs j = y j * homoLinearizedAccel (twoSpikeNTK y a βc βs) y j := by rfl

/-- Closed-form scalar margin acceleration on majority and minority groups. -/
theorem homoMarginAccel_eq {n : ℕ} {y a : Fin n → ℝ} {α βc βs : ℝ}
    (hdata : IsSpuriousDataset n y a α) (j : Fin n) :
    homoMarginAccel y a βc βs j =
      -(1 / 8) * (βc ^ 2 + βc * βs * (2 * α - 1) ^ 2 +
        (2 * α - 1) * (βc * βs + βs ^ 2) * (y j * a j)) := by
  rw [homoMarginAccel, homoLinearizedAccel_eq hdata j]
  calc y j * (-(1 / 8) * ((βc ^ 2 + βc * βs * (2 * α - 1) ^ 2) * y j +
          (2 * α - 1) * (βc * βs + βs ^ 2) * a j))
      = -(1 / 8) * ((βc ^ 2 + βc * βs * (2 * α - 1) ^ 2) * (y j * y j) +
          (2 * α - 1) * (βc * βs + βs ^ 2) * (y j * a j)) := by ring
    _ = -(1 / 8) * (βc ^ 2 + βc * βs * (2 * α - 1) ^ 2 +
          (2 * α - 1) * (βc * βs + βs ^ 2) * (y j * a j)) := by
        rw [hdata.2.1.mul_self j, mul_one]

/-- **Corollary 2 (`cor:homo_accel_dynamics`, Part 1)**: every majority sample strictly
decelerates (`A_maj < 0`). -/
theorem homo_majority_deceleration {n : ℕ} {y a : Fin n → ℝ} {α βc βs : ℝ}
    (hdata : IsSpuriousDataset n y a α) (hβc : 0 < βc) (hβs : 0 < βs)
    {j : Fin n} (hj : j ∈ majorityGroup y a) :
    homoMarginAccel y a βc βs j =
      -(1 / 8) * (βc ^ 2 + βc * βs * (2 * α - 1) ^ 2 +
        (2 * α - 1) * (βc * βs + βs ^ 2)) ∧
    homoMarginAccel y a βc βs j < 0 := by
  have hya : y j * a j = 1 :=
    (hdata.2.1.mul_eq_one_iff hdata.2.2.1 j).mpr ((mem_majorityGroup_iff y a j).mp hj)
  have heq : homoMarginAccel y a βc βs j =
      -(1 / 8) * (βc ^ 2 + βc * βs * (2 * α - 1) ^ 2 +
        (2 * α - 1) * (βc * βs + βs ^ 2)) := by
    rw [homoMarginAccel_eq hdata j, hya, mul_one]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpos : 0 < βc ^ 2 + βc * βs * (2 * α - 1) ^ 2 + (2 * α - 1) * (βc * βs + βs ^ 2) := by
    have h1 := sq_pos_of_pos hβc
    have h2 : 0 ≤ βc * βs * (2 * α - 1) ^ 2 :=
      mul_nonneg (mul_nonneg hβc.le hβs.le) (sq_nonneg _)
    have h3 : 0 < (2 * α - 1) * (βc * βs + βs ^ 2) :=
      mul_pos hdata.two_mul_alpha_sub_one_pos (by positivity)
    linarith
  linarith

/-- **Corollary 2 (`cor:homo_accel_dynamics`, Part 2)**: a minority sample accelerates (`A_min > 0`)
iff `(2 * α - 1) * βs ^ 2 + (2 * α - 1) * βc * βs > βc ^ 2 + βc * βs * (2 * α - 1) ^ 2`. -/
theorem homo_minority_accel_iff {n : ℕ} {y a : Fin n → ℝ} {α βc βs : ℝ}
    (hdata : IsSpuriousDataset n y a α) {j : Fin n} (hj : j ∈ minorityGroup y a) :
    0 < homoMarginAccel y a βc βs j ↔
      βc ^ 2 + βc * βs * (2 * α - 1) ^ 2 <
        (2 * α - 1) * βs ^ 2 + (2 * α - 1) * βc * βs := by
  have hya : y j * a j = -1 :=
    (hdata.2.1.mul_eq_neg_one_iff hdata.2.2.1 j).mpr ((mem_minorityGroup_iff y a j).mp hj)
  rw [homoMarginAccel_eq hdata j, hya, mul_neg_one]
  constructor <;> intro h <;> linarith

/-- **Corollary 2 (`cor:homo_accel_dynamics`, Part 3)**: when both groups decelerate (`A_min < 0`),
the majority group decelerates with strictly greater magnitude (`|A_maj| > |A_min|`). -/
theorem homo_relative_saturation_strength {n : ℕ} {y a : Fin n → ℝ} {α βc βs : ℝ}
    (hdata : IsSpuriousDataset n y a α) (hβc : 0 < βc) (hβs : 0 < βs)
    {j₁ j₂ : Fin n} (hj₁ : j₁ ∈ majorityGroup y a) (hj₂ : j₂ ∈ minorityGroup y a)
    (hmin_neg : homoMarginAccel y a βc βs j₂ < 0) :
    |homoMarginAccel y a βc βs j₂| < |homoMarginAccel y a βc βs j₁| := by
  have hmaj := (homo_majority_deceleration hdata hβc hβs hj₁).2
  have hmaj_eq := (homo_majority_deceleration hdata hβc hβs hj₁).1
  have hya₂ : y j₂ * a j₂ = -1 :=
    (hdata.2.1.mul_eq_neg_one_iff hdata.2.2.1 j₂).mpr ((mem_minorityGroup_iff y a j₂).mp hj₂)
  have hmin_eq : homoMarginAccel y a βc βs j₂ =
      -(1 / 8) * (βc ^ 2 + βc * βs * (2 * α - 1) ^ 2 -
        (2 * α - 1) * (βc * βs + βs ^ 2)) := by
    rw [homoMarginAccel_eq hdata j₂, hya₂]; ring
  rw [abs_of_neg hmaj, abs_of_neg hmin_neg, hmaj_eq, hmin_eq]
  have h3 : 0 < (2 * α - 1) * (βc * βs + βs ^ 2) :=
    mul_pos hdata.two_mul_alpha_sub_one_pos (by positivity)
  linarith

end HomogeneousSpiked

end Papers.arxiv_2606_02830
