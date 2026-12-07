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
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2606_02830.ProblemSetting

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Empirical NTK, Gradient Flow, Expected Init Gradient, and Kernel Decomposition

This module formalizes the NTK foundations (Appendix A.4 and A.1 setup) and spiked covariance
kernel algebra from Fazla and Hashemi (`arXiv:2606.02830v1`):

- **Empirical NTK & Gradient Flow (`sec:app_theo_anal`, Appendix A.4.1 Theorem 8)**: `empiricalNTK`,
  `empiricalNTK_symm`, `empiricalNTK_self_nonneg`, `posSemidef_empiricalNTK`,
  `hasGradientAt_ermLoss`, `hasDerivAt_logit_of_gradientFlow` (exact logit ODE Eq. (4),
  `eq:flow_ode`), `hasDerivAt_logit_of_logisticGradientFlow`, and
  `hasDerivAt_expectedLogit_of_ode`.
- **Symmetric Initialization & Proposition 1 (`assum:sym_init`, `prop:init_grad`)**:
  `SymmetricLogitInit`, `SymmetricLogitInit.of_gaussianReal`, `SymmetricLogitInit.of_isGaussian`,
  `SymmetricLogitInit.integral_eq_zero`, `expected_init_grad_eq`,
  `expected_init_grad_eq_of_gaussianReal`, `expected_init_grad_eq_of_isGaussian`.
- **Additive Model & NTK Decomposition (`assum:decomp`, `prop:decomp_kernel`, Appendix A.3.3)**:
  `decomposedLogit`, `hasGradientAt_decomposedLogit`, `empiricalNTK_decomposedLogit`
  (`K = K_c + K_s`), `multiDecomposedLogit`, `hasGradientAt_multiDecomposedLogit`, and
  `empiricalNTK_multiDecomposedLogit` (`K = K_c + ∑ m, K_{s,m}`).
- **Spiked Covariance Kernel Matrix Identities (Appendix A.4.2)**:
  `twoSpikeNTK`, `twoSpikeNTK_eq_multiSpikedCovariance`, `posSemidef_twoSpikeNTK`,
  `twoSpikeNTK_mulVec_label`, `twoSpikeNTK_mulVec_spurious`, `twoSpikeNTK_sq_mulVec_label`, and
  `multiSpikedCovariance_eq_sum_vecMulVec`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Gradient InnerProductSpace Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2606_02830

/-! ### 1. Empirical NTK Definition, Symmetry, PSD Gram Matrix, and Gradient Flow ODE -/

section NTKAndFlow

/-- Empirical Neural Tangent Kernel `K(x, x'; W) = ⟪∇_W h(x; W), ∇_W h(x'; W)⟫_ℝ`
(Appendix A.4.1). -/
@[expose] noncomputable def empiricalNTK {X W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] (h : X → W → ℝ) (w : W) (x x' : X) : ℝ :=
  ⟪gradient (h x) w, gradient (h x') w⟫_ℝ

/-- Unfolding lemma for `empiricalNTK`. -/
lemma empiricalNTK_def {X W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] (h : X → W → ℝ) (w : W) (x x' : X) :
    empiricalNTK h w x x' = ⟪gradient (h x) w, gradient (h x') w⟫_ℝ := by rfl

/-- Symmetry of the empirical NTK in its input arguments. -/
lemma empiricalNTK_symm {X W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] (h : X → W → ℝ) (w : W) (x x' : X) :
    empiricalNTK h w x x' = empiricalNTK h w x' x := by
  simp only [empiricalNTK_def, real_inner_comm]

/-- Nonnegativity of the diagonal of the empirical NTK. -/
lemma empiricalNTK_self_nonneg {X W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] (h : X → W → ℝ) (w : W) (x : X) :
    0 ≤ empiricalNTK h w x x :=
  real_inner_self_nonneg

/-- For any finite dataset `x : Fin n → X`, the empirical NTK Gram matrix is positive
semidefinite. -/
theorem posSemidef_empiricalNTK {X W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] {n : ℕ} (h : X → W → ℝ) (w : W) (x : Fin n → X) :
    (Matrix.of fun i j : Fin n ↦ empiricalNTK h w (x i) (x j)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact empiricalNTK_symm h w (x j) (x i)
  · have hquad : star v ⬝ᵥ
        ((Matrix.of fun i j : Fin n ↦ empiricalNTK h w (x i) (x j)) *ᵥ v) =
        ‖∑ i : Fin n, v i • gradient (h (x i)) w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sum]
      simp only [sum_inner, real_inner_smul_left, real_inner_smul_right, dotProduct, Matrix.mulVec,
        Matrix.of_apply, Pi.star_apply, star_trivial, empiricalNTK_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_comm (gradient (h (x i)) w)]
      ring
    exact hquad ▸ sq_nonneg _

/-- Exact gradient of the empirical risk `ermLoss ℓ h x y` when each per-sample loss `ℓ (y i)`
has derivative `ℓ' i` at `h (x i) w` and each `h (x i)` is differentiable at `w`. -/
theorem hasGradientAt_ermLoss {X W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] {n : ℕ} (ℓ : ℝ → ℝ → ℝ) (h : X → W → ℝ) (x : Fin n → X) (y : Fin n → ℝ)
    (w : W) {ℓ' : Fin n → ℝ} (hℓ : ∀ i, HasDerivAt (ℓ (y i)) (ℓ' i) (h (x i) w))
    (hh : ∀ i, DifferentiableAt ℝ (h (x i)) w) :
    HasGradientAt (ermLoss ℓ h x y)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, ℓ' i • gradient (h (x i)) w) w := by
  have hterm : ∀ i : Fin n, HasFDerivAt (fun u : W ↦ ℓ (y i) (h (x i) u))
      (InnerProductSpace.toDual ℝ W (ℓ' i • gradient (h (x i)) w)) w := fun i ↦
    hasGradientAt_iff_hasFDerivAt.mp ((hℓ i).comp_hasGradientAt (hh i).hasGradientAt)
  have hsum : HasFDerivAt (fun u : W ↦ ∑ i : Fin n, ℓ (y i) (h (x i) u))
      (∑ i : Fin n, InnerProductSpace.toDual ℝ W (ℓ' i • gradient (h (x i)) w)) w := by
    convert HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i using 1
    ext u; simp
  have hscaled : HasFDerivAt (ermLoss ℓ h x y)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, InnerProductSpace.toDual ℝ W (ℓ' i • gradient (h (x i)) w)) w := by
    convert hsum.const_mul (n : ℝ)⁻¹ using 1
    ext u; rfl
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  convert hscaled using 1
  simp only [map_smul, map_sum]

/-- Gradient formula for `ermLoss ℓ h x y`. -/
theorem gradient_ermLoss {X W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [CompleteSpace W] {n : ℕ} (ℓ : ℝ → ℝ → ℝ) (h : X → W → ℝ) (x : Fin n → X) (y : Fin n → ℝ)
    (w : W) {ℓ' : Fin n → ℝ} (hℓ : ∀ i, HasDerivAt (ℓ (y i)) (ℓ' i) (h (x i) w))
    (hh : ∀ i, DifferentiableAt ℝ (h (x i)) w) :
    gradient (ermLoss ℓ h x y) w = (n : ℝ)⁻¹ • ∑ i : Fin n, ℓ' i • gradient (h (x i)) w :=
  (hasGradientAt_ermLoss ℓ h x y w hℓ hh).gradient

/-- **Exact logit gradient-flow ODE (Eq. (4), `eq:flow_ode`, Appendix A.4.1)**: under continuous
gradient flow `dW/dt = -∇_W L(W_t)`, the logit `h(x₀; W_t)` satisfies
`d h(x₀; W_t) / dt = -(1/n) ∑_i K(x₀, x_i; W_t) ∂ℓ(y_i, h(x_i; W_t))/∂h`. -/
theorem hasDerivAt_logit_of_gradientFlow {X W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] {n : ℕ} (ℓ : ℝ → ℝ → ℝ) (h : X → W → ℝ)
    (x : Fin n → X) (y : Fin n → ℝ) (w : ℝ → W) {t : ℝ}
    (hw : HasDerivAt w (-gradient (ermLoss ℓ h x y) (w t)) t)
    (x₀ : X) (hh₀ : DifferentiableAt ℝ (h x₀) (w t))
    (hhi : ∀ i, DifferentiableAt ℝ (h (x i)) (w t))
    {ℓ' : Fin n → ℝ} (hℓ : ∀ i, HasDerivAt (ℓ (y i)) (ℓ' i) (h (x i) (w t))) :
    HasDerivAt (fun s ↦ h x₀ (w s))
      (-(n : ℝ)⁻¹ * ∑ i : Fin n, empiricalNTK h (w t) x₀ (x i) * ℓ' i) t := by
  have hcomp := hh₀.hasFDerivAt.comp_hasDerivAt t hw
  refine hcomp.congr_deriv ?_
  rw [hh₀.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]
  simp only [gradient_ermLoss ℓ h x y (w t) hℓ hhi, inner_neg_right, real_inner_smul_right,
    inner_sum, empiricalNTK_def, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Exact logistic-loss logit gradient-flow ODE**: specialization of
`hasDerivAt_logit_of_gradientFlow` to `logisticLoss`. -/
theorem hasDerivAt_logit_of_logisticGradientFlow {X W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [CompleteSpace W] {n : ℕ} (h : X → W → ℝ) (x : Fin n → X)
    (y : Fin n → ℝ) (w : ℝ → W) {t : ℝ}
    (hw : HasDerivAt w (-gradient (ermLoss logisticLoss h x y) (w t)) t)
    (x₀ : X) (hh₀ : DifferentiableAt ℝ (h x₀) (w t))
    (hhi : ∀ i, DifferentiableAt ℝ (h (x i)) (w t)) :
    HasDerivAt (fun s ↦ h x₀ (w s))
      (-(n : ℝ)⁻¹ * ∑ i : Fin n, empiricalNTK h (w t) x₀ (x i) *
        logisticLossDeriv (y i) (h (x i) (w t))) t :=
  hasDerivAt_logit_of_gradientFlow logisticLoss h x y w hw x₀ hh₀ hhi
    fun i ↦ hasDerivAt_logisticLoss (y i) (h (x i) (w t))

/-- **Expected logit gradient-flow ODE (Theorem 8, Appendix A.4.1)**: differentiating under the
expectation `E_{W_0}[h(x₀; W_t)]` using the uniform bound `|logisticLossDeriv (y i) u| ≤ |y i|`
when the limiting NTK `K` is deterministic and time-invariant. -/
theorem hasDerivAt_expectedLogit_of_ode {Ω X : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (h : X → Ω → ℝ → ℝ) (K : X → X → ℝ)
    (x : Fin n → X) (y : Fin n → ℝ) (x₀ : X) {t₀ r : ℝ} (hr : 0 < r)
    (h_meas₀ : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun ω ↦ h x₀ ω t) P)
    (h_measi : ∀ i, AEStronglyMeasurable (fun ω ↦ h (x i) ω t₀) P)
    (h_int : Integrable (fun ω ↦ h x₀ ω t₀) P)
    (h_ode : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball t₀ r,
      HasDerivAt (fun s ↦ h x₀ ω s)
        (-(n : ℝ)⁻¹ * ∑ i : Fin n, K x₀ (x i) * logisticLossDeriv (y i) (h (x i) ω t)) t) :
    HasDerivAt (fun t ↦ ∫ ω, h x₀ ω t ∂P)
      (-(n : ℝ)⁻¹ * ∑ i : Fin n, K x₀ (x i) *
        ∫ ω, logisticLossDeriv (y i) (h (x i) ω t₀) ∂P) t₀ := by
  let B : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, |K x₀ (x i)| * |y i|
  let F' : ℝ → Ω → ℝ := fun t ω ↦
    -(n : ℝ)⁻¹ * ∑ i : Fin n, K x₀ (x i) * logisticLossDeriv (y i) (h (x i) ω t)
  have hterm_meas : ∀ i : Fin n,
      AEStronglyMeasurable (fun ω ↦ K x₀ (x i) * logisticLossDeriv (y i) (h (x i) ω t₀)) P := by
    intro i
    have hcont : Continuous fun u : ℝ ↦ -y i * Real.sigmoid (-y i * u) :=
      continuous_const.mul (_root_.continuous_sigmoid.comp (continuous_const.mul continuous_id))
    exact (hcont.measurable.comp_aemeasurable (h_measi i).aemeasurable).aestronglyMeasurable
      |>.const_mul (K x₀ (x i))
  have hsum_meas : AEStronglyMeasurable
      (fun ω ↦ ∑ i : Fin n, K x₀ (x i) * logisticLossDeriv (y i) (h (x i) ω t₀)) P := by
    rw [show (fun ω ↦ ∑ i : Fin n, K x₀ (x i) * logisticLossDeriv (y i) (h (x i) ω t₀)) =
        ∑ i : Fin n, (fun ω ↦ K x₀ (x i) * logisticLossDeriv (y i) (h (x i) ω t₀)) from
      by ext ω; simp]
    exact Finset.aestronglyMeasurable_sum _ fun i _ ↦ hterm_meas i
  have hderiv_meas : AEStronglyMeasurable (F' t₀) P := hsum_meas.const_mul (-(n : ℝ)⁻¹)
  have h_bound : ∀ᵐ ω ∂P, ∀ t ∈ Metric.ball t₀ r, ‖F' t ω‖ ≤ B := by
    refine .of_forall fun ω t _ ↦ ?_
    rw [Real.norm_eq_abs]
    dsimp only [F', B]
    rw [abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
    calc |∑ i : Fin n, K x₀ (x i) * logisticLossDeriv (y i) (h (x i) ω t)|
        ≤ ∑ i : Fin n, |K x₀ (x i) * logisticLossDeriv (y i) (h (x i) ω t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |K x₀ (x i)| * |logisticLossDeriv (y i) (h (x i) ω t)| := by
          simp_rw [abs_mul]
      _ ≤ ∑ i : Fin n, |K x₀ (x i)| * |y i| :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (abs_logisticLossDeriv_le _ _) (abs_nonneg _)
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P)
    (F := fun t ω ↦ h x₀ ω t) (F' := F') (x₀ := t₀) (bound := fun _ ↦ B)
    (s := Metric.ball t₀ r) (Metric.ball_mem_nhds t₀ hr)
    h_meas₀ h_int hderiv_meas h_bound (integrable_const B) h_ode).2
  have hterm_int : ∀ i : Fin n,
      Integrable (fun ω ↦ K x₀ (x i) * logisticLossDeriv (y i) (h (x i) ω t₀)) P := by
    intro i
    refine Integrable.of_bound (hterm_meas i) (|K x₀ (x i)| * |y i|) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_logisticLossDeriv_le _ _) (abs_nonneg _)
  refine hmain.congr_deriv ?_
  dsimp only [F']
  rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun i _ ↦ hterm_int i]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul]

end NTKAndFlow

/-! ### 2. Symmetric Initialization (`assum:sym_init`) and Initial Gradient (`prop:init_grad`) -/

section SymmetricInit

/-- **Assumption 1 (`assum:sym_init`)**: a random initial logit `H₀ : Ω → ℝ` is measurable
and has a distribution symmetric about zero (`P.map (-H₀) = P.map H₀`). -/
@[expose] def SymmetricLogitInit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (H₀ : Ω → ℝ) :
    Prop :=
  AEMeasurable H₀ P ∧ P.map (fun ω ↦ -H₀ ω) = P.map H₀

/-- Unfolding lemma for `SymmetricLogitInit`. -/
lemma symmetricLogitInit_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (H₀ : Ω → ℝ) :
    SymmetricLogitInit P H₀ =
      (AEMeasurable H₀ P ∧ P.map (fun ω ↦ -H₀ ω) = P.map H₀) := by rfl

/-- Any centered real Gaussian random variable satisfies `SymmetricLogitInit`. -/
theorem SymmetricLogitInit.of_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H₀ : Ω → ℝ} {v : NNReal} (hH : HasLaw H₀ (gaussianReal 0 v) P) :
    SymmetricLogitInit P H₀ := by
  refine ⟨hH.aemeasurable, ?_⟩
  have hneg : HasLaw (-H₀) (gaussianReal (-0) v) P := ProbabilityTheory.gaussianReal_neg hH
  rw [neg_zero] at hneg
  simpa only [Pi.neg_def, hH.map_eq] using hneg.map_eq

/-- Any centered Gaussian random variable (`IsGaussian (P.map H₀)` with zero mean) satisfies
`SymmetricLogitInit`, via `TauCeti`'s `IsGaussian.map_neg_eq_self`. -/
theorem SymmetricLogitInit.of_isGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H₀ : Ω → ℝ} (hm : AEMeasurable H₀ P)
    [IsGaussian (P.map H₀)] (hmean : ∫ x, x ∂(P.map H₀) = 0) :
    SymmetricLogitInit P H₀ := by
  refine ⟨hm, ?_⟩
  rw [show (fun ω ↦ -H₀ ω) = Neg.neg ∘ H₀ from rfl,
    ← AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hm]
  exact IsGaussian.map_neg_eq_self (P.map H₀) hmean

/-- Any integrable `SymmetricLogitInit` random variable has zero expectation. -/
theorem SymmetricLogitInit.integral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {H₀ : Ω → ℝ} (hH : SymmetricLogitInit P H₀)
    (_h_int : Integrable H₀ P) :
    ∫ ω, H₀ ω ∂P = 0 := by
  have hneg_int : ∫ ω, -H₀ ω ∂P = ∫ ω, H₀ ω ∂P := by
    calc ∫ ω, -H₀ ω ∂P
        = ∫ z, z ∂(P.map (fun ω ↦ -H₀ ω)) :=
          (integral_map hH.1.neg aestronglyMeasurable_id).symm
      _ = ∫ z, z ∂(P.map H₀) := by rw [hH.2]
      _ = ∫ ω, H₀ ω ∂P := integral_map hH.1 aestronglyMeasurable_id
  rw [integral_neg] at hneg_int
  linarith

/-- **Proposition 1 (`prop:init_grad`)**: under symmetric initialization (`SymmetricLogitInit`),
the expected initial logistic loss derivative equals `-(1 / 2) * y` for any label `y : ℝ`. -/
theorem expected_init_grad_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {H₀ : Ω → ℝ} (hH : SymmetricLogitInit P H₀) (y : ℝ) :
    ∫ ω, logisticLossDeriv y (H₀ ω) ∂P = -(1 / 2) * y := by
  let Z : Ω → ℝ := fun ω ↦ -y * H₀ ω
  have hZm : AEMeasurable Z P := hH.1.const_mul (-y)
  have hZneg_m : AEMeasurable (fun ω ↦ -Z ω) P := hZm.neg
  have hHneg_m : AEMeasurable (fun ω ↦ -H₀ ω) P := hH.1.neg
  have hZsym : P.map (fun ω ↦ -Z ω) = P.map Z := by
    have hcomp1 : (fun ω ↦ -Z ω) = (fun u : ℝ ↦ (-y) * u) ∘ (fun ω ↦ -H₀ ω) := by
      ext ω; simp [Z]
    have hcomp2 : Z = (fun u : ℝ ↦ (-y) * u) ∘ H₀ := rfl
    rw [hcomp1, ← AEMeasurable.map_map_of_aemeasurable
      (measurable_const_mul (-y)).aemeasurable hHneg_m]
    rw [hcomp2, ← AEMeasurable.map_map_of_aemeasurable
      (measurable_const_mul (-y)).aemeasurable hH.1]
    rw [hH.2]
  have hint : Integrable (fun ω ↦ Real.sigmoid (Z ω)) P := by
    refine Integrable.of_bound
      ((_root_.continuous_sigmoid.measurable.comp_aemeasurable hZm).aestronglyMeasurable) 1
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sigmoid_nonneg _)]
    exact Real.sigmoid_le_one _
  have hsym_int : ∫ ω, Real.sigmoid (-Z ω) ∂P = ∫ ω, Real.sigmoid (Z ω) ∂P := by
    calc ∫ ω, Real.sigmoid (-Z ω) ∂P
        = ∫ z, Real.sigmoid z ∂(P.map (fun ω ↦ -Z ω)) :=
          (integral_map hZneg_m _root_.continuous_sigmoid.aestronglyMeasurable).symm
      _ = ∫ z, Real.sigmoid z ∂(P.map Z) := by rw [hZsym]
      _ = ∫ ω, Real.sigmoid (Z ω) ∂P :=
          integral_map hZm _root_.continuous_sigmoid.aestronglyMeasurable
  have hflip : ∫ ω, Real.sigmoid (-Z ω) ∂P = 1 - ∫ ω, Real.sigmoid (Z ω) ∂P := by
    simp_rw [Real.sigmoid_neg]
    rw [integral_sub (integrable_const 1) hint, integral_const, probReal_univ, smul_eq_mul,
      mul_one]
  have hhalf : ∫ ω, Real.sigmoid (Z ω) ∂P = 1 / 2 := by linarith
  calc ∫ ω, logisticLossDeriv y (H₀ ω) ∂P
      = ∫ ω, (-y) * Real.sigmoid (Z ω) ∂P := rfl
    _ = (-y) * ∫ ω, Real.sigmoid (Z ω) ∂P := integral_const_mul (-y) _
    _ = -(1 / 2) * y := by rw [hhalf]; ring

/-- Specialization of Proposition 1 (`prop:init_grad`) to centered real Gaussian logits. -/
theorem expected_init_grad_eq_of_gaussianReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {H₀ : Ω → ℝ} {v : NNReal}
    (hH : HasLaw H₀ (gaussianReal 0 v) P) (y : ℝ) :
    ∫ ω, logisticLossDeriv y (H₀ ω) ∂P = -(1 / 2) * y :=
  expected_init_grad_eq P (SymmetricLogitInit.of_gaussianReal hH) y

/-- Specialization of Proposition 1 (`prop:init_grad`) to arbitrary zero-mean Gaussian laws. -/
theorem expected_init_grad_eq_of_isGaussian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {H₀ : Ω → ℝ} (hm : AEMeasurable H₀ P)
    [IsGaussian (P.map H₀)] (hmean : ∫ x, x ∂(P.map H₀) = 0) (y : ℝ) :
    ∫ ω, logisticLossDeriv y (H₀ ω) ∂P = -(1 / 2) * y :=
  expected_init_grad_eq P (SymmetricLogitInit.of_isGaussian hm hmean) y

end SymmetricInit

/-! ### 3. Additive Model and NTK Decomposition (`assum:decomp`, `prop:decomp_kernel`) -/

section KernelDecomposition

/-- **Assumption 2 (`assum:decomp`)**: additively decomposed logit `h_c(x^c; W^c) + h_s(x^s; W^s)`
over the Hilbert direct-sum parameter space `WithLp 2 (E × F)` with disjoint parameter blocks
`w.fst : E` and `w.snd : F`. -/
@[expose] def decomposedLogit {X Xc Xs E F : Type*} (projC : X → Xc) (projS : X → Xs)
    (hc : Xc → E → ℝ) (hs : Xs → F → ℝ) (x : X) (w : WithLp 2 (E × F)) : ℝ :=
  hc (projC x) w.fst + hs (projS x) w.snd

/-- Unfolding lemma for `decomposedLogit`. -/
lemma decomposedLogit_def {X Xc Xs E F : Type*} (projC : X → Xc) (projS : X → Xs)
    (hc : Xc → E → ℝ) (hs : Xs → F → ℝ) (x : X) (w : WithLp 2 (E × F)) :
    decomposedLogit projC projS hc hs x w = hc (projC x) w.fst + hs (projS x) w.snd := by rfl

private theorem hasGradientAt_separatedSum_aux {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : E → ℝ} {g : F → ℝ} {w : WithLp 2 (E × F)}
    (hf : DifferentiableAt ℝ f w.fst) (hg : DifferentiableAt ℝ g w.snd) :
    HasGradientAt (fun z : WithLp 2 (E × F) ↦ f z.fst + g z.snd)
      (WithLp.toLp 2 (gradient f w.fst, gradient g w.snd)) w := by
  have h1 : HasFDerivAt (fun z : WithLp 2 (E × F) ↦ f z.fst)
      ((InnerProductSpace.toDual ℝ E (gradient f w.fst)).comp (WithLp.fstL 2 ℝ E F)) w :=
    (hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).comp w (WithLp.fstL 2 ℝ E F).hasFDerivAt
  have h2 : HasFDerivAt (fun z : WithLp 2 (E × F) ↦ g z.snd)
      ((InnerProductSpace.toDual ℝ F (gradient g w.snd)).comp (WithLp.sndL 2 ℝ E F)) w :=
    (hasGradientAt_iff_hasFDerivAt.mp hg.hasGradientAt).comp w (WithLp.sndL 2 ℝ E F).hasFDerivAt
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  convert h1.add h2 using 1
  ext u
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    InnerProductSpace.toDual_apply_apply, WithLp.fstL_apply, WithLp.sndL_apply,
    WithLp.prod_inner_apply]
  rfl

/-- Exact gradient of `decomposedLogit` in `WithLp 2 (E × F)` is the concatenated pair
`[∇_{W^c} h_c ; ∇_{W^s} h_s]` (via `TauCeti.hasGradientAt_separatedSum`). -/
theorem hasGradientAt_decomposedLogit {X Xc Xs E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (projC : X → Xc) (projS : X → Xs) (hc : Xc → E → ℝ) (hs : Xs → F → ℝ)
    (x : X) (w : WithLp 2 (E × F))
    (hhc : DifferentiableAt ℝ (hc (projC x)) w.fst)
    (hhs : DifferentiableAt ℝ (hs (projS x)) w.snd) :
    HasGradientAt (decomposedLogit projC projS hc hs x)
      (WithLp.toLp 2 (gradient (hc (projC x)) w.fst, gradient (hs (projS x)) w.snd)) w :=
  hasGradientAt_separatedSum_aux hhc hhs

/-- **Proposition 2 (`prop:decomp_kernel`)**: under disjoint additive model decomposition
`h(x; W) = h_c(x^c; W^c) + h_s(x^s; W^s)`, the empirical NTK additively decomposes as
`K(x, x'; W) = K_c(x^c, x'^c; W^c) + K_s(x^s, x'^s; W^s)`. -/
theorem empiricalNTK_decomposedLogit {X Xc Xs E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (projC : X → Xc) (projS : X → Xs) (hc : Xc → E → ℝ) (hs : Xs → F → ℝ)
    (w : WithLp 2 (E × F)) (x x' : X)
    (hhc : DifferentiableAt ℝ (hc (projC x)) w.fst)
    (hhs : DifferentiableAt ℝ (hs (projS x)) w.snd)
    (hhc' : DifferentiableAt ℝ (hc (projC x')) w.fst)
    (hhs' : DifferentiableAt ℝ (hs (projS x')) w.snd) :
    empiricalNTK (decomposedLogit projC projS hc hs) w x x' =
      empiricalNTK hc w.fst (projC x) (projC x') +
        empiricalNTK hs w.snd (projS x) (projS x') := by
  rw [empiricalNTK_def,
    (hasGradientAt_decomposedLogit projC projS hc hs x w hhc hhs).gradient,
    (hasGradientAt_decomposedLogit projC projS hc hs x' w hhc' hhs').gradient,
    WithLp.prod_inner_apply]
  simp only [empiricalNTK_def]

/-- Multi-spurious additive model logit
`h_c(x^c; W^c) + ∑ m, h_{s,m}(x^{s,m}; W^{s,m})` over the `M + 1`-block Hilbert direct sum
`WithLp 2 (E × PiLp 2 F)` (Appendix A.3.3). -/
@[expose] def multiDecomposedLogit {X Xc : Type*} {M : ℕ} {Xs : Fin M → Type*}
    {E : Type*} {F : Fin M → Type*} (projC : X → Xc) (projS : ∀ m, X → Xs m)
    (hc : Xc → E → ℝ) (hs : ∀ m, Xs m → F m → ℝ) (x : X)
    (w : WithLp 2 (E × PiLp 2 F)) : ℝ :=
  hc (projC x) w.fst + ∑ m : Fin M, hs m (projS m x) (w.snd m)

/-- Unfolding lemma for `multiDecomposedLogit`. -/
lemma multiDecomposedLogit_def {X Xc : Type*} {M : ℕ} {Xs : Fin M → Type*}
    {E : Type*} {F : Fin M → Type*} (projC : X → Xc) (projS : ∀ m, X → Xs m)
    (hc : Xc → E → ℝ) (hs : ∀ m, Xs m → F m → ℝ) (x : X)
    (w : WithLp 2 (E × PiLp 2 F)) :
    multiDecomposedLogit projC projS hc hs x w =
      hc (projC x) w.fst + ∑ m : Fin M, hs m (projS m x) (w.snd m) := by rfl

private theorem hasGradientAt_piSum {M : ℕ} {F : Fin M → Type*}
    [∀ m, NormedAddCommGroup (F m)] [∀ m, InnerProductSpace ℝ (F m)] [∀ m, CompleteSpace (F m)]
    (g : ∀ m, F m → ℝ) (v : PiLp 2 F) (hg : ∀ m, DifferentiableAt ℝ (g m) (v m)) :
    HasGradientAt (fun z : PiLp 2 F ↦ ∑ m : Fin M, g m (z m))
      (WithLp.toLp 2 fun m ↦ gradient (g m) (v m)) v := by
  have hterm : ∀ m : Fin M, HasFDerivAt (fun z : PiLp 2 F ↦ g m (z m))
      ((InnerProductSpace.toDual ℝ (F m) (gradient (g m) (v m))).comp
        (PiLp.proj 2 F m)) v := fun m ↦
    (hasGradientAt_iff_hasFDerivAt.mp (hg m).hasGradientAt).comp v
      (PiLp.proj 2 F m).hasFDerivAt
  have hsum : HasFDerivAt (fun z : PiLp 2 F ↦ ∑ m : Fin M, g m (z m))
      (∑ m : Fin M, (InnerProductSpace.toDual ℝ (F m) (gradient (g m) (v m))).comp
        (PiLp.proj 2 F m)) v := by
    convert HasFDerivAt.sum (u := Finset.univ) fun m _ ↦ hterm m using 1
    ext z; simp
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  convert hsum using 1
  ext u
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
    PiLp.proj_apply]

/-- Exact block gradient of `multiDecomposedLogit` in `WithLp 2 (E × PiLp 2 F)`. -/
theorem hasGradientAt_multiDecomposedLogit {X Xc : Type*} {M : ℕ} {Xs : Fin M → Type*}
    {E : Type*} {F : Fin M → Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [∀ m, NormedAddCommGroup (F m)] [∀ m, InnerProductSpace ℝ (F m)] [∀ m, CompleteSpace (F m)]
    (projC : X → Xc) (projS : ∀ m, X → Xs m) (hc : Xc → E → ℝ) (hs : ∀ m, Xs m → F m → ℝ)
    (x : X) (w : WithLp 2 (E × PiLp 2 F))
    (hhc : DifferentiableAt ℝ (hc (projC x)) w.fst)
    (hhs : ∀ m, DifferentiableAt ℝ (hs m (projS m x)) (w.snd m)) :
    HasGradientAt (multiDecomposedLogit projC projS hc hs x)
      (WithLp.toLp 2 (gradient (hc (projC x)) w.fst,
        WithLp.toLp 2 fun m ↦ gradient (hs m (projS m x)) (w.snd m))) w := by
  have h1 := hasGradientAt_piSum (fun m ↦ hs m (projS m x)) w.snd hhs
  have hsep := hasGradientAt_separatedSum_aux hhc h1.differentiableAt
  rw [h1.gradient] at hsep
  exact hsep

/-- **Multi-spurious NTK decomposition (Appendix A.3.3, Eq. (63))**:
`K(x, x'; W) = K_c(x^c, x'^c; W^c) + ∑ m, K_{s,m}(x^{s,m}, x'^{s,m}; W^{s,m})`. -/
theorem empiricalNTK_multiDecomposedLogit {X Xc : Type*} {M : ℕ} {Xs : Fin M → Type*}
    {E : Type*} {F : Fin M → Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [∀ m, NormedAddCommGroup (F m)] [∀ m, InnerProductSpace ℝ (F m)] [∀ m, CompleteSpace (F m)]
    (projC : X → Xc) (projS : ∀ m, X → Xs m) (hc : Xc → E → ℝ) (hs : ∀ m, Xs m → F m → ℝ)
    (w : WithLp 2 (E × PiLp 2 F)) (x x' : X)
    (hhc : DifferentiableAt ℝ (hc (projC x)) w.fst)
    (hhs : ∀ m, DifferentiableAt ℝ (hs m (projS m x)) (w.snd m))
    (hhc' : DifferentiableAt ℝ (hc (projC x')) w.fst)
    (hhs' : ∀ m, DifferentiableAt ℝ (hs m (projS m x')) (w.snd m)) :
    empiricalNTK (multiDecomposedLogit projC projS hc hs) w x x' =
      empiricalNTK hc w.fst (projC x) (projC x') +
        ∑ m : Fin M, empiricalNTK (hs m) (w.snd m) (projS m x) (projS m x') := by
  rw [empiricalNTK_def,
    (hasGradientAt_multiDecomposedLogit projC projS hc hs x w hhc hhs).gradient,
    (hasGradientAt_multiDecomposedLogit projC projS hc hs x' w hhc' hhs').gradient,
    WithLp.prod_inner_apply]
  simp only [PiLp.inner_apply, empiricalNTK_def]

end KernelDecomposition

/-! ### 4. Spiked Covariance Kernel Matrix Algebra (Appendix A.4.2) -/

section SpikedKernelMatrix

/-- Expansion of `PaperLib`'s `Matrix.multiSpikedCovariance` into isotropic background plus a
sum of rank-one outer products `θ k • vecMulVec v_k v_k`. -/
theorem multiSpikedCovariance_eq_sum_vecMulVec {p r : Type*} [DecidableEq p]
    [Fintype r] [DecidableEq r] (σSq : ℝ) (θ : r → ℝ) (V : Matrix p r ℝ) :
    Matrix.multiSpikedCovariance σSq θ V =
      σSq • (1 : Matrix p p ℝ) +
        ∑ k : r, θ k • Matrix.vecMulVec (fun i ↦ V i k) (fun i ↦ V i k) := by
  ext i j
  simp only [Matrix.multiSpikedCovariance_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul, star_trivial,
    RCLike.ofReal_real_eq_id, id_eq, mul_ite, mul_one, mul_zero]

/-- Homogeneous two-spike NTK Gram matrix `K = βc • y yᵀ + βs • a aᵀ` (Appendix A.4.2). -/
@[expose] noncomputable def twoSpikeNTK {n : ℕ} (y a : Fin n → ℝ) (βc βs : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  βc • Matrix.vecMulVec y y + βs • Matrix.vecMulVec a a

/-- Unfolding lemma for `twoSpikeNTK`. -/
lemma twoSpikeNTK_def {n : ℕ} (y a : Fin n → ℝ) (βc βs : ℝ) :
    twoSpikeNTK y a βc βs = βc • Matrix.vecMulVec y y + βs • Matrix.vecMulVec a a := by rfl

/-- Entrywise evaluation of `twoSpikeNTK`. -/
@[simp]
lemma twoSpikeNTK_apply {n : ℕ} (y a : Fin n → ℝ) (βc βs : ℝ) (j i : Fin n) :
    twoSpikeNTK y a βc βs j i = βc * y j * y i + βs * a j * a i := by
  simp [twoSpikeNTK_def, Matrix.vecMulVec_apply, mul_assoc]

/-- Identification of `twoSpikeNTK` with `Matrix.multiSpikedCovariance` at bulk variance `0`. -/
theorem twoSpikeNTK_eq_multiSpikedCovariance {n : ℕ} (y a : Fin n → ℝ) (βc βs : ℝ) :
    twoSpikeNTK y a βc βs =
      Matrix.multiSpikedCovariance 0 ![βc, βs]
        (Matrix.of fun i (k : Fin 2) ↦ if k = 0 then y i else a i) := by
  ext i j
  simp [twoSpikeNTK_apply, Fin.sum_univ_two, mul_assoc]

/-- For `0 ≤ βc` and `0 ≤ βs`, `twoSpikeNTK y a βc βs` is positive semidefinite. -/
theorem posSemidef_twoSpikeNTK {n : ℕ} (y a : Fin n → ℝ) {βc βs : ℝ}
    (hβc : 0 ≤ βc) (hβs : 0 ≤ βs) :
    (twoSpikeNTK y a βc βs).PosSemidef := by
  rw [twoSpikeNTK_eq_multiSpikedCovariance]
  refine Matrix.posSemidef_multiSpikedCovariance le_rfl (fun k ↦ ?_) _
  fin_cases k <;> simp [hβc, hβs]

/-- Spectral action `K *ᵥ y = (n * βc) • y + (n * βs * (2 * α - 1)) • a` under
`IsSpuriousDataset`. -/
theorem twoSpikeNTK_mulVec_label {n : ℕ} {y a : Fin n → ℝ} {α βc βs : ℝ}
    (h : IsSpuriousDataset n y a α) :
    twoSpikeNTK y a βc βs *ᵥ y =
      ((n : ℝ) * βc) • y + ((n : ℝ) * βs * (2 * α - 1)) • a := by
  have hyy : ∑ i : Fin n, y i * y i = (n : ℝ) := by
    simp_rw [h.2.1.mul_self]
    simp
  have hay : ∑ i : Fin n, a i * y i = (n : ℝ) * (2 * α - 1) :=
    sum_spurious_mul_label_eq h
  ext j
  simp only [Matrix.mulVec, dotProduct, twoSpikeNTK_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  calc ∑ i : Fin n, (βc * y j * y i + βs * a j * a i) * y i
      = ∑ i : Fin n, (βc * y j * (y i * y i) + βs * a j * (a i * y i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = βc * y j * (∑ i : Fin n, y i * y i) + βs * a j * (∑ i : Fin n, a i * y i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = ((n : ℝ) * βc) * y j + ((n : ℝ) * βs * (2 * α - 1)) * a j := by
        rw [hyy, hay]; ring

/-- Spectral action `K *ᵥ a = (n * βc * (2 * α - 1)) • y + (n * βs) • a` under
`IsSpuriousDataset`. -/
theorem twoSpikeNTK_mulVec_spurious {n : ℕ} {y a : Fin n → ℝ} {α βc βs : ℝ}
    (h : IsSpuriousDataset n y a α) :
    twoSpikeNTK y a βc βs *ᵥ a =
      ((n : ℝ) * βc * (2 * α - 1)) • y + ((n : ℝ) * βs) • a := by
  have haa : ∑ i : Fin n, a i * a i = (n : ℝ) := by
    simp_rw [h.2.2.1.mul_self]
    simp
  have hya : ∑ i : Fin n, y i * a i = (n : ℝ) * (2 * α - 1) := by
    simpa only [mul_comm] using sum_spurious_mul_label_eq h
  ext j
  simp only [Matrix.mulVec, dotProduct, twoSpikeNTK_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  calc ∑ i : Fin n, (βc * y j * y i + βs * a j * a i) * a i
      = ∑ i : Fin n, (βc * y j * (y i * a i) + βs * a j * (a i * a i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = βc * y j * (∑ i : Fin n, y i * a i) + βs * a j * (∑ i : Fin n, a i * a i) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = ((n : ℝ) * βc * (2 * α - 1)) * y j + ((n : ℝ) * βs) * a j := by
        rw [hya, haa]; ring

/-- Iterated spectral action `K *ᵥ (K *ᵥ y)` in the proof of Theorem 2 (`thm:homo_acceleration`,
`appendix/sec_a.tex:222–227`). -/
theorem twoSpikeNTK_sq_mulVec_label {n : ℕ} {y a : Fin n → ℝ} {α βc βs : ℝ}
    (h : IsSpuriousDataset n y a α) :
    twoSpikeNTK y a βc βs *ᵥ (twoSpikeNTK y a βc βs *ᵥ y) =
      ((n : ℝ) ^ 2 * (βc ^ 2 + βc * βs * (2 * α - 1) ^ 2)) • y +
        ((n : ℝ) ^ 2 * (2 * α - 1) * (βc * βs + βs ^ 2)) • a := by
  rw [twoSpikeNTK_mulVec_label h, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    twoSpikeNTK_mulVec_label h, twoSpikeNTK_mulVec_spurious h]
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end SpikedKernelMatrix

end Papers.arxiv_2606_02830
