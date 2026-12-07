module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, "A Relaxed Gradient
   Step Denoiser for Splitting Methods in Poisson Inverse Problems", arXiv:2607.26864 (v2),
   https://arxiv.org/abs/2607.26864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.SoftplusNetwork.Activation
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.InputConvexNetwork.Basic
public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv

/-!
# Smoothed LeakyReLU Input Convex Neural Networks and Training Regularization

Formalizes Section 3 of Alessandro Benfenati,
*A Relaxed Gradient Step Denoiser for Splitting Methods in Poisson Inverse Problems*,
`arXiv:2607.26864v2`:

- **Custom smoothed LeakyReLU activation** (`\eqref{eq:customAct}`, `L411–429`):
  `Papers.arxiv_2607_26864.logisticSigmoid` (`σ(t) = (1 + exp(-t))⁻¹`),
  `Papers.arxiv_2607_26864.leakyRelu` (`\mathrm{LeakyReLU}_a(t)`),
  `Papers.arxiv_2607_26864.smoothedLeakyRelu`
  (`ρ_{a,c}(t) = a t + ((1 - a) / c) log(1 + exp(c t))`),
  bridge to `Real.rescaledSoftplus c t`, exact first derivative
  `ρ_{a,c}'(t) = a + (1 - a) σ(c t)` and second derivative
  `ρ_{a,c}''(t) = (1 - a) c σ(c t) (1 - σ(c t))` (`L423–428`), `C^∞` smoothness, monotonicity,
  convexity, `1`-Lipschitzness, `((1 - a) c / 4)`-Lipschitzness of `ρ_{a,c}'`, and uniform `O(1/c)`
  convergence `lim_{c → ∞} ρ_{a,c}(t) = \mathrm{LeakyReLU}_a(t)` (`L423`).
- **Smooth Convolutional / Skip-Free ICNN Potential (`L410–440`)**:
  embedding multi-channel 2D zero-padded stride-1 `3 × 3` bias-free convolutions as structured
  linear operators (`Papers.arxiv_2607_26864.conv2dZeroPadMatrix`), skip-free nonnegative-weight
  `Optimization.Ficnn` potential `Papers.arxiv_2607_26864.icnnPotential` (`ψ_ϑ`), global
  convexity on `EuclideanSpace ℝ (Fin n)` (`Papers.arxiv_2607_26864.convexOn_icnnPotential`),
  global `C^1` smoothness with explicit Lipschitz gradient bound
  (`Papers.arxiv_2607_26864.exists_hasLipschitzGrad_icnnPotential`), and a concrete multi-layer
  `n ≥ 2` witness at the paper's parameters `a = 1 / 10`, `c = 5`.
- **Residual Gaussian Denoising Loss and Hessian Spectral Penalty**
  (`\eqref{eq:LOSS1}`, `L430–461`):
  pointwise residual equivalence `‖(y - ∇ψ_ϑ(y)) - x‖² = ‖∇ψ_ϑ(y) - (y - x)‖²` (`\eqref{eq:LOSS1}`),
  Hessian spectral penalty `Papers.arxiv_2607_26864.fneSpectralPenalty`
  (`R_{\mathrm{FNE}}(ϑ) = μ_{\mathrm{FNE}} \mathrm{ReLU}(l_ϑ(y) - L_{\mathrm{target}})²`),
  zero-characterization `l_ϑ(y) ≤ L_{\mathrm{target}}`, and proof of the Remark at `L459–461`:
  vanishing of the sampled spectral penalty on any finite training set does not imply a global
  `≤ 1`-Lipschitz gradient.

## Main declarations

- `Papers.arxiv_2607_26864.logisticSigmoid`, `Papers.arxiv_2607_26864.leakyRelu`,
  `Papers.arxiv_2607_26864.smoothedLeakyRelu`,
  `Papers.arxiv_2607_26864.smoothedLeakyRelu_eq_add_rescaledSoftplus`,
  `Papers.arxiv_2607_26864.hasDerivAt_smoothedLeakyRelu`,
  `Papers.arxiv_2607_26864.hasDerivAt_deriv_smoothedLeakyRelu`,
  `Papers.arxiv_2607_26864.contDiff_smoothedLeakyRelu`,
  `Papers.arxiv_2607_26864.monotone_smoothedLeakyRelu`,
  `Papers.arxiv_2607_26864.convexOn_smoothedLeakyRelu`,
  `Papers.arxiv_2607_26864.tendsto_smoothedLeakyRelu_atTop`,
  `Papers.arxiv_2607_26864.abs_smoothedLeakyRelu_sub_leakyRelu_le`
- `Papers.arxiv_2607_26864.conv2dZeroPadMatrix`,
  `Papers.arxiv_2607_26864.conv2dZeroPadMatrix_nonneg`,
  `Papers.arxiv_2607_26864.icnnPotential`, `Papers.arxiv_2607_26864.convexOn_icnnPotential`,
  `Papers.arxiv_2607_26864.exists_hasLipschitzGrad_icnnPotential`,
  `Papers.arxiv_2607_26864.exists_smooth_icnnPotential_paper_params_fin2`
- `Papers.arxiv_2607_26864.gsdSampleLoss_eq_residual_sq`,
  `Papers.arxiv_2607_26864.fneSpectralPenalty`,
  `Papers.arxiv_2607_26864.fneSpectralPenalty_eq_zero_iff`,
  `Papers.arxiv_2607_26864.exists_zero_sampled_fneSpectralPenalty_not_global_lipschitz_one`

## Source correspondence

Read against `ARXIV.tex` (`arXiv:2607.26864v2`):
- `\label{eq:customAct}` and derivatives / limit (`L411–429`): `logisticSigmoid`, `leakyRelu`,
  `smoothedLeakyRelu`, `hasDerivAt_smoothedLeakyRelu`, `hasDerivAt_deriv_smoothedLeakyRelu`,
  `monotone_smoothedLeakyRelu`, `convexOn_smoothedLeakyRelu`, `tendsto_smoothedLeakyRelu_atTop`.
- Convolutional skip-free nonnegative-weight ICNN (`L410–440`): `conv2dZeroPadMatrix`,
  `icnnPotential`, `convexOn_icnnPotential`, `exists_hasLipschitzGrad_icnnPotential`,
  `exists_smooth_icnnPotential_paper_params_fin2`.
- `\label{eq:LOSS1}` (`L431–438`): `gsdSampleLoss_eq_residual_sq`, `gsdExpectedLoss_integrand_eq`.
- Hessian spectral penalty `R_{\mathrm{FNE}}` and Remark (`L449–461`): `fneSpectralPenalty`,
  `fneSpectralPenalty_eq_zero_iff`,
  `exists_zero_sampled_fneSpectralPenalty_not_global_lipschitz_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_26864

/-! ### 1. Smoothed LeakyReLU Activation (`\eqref{eq:customAct}`) -/

section SmoothedLeakyRelu

/-- Logistic sigmoid `σ(t) = (1 + exp(-t))⁻¹` (`L428`). -/
noncomputable def logisticSigmoid (t : ℝ) : ℝ :=
  (1 + Real.exp (-t))⁻¹

/-- Definitional unfolding of `Papers.arxiv_2607_26864.logisticSigmoid`. -/
theorem logisticSigmoid_def (t : ℝ) :
    logisticSigmoid t = (1 + Real.exp (-t))⁻¹ :=
  rfl

/-- Equivalent positive-exponent form `σ(t) = exp(t) / (1 + exp(t))`. -/
theorem logisticSigmoid_eq_exp_div (t : ℝ) :
    logisticSigmoid t = Real.exp t / (1 + Real.exp t) := by
  rw [logisticSigmoid_def, Real.exp_neg]
  have hexp : 0 < Real.exp t := Real.exp_pos t
  field_simp [hexp.ne']
  ring

/-- `0 < logisticSigmoid t` for all `t : ℝ`. -/
theorem logisticSigmoid_pos (t : ℝ) : 0 < logisticSigmoid t := by
  rw [logisticSigmoid_def]
  positivity

/-- `logisticSigmoid t < 1` for all `t : ℝ`. -/
theorem logisticSigmoid_lt_one (t : ℝ) : logisticSigmoid t < 1 := by
  rw [logisticSigmoid_eq_exp_div, div_lt_one (by positivity)]
  linarith

/-- Classical LeakyReLU activation `\mathrm{LeakyReLU}_a(t) = a t + (1 - a) \mathrm{ReLU}(t)`
(agreeing with `t` for `t ≥ 0` and `a t` for `t ≤ 0`). -/
noncomputable def leakyRelu (a t : ℝ) : ℝ :=
  a * t + (1 - a) * Real.relu t

/-- Definitional unfolding of `Papers.arxiv_2607_26864.leakyRelu`. -/
theorem leakyRelu_def (a t : ℝ) :
    leakyRelu a t = a * t + (1 - a) * Real.relu t :=
  rfl

/-- Piecewise evaluation of `leakyRelu a t` for `t ≥ 0`. -/
theorem leakyRelu_of_nonneg {a t : ℝ} (ht : 0 ≤ t) : leakyRelu a t = t := by
  rw [leakyRelu_def, Real.relu_of_nonneg ht]; ring

/-- Piecewise evaluation of `leakyRelu a t` on `(-∞, 0]`. -/
theorem leakyRelu_of_nonpos {a t : ℝ} (ht : t ≤ 0) : leakyRelu a t = a * t := by
  rw [leakyRelu_def, Real.relu_of_nonpos ht]; ring

/-- Custom smoothed LeakyReLU activation (`\eqref{eq:customAct}`, `L412–421`):
`ρ_{a,c}(t) = a t + ((1 - a) / c) log(1 + exp(c t))`. -/
noncomputable def smoothedLeakyRelu (a c t : ℝ) : ℝ :=
  a * t + ((1 - a) / c) * Real.log (1 + Real.exp (c * t))

/-- Definitional unfolding of `Papers.arxiv_2607_26864.smoothedLeakyRelu`. -/
theorem smoothedLeakyRelu_def (a c t : ℝ) :
    smoothedLeakyRelu a c t = a * t + ((1 - a) / c) * Real.log (1 + Real.exp (c * t)) :=
  rfl

/-- Bridge to `Real.rescaledSoftplus`:
`smoothedLeakyRelu a c t = a * t + (1 - a) * Real.rescaledSoftplus c t`. -/
theorem smoothedLeakyRelu_eq_add_rescaledSoftplus (a c t : ℝ) :
    smoothedLeakyRelu a c t = a * t + (1 - a) * Real.rescaledSoftplus c t := by
  rw [smoothedLeakyRelu_def, Real.rescaledSoftplus_def, Real.softplus_def, div_eq_mul_inv,
    mul_assoc]

/-- **First derivative of `ρ_{a,c}` (`L423–425`)**: for `c ≠ 0`,
`HasDerivAt (smoothedLeakyRelu a c) (a + (1 - a) * logisticSigmoid (c * t)) t`. -/
theorem hasDerivAt_smoothedLeakyRelu (a : ℝ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (smoothedLeakyRelu a c) (a + (1 - a) * logisticSigmoid (c * t)) t := by
  have hfun : smoothedLeakyRelu a c =
      fun s ↦ a * s + (1 - a) * Real.rescaledSoftplus c s :=
    funext (smoothedLeakyRelu_eq_add_rescaledSoftplus a c)
  rw [hfun, logisticSigmoid_eq_exp_div]
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul a
  exact hlin.add ((Real.hasDerivAt_rescaledSoftplus hc t).const_mul (1 - a))

/-- Closed-form `deriv` of `smoothedLeakyRelu a c` for `c ≠ 0`. -/
@[simp]
theorem deriv_smoothedLeakyRelu (a : ℝ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    deriv (smoothedLeakyRelu a c) t = a + (1 - a) * logisticSigmoid (c * t) :=
  (hasDerivAt_smoothedLeakyRelu a hc t).deriv

/-- **Second derivative of `ρ_{a,c}` (`L425–428`)**: for `c ≠ 0`,
`HasDerivAt (deriv (smoothedLeakyRelu a c))
  ((1 - a) * c * logisticSigmoid (c * t) * (1 - logisticSigmoid (c * t))) t`. -/
theorem hasDerivAt_deriv_smoothedLeakyRelu (a : ℝ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    HasDerivAt (deriv (smoothedLeakyRelu a c))
      ((1 - a) * c * logisticSigmoid (c * t) * (1 - logisticSigmoid (c * t))) t := by
  have hfun : deriv (smoothedLeakyRelu a c) =
      fun s ↦ a + (1 - a) * deriv (Real.rescaledSoftplus c) s := by
    funext s
    rw [deriv_smoothedLeakyRelu a hc s, Real.deriv_rescaledSoftplus hc s,
      logisticSigmoid_eq_exp_div]
  rw [hfun]
  have h2 := ((Real.hasDerivAt_deriv_rescaledSoftplus hc t).const_mul (1 - a)).const_add a
  refine h2.congr_deriv ?_
  rw [logisticSigmoid_eq_exp_div]
  have hden : 0 < 1 + Real.exp (c * t) := by positivity
  field_simp [hden.ne']
  ring

/-- Closed-form second derivative `deriv (deriv (smoothedLeakyRelu a c)) t` for `c ≠ 0`. -/
theorem deriv_deriv_smoothedLeakyRelu (a : ℝ) {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    deriv (deriv (smoothedLeakyRelu a c)) t =
      (1 - a) * c * logisticSigmoid (c * t) * (1 - logisticSigmoid (c * t)) :=
  (hasDerivAt_deriv_smoothedLeakyRelu a hc t).deriv

/-- `smoothedLeakyRelu a c` is `C^∞` (`ContDiff ℝ n` for every `n`) for all `a, c : ℝ`. -/
theorem contDiff_smoothedLeakyRelu {n : WithTop ℕ∞} (a c : ℝ) :
    ContDiff ℝ n (smoothedLeakyRelu a c) := by
  have hfun : smoothedLeakyRelu a c =
      fun t ↦ a * t + (1 - a) * Real.rescaledSoftplus c t :=
    funext (smoothedLeakyRelu_eq_add_rescaledSoftplus a c)
  rw [hfun]
  exact (contDiff_const.mul contDiff_id).add (contDiff_const.mul (Real.contDiff_rescaledSoftplus c))

/-- **Monotonicity of `ρ_{a,c}` (`L428`)**: for `a ∈ [0, 1]` and `c > 0`, `smoothedLeakyRelu a c` is
strictly increasing (hence nondecreasing). -/
theorem strictMono_smoothedLeakyRelu {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc : 0 < c) :
    StrictMono (smoothedLeakyRelu a c) := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [deriv_smoothedLeakyRelu a hc.ne' t]
  rcases eq_or_lt_of_le ha1 with rfl | ha_lt
  · norm_num
  · have hsig := logisticSigmoid_pos (c * t)
    have h1a : 0 < 1 - a := sub_pos.mpr ha_lt
    linarith [mul_pos h1a hsig]

/-- `smoothedLeakyRelu a c` is monotone (`Monotone`) for `a ∈ [0, 1]` and `c > 0`. -/
theorem monotone_smoothedLeakyRelu {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc : 0 < c) :
    Monotone (smoothedLeakyRelu a c) :=
  (strictMono_smoothedLeakyRelu ha0 ha1 hc).monotone

/-- **Convexity of `ρ_{a,c}` (`L428`)**: for `a ∈ [0, 1]` and `c > 0`, `smoothedLeakyRelu a c` is
globally convex on `ℝ`. -/
theorem convexOn_smoothedLeakyRelu {a c : ℝ} (ha1 : a ≤ 1) (hc : 0 < c) :
    ConvexOn ℝ univ (smoothedLeakyRelu a c) := by
  refine convexOn_univ_of_deriv2_nonneg
    (fun t ↦ (hasDerivAt_smoothedLeakyRelu a hc.ne' t).differentiableAt)
    (fun t ↦ (hasDerivAt_deriv_smoothedLeakyRelu a hc.ne' t).differentiableAt)
    fun t ↦ ?_
  change 0 ≤ deriv (deriv (smoothedLeakyRelu a c)) t
  rw [deriv_deriv_smoothedLeakyRelu a hc.ne' t]
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have hs0 : 0 ≤ logisticSigmoid (c * t) := (logisticSigmoid_pos _).le
  have hs1 : 0 ≤ 1 - logisticSigmoid (c * t) := sub_nonneg.mpr (logisticSigmoid_lt_one _).le
  positivity

/-- Global `1`-Lipschitz continuity of `smoothedLeakyRelu a c` for `a ∈ [0, 1]` and `c > 0`. -/
theorem lipschitzWith_one_smoothedLeakyRelu {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc : 0 < c) :
    LipschitzWith 1 (smoothedLeakyRelu a c) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun t ↦ (hasDerivAt_smoothedLeakyRelu a hc.ne' t).differentiableAt) fun t ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs,
    deriv_smoothedLeakyRelu a hc.ne' t]
  have hpos : 0 ≤ a + (1 - a) * logisticSigmoid (c * t) :=
    add_nonneg ha0 (mul_nonneg (sub_nonneg.mpr ha1) (logisticSigmoid_pos _).le)
  have hle1 : a + (1 - a) * logisticSigmoid (c * t) ≤ 1 := by
    nlinarith [sub_nonneg.mpr ha1, (logisticSigmoid_lt_one (c * t)).le]
  rw [abs_of_nonneg hpos]
  exact hle1

/-- Global `((1 - a) * c / 4)`-Lipschitz continuity of `deriv (smoothedLeakyRelu a c)` for
`a ∈ [0, 1]` and `c > 0`. -/
theorem abs_deriv_smoothedLeakyRelu_sub_le {a c : ℝ} (ha1 : a ≤ 1) (hc : 0 < c) (t₁ t₂ : ℝ) :
    |deriv (smoothedLeakyRelu a c) t₁ - deriv (smoothedLeakyRelu a c) t₂| ≤
      ((1 - a) * c / 4) * |t₁ - t₂| := by
  have hd : ∀ t, deriv (smoothedLeakyRelu a c) t =
      a + (1 - a) * deriv (Real.rescaledSoftplus c) t := fun t ↦ by
    rw [deriv_smoothedLeakyRelu a hc.ne' t, Real.deriv_rescaledSoftplus hc.ne' t,
      logisticSigmoid_eq_exp_div]
  rw [hd t₁, hd t₂, show (a + (1 - a) * deriv (Real.rescaledSoftplus c) t₁) -
      (a + (1 - a) * deriv (Real.rescaledSoftplus c) t₂) =
      (1 - a) * (deriv (Real.rescaledSoftplus c) t₁ - deriv (Real.rescaledSoftplus c) t₂) by ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr ha1)]
  calc (1 - a) * |deriv (Real.rescaledSoftplus c) t₁ - deriv (Real.rescaledSoftplus c) t₂|
      ≤ (1 - a) * ((c / 4) * |t₁ - t₂|) :=
        mul_le_mul_of_nonneg_left (Real.abs_deriv_rescaledSoftplus_sub_le hc t₁ t₂)
          (sub_nonneg.mpr ha1)
    _ = ((1 - a) * c / 4) * |t₁ - t₂| := by ring

/-- Quantitative uniform LeakyReLU approximation error (`L423`): for `a ∈ [0, 1]` and `c > 0`,
`|smoothedLeakyRelu a c t - leakyRelu a t| ≤ (1 - a) * Real.log 2 / c`. -/
theorem abs_smoothedLeakyRelu_sub_leakyRelu_le {a c : ℝ} (ha1 : a ≤ 1) (hc : 0 < c) (t : ℝ) :
    |smoothedLeakyRelu a c t - leakyRelu a t| ≤ (1 - a) * Real.log 2 / c := by
  rw [smoothedLeakyRelu_eq_add_rescaledSoftplus, leakyRelu_def,
    show (a * t + (1 - a) * Real.rescaledSoftplus c t) - (a * t + (1 - a) * Real.relu t) =
      (1 - a) * (Real.rescaledSoftplus c t - Real.relu t) by ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr ha1)]
  calc (1 - a) * |Real.rescaledSoftplus c t - Real.relu t|
      ≤ (1 - a) * (Real.log 2 / c) :=
        mul_le_mul_of_nonneg_left (Real.abs_rescaledSoftplus_sub_relu_le hc t)
          (sub_nonneg.mpr ha1)
    _ = (1 - a) * Real.log 2 / c := by ring

/-- **Smoothing limit (`L423`)**: for every `a, t ∈ ℝ`,
`lim_{c → +∞} smoothedLeakyRelu a c t = leakyRelu a t`. -/
theorem tendsto_smoothedLeakyRelu_atTop (a t : ℝ) :
    Tendsto (fun c : ℝ ↦ smoothedLeakyRelu a c t) atTop (𝓝 (leakyRelu a t)) := by
  simp_rw [smoothedLeakyRelu_eq_add_rescaledSoftplus, leakyRelu_def]
  exact tendsto_const_nhds.add ((Real.tendsto_rescaledSoftplus_atTop t).const_mul (1 - a))

end SmoothedLeakyRelu

/-! ### 2. Smooth Convolutional / Skip-Free ICNN Potential (`L410–440`) -/

section SmoothICNNPotential

/-- Multi-channel 2D zero-padded stride-1 `3 × 3` bias-free convolution layer (`L410`, matching the
5-layer, 16-filter `3 × 3`, stride-1, padding-1 convolutional operator on `H × W` feature maps)
represented explicitly as a linear matrix on flattened channel-spatial tensors
`Fin cOut × Fin hImg × Fin wImg` ← `Fin cIn × Fin hImg × Fin wImg`. -/
def conv2dZeroPadMatrix (cOut cIn hImg wImg : ℕ)
    (kernel : Fin cOut → Fin cIn → Fin 3 → Fin 3 → ℝ) :
    Matrix (Fin cOut × Fin hImg × Fin wImg) (Fin cIn × Fin hImg × Fin wImg) ℝ :=
  Matrix.of fun ⟨co, r, s⟩ ⟨ci, r', s'⟩ ↦
    let dr : ℤ := (r' : ℤ) - (r : ℤ) + 1
    let ds : ℤ := (s' : ℤ) - (s : ℤ) + 1
    if hdr : 0 ≤ dr ∧ dr < 3 then
      if hds : 0 ≤ ds ∧ ds < 3 then
        kernel co ci ⟨dr.toNat, by omega⟩ ⟨ds.toNat, by omega⟩
      else 0
    else 0

/-- Entrywise nonnegativity of `conv2dZeroPadMatrix` whenever all `3 × 3` filter weights are
nonnegative (`L439`). -/
theorem conv2dZeroPadMatrix_nonneg {cOut cIn hImg wImg : ℕ}
    {kernel : Fin cOut → Fin cIn → Fin 3 → Fin 3 → ℝ}
    (hk : ∀ co ci u v, 0 ≤ kernel co ci u v)
    (p : Fin cOut × Fin hImg × Fin wImg) (q : Fin cIn × Fin hImg × Fin wImg) :
    0 ≤ conv2dZeroPadMatrix cOut cIn hImg wImg kernel p q := by
  rcases p with ⟨co, r, s⟩
  rcases q with ⟨ci, r', s'⟩
  simp only [conv2dZeroPadMatrix, Matrix.of_apply]
  split_ifs
  · exact hk _ _ _ _
  · exact le_rfl
  · exact le_rfl

/-- Learned scalar ICNN potential `ψ_ϑ : EuclideanSpace ℝ (Fin n) → ℝ` induced by an
`Optimization.Ficnn` architecture (`PaperLib.Optimization.InputConvexNetwork.Basic`) with
custom smoothed LeakyReLU activation `smoothedLeakyRelu a c` (`\eqref{eq:customAct}`). -/
noncomputable def icnnPotential {k n : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn n 1 width) (a c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  net.evalScalar (smoothedLeakyRelu a c) x.ofLp

/-- Definitional unfolding of `Papers.arxiv_2607_26864.icnnPotential`. -/
theorem icnnPotential_def {k n : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn n 1 width) (a c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    icnnPotential net a c x = net.evalScalar (smoothedLeakyRelu a c) x.ofLp :=
  rfl

/-- **Global input convexity of `icnnPotential` (`L439`)**: for any `Optimization.Ficnn` with
nonnegative inter-layer weights (`net.IsNonnegWeights`), `a ∈ [0, 1]`, and `c > 0`,
`icnnPotential net a c` is globally convex on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_icnnPotential {k n : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn n 1 width) {a c : ℝ}
    (hW : net.IsNonnegWeights) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc : 0 < c) :
    ConvexOn ℝ univ (icnnPotential net a c) := by
  have hbase := net.convexOn_evalScalar hW (convexOn_smoothedLeakyRelu ha1 hc)
    (monotone_smoothedLeakyRelu ha0 ha1 hc)
  refine ⟨convex_univ, fun x hx y hy u v hu hv huv ↦ ?_⟩
  exact hbase.2 hx hy hu hv huv

private lemma hasLipschitzGrad_const {n : ℕ} (b : ℝ) :
    TauCeti.HasLipschitzGrad 0 (fun _ : EuclideanSpace ℝ (Fin n) ↦ b)
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin n))) := by
  refine ⟨le_rfl, fun x ↦ ?_, fun _ _ ↦ by simp⟩
  simpa only [map_zero] using hasFDerivAt_const b x

private lemma hasLipschitzGrad_linear_row {n : ℕ} (w : Fin n → ℝ) :
    TauCeti.HasLipschitzGrad 0
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, w j * x j)
      (fun _ ↦ WithLp.toLp 2 w) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ ∑ j : Fin n, w j * x j
        map_add' := fun u v ↦ by
          simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u ↦ by
          simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  have hL_eq : L = innerSL ℝ (WithLp.toLp 2 w) := by
    ext x
    simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      innerSL_apply_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (w j) (x j)
  refine ⟨le_rfl, fun x ↦ ?_, fun _ _ ↦ by simp⟩
  exact (L.hasFDerivAt (x := x)).congr_fderiv hL_eq

private lemma hasLipschitzGrad_add {n : ℕ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L₁ L₂ : ℝ} (h₁ : TauCeti.HasLipschitzGrad L₁ f₁ g₁)
    (h₂ : TauCeti.HasLipschitzGrad L₂ f₂ g₂) :
    TauCeti.HasLipschitzGrad (L₁ + L₂) (fun x ↦ f₁ x + f₂ x) (fun x ↦ g₁ x + g₂ x) := by
  refine ⟨add_nonneg h₁.nonneg h₂.nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hf := HasFDerivAt.add (h₁.hasFDerivAt x) (h₂.hasFDerivAt x)
    rw [← map_add] at hf
    exact hf
  · calc ‖(g₁ x + g₂ x) - (g₁ y + g₂ y)‖
        = ‖(g₁ x - g₁ y) + (g₂ x - g₂ y)‖ := by congr 1; abel
      _ ≤ ‖g₁ x - g₁ y‖ + ‖g₂ x - g₂ y‖ := norm_add_le _ _
      _ ≤ L₁ * ‖x - y‖ + L₂ * ‖x - y‖ := add_le_add (h₁.lipschitz x y) (h₂.lipschitz x y)
      _ = (L₁ + L₂) * ‖x - y‖ := (add_mul L₁ L₂ _).symm

private lemma hasLipschitzGrad_const_mul {n : ℕ} (w : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ℝ} (hf : TauCeti.HasLipschitzGrad L f g) :
    TauCeti.HasLipschitzGrad (|w| * L) (fun x ↦ w * f x) (fun x ↦ w • g x) := by
  have hL : 0 ≤ |w| * L := mul_nonneg (abs_nonneg w) hf.nonneg
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h := (hf.hasFDerivAt x).const_mul w
    refine h.congr_fderiv ?_
    ext v
    simp [innerSL_apply_apply]
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.lipschitz x y) (abs_nonneg w)

private lemma hasLipschitzGrad_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {L : ι → ℝ} (h : ∀ i ∈ s, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) :
    TauCeti.HasLipschitzGrad (∑ i ∈ s, L i) (fun x ↦ ∑ i ∈ s, f i x)
      (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using hasLipschitzGrad_const (n := n) 0
  | insert a t ha ih =>
    have ha_lip := h a (Finset.mem_insert_self a t)
    have ht_lip := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    have hsum := hasLipschitzGrad_add ha_lip ht_lip
    simpa only [Finset.sum_insert ha] using hsum

private lemma hasLipschitzGrad_comp_smoothedLeakyRelu {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Lf a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc : 0 < c)
    (hf : TauCeti.HasLipschitzGrad Lf f gf) {B : ℝ} (hB_nn : 0 ≤ B)
    (hgf_bd : ∀ x, ‖gf x‖ ≤ B) :
    ∃ gOut : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      TauCeti.HasLipschitzGrad (Lf + ((1 - a) * c / 4) * B ^ 2)
        (fun x ↦ smoothedLeakyRelu a c (f x)) gOut ∧
      ∀ x, ‖gOut x‖ ≤ B := by
  let gOut : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ deriv (smoothedLeakyRelu a c) (f x) • gf x
  have hd_abs : ∀ t : ℝ, |deriv (smoothedLeakyRelu a c) t| ≤ 1 := fun t ↦ by
    rw [deriv_smoothedLeakyRelu a hc.ne' t,
      abs_of_nonneg (add_nonneg ha0 (mul_nonneg (sub_nonneg.mpr ha1) (logisticSigmoid_pos _).le))]
    nlinarith [sub_nonneg.mpr ha1, (logisticSigmoid_lt_one (c * t)).le]
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1
  have hL_nn : 0 ≤ Lf + ((1 - a) * c / 4) * B ^ 2 :=
    add_nonneg hf.nonneg (mul_nonneg (by positivity) (sq_nonneg B))
  refine ⟨gOut, ⟨hL_nn, fun x ↦ ?_, fun x y ↦ ?_⟩, fun x ↦ ?_⟩
  · have hcomp := (hasDerivAt_smoothedLeakyRelu a hc.ne' (f x)).comp_hasFDerivAt x
      (hf.hasFDerivAt x)
    refine hcomp.congr_fderiv ?_
    ext v
    simp [gOut, deriv_smoothedLeakyRelu a hc.ne' (f x), innerSL_apply_apply]
  · set d₁ := deriv (smoothedLeakyRelu a c) (f x)
    set d₂ := deriv (smoothedLeakyRelu a c) (f y)
    have hsplit : gOut x - gOut y = d₁ • (gf x - gf y) + (d₁ - d₂) • gf y := by
      dsimp only [gOut, d₁, d₂]; module
    have hfx_sub : |f x - f y| ≤ B * ‖x - y‖ := by
      have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (𝕜 := ℝ) (s := univ) (f := f) (f' := fun z ↦ innerSL ℝ (gf z)) (C := B)
        (fun z _ ↦ (hf.hasFDerivAt z).hasFDerivWithinAt)
        (fun z _ ↦ by rw [innerSL_apply_norm]; exact hgf_bd z)
        convex_univ (mem_univ y) (mem_univ x)
      simpa only [Real.norm_eq_abs] using hmvt
    have hterm1 : ‖d₁ • (gf x - gf y)‖ ≤ Lf * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |d₁| * ‖gf x - gf y‖ ≤ 1 * (Lf * ‖x - y‖) :=
            mul_le_mul (hd_abs (f x)) (hf.lipschitz x y) (norm_nonneg _) zero_le_one
        _ = Lf * ‖x - y‖ := one_mul _
    have hterm2 : ‖(d₁ - d₂) • gf y‖ ≤ (((1 - a) * c / 4) * B ^ 2) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hd_lip := abs_deriv_smoothedLeakyRelu_sub_le ha1 hc (f x) (f y)
      calc |d₁ - d₂| * ‖gf y‖
          ≤ (((1 - a) * c / 4) * |f x - f y|) * B :=
            mul_le_mul hd_lip (hgf_bd y) (norm_nonneg _) (by positivity)
        _ ≤ (((1 - a) * c / 4) * (B * ‖x - y‖)) * B :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hfx_sub (by positivity)) hB_nn
        _ = (((1 - a) * c / 4) * B ^ 2) * ‖x - y‖ := by ring
    rw [hsplit]
    calc ‖d₁ • (gf x - gf y) + (d₁ - d₂) • gf y‖
        ≤ ‖d₁ • (gf x - gf y)‖ + ‖(d₁ - d₂) • gf y‖ := norm_add_le _ _
      _ ≤ Lf * ‖x - y‖ + (((1 - a) * c / 4) * B ^ 2) * ‖x - y‖ := add_le_add hterm1 hterm2
      _ = (Lf + ((1 - a) * c / 4) * B ^ 2) * ‖x - y‖ := (add_mul ..).symm
  · dsimp only [gOut]
    rw [norm_smul, Real.norm_eq_abs]
    calc |deriv (smoothedLeakyRelu a c) (f x)| * ‖gf x‖
        ≤ 1 * B := mul_le_mul (hd_abs (f x)) (hgf_bd x) (norm_nonneg _) zero_le_one
      _ = B := one_mul B

private lemma exists_hasLipschitzGrad_evalHidden {k n : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn n 1 width) {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc : 0 < c)
    (l : Fin (k + 1)) :
    ∀ i : Fin (width l), ∃ (L : ℝ) (B : ℝ)
      (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      0 ≤ B ∧
      TauCeti.HasLipschitzGrad L
        (fun x : EuclideanSpace ℝ (Fin n) ↦ net.evalHidden (smoothedLeakyRelu a c) x.ofLp l i) g ∧
      ∀ x, ‖g x‖ ≤ B := by
  induction l using Fin.induction with
  | zero =>
    intro i
    let fAff : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun x ↦ (∑ j : Fin n, net.firstSkip i j * x j) + net.firstBias i
    have hfAff : TauCeti.HasLipschitzGrad 0 fAff
        (fun _ ↦ WithLp.toLp 2 (net.firstSkip i) + 0) := by
      simpa only [zero_add] using hasLipschitzGrad_add
        (hasLipschitzGrad_linear_row (net.firstSkip i)) (hasLipschitzGrad_const (net.firstBias i))
    let B : ℝ := ‖WithLp.toLp 2 (net.firstSkip i) + (0 : EuclideanSpace ℝ (Fin n))‖
    obtain ⟨gOut, hgLip, hgBd⟩ :=
      hasLipschitzGrad_comp_smoothedLeakyRelu ha0 ha1 hc hfAff (norm_nonneg _)
        (B := B) (fun _ ↦ le_rfl)
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
        net.evalHidden (smoothedLeakyRelu a c) x.ofLp 0 i) =
        fun x ↦ smoothedLeakyRelu a c (fAff x) := by
      funext x
      simp [Optimization.Ficnn.evalHidden_zero, fAff, Matrix.mulVec, dotProduct]
    rw [← heq] at hgLip
    exact ⟨0 + ((1 - a) * c / 4) * B ^ 2, B, gOut, norm_nonneg _, hgLip, hgBd⟩
  | succ l ih =>
    intro i
    choose Lprev Bprev gprev hBprev hLipPrev hBdPrev using ih
    have hsumPrev : TauCeti.HasLipschitzGrad
        (∑ j : Fin (width l.castSucc), |net.interWeight l i j| * Lprev j)
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          ∑ j : Fin (width l.castSucc),
            net.interWeight l i j *
              net.evalHidden (smoothedLeakyRelu a c) x.ofLp l.castSucc j)
        (fun x ↦ ∑ j : Fin (width l.castSucc), net.interWeight l i j • gprev j x) :=
      hasLipschitzGrad_finset_sum Finset.univ fun j _ ↦
        hasLipschitzGrad_const_mul (net.interWeight l i j) (hLipPrev j)
    have hskip : TauCeti.HasLipschitzGrad 0
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (∑ j : Fin n, net.interSkip l i j * x j) + net.interBias l i)
        (fun _ ↦ WithLp.toLp 2 (net.interSkip l i) + 0) := by
      simpa only [zero_add] using hasLipschitzGrad_add
        (hasLipschitzGrad_linear_row (net.interSkip l i))
        (hasLipschitzGrad_const (net.interBias l i))
    have hpre := hasLipschitzGrad_add hsumPrev hskip
    let B : ℝ := (∑ j : Fin (width l.castSucc), |net.interWeight l i j| * Bprev j) +
      ‖WithLp.toLp 2 (net.interSkip l i) + (0 : EuclideanSpace ℝ (Fin n))‖
    have hB_nn : 0 ≤ B := add_nonneg
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hBprev j)) (norm_nonneg _)
    have hpre_bd : ∀ x : EuclideanSpace ℝ (Fin n),
        ‖(∑ j : Fin (width l.castSucc), net.interWeight l i j • gprev j x) +
          (WithLp.toLp 2 (net.interSkip l i) + 0)‖ ≤ B := fun x ↦ by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hBdPrev j x) (abs_nonneg _)
    obtain ⟨gOut, hgLip, hgBd⟩ :=
      hasLipschitzGrad_comp_smoothedLeakyRelu ha0 ha1 hc hpre hB_nn hpre_bd
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦
        net.evalHidden (smoothedLeakyRelu a c) x.ofLp l.succ i) =
        fun x ↦ smoothedLeakyRelu a c
          ((∑ j : Fin (width l.castSucc),
              net.interWeight l i j *
                net.evalHidden (smoothedLeakyRelu a c) x.ofLp l.castSucc j) +
            ((∑ j : Fin n, net.interSkip l i j * x j) + net.interBias l i)) := by
      funext x
      simp only [Optimization.Ficnn.evalHidden_succ, Matrix.mulVec, dotProduct, Pi.add_apply]
      congr 1
      ring
    rw [← heq] at hgLip
    exact ⟨((∑ j : Fin (width l.castSucc), |net.interWeight l i j| * Lprev j) + 0) +
      ((1 - a) * c / 4) * B ^ 2, B, gOut, hB_nn, hgLip, hgBd⟩

/-- **Global `L`-smoothness of `icnnPotential` (`L428`, `L439`)**: every `Optimization.Ficnn`
potential equipped with `smoothedLeakyRelu a c` (`a ∈ [0, 1]`, `c > 0`) is globally `C^{1,1}`
(`TauCeti.HasLipschitzGrad L (icnnPotential net a c) gradPsi` for some `L > 0` and explicit gradient
field `gradPsi`). -/
theorem exists_hasLipschitzGrad_icnnPotential {k n : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn n 1 width) {a c : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc : 0 < c) :
    ∃ (L : ℝ) (gradPsi : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      0 < L ∧ TauCeti.HasLipschitzGrad L (icnnPotential net a c) gradPsi := by
  choose Llast Blast glast _ hLipLast _ using
    exists_hasLipschitzGrad_evalHidden net ha0 ha1 hc (Fin.last k)
  have hsumOut : TauCeti.HasLipschitzGrad
      (∑ j : Fin (width (Fin.last k)), |net.outWeight 0 j| * Llast j)
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        ∑ j : Fin (width (Fin.last k)),
          net.outWeight 0 j *
            net.evalHidden (smoothedLeakyRelu a c) x.ofLp (Fin.last k) j)
      (fun x ↦ ∑ j : Fin (width (Fin.last k)), net.outWeight 0 j • glast j x) :=
    hasLipschitzGrad_finset_sum Finset.univ fun j _ ↦
      hasLipschitzGrad_const_mul (net.outWeight 0 j) (hLipLast j)
  have hskipOut : TauCeti.HasLipschitzGrad 0
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (∑ j : Fin n, net.outSkip 0 j * x j) + net.outBias 0)
      (fun _ ↦ WithLp.toLp 2 (net.outSkip 0) + 0) := by
    simpa only [zero_add] using hasLipschitzGrad_add
      (hasLipschitzGrad_linear_row (net.outSkip 0))
      (hasLipschitzGrad_const (net.outBias 0))
  have hfull := hasLipschitzGrad_add hsumOut hskipOut
  have heq : icnnPotential net a c =
      fun x : EuclideanSpace ℝ (Fin n) ↦
        (∑ j : Fin (width (Fin.last k)),
          net.outWeight 0 j *
            net.evalHidden (smoothedLeakyRelu a c) x.ofLp (Fin.last k) j) +
        ((∑ j : Fin n, net.outSkip 0 j * x j) + net.outBias 0) := by
    funext x
    simp only [icnnPotential_def, Optimization.Ficnn.evalScalar_def, Optimization.Ficnn.eval_apply,
      Matrix.mulVec, dotProduct, Pi.add_apply]
    ring
  rw [← heq] at hfull
  refine ⟨((∑ j : Fin (width (Fin.last k)), |net.outWeight 0 j| * Llast j) + 0) + 1,
    _, lt_add_of_le_of_pos hfull.nonneg zero_lt_one, hfull.mono (by linarith)⟩

/-- **Concrete `n = 2` smooth ICNN witness at the paper's hyperparameters `a = 1 / 10`, `c = 5`**
(`L423`, `L439`): there exists a two-hidden-layer (`k = 1`), skip-free, bias-free,
nonnegative-weight `Optimization.Ficnn` on `EuclideanSpace ℝ (Fin 2)` whose potential
`ψ = icnnPotential net (1 / 10) 5` is globally convex, globally `L`-smooth (`L > 0`), and has
non-constant gradient (`gradPsi 0 ≠ gradPsi (1, 1)`). -/
theorem exists_smooth_icnnPotential_paper_params_fin2 :
    ∃ (net : Optimization.Ficnn (k := 1) 2 1 (fun _ ↦ 2))
      (L : ℝ) (gradPsi : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      net.IsNonnegWeights ∧
      net.IsSkipFree ∧
      0 < L ∧
      ConvexOn ℝ univ (icnnPotential net (1 / 10) 5) ∧
      TauCeti.HasLipschitzGrad L (icnnPotential net (1 / 10) 5) gradPsi ∧
      gradPsi 0 ≠ gradPsi (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) := by
  let I2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let Wout : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let net : Optimization.Ficnn (k := 1) 2 1 (fun _ ↦ 2) :=
    { firstSkip := I2
      firstBias := 0
      interWeight := fun _ ↦ I2
      interSkip := fun _ ↦ 0
      interBias := fun _ ↦ 0
      outWeight := Wout
      outSkip := 0
      outBias := 0 }
  have hW : net.IsNonnegWeights := by
    refine ⟨fun _ i j ↦ ?_, fun _ _ ↦ by simp [net, Wout]⟩
    simp only [net, I2, Matrix.of_apply]
    split_ifs <;> norm_num
  have hsf : net.IsSkipFree := ⟨fun _ ↦ rfl, rfl⟩
  have ha0 : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have ha1 : (1 / 10 : ℝ) ≤ 1 := by norm_num
  have hc : (0 : ℝ) < 5 := by norm_num
  obtain ⟨L, gradPsi, hL_pos, hLip⟩ := exists_hasLipschitzGrad_icnnPotential net ha0 ha1 hc
  refine ⟨net, L, gradPsi, hW, hsf, hL_pos, convexOn_icnnPotential net hW ha0 ha1 hc, hLip, ?_⟩
  intro hgrad_eq
  let ρ := smoothedLeakyRelu (1 / 10) 5
  have hρ_strict : StrictMono ρ := strictMono_smoothedLeakyRelu ha0 ha1 hc
  have heval : ∀ x : EuclideanSpace ℝ (Fin 2),
      icnnPotential net (1 / 10) 5 x = ρ (ρ (x 0)) + ρ (ρ (x 1)) := fun x ↦ by
    rw [icnnPotential_def, Optimization.Ficnn.evalScalar_def, Optimization.Ficnn.eval_apply,
      show Fin.last 1 = (0 : Fin 1).succ from rfl, Optimization.Ficnn.evalHidden_succ,
      show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl, Optimization.Ficnn.evalHidden_zero]
    simp [net, I2, Wout, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ρ]
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))
  have hd_at : ∀ z : EuclideanSpace ℝ (Fin 2),
      HasDerivAt (fun t : ℝ ↦ icnnPotential net (1 / 10) 5 (z + t • e₀))
        ⟪gradPsi z, e₀⟫ 0 := fun z ↦ by
    have hsmul : HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const e₀
    have hline : HasDerivAt (fun t : ℝ ↦ z + t • e₀) e₀ 0 := hsmul.const_add z
    have hcomp := (hLip.hasFDerivAt (z + (0 : ℝ) • e₀)).comp_hasDerivAt (0 : ℝ) hline
    simpa only [Function.comp_def, zero_smul, add_zero, innerSL_apply_apply] using hcomp
  have hd_formula : ∀ s : ℝ,
      HasDerivAt (fun t : ℝ ↦ ρ (ρ (s + t)) + ρ (ρ s))
        (deriv ρ (ρ s) * deriv ρ s) 0 := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ s + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add s
    have h2 : HasDerivAt (fun t : ℝ ↦ ρ (s + t)) (deriv ρ s) 0 := by
      have h := (hasDerivAt_smoothedLeakyRelu (1 / 10) hc.ne' (s + 0)).comp (0 : ℝ) h1
      rw [add_zero, mul_one, ← deriv_smoothedLeakyRelu (1 / 10) hc.ne' s] at h
      exact h
    have h3 : HasDerivAt (fun t : ℝ ↦ ρ (ρ (s + t))) (deriv ρ (ρ s) * deriv ρ s) 0 := by
      have h := (hasDerivAt_smoothedLeakyRelu (1 / 10) hc.ne' (ρ (s + 0))).comp (0 : ℝ) h2
      rw [add_zero, ← deriv_smoothedLeakyRelu (1 / 10) hc.ne' (ρ s)] at h
      exact h
    exact h3.add_const (ρ (ρ s))
  have h0_eq : ⟪gradPsi 0, e₀⟫ = deriv ρ (ρ 0) * deriv ρ 0 := by
    refine (hd_at 0).unique
      ((hd_formula 0).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_))
    change icnnPotential net (1 / 10) 5 (0 + t • e₀) = ρ (ρ (0 + t)) + ρ (ρ 0)
    rw [heval]
    simp [e₀]
  have h1_eq : ⟪gradPsi x₁, e₀⟫ = deriv ρ (ρ 1) * deriv ρ 1 := by
    refine (hd_at x₁).unique
      ((hd_formula 1).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_))
    change icnnPotential net (1 / 10) 5 (x₁ + t • e₀) = ρ (ρ (1 + t)) + ρ (ρ 1)
    rw [heval]
    simp [x₁, e₀]
  have hstrict_d : StrictMono (deriv ρ) := by
    refine strictMono_of_deriv_pos fun s ↦ ?_
    change 0 < deriv (deriv (smoothedLeakyRelu (1 / 10) 5)) s
    rw [deriv_deriv_smoothedLeakyRelu (1 / 10) hc.ne' s]
    have hs0 := logisticSigmoid_pos (5 * s)
    have hs1 : 0 < 1 - logisticSigmoid (5 * s) := sub_pos.mpr (logisticSigmoid_lt_one _)
    positivity
  have hd_pos : ∀ s : ℝ, 0 < deriv ρ s := fun s ↦ by
    change 0 < deriv (smoothedLeakyRelu (1 / 10) 5) s
    rw [deriv_smoothedLeakyRelu (1 / 10) hc.ne' s]
    have hs0 := logisticSigmoid_pos (5 * s)
    positivity
  have hlt1 : deriv ρ 0 < deriv ρ 1 := hstrict_d zero_lt_one
  have hlt2 : deriv ρ (ρ 0) < deriv ρ (ρ 1) := hstrict_d (hρ_strict zero_lt_one)
  have hprod_lt : deriv ρ (ρ 0) * deriv ρ 0 < deriv ρ (ρ 1) * deriv ρ 1 :=
    mul_lt_mul'' hlt2 hlt1 (hd_pos (ρ 0)).le (hd_pos 0).le
  have heq_inner : ⟪gradPsi 0, e₀⟫ = ⟪gradPsi x₁, e₀⟫ := by rw [hgrad_eq]
  linarith

end SmoothICNNPotential

/-! ### 3. Denoising Loss Equivalence (`\eqref{eq:LOSS1}`) and Hessian Spectral Penalty -/

section TrainingLossAndPenalty

/-- Pointwise identity underlying `\eqref{eq:LOSS1}` (`L433`): for noisy input `y` and clean target
`x`, the denoised reconstruction error `‖(y - g_y) - x‖ ^ 2` of `D_{ϑ,1}(y) = y - ∇ψ_ϑ(y)` coincides
identically with the noise-residual prediction error `‖g_y - (y - x)‖ ^ 2`. -/
theorem gsdSampleLoss_eq_residual_sq {E : Type*} [NormedAddCommGroup E] (x y gy : E) :
    ‖(y - gy) - x‖ ^ 2 = ‖gy - (y - x)‖ ^ 2 := by
  rw [← norm_neg (gy - (y - x)), show -(gy - (y - x)) = (y - gy) - x by abel]

/-- Expectation-level loss identity (`\eqref{eq:LOSS1}`, `L433`) over any sample space:
`(fun s ↦ ‖(y s - gradPsi (y s)) - x s‖ ^ 2) = (fun s ↦ ‖gradPsi (y s) - (y s - x s)‖ ^ 2)`. -/
theorem gsdExpectedLoss_integrand_eq {Ω E : Type*} [NormedAddCommGroup E]
    (x y : Ω → E) (gradPsi : E → E) :
    (fun s ↦ ‖(y s - gradPsi (y s)) - x s‖ ^ 2) =
      fun s ↦ ‖gradPsi (y s) - (y s - x s)‖ ^ 2 :=
  funext fun s ↦ gsdSampleLoss_eq_residual_sq (x s) (y s) (gradPsi (y s))

/-- Empirical Hessian spectral penalty (`L450–453`):
`R_{\mathrm{FNE}}(ϑ) = μ_{\mathrm{FNE}} * \mathrm{ReLU}(l_ϑ(y) - L_{\mathrm{target}}) ^ 2`. -/
noncomputable def fneSpectralPenalty (μFNE lEst lTarget : ℝ) : ℝ :=
  μFNE * Real.relu (lEst - lTarget) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2607_26864.fneSpectralPenalty`. -/
theorem fneSpectralPenalty_def (μFNE lEst lTarget : ℝ) :
    fneSpectralPenalty μFNE lEst lTarget = μFNE * Real.relu (lEst - lTarget) ^ 2 :=
  rfl

/-- Nonnegativity of `fneSpectralPenalty` whenever `μFNE ≥ 0`. -/
theorem fneSpectralPenalty_nonneg {μFNE : ℝ} (hμ : 0 ≤ μFNE) (lEst lTarget : ℝ) :
    0 ≤ fneSpectralPenalty μFNE lEst lTarget :=
  mul_nonneg hμ (sq_nonneg _)

/-- For `μFNE > 0`, `fneSpectralPenalty μFNE lEst lTarget = 0` if and only if `lEst ≤ lTarget`
(in particular `lEst ≤ 1` when `L_{\mathrm{target}} = 1`, `L453`). -/
theorem fneSpectralPenalty_eq_zero_iff {μFNE lEst lTarget : ℝ} (hμ : 0 < μFNE) :
    fneSpectralPenalty μFNE lEst lTarget = 0 ↔ lEst ≤ lTarget := by
  rw [fneSpectralPenalty_def, mul_eq_zero, or_iff_right hμ.ne', sq_eq_zero_iff]
  constructor
  · intro h0
    by_contra hgt
    push Not at hgt
    have hpos : 0 < lEst - lTarget := sub_pos.mpr hgt
    rw [Real.relu_of_nonneg hpos.le] at h0
    linarith
  · intro hle
    exact Real.relu_of_nonpos (sub_nonpos.mpr hle)

/-- **Formalization of the Remark at `L459–461`**: for any finite sampled training set
`S : Finset ℝ`, there exists a `C^∞` globally convex potential `ψ : ℝ → ℝ` whose exact second
derivative `ψ''(y)` satisfies `ψ''(y) ≤ 1` (hence `fneSpectralPenalty μFNE (ψ'' y) 1 = 0`) at every
sample `y ∈ S`, yet `ψ'` is **not** globally `L`-Lipschitz on `ℝ` for any `L : ℝ≥0` and
`id - ψ'` is not globally firmly nonexpansive. -/
theorem exists_zero_sampled_fneSpectralPenalty_not_global_lipschitz_one
    (S : Finset ℝ) {μFNE : ℝ} (hμ : 0 < μFNE) :
    ∃ ψ : ℝ → ℝ,
      ConvexOn ℝ univ ψ ∧
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      (∀ y ∈ S, fneSpectralPenalty μFNE (deriv (deriv ψ) y) 1 = 0) ∧
      (¬ ∃ L : ℝ≥0, LipschitzWith L (deriv ψ)) ∧
      ¬ IsFirmlyNonexpansive (fun x : ℝ ↦ x - deriv ψ x) := by
  let M : ℝ := ∑ y ∈ S, |y|
  have hle_M : ∀ y ∈ S, y ≤ M := fun y hy ↦
    (le_abs_self y).trans (Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hy)
  let ψ : ℝ → ℝ := fun x ↦ Real.exp (x - M)
  have hd_psi : ∀ x : ℝ, HasDerivAt ψ (ψ x) x := fun x ↦ by
    have h := (Real.hasDerivAt_exp (x - M)).comp x ((hasDerivAt_id' x).sub_const M)
    simpa only [Function.comp_def, mul_one] using h
  have hderiv1 : deriv ψ = ψ := funext fun x ↦ (hd_psi x).deriv
  have hderiv2 : deriv (deriv ψ) = ψ := by rw [hderiv1]; exact hderiv1
  have hconv : ConvexOn ℝ univ ψ := by
    refine convexOn_univ_of_deriv2_nonneg
      (fun x ↦ (hd_psi x).differentiableAt)
      (fun x ↦ by rw [hderiv1]; exact (hd_psi x).differentiableAt)
      fun x ↦ ?_
    change 0 ≤ deriv (deriv ψ) x
    rw [hderiv2]
    exact (Real.exp_pos _).le
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)
  have hexp_quad : ∀ {t : ℝ}, 0 ≤ t → 1 + t + t ^ 2 / 2 ≤ Real.exp t := fun {t} ht ↦ by
    have hsum := Real.sum_le_exp_of_nonneg ht 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    linarith
  refine ⟨ψ, hconv, hsmooth, fun y hy ↦ ?_, ?_, ?_⟩
  · rw [hderiv2, fneSpectralPenalty_eq_zero_iff hμ]
    exact Real.exp_le_one_iff.mpr (sub_nonpos.mpr (hle_M y hy))
  · rintro ⟨L, hLip⟩
    rw [hderiv1] at hLip
    let t : ℝ := 2 * ((L : ℝ) + 1)
    have ht_pos : 0 < t := by positivity
    have hdist := hLip.dist_le_mul (M + t) M
    simp only [Real.dist_eq, ψ] at hdist
    rw [show M + t - M = t by ring, sub_self, Real.exp_zero, abs_of_pos ht_pos] at hdist
    have hq := hexp_quad ht_pos.le
    have hexp_gt1 : 0 < Real.exp t - 1 := by linarith [sq_nonneg t]
    rw [abs_of_pos hexp_gt1] at hdist
    have hstrict : (L : ℝ) * t < 1 + t + t ^ 2 / 2 - 1 := by
      dsimp only [t]
      nlinarith [NNReal.coe_nonneg L]
    linarith
  · intro hfne
    have hLip1 : LipschitzWith 1 (fun x : ℝ ↦ x - deriv ψ x) := hfne.lipschitzWith_one
    rw [hderiv1] at hLip1
    have hdist := hLip1.dist_le_mul (M + 3) M
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, ψ] at hdist
    rw [show M + 3 - M = 3 by ring, sub_self, Real.exp_zero] at hdist
    have hq := hexp_quad (by norm_num : (0 : ℝ) ≤ 3)
    have hexp3_ge : (17 / 2 : ℝ) ≤ Real.exp 3 := by linarith
    have hlhs : |(M + 3 - Real.exp 3) - (M - 1)| = Real.exp 3 - 4 := by
      rw [show (M + 3 - Real.exp 3) - (M - 1) = -(Real.exp 3 - 4) by ring, abs_neg,
        abs_of_pos (by linarith)]
    have hrhs : |(3 : ℝ)| = 3 := by norm_num
    rw [hlhs, hrhs] at hdist
    linarith

end TrainingLossAndPenalty

end Papers.arxiv_2607_26864
