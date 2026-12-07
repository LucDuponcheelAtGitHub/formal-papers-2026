module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pablo Herrera, Jamie M. Taylor, Carlos Uriarte,
Ignacio Muga, David Pardo, and Kristoffer G. van der Zee, "RUNNs: Ritz-Uzawa Neural Networks for
Solving Variational Problems", arXiv:2603.12982 (v2), https://arxiv.org/abs/2603.12982.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.Distributions.Uniform

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Sinusoidal Fourier Feature RUNN Architecture and NCPSD Spectral Initialization

Formalization of Sections 3.1–3.2 (and activation/cutoff regularity properties used in Section 5)
of *RUNNs: Ritz-Uzawa Neural Networks for Solving Variational Problems* (`arXiv:2603.12982v2`):

1. **Sinusoidal Fourier Feature RUNN Architecture & Activations (Section 3.1 & Section 5)**:
   frequency-scaled Layer 1 (`fourierFeatureLayer`, `fourierFeatureMap`,
   `fourierFeatureMap_eq_multidimAct_eval`, `contDiff_fourierFeatureMap`), depth-$L$ hidden feature
   map (`runnHiddenFeature`), boundary-cutoff generators and linear output combination
   (`runnGenerator`, `runnEval`, linearity in `wOut`, exact Dirichlet enforcement,
   `intervalDirichletCutoff`, and $C^k$ / $C^\infty$ smoothness), and cubic ReLU activation
   `reluCube` with exact derivatives, global $C^2(\mathbb{R})$ smoothness, and $C^3$-sharpness at
   the origin.
2. **Spectral Bandwidth Selection via Discrete NCPSD (Section 3.2)**:
   Sobolev frequency weights `sobolevFreqWeight`, discrete spectral energy `sobolevSpectralEnergy`,
   Normalized Cumulative Power Spectral Density `discreteNCPSD`, CDF bounds, nonzero scalar
   invariance, symmetric tail-truncation bandwidth energy fraction $1 - 2\alpha$, and log-uniform
   multiscale frequency sampling (`ae_exp_mem_Ioo_of_isUniform_Ioo_log`,
   `measure_exp_mem_Icc_of_isUniform_Ioo_log`).

## Main declarations

* `Papers.arxiv_2603_12982.fourierFeatureLayer`, `Papers.arxiv_2603_12982.fourierFeatureMap`,
  `Papers.arxiv_2603_12982.runnHiddenFeature`, `Papers.arxiv_2603_12982.runnGenerator`,
  `Papers.arxiv_2603_12982.runnEval`, `Papers.arxiv_2603_12982.intervalDirichletCutoff`,
  `Papers.arxiv_2603_12982.reluCube`.
* `Papers.arxiv_2603_12982.contDiff_fourierFeatureMap`,
  `Papers.arxiv_2603_12982.contDiff_runnEval`, `Papers.arxiv_2603_12982.contDiff_runnEval_tanh`,
  `Papers.arxiv_2603_12982.contDiff_two_reluCube`,
  `Papers.arxiv_2603_12982.not_differentiableAt_iteratedDeriv_two_reluCube_zero`,
  `Papers.arxiv_2603_12982.not_contDiffAt_three_reluCube_zero`.
* `Papers.arxiv_2603_12982.sobolevFreqWeight`,
  `Papers.arxiv_2603_12982.sobolevSpectralEnergy`, `Papers.arxiv_2603_12982.discreteNCPSD`,
  `Papers.arxiv_2603_12982.discreteNCPSD_band_eq_one_sub_two_mul`,
  `Papers.arxiv_2603_12982.ae_exp_mem_Ioo_of_isUniform_Ioo_log`.

## Source correspondence

From `main.tex` (`arXiv:2603.12982v2`):

* Section 3.1 and Section 5:
  `fourierFeatureLayer`, `fourierFeatureMap`, `fourierFeatureMap_eq_multidimAct_eval`,
  `contDiff_fourierFeatureMap`, `runnHiddenFeature`, `runnGenerator`, `runnEval`,
  `runnEval_zero_wOut`, `runnEval_add_wOut`, `runnEval_smul_wOut`,
  `runnGenerator_eq_zero_of_cutoff_eq_zero`, `runnEval_eq_zero_of_cutoff_eq_zero`,
  `contDiff_runnEval`, `contDiff_runnEval_tanh`, `intervalDirichletCutoff`, `reluCube`,
  `hasDerivAt_reluCube`, `deriv_reluCube`, `iteratedDeriv_two_reluCube`, `contDiff_two_reluCube`,
  `not_differentiableAt_iteratedDeriv_two_reluCube_zero`, `not_contDiffAt_three_reluCube_zero`.
* Section 3.2:
  `sobolevFreqWeight`, `sobolevFreqWeight_pos`, `sobolevFreqWeight_zero`, `sobolevSpectralEnergy`,
  `sobolevSpectralEnergy_nonneg`, `sobolevSpectralEnergy_pos_iff`, `discreteNCPSD`,
  `discreteNCPSD_nonneg`, `discreteNCPSD_le_one`, `discreteNCPSD_mem_Icc`, `discreteNCPSD_mono`,
  `discreteNCPSD_of_neg`, `discreteNCPSD_eq_one_of_forall_abs_le`, `discreteNCPSD_smul`,
  `discreteNCPSD_band_eq_one_sub_two_mul`, `exp_mem_Icc_iff_mem_Icc_log`,
  `ae_exp_mem_Ioo_of_isUniform_Ioo_log`, `measure_exp_mem_Icc_of_isUniform_Ioo_log`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix Topology ENNReal RealInnerProductSpace

namespace Papers.arxiv_2603_12982

/-! ### Section 3.1: Sinusoidal Fourier Feature RUNN Architecture and Activations -/

section Architecture

variable {d n : ℕ}

/-- Frequency-scaled first affine layer of a RUNN, scaling row `j` of `(W₁, b₁)` by `κ j`. -/
def fourierFeatureLayer (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ)
    (b₁ : Fin n → ℝ) : NeuralNetwork.AffineLayer d n where
  weight := Matrix.of fun j i ↦ κ j * W₁ j i
  bias := fun j ↦ κ j * b₁ j

lemma fourierFeatureLayer_def (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ) (b₁ : Fin n → ℝ) :
    fourierFeatureLayer κ W₁ b₁ =
      { weight := Matrix.of fun j i ↦ κ j * W₁ j i, bias := fun j ↦ κ j * b₁ j } := rfl

@[simp, grind =]
lemma weight_fourierFeatureLayer (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ)
    (b₁ : Fin n → ℝ) (j : Fin n) (i : Fin d) :
    (fourierFeatureLayer κ W₁ b₁).weight j i = κ j * W₁ j i := rfl

@[simp, grind =]
lemma bias_fourierFeatureLayer (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ)
    (b₁ : Fin n → ℝ) (j : Fin n) :
    (fourierFeatureLayer κ W₁ b₁).bias j = κ j * b₁ j := rfl

@[simp, grind =]
lemma mulVec_weight_fourierFeatureLayer (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ)
    (b₁ : Fin n → ℝ) (x : Fin d → ℝ) (j : Fin n) :
    ((fourierFeatureLayer κ W₁ b₁).weight *ᵥ x) j = κ j * (W₁ *ᵥ x) j := by
  simp only [Matrix.mulVec, dotProduct, weight_fourierFeatureLayer, mul_assoc, ← Finset.mul_sum]

/-- Evaluating `fourierFeatureLayer κ W₁ b₁` at `x` scales coordinate `j` of `W₁ *ᵥ x + b₁` by
`κ j`. -/
@[grind =]
theorem fourierFeatureLayer_eval_apply (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ)
    (b₁ : Fin n → ℝ) (x : Fin d → ℝ) (j : Fin n) :
    (fourierFeatureLayer κ W₁ b₁).eval x j = κ j * ((W₁ *ᵥ x) j + b₁ j) := by
  rw [NeuralNetwork.AffineLayer.eval_apply, mulVec_weight_fourierFeatureLayer,
    bias_fourierFeatureLayer, ← mul_add]

/-- Sinusoidal Fourier feature mapping `γ_κ(x)_j = sin(κ_j (w_jᵀ x + b_j))` forming Layer 1 of
the RUNN architecture. -/
def fourierFeatureMap (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ) (b₁ : Fin n → ℝ)
    (x : Fin d → ℝ) : Fin n → ℝ :=
  fun j ↦ Real.sin (κ j * ((W₁ *ᵥ x) j + b₁ j))

lemma fourierFeatureMap_def (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ) (b₁ : Fin n → ℝ)
    (x : Fin d → ℝ) :
    fourierFeatureMap κ W₁ b₁ x = fun j ↦ Real.sin (κ j * ((W₁ *ᵥ x) j + b₁ j)) := rfl

@[simp, grind =]
lemma fourierFeatureMap_apply (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ) (b₁ : Fin n → ℝ)
    (x : Fin d → ℝ) (j : Fin n) :
    fourierFeatureMap κ W₁ b₁ x j = Real.sin (κ j * ((W₁ *ᵥ x) j + b₁ j)) := rfl

/-- `fourierFeatureMap` coincides with coordinatewise `Real.sin` activation applied to the
evaluation of `fourierFeatureLayer`. -/
theorem fourierFeatureMap_eq_multidimAct_eval (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ)
    (b₁ : Fin n → ℝ) (x : Fin d → ℝ) :
    fourierFeatureMap κ W₁ b₁ x =
      NeuralNetwork.multidimAct Real.sin ((fourierFeatureLayer κ W₁ b₁).eval x) := by
  ext j
  rw [fourierFeatureMap_apply, NeuralNetwork.multidimAct_apply, fourierFeatureLayer_eval_apply]

/-- The sinusoidal Fourier feature mapping `fourierFeatureMap κ W₁ b₁` is smooth (`C^∞`). -/
theorem contDiff_fourierFeatureMap (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ)
    (b₁ : Fin n → ℝ) : ContDiff ℝ ⊤ (fourierFeatureMap κ W₁ b₁) := by
  rw [show fourierFeatureMap κ W₁ b₁ =
    NeuralNetwork.multidimAct Real.sin ∘ (fourierFeatureLayer κ W₁ b₁).eval from
    funext (fourierFeatureMap_eq_multidimAct_eval κ W₁ b₁)]
  exact (NeuralNetwork.contDiff_multidimAct Real.contDiff_sin).comp
    (fourierFeatureLayer κ W₁ b₁).contDiff_eval

/-- Depth-`L` RUNN hidden feature vector `z_L(x) ∈ ℝ^n` obtained by passing `fourierFeatureMap`
sequentially through `hiddenLayers` with scalar activation `σ`. -/
def runnHiddenFeature (σ : ℝ → ℝ) (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ) (b₁ : Fin n → ℝ)
    (hiddenLayers : List (NeuralNetwork.AffineLayer n n)) (x : Fin d → ℝ) : Fin n → ℝ :=
  hiddenLayers.foldl (fun z L_l ↦ NeuralNetwork.multidimAct σ (L_l.eval z))
    (fourierFeatureMap κ W₁ b₁ x)

lemma runnHiddenFeature_def (σ : ℝ → ℝ) (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ)
    (b₁ : Fin n → ℝ) (hiddenLayers : List (NeuralNetwork.AffineLayer n n)) (x : Fin d → ℝ) :
    runnHiddenFeature σ κ W₁ b₁ hiddenLayers x =
      hiddenLayers.foldl (fun z L_l ↦ NeuralNetwork.multidimAct σ (L_l.eval z))
        (fourierFeatureMap κ W₁ b₁ x) := rfl

@[simp, grind =]
lemma runnHiddenFeature_nil (σ : ℝ → ℝ) (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ)
    (b₁ : Fin n → ℝ) (x : Fin d → ℝ) :
    runnHiddenFeature σ κ W₁ b₁ [] x = fourierFeatureMap κ W₁ b₁ x := rfl

@[simp, grind =]
lemma runnHiddenFeature_append_singleton (σ : ℝ → ℝ) (κ : Fin n → ℝ)
    (W₁ : Matrix (Fin n) (Fin d) ℝ) (b₁ : Fin n → ℝ)
    (hiddenLayers : List (NeuralNetwork.AffineLayer n n)) (L_last : NeuralNetwork.AffineLayer n n)
    (x : Fin d → ℝ) :
    runnHiddenFeature σ κ W₁ b₁ (hiddenLayers ++ [L_last]) x =
      NeuralNetwork.multidimAct σ (L_last.eval (runnHiddenFeature σ κ W₁ b₁ hiddenLayers x)) := by
  simp [runnHiddenFeature_def]

private lemma contDiff_foldl_hidden {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (Ls : List (NeuralNetwork.AffineLayer n n)) {g : (Fin d → ℝ) → (Fin n → ℝ)}
    (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun x ↦
      Ls.foldl (fun z L_l ↦ NeuralNetwork.multidimAct σ (L_l.eval z)) (g x)) := by
  induction Ls generalizing g with
  | nil => exact hg
  | cons L_l tail ih =>
    exact ih (((NeuralNetwork.contDiff_multidimAct hσ).comp L_l.contDiff_eval).comp hg)

/-- If the hidden activation `σ` is `ContDiff ℝ k`, then `runnHiddenFeature` is `ContDiff ℝ k`. -/
theorem contDiff_runnHiddenFeature {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ) (b₁ : Fin n → ℝ)
    (hiddenLayers : List (NeuralNetwork.AffineLayer n n)) :
    ContDiff ℝ k (runnHiddenFeature σ κ W₁ b₁ hiddenLayers) :=
  contDiff_foldl_hidden hσ hiddenLayers ((contDiff_fourierFeatureMap κ W₁ b₁).of_le le_top)

/-- Output generator vector `φ(x) ∈ ℝ^n` with `φ_j(x) = (z_L(x))_j * ξ(x)`, multiplying each
hidden feature by a boundary cutoff `ξ` to enforce homogeneous Dirichlet boundary conditions. -/
def runnGenerator (σ : ℝ → ℝ) (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ) (b₁ : Fin n → ℝ)
    (hiddenLayers : List (NeuralNetwork.AffineLayer n n)) (ξ : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : Fin n → ℝ :=
  fun j ↦ runnHiddenFeature σ κ W₁ b₁ hiddenLayers x j * ξ x

lemma runnGenerator_def (σ : ℝ → ℝ) (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ)
    (b₁ : Fin n → ℝ) (hiddenLayers : List (NeuralNetwork.AffineLayer n n))
    (ξ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    runnGenerator σ κ W₁ b₁ hiddenLayers ξ x =
      fun j ↦ runnHiddenFeature σ κ W₁ b₁ hiddenLayers x j * ξ x := rfl

@[simp, grind =]
lemma runnGenerator_apply (σ : ℝ → ℝ) (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ)
    (b₁ : Fin n → ℝ) (hiddenLayers : List (NeuralNetwork.AffineLayer n n))
    (ξ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (j : Fin n) :
    runnGenerator σ κ W₁ b₁ hiddenLayers ξ x j =
      runnHiddenFeature σ κ W₁ b₁ hiddenLayers x j * ξ x := rfl

/-- Scalar RUNN realization `v_θ(x) = ∑ j, wOut j * φ_j(x)` combining the output generators
linearly via output weights `wOut ∈ ℝ^n`. -/
def runnEval (σ : ℝ → ℝ) (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ) (b₁ : Fin n → ℝ)
    (hiddenLayers : List (NeuralNetwork.AffineLayer n n)) (ξ : (Fin d → ℝ) → ℝ)
    (wOut : Fin n → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ j : Fin n, wOut j * runnGenerator σ κ W₁ b₁ hiddenLayers ξ x j

lemma runnEval_def (σ : ℝ → ℝ) (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ) (b₁ : Fin n → ℝ)
    (hiddenLayers : List (NeuralNetwork.AffineLayer n n)) (ξ : (Fin d → ℝ) → ℝ)
    (wOut : Fin n → ℝ) (x : Fin d → ℝ) :
    runnEval σ κ W₁ b₁ hiddenLayers ξ wOut x =
      ∑ j : Fin n, wOut j * runnGenerator σ κ W₁ b₁ hiddenLayers ξ x j := rfl

/-- `runnEval` equals the Euclidean dot product `wOut ⬝ᵥ runnGenerator ... ξ x`. -/
theorem runnEval_eq_dotProduct (σ : ℝ → ℝ) (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ)
    (b₁ : Fin n → ℝ) (hiddenLayers : List (NeuralNetwork.AffineLayer n n))
    (ξ : (Fin d → ℝ) → ℝ) (wOut : Fin n → ℝ) (x : Fin d → ℝ) :
    runnEval σ κ W₁ b₁ hiddenLayers ξ wOut x =
      wOut ⬝ᵥ runnGenerator σ κ W₁ b₁ hiddenLayers ξ x := rfl

/-- Zero output weights produce the identically zero function. -/
@[simp, grind =]
theorem runnEval_zero_wOut (σ : ℝ → ℝ) (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ)
    (b₁ : Fin n → ℝ) (hiddenLayers : List (NeuralNetwork.AffineLayer n n))
    (ξ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    runnEval σ κ W₁ b₁ hiddenLayers ξ 0 x = 0 := by simp [runnEval_def]

/-- Additivity of `runnEval` with respect to output weights `wOut`. -/
@[simp, grind =]
theorem runnEval_add_wOut (σ : ℝ → ℝ) (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ)
    (b₁ : Fin n → ℝ) (hiddenLayers : List (NeuralNetwork.AffineLayer n n))
    (ξ : (Fin d → ℝ) → ℝ) (w₁ w₂ : Fin n → ℝ) (x : Fin d → ℝ) :
    runnEval σ κ W₁ b₁ hiddenLayers ξ (w₁ + w₂) x =
      runnEval σ κ W₁ b₁ hiddenLayers ξ w₁ x + runnEval σ κ W₁ b₁ hiddenLayers ξ w₂ x := by
  simp [runnEval_def, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `runnEval` with respect to output weights `wOut`. -/
@[simp, grind =]
theorem runnEval_smul_wOut (σ : ℝ → ℝ) (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ)
    (b₁ : Fin n → ℝ) (hiddenLayers : List (NeuralNetwork.AffineLayer n n))
    (ξ : (Fin d → ℝ) → ℝ) (c : ℝ) (wOut : Fin n → ℝ) (x : Fin d → ℝ) :
    runnEval σ κ W₁ b₁ hiddenLayers ξ (c • wOut) x =
      c * runnEval σ κ W₁ b₁ hiddenLayers ξ wOut x := by
  simp [runnEval_def, mul_assoc, Finset.mul_sum]

/-- Exact homogeneous Dirichlet enforcement on generators: if `ξ x = 0`, every `φ_j(x) = 0`. -/
theorem runnGenerator_eq_zero_of_cutoff_eq_zero (σ : ℝ → ℝ) (κ : Fin n → ℝ)
    (W₁ : Matrix (Fin n) (Fin d) ℝ) (b₁ : Fin n → ℝ)
    (hiddenLayers : List (NeuralNetwork.AffineLayer n n)) {ξ : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} (hξ : ξ x = 0) (j : Fin n) :
    runnGenerator σ κ W₁ b₁ hiddenLayers ξ x j = 0 := by
  rw [runnGenerator_apply, hξ, mul_zero]

/-- Exact homogeneous Dirichlet enforcement on network output: if `ξ x = 0`, `v_θ(x) = 0`. -/
theorem runnEval_eq_zero_of_cutoff_eq_zero (σ : ℝ → ℝ) (κ : Fin n → ℝ)
    (W₁ : Matrix (Fin n) (Fin d) ℝ) (b₁ : Fin n → ℝ)
    (hiddenLayers : List (NeuralNetwork.AffineLayer n n)) {ξ : (Fin d → ℝ) → ℝ}
    (wOut : Fin n → ℝ) {x : Fin d → ℝ} (hξ : ξ x = 0) :
    runnEval σ κ W₁ b₁ hiddenLayers ξ wOut x = 0 := by simp [runnEval_def, hξ]

/-- If both `σ` and `ξ` are `ContDiff ℝ k`, then `runnGenerator` is `ContDiff ℝ k`. -/
theorem contDiff_runnGenerator {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ) (b₁ : Fin n → ℝ)
    (hiddenLayers : List (NeuralNetwork.AffineLayer n n)) {ξ : (Fin d → ℝ) → ℝ}
    (hξ : ContDiff ℝ k ξ) :
    ContDiff ℝ k (runnGenerator σ κ W₁ b₁ hiddenLayers ξ) :=
  contDiff_pi.mpr fun j ↦
    (((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp
      (contDiff_runnHiddenFeature hσ κ W₁ b₁ hiddenLayers)).mul hξ)

/-- If both `σ` and `ξ` are `ContDiff ℝ k`, then `runnEval` is `ContDiff ℝ k`. -/
theorem contDiff_runnEval {k : WithTop ℕ∞} {σ : ℝ → ℝ} (hσ : ContDiff ℝ k σ)
    (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ) (b₁ : Fin n → ℝ)
    (hiddenLayers : List (NeuralNetwork.AffineLayer n n)) {ξ : (Fin d → ℝ) → ℝ}
    (hξ : ContDiff ℝ k ξ) (wOut : Fin n → ℝ) :
    ContDiff ℝ k (runnEval σ κ W₁ b₁ hiddenLayers ξ wOut) :=
  ContDiff.sum fun j _ ↦ contDiff_const.mul
    ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) j).comp
      (contDiff_runnGenerator hσ κ W₁ b₁ hiddenLayers hξ))

/-- Every `Real.tanh`-activated RUNN with a `C^∞` cutoff `ξ` defines a smooth (`C^∞`) function. -/
theorem contDiff_runnEval_tanh (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ)
    (b₁ : Fin n → ℝ) (hiddenLayers : List (NeuralNetwork.AffineLayer n n))
    {ξ : (Fin d → ℝ) → ℝ} (hξ : ContDiff ℝ ⊤ ξ) (wOut : Fin n → ℝ) :
    ContDiff ℝ ⊤ (runnEval Real.tanh κ W₁ b₁ hiddenLayers ξ wOut) :=
  contDiff_runnEval NeuralNetwork.contDiff_tanh κ W₁ b₁ hiddenLayers hξ wOut

/-- Polynomial cutoff `ξ(x) = 1 - x₀²` enforcing homogeneous Dirichlet boundary conditions at
`x₀ = ±1` on `Ω = (-1, 1)`. -/
def intervalDirichletCutoff (x : Fin 1 → ℝ) : ℝ := 1 - (x 0) ^ 2

lemma intervalDirichletCutoff_def (x : Fin 1 → ℝ) :
    intervalDirichletCutoff x = 1 - (x 0) ^ 2 := rfl

/-- `intervalDirichletCutoff` is smooth (`C^∞`) and vanishes at both endpoints `x₀ = ±1`. -/
theorem contDiff_and_endpoints_intervalDirichletCutoff :
    ContDiff ℝ ⊤ intervalDirichletCutoff ∧
      intervalDirichletCutoff (fun _ ↦ -1) = 0 ∧
      intervalDirichletCutoff (fun _ ↦ 1) = 0 := by
  refine ⟨contDiff_const.sub ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).pow 2), ?_, ?_⟩ <;>
    norm_num [intervalDirichletCutoff_def]

/-! #### Cubic ReLU Activation (`ReLU³`) and Sharp $C^2$ Regularity -/

/-- Cubic ReLU activation `reluCube(t) = max(t, 0)³`, providing global `C²(ℝ)` smoothness for
ultra-weak test networks. -/
def reluCube (t : ℝ) : ℝ := (max t 0) ^ 3

lemma reluCube_def (t : ℝ) : reluCube t = (max t 0) ^ 3 := rfl

@[simp, grind =]
lemma reluCube_zero : reluCube 0 = 0 := by norm_num [reluCube_def]

lemma reluCube_of_nonneg {t : ℝ} (ht : 0 ≤ t) : reluCube t = t ^ 3 := by
  rw [reluCube_def, max_eq_left ht]

lemma reluCube_of_nonpos {t : ℝ} (ht : t ≤ 0) : reluCube t = 0 := by
  rw [reluCube_def, max_eq_right ht]; ring

theorem reluCube_nonneg (t : ℝ) : 0 ≤ reluCube t := pow_nonneg (le_max_right t 0) 3

private lemma hasDerivAt_piecewise_zero_left {f g d : ℝ → ℝ}
    (hneg : ∀ y ≤ 0, f y = 0) (hpos : ∀ y ≥ 0, f y = g y)
    (hg : ∀ t, HasDerivAt g (d t) t) (hd0 : d 0 = 0) (t : ℝ) :
    HasDerivAt f (if 0 ≤ t then d t else 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have heq : f =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with y hy using hneg y hy.le
    simpa [not_le.mpr ht] using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq heq
  · have hleft : HasDerivWithinAt f 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr
        (fun y hy ↦ hneg y hy) (hneg 0 le_rfl)
    have hright : HasDerivWithinAt f 0 (Set.Ici 0) 0 :=
      (hd0 ▸ (hg 0).hasDerivWithinAt).congr (fun y hy ↦ hpos y hy) (hpos 0 le_rfl)
    simp only [le_rfl, ↓reduceIte, hd0, ← hasDerivWithinAt_univ]
    rw [← Set.Iic_union_Ici]
    exact hleft.union hright
  · have heq : f =ᶠ[𝓝 t] g := by
      filter_upwards [Ioi_mem_nhds ht] with y hy using hpos y hy.le
    simpa [ht.le] using (hg t).congr_of_eventuallyEq heq

/-- Exact first derivative of `reluCube`: `reluCube'(t) = 3 * max(t, 0)²` for all `t ∈ ℝ`. -/
theorem hasDerivAt_reluCube (t : ℝ) : HasDerivAt reluCube (3 * (max t 0) ^ 2) t := by
  have h := hasDerivAt_piecewise_zero_left (f := reluCube) (g := fun y ↦ y ^ 3)
    (d := fun y ↦ 3 * y ^ 2) (fun _ ↦ reluCube_of_nonpos) (fun _ ↦ reluCube_of_nonneg)
    (fun y ↦ by simpa using hasDerivAt_pow 3 y) (by ring) t
  rcases le_or_gt 0 t with ht | ht
  · simpa [ht, max_eq_left ht] using h
  · simpa [not_le.mpr ht, max_eq_right ht.le] using h

/-- Pointwise formula for `deriv reluCube`. -/
@[simp, grind =]
theorem deriv_reluCube (t : ℝ) : deriv reluCube t = 3 * (max t 0) ^ 2 :=
  (hasDerivAt_reluCube t).deriv

private lemma hasDerivAt_deriv_reluCube (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 3 * (max s 0) ^ 2) (6 * max t 0) t := by
  have h := hasDerivAt_piecewise_zero_left (f := fun s ↦ 3 * (max s 0) ^ 2)
    (g := fun y ↦ 3 * y ^ 2) (d := fun y ↦ 6 * y)
    (fun y hy ↦ by simp [max_eq_right hy]) (fun y hy ↦ by simp [max_eq_left hy])
    (fun y ↦ by convert (hasDerivAt_pow 2 y).const_mul 3 using 1; ring) (by ring) t
  rcases le_or_gt 0 t with ht | ht
  · simpa [ht, max_eq_left ht] using h
  · simpa [not_le.mpr ht, max_eq_right ht.le] using h

/-- Exact second derivative of `reluCube`: `(reluCube)''(t) = 6 * max(t, 0)` for all `t ∈ ℝ`. -/
theorem iteratedDeriv_two_reluCube (t : ℝ) : iteratedDeriv 2 reluCube t = 6 * max t 0 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, funext deriv_reluCube]
  exact (hasDerivAt_deriv_reluCube t).deriv

/-- `reluCube` is twice continuously differentiable (`ContDiff ℝ 2`) on all of `ℝ`. -/
theorem contDiff_two_reluCube : ContDiff ℝ (2 : ℕ) reluCube := by
  rw [contDiff_nat_iff_iteratedDeriv]
  have hd0 : Differentiable ℝ reluCube := fun t ↦ (hasDerivAt_reluCube t).differentiableAt
  have hd1 : Differentiable ℝ (iteratedDeriv 1 reluCube) := by
    rw [iteratedDeriv_one, funext deriv_reluCube]
    exact fun t ↦ (hasDerivAt_deriv_reluCube t).differentiableAt
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · match m with
    | 0 => simpa using hd0.continuous
    | 1 => exact hd1.continuous
    | 2 =>
      rw [funext iteratedDeriv_two_reluCube]
      exact continuous_const.mul (continuous_id.max continuous_const)
  · match m with
    | 0 => simpa using hd0
    | 1 => exact hd1

/-- Every `reluCube`-activated RUNN with a `C²` cutoff `ξ` is globally `C²` (`ContDiff ℝ 2`). -/
theorem contDiff_two_runnEval_reluCube (κ : Fin n → ℝ) (W₁ : Matrix (Fin n) (Fin d) ℝ)
    (b₁ : Fin n → ℝ) (hiddenLayers : List (NeuralNetwork.AffineLayer n n))
    {ξ : (Fin d → ℝ) → ℝ} (hξ : ContDiff ℝ (2 : ℕ) ξ) (wOut : Fin n → ℝ) :
    ContDiff ℝ (2 : ℕ) (runnEval reluCube κ W₁ b₁ hiddenLayers ξ wOut) :=
  contDiff_runnEval contDiff_two_reluCube κ W₁ b₁ hiddenLayers hξ wOut

/-- Sharpness of `C²` regularity for `reluCube`: its second derivative `t ↦ 6 * max(t, 0)` is not
differentiable at `0` (left slope `0`, right slope `6`). -/
theorem not_differentiableAt_iteratedDeriv_two_reluCube_zero :
    ¬ DifferentiableAt ℝ (iteratedDeriv 2 reluCube) 0 := by
  intro hd
  have h := hd.hasDerivAt
  have hleft : HasDerivWithinAt (iteratedDeriv 2 reluCube) 0 (Set.Iic 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr
      (fun y hy ↦ by rw [iteratedDeriv_two_reluCube, max_eq_right hy, mul_zero])
      (by rw [iteratedDeriv_two_reluCube, max_self, mul_zero])
  have hright_raw : HasDerivWithinAt (fun y : ℝ ↦ 6 * y) 6 (Set.Ici 0) 0 := by
    simpa using (hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).const_mul (6 : ℝ)
  have hright : HasDerivWithinAt (iteratedDeriv 2 reluCube) 6 (Set.Ici 0) 0 :=
    hright_raw.congr (fun y hy ↦ by rw [iteratedDeriv_two_reluCube, max_eq_left hy])
      (by rw [iteratedDeriv_two_reluCube, max_self])
  have hd0 : deriv (iteratedDeriv 2 reluCube) 0 = 0 :=
    (uniqueDiffOn_Iic 0 0 (Set.mem_Iic.mpr le_rfl)).eq_deriv (Set.Iic 0) h.hasDerivWithinAt hleft
  have hd6 : deriv (iteratedDeriv 2 reluCube) 0 = 6 :=
    (uniqueDiffOn_Ici 0 0 (Set.mem_Ici.mpr le_rfl)).eq_deriv (Set.Ici 0) h.hasDerivWithinAt hright
  linarith

/-- Sharpness of `contDiff_two_reluCube`: `reluCube` is not `C³` at `0`. -/
theorem not_contDiffAt_three_reluCube_zero : ¬ ContDiffAt ℝ (3 : ℕ) reluCube 0 := by
  intro hc
  apply not_differentiableAt_iteratedDeriv_two_reluCube_zero
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 2) ℝ).symm.differentiableAt.comp 0
    (hc.differentiableAt_iteratedFDeriv (by norm_num))

end Architecture

/-! ### Section 3.2: Spectral Bandwidth Selection via Discrete NCPSD -/

section SpectralNCPSD

variable {M : ℕ}

/-- Plancherel Sobolev frequency weight `(1 + ω²)^s` for regularity index `s ∈ ℤ`. -/
def sobolevFreqWeight (s : ℤ) (ω : ℝ) : ℝ := (1 + ω ^ 2) ^ s

lemma sobolevFreqWeight_def (s : ℤ) (ω : ℝ) : sobolevFreqWeight s ω = (1 + ω ^ 2) ^ s := rfl

/-- `sobolevFreqWeight s ω` is strictly positive for every `s ∈ ℤ` and `ω ∈ ℝ`. -/
theorem sobolevFreqWeight_pos (s : ℤ) (ω : ℝ) : 0 < sobolevFreqWeight s ω :=
  zpow_pos (by positivity) s

theorem sobolevFreqWeight_nonneg (s : ℤ) (ω : ℝ) : 0 ≤ sobolevFreqWeight s ω :=
  (sobolevFreqWeight_pos s ω).le

/-- At regularity index `s = 0`, `sobolevFreqWeight 0 ω = 1`. -/
@[simp, grind =]
theorem sobolevFreqWeight_zero (ω : ℝ) : sobolevFreqWeight 0 ω = 1 := by
  simp [sobolevFreqWeight_def]

@[simp, grind =]
theorem sobolevFreqWeight_neg_freq (s : ℤ) (ω : ℝ) :
    sobolevFreqWeight s (-ω) = sobolevFreqWeight s ω := by
  simp [sobolevFreqWeight_def]

/-- Total discrete `H^s`-weighted spectral energy `∑ m, (1 + ω_m²)^s ‖ĝ_m‖²`. -/
def sobolevSpectralEnergy (s : ℤ) (ω : Fin M → ℝ) (gHat : Fin M → ℂ) : ℝ :=
  ∑ m : Fin M, sobolevFreqWeight s (ω m) * ‖gHat m‖ ^ 2

lemma sobolevSpectralEnergy_def (s : ℤ) (ω : Fin M → ℝ) (gHat : Fin M → ℂ) :
    sobolevSpectralEnergy s ω gHat =
      ∑ m : Fin M, sobolevFreqWeight s (ω m) * ‖gHat m‖ ^ 2 := rfl

/-- Discrete Sobolev spectral energy is always nonnegative. -/
theorem sobolevSpectralEnergy_nonneg (s : ℤ) (ω : Fin M → ℝ) (gHat : Fin M → ℂ) :
    0 ≤ sobolevSpectralEnergy s ω gHat :=
  Finset.sum_nonneg fun m _ ↦ mul_nonneg (sobolevFreqWeight_nonneg s (ω m)) (sq_nonneg _)

@[simp, grind =]
theorem sobolevSpectralEnergy_zero_gHat (s : ℤ) (ω : Fin M → ℝ) :
    sobolevSpectralEnergy s ω 0 = 0 := by simp [sobolevSpectralEnergy_def]

/-- `sobolevSpectralEnergy s ω gHat` vanishes if and only if `gHat = 0`. -/
theorem sobolevSpectralEnergy_eq_zero_iff (s : ℤ) (ω : Fin M → ℝ) (gHat : Fin M → ℂ) :
    sobolevSpectralEnergy s ω gHat = 0 ↔ gHat = 0 := by
  rw [sobolevSpectralEnergy_def,
    Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      mul_nonneg (sobolevFreqWeight_nonneg s (ω m)) (sq_nonneg _)]
  refine ⟨fun h ↦ funext fun m ↦ ?_, fun h m _ ↦ by simp [h]⟩
  rcases mul_eq_zero.mp (h m (Finset.mem_univ m)) with hw | hnorm
  · exact absurd hw (sobolevFreqWeight_pos s (ω m)).ne'
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- `sobolevSpectralEnergy s ω gHat` is strictly positive if and only if `gHat ≠ 0`. -/
theorem sobolevSpectralEnergy_pos_iff (s : ℤ) (ω : Fin M → ℝ) (gHat : Fin M → ℂ) :
    0 < sobolevSpectralEnergy s ω gHat ↔ gHat ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (sobolevSpectralEnergy_nonneg s ω gHat), ne_comm, ne_eq,
    sobolevSpectralEnergy_eq_zero_iff]

/-- Discrete Normalized Cumulative Power Spectral Density (`NCPSD_s(g)(η)`) measuring the fraction
of `H^s`-weighted DFT energy carried by angular frequencies `|ω_m| ≤ η`. -/
def discreteNCPSD (s : ℤ) (ω : Fin M → ℝ) (gHat : Fin M → ℂ) (η : ℝ) : ℝ :=
  (∑ m : Fin M with |ω m| ≤ η, sobolevFreqWeight s (ω m) * ‖gHat m‖ ^ 2) /
    sobolevSpectralEnergy s ω gHat

lemma discreteNCPSD_def (s : ℤ) (ω : Fin M → ℝ) (gHat : Fin M → ℂ) (η : ℝ) :
    discreteNCPSD s ω gHat η =
      (∑ m : Fin M with |ω m| ≤ η, sobolevFreqWeight s (ω m) * ‖gHat m‖ ^ 2) /
        sobolevSpectralEnergy s ω gHat := rfl

/-- `discreteNCPSD` is always nonnegative. -/
theorem discreteNCPSD_nonneg (s : ℤ) (ω : Fin M → ℝ) (gHat : Fin M → ℂ) (η : ℝ) :
    0 ≤ discreteNCPSD s ω gHat η :=
  div_nonneg
    (Finset.sum_nonneg fun m _ ↦ mul_nonneg (sobolevFreqWeight_nonneg s (ω m)) (sq_nonneg _))
    (sobolevSpectralEnergy_nonneg s ω gHat)

/-- For any nonzero spectrum `gHat ≠ 0`, `discreteNCPSD s ω gHat η ≤ 1`. -/
theorem discreteNCPSD_le_one {s : ℤ} {ω : Fin M → ℝ} {gHat : Fin M → ℂ} (hg : gHat ≠ 0) (η : ℝ) :
    discreteNCPSD s ω gHat η ≤ 1 := by
  rw [discreteNCPSD_def, div_le_one ((sobolevSpectralEnergy_pos_iff s ω gHat).mpr hg),
    sobolevSpectralEnergy_def]
  exact Finset.sum_le_univ_sum_of_nonneg fun m ↦
    mul_nonneg (sobolevFreqWeight_nonneg s (ω m)) (sq_nonneg _)

/-- For any nonzero spectrum `gHat ≠ 0`, `discreteNCPSD s ω gHat η ∈ [0, 1]`. -/
theorem discreteNCPSD_mem_Icc {s : ℤ} {ω : Fin M → ℝ} {gHat : Fin M → ℂ} (hg : gHat ≠ 0)
    (η : ℝ) : discreteNCPSD s ω gHat η ∈ Set.Icc 0 1 :=
  ⟨discreteNCPSD_nonneg s ω gHat η, discreteNCPSD_le_one hg η⟩

/-- Monotonicity of `discreteNCPSD` with respect to the frequency threshold `η`. -/
theorem discreteNCPSD_mono (s : ℤ) (ω : Fin M → ℝ) (gHat : Fin M → ℂ) {η₁ η₂ : ℝ}
    (hη : η₁ ≤ η₂) : discreteNCPSD s ω gHat η₁ ≤ discreteNCPSD s ω gHat η₂ := by
  rw [discreteNCPSD_def, discreteNCPSD_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ ↦
    mul_nonneg (sobolevFreqWeight_nonneg s (ω m)) (sq_nonneg _))
    (sobolevSpectralEnergy_nonneg s ω gHat)
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
  exact hm.trans hη

/-- For negative thresholds `η < 0`, `discreteNCPSD` vanishes identically. -/
theorem discreteNCPSD_of_neg (s : ℤ) (ω : Fin M → ℝ) (gHat : Fin M → ℂ) {η : ℝ} (hη : η < 0) :
    discreteNCPSD s ω gHat η = 0 := by
  rw [discreteNCPSD_def]
  have hempty : ({m ∈ Finset.univ | |ω m| ≤ η} : Finset (Fin M)) = ∅ := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro hle; linarith [abs_nonneg (ω m)]
  rw [hempty, Finset.sum_empty, zero_div]

/-- When `gHat ≠ 0` and every frequency satisfies `|ω m| ≤ η`, `discreteNCPSD` equals `1`. -/
theorem discreteNCPSD_eq_one_of_forall_abs_le {s : ℤ} {ω : Fin M → ℝ} {gHat : Fin M → ℂ}
    (hg : gHat ≠ 0) {η : ℝ} (hη : ∀ m : Fin M, |ω m| ≤ η) :
    discreteNCPSD s ω gHat η = 1 := by
  rw [discreteNCPSD_def]
  have hall : ({m ∈ Finset.univ | |ω m| ≤ η} : Finset (Fin M)) = Finset.univ := by
    ext m; simp [hη m]
  rw [hall, ← sobolevSpectralEnergy_def]
  exact div_self ((sobolevSpectralEnergy_pos_iff s ω gHat).mpr hg).ne'

/-- Scale invariance of `discreteNCPSD` under nonzero complex scalar multiplication of `gHat`. -/
theorem discreteNCPSD_smul (s : ℤ) (ω : Fin M → ℝ) (gHat : Fin M → ℂ) {c : ℂ} (hc : c ≠ 0)
    (η : ℝ) : discreteNCPSD s ω (c • gHat) η = discreteNCPSD s ω gHat η := by
  have hc_sq : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
  rw [discreteNCPSD_def, discreteNCPSD_def, sobolevSpectralEnergy_def, sobolevSpectralEnergy_def]
  have hterm : ∀ m : Fin M, sobolevFreqWeight s (ω m) * ‖(c • gHat) m‖ ^ 2 =
      ‖c‖ ^ 2 * (sobolevFreqWeight s (ω m) * ‖gHat m‖ ^ 2) := fun m ↦ by
    simp only [Pi.smul_apply, norm_smul, mul_pow]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc_sq

/-- Symmetric tail-truncation identity: if `ωMin ≤ ωMax`, `discreteNCPSD s ω gHat ωMin = α`, and
`discreteNCPSD s ω gHat ωMax = 1 - α`, then the spectral energy fraction in `(ωMin, ωMax]` equals
`1 - 2 * α`. -/
theorem discreteNCPSD_band_eq_one_sub_two_mul {s : ℤ} {ω : Fin M → ℝ} {gHat : Fin M → ℂ}
    {ωMin ωMax α : ℝ} (hω : ωMin ≤ ωMax)
    (hMin : discreteNCPSD s ω gHat ωMin = α) (hMax : discreteNCPSD s ω gHat ωMax = 1 - α) :
    (∑ m : Fin M with ωMin < |ω m| ∧ |ω m| ≤ ωMax,
      sobolevFreqWeight s (ω m) * ‖gHat m‖ ^ 2) / sobolevSpectralEnergy s ω gHat = 1 - 2 * α := by
  let sMin : Finset (Fin M) := {m ∈ Finset.univ | |ω m| ≤ ωMin}
  let sBand : Finset (Fin M) := {m ∈ Finset.univ | ωMin < |ω m| ∧ |ω m| ≤ ωMax}
  let sMax : Finset (Fin M) := {m ∈ Finset.univ | |ω m| ≤ ωMax}
  have hpart : sMin ∪ sBand = sMax := by
    ext m
    simp only [sMin, sBand, sMax, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim (fun h₁ ↦ h₁.trans hω) And.right, fun h ↦
      (le_or_gt |ω m| ωMin).imp id fun hgt ↦ ⟨hgt, h⟩⟩
  have hdisj : Disjoint sMin sBand := by
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    simp only [sMin, sBand, Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
    linarith [hm₂.1]
  have hsum := Finset.sum_union hdisj (f := fun m ↦ sobolevFreqWeight s (ω m) * ‖gHat m‖ ^ 2)
  rw [hpart] at hsum
  have hsub : (∑ m ∈ sBand, sobolevFreqWeight s (ω m) * ‖gHat m‖ ^ 2) /
      sobolevSpectralEnergy s ω gHat =
      discreteNCPSD s ω gHat ωMax - discreteNCPSD s ω gHat ωMin := by
    rw [discreteNCPSD_def, discreteNCPSD_def, ← sub_div]
    change (∑ m ∈ sBand, _) / _ = (∑ m ∈ sMax, _ - ∑ m ∈ sMin, _) / _
    rw [hsum, add_sub_cancel_left]
  change (∑ m ∈ sBand, _) / _ = 1 - 2 * α
  rw [hsub, hMin, hMax]
  ring

/-! #### Log-Uniform Multiscale Frequency Initialization -/

/-- Log-exp bijection on closed frequency bands: for `0 < ωMin ≤ ωMax`, `exp u ∈ [ωMin, ωMax]`
if and only if `u ∈ [log ωMin, log ωMax]`. -/
theorem exp_mem_Icc_iff_mem_Icc_log {ωMin ωMax : ℝ} (hωMin : 0 < ωMin) (hω : ωMin ≤ ωMax)
    (u : ℝ) :
    Real.exp u ∈ Set.Icc ωMin ωMax ↔ u ∈ Set.Icc (Real.log ωMin) (Real.log ωMax) := by
  have hωMax : 0 < ωMax := lt_of_lt_of_le hωMin hω
  simp only [Set.mem_Icc, Real.le_log_iff_exp_le hωMax, Real.log_le_iff_le_exp hωMin]

/-- Log-exp bijection on open frequency bands: for `0 < ωMin < ωMax`, `exp u ∈ (ωMin, ωMax)`
if and only if `u ∈ (log ωMin, log ωMax)`. -/
theorem exp_mem_Ioo_iff_mem_Ioo_log {ωMin ωMax : ℝ} (hωMin : 0 < ωMin) (hω : ωMin < ωMax)
    (u : ℝ) :
    Real.exp u ∈ Set.Ioo ωMin ωMax ↔ u ∈ Set.Ioo (Real.log ωMin) (Real.log ωMax) := by
  have hωMax : 0 < ωMax := lt_trans hωMin hω
  simp only [Set.mem_Ioo, Real.lt_log_iff_exp_lt hωMax, Real.log_lt_iff_lt_exp hωMin]

/-- If `Y` has uniform distribution on `(log ωMin, log ωMax)` with `0 < ωMin < ωMax`, then `P` is
a probability measure and `κ = exp(Y)` almost surely lies in `(ωMin, ωMax)`. -/
theorem ae_exp_mem_Ioo_of_isUniform_Ioo_log {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {Y : Ω → ℝ} {ωMin ωMax : ℝ}
    (hωMin : 0 < ωMin) (hω : ωMin < ωMax)
    (hY : MeasureTheory.pdf.IsUniform Y (Set.Ioo (Real.log ωMin) (Real.log ωMax)) P) :
    MeasureTheory.IsProbabilityMeasure P ∧ ∀ᵐ x ∂P, Real.exp (Y x) ∈ Set.Ioo ωMin ωMax := by
  set s := Set.Ioo (Real.log ωMin) (Real.log ωMax)
  have hlog : Real.log ωMin < Real.log ωMax := Real.log_lt_log hωMin hω
  have hvol : MeasureTheory.volume s = ENNReal.ofReal (Real.log ωMax - Real.log ωMin) :=
    Real.volume_Ioo
  have hns : MeasureTheory.volume s ≠ 0 :=
    hvol ▸ (ENNReal.ofReal_pos.mpr (sub_pos.mpr hlog)).ne'
  have hnt : MeasureTheory.volume s ≠ ⊤ := hvol ▸ ENNReal.ofReal_ne_top
  refine ⟨hY.isProbabilityMeasure hns hnt, ?_⟩
  have hcompl : P (Y ⁻¹' sᶜ) = 0 := by
    rw [hY.measure_preimage measurableSet_Ioo.compl, Set.inter_compl_self,
      MeasureTheory.measure_empty, ENNReal.zero_div]
  filter_upwards [MeasureTheory.ae_iff.mpr hcompl] with x hx
  exact (exp_mem_Ioo_iff_mem_Ioo_log hωMin hω (Y x)).mpr hx

/-- Exact logarithmic-scale law of a log-uniform frequency `κ = exp(Y)`: for every sub-band
`[a, b] ⊆ [ωMin, ωMax]` with `0 < ωMin < ωMax`, `P {x | exp(Y x) ∈ [a, b]}` is proportional to
`log b - log a`. -/
theorem measure_exp_mem_Icc_of_isUniform_Ioo_log {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {Y : Ω → ℝ} {ωMin ωMax a b : ℝ}
    (hωMin : 0 < ωMin) (hω : ωMin < ωMax) (ha : ωMin ≤ a) (hab : a ≤ b) (hb : b ≤ ωMax)
    (hY : MeasureTheory.pdf.IsUniform Y (Set.Ioo (Real.log ωMin) (Real.log ωMax)) P) :
    P {x | Real.exp (Y x) ∈ Set.Icc a b} =
      ENNReal.ofReal ((Real.log b - Real.log a) / (Real.log ωMax - Real.log ωMin)) := by
  have ha_pos : 0 < a := lt_of_lt_of_le hωMin ha
  have hlog : Real.log ωMin < Real.log ωMax := Real.log_lt_log hωMin hω
  have hlog_a : Real.log ωMin ≤ Real.log a := Real.log_le_log hωMin ha
  have hlog_b : Real.log b ≤ Real.log ωMax := Real.log_le_log (lt_of_lt_of_le ha_pos hab) hb
  have hpre : {x | Real.exp (Y x) ∈ Set.Icc a b} = Y ⁻¹' Set.Icc (Real.log a) (Real.log b) :=
    Set.ext fun x ↦ exp_mem_Icc_iff_mem_Icc_log ha_pos hab (Y x)
  rw [hpre, hY.measure_preimage measurableSet_Icc]
  have hinter_vol :
      MeasureTheory.volume
        (Set.Ioo (Real.log ωMin) (Real.log ωMax) ∩ Set.Icc (Real.log a) (Real.log b)) =
        ENNReal.ofReal (Real.log b - Real.log a) := by
    refine le_antisymm
      ((MeasureTheory.measure_mono Set.inter_subset_right).trans_eq Real.volume_Icc)
      (Real.volume_Ioo.symm.trans_le (MeasureTheory.measure_mono fun u hu ↦
        ⟨⟨lt_of_le_of_lt hlog_a hu.1, lt_of_lt_of_le hu.2 hlog_b⟩,
          Set.Ioo_subset_Icc_self hu⟩))
  rw [hinter_vol, Real.volume_Ioo, ENNReal.ofReal_div_of_pos (sub_pos.mpr hlog)]

end SpectralNCPSD


end Papers.arxiv_2603_12982

end
