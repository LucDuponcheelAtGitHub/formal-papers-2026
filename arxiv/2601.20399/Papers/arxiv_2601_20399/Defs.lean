module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaku Omiya, Pierre-Louis Poirion, Akiko
   Takeda, "Convergence Analysis of Randomized Subspace Normalized SGD under Heavy-Tailed
   Noise", arXiv:2601.20399 (v2), https://arxiv.org/abs/2601.20399. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.MatrixCompletion.Basic
public import PaperLib.Probability.NormSubgaussianVector.Basic
public import PaperLib.Probability.RandomMatrix.HaarOrthogonalMinors
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic

import PaperLib.Analysis.Matrix.EffectiveRank
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Core Definitions, Assumptions, Algorithms, and Probability Space Construction

Shared mathematical definitions, problem assumptions, effective-rank quantities, Algorithm 1
iterations (RS-SGD, RS-NSGD, RS-NGD), Haar projection matrix laws, and joint probability-space
inhabitation for the formalization of `arXiv:2601.20399v2`.

## Main declarations

- **Objective assumptions (`ass:lower`, `ass:Lsmooth`, `onesided-Lplus`,
  `lem:init-grad-bound`)**: `FStar`, `deltaZero`, `HasMatrixSmoothness`,
  `hasMatrixSmoothness_smul_one`, `lem_init_grad_bound`.
- **Stochastic gradient assumptions (`ass:unbiased`, `ass:subgauss`, `ass:BV`, `ass:pBCM`,
  `app:def:norm-subg`)**: `IsUnbiasedGrad`, `IsNormSubgaussian`,
  `isNormSubgaussian_iff_hasNormSubgaussian`, `HasSubgaussianGrad`, `HasBoundedVarianceGrad`,
  `HasBoundedMomentGrad`, and the inclusion chain
  `HasSubgaussianGrad.hasBoundedVarianceGrad`,
  `HasBoundedVarianceGrad.hasBoundedMomentGrad_two`,
  `HasBoundedMomentGrad.mono_exponent`.
- **Effective rank (`def:effective-rank`)**: `effRank`, `ellParam`, bounds `one_le_effRank`,
  `effRank_le_dim`, `one_le_ellParam`, `ellParam_le_div`, `ellParam_eq_div_iff_smul_one`,
  and `coeff_norm_add_coeff_trace_eq_ellParam_mul`.
- **Haar projections and constants**: `haarProjectionMatrix`, `haarSubspaceMeasure`,
  `tauConst`, `muConst`, `alphaConst`, `minibatchSize`.
- **Algorithms (`alg:rs-nsgd`, `app:rngd`)**: `rsIter`, `rsSGDPhi`, `rsNSGDPhi`, `rsNGDIter`,
  prefix dependence `rsIter_prefix_eq`, and measurability `measurable_rsIter`,
  `measurable_rsNGDIter`.
- **Non-vacuity and joint probability space**: `exists_iid_haar_and_samples`,
  `exists_nondegenerate_quadratic_problem`.

## Source correspondence

- `arxiv.tex:304-391` (`ass:lower`, `ass:Lsmooth`, `onesided-Lplus`, `ass:unbiased`,
  `ass:subgauss`, `ass:BV`, `ass:pBCM`)
- `arxiv.tex:397-448` (`alg:rs-nsgd`)
- `arxiv.tex:483-498`, `arxiv.tex:574-586`, `arxiv.tex:617-643`, `arxiv.tex:1052-1059`
  (`eq:def_mu`, `prop:tau`, `def:effective-rank`, `app:def:norm-subg`)
- `arxiv.tex:2682-2709` (`lem:init-grad-bound`)
- `arxiv.tex:3089-3101` (`app:rngd`)

## Implementation notes

- For `ellParam`, when `r = d` (including `d = 1, r = 1`), the source adopts the explicit
  convention `ℓ(S) = 1` (`arxiv.tex:634`), encoded directly by the `if r = d then 1 else ...`
  branch in `ellParam`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2601_20399

/-! ### 1. Lower Boundedness and Smoothness (`ass:lower`, `ass:Lsmooth`) -/

section ObjectiveAssumptions

/-- Infimum `F_* = inf_x F(x)` of an objective function `F : E → ℝ`. -/
def FStar {E : Type*} (F : E → ℝ) : ℝ := iInf F

theorem FStar_def {E : Type*} (F : E → ℝ) : FStar F = iInf F := by rfl

/-- When `F` is bounded below, `FStar F ≤ F x` for every `x`. -/
theorem FStar_le {E : Type*} {F : E → ℝ} (hF : BddBelow (Set.range F)) (x : E) :
    FStar F ≤ F x := by
  rw [FStar_def]
  exact ciInf_le hF x

/-- Initial optimality gap `Δ₀ = F(x₀) - F_*`. -/
def deltaZero {E : Type*} (F : E → ℝ) (x0 : E) : ℝ := F x0 - FStar F

theorem deltaZero_def {E : Type*} (F : E → ℝ) (x0 : E) :
    deltaZero F x0 = F x0 - FStar F := by rfl

/-- Nonnegativity of `deltaZero F x0` when `F` is bounded below. -/
theorem deltaZero_nonneg {E : Type*} {F : E → ℝ}
    (hF : BddBelow (Set.range F)) (x0 : E) : 0 ≤ deltaZero F x0 := by
  rw [deltaZero_def]
  exact sub_nonneg.mpr (FStar_le hF x0)

/-- Descent telescope bound `F x0 - F x ≤ deltaZero F x0` when `F` is bounded below. -/
theorem sub_le_deltaZero {E : Type*} {F : E → ℝ}
    (hF : BddBelow (Set.range F)) (x0 x : E) : F x0 - F x ≤ deltaZero F x0 := by
  rw [deltaZero_def]
  exact sub_le_sub_left (FStar_le hF x) (F x0)

/-- Matrix-valued one-sided quadratic smoothness (`\eqref{onesided-Lplus}` in `ass:Lsmooth`):
`Lmat` is a nonzero symmetric positive-semidefinite matrix satisfying
`F y - F x - ⟪gradF x, y - x⟫_ℝ ≤ (1 / 2) * ⟪y - x, Lmat (y - x)⟫_ℝ` for all `x, y`. -/
def HasMatrixSmoothness {d : ℕ} (Lmat : Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  Lmat.PosSemidef ∧ Lmat ≠ 0 ∧
    ∀ x y : EuclideanSpace ℝ (Fin d),
      F y - F x - ⟪gradF x, y - x⟫_ℝ ≤ (1 / 2 : ℝ) * ⟪y - x, Lmat.toEuclideanLin (y - x)⟫_ℝ

theorem hasMatrixSmoothness_def {d : ℕ} (Lmat : Matrix (Fin d) (Fin d) ℝ)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    HasMatrixSmoothness Lmat F gradF =
      (Lmat.PosSemidef ∧ Lmat ≠ 0 ∧
        ∀ x y : EuclideanSpace ℝ (Fin d),
          F y - F x - ⟪gradF x, y - x⟫_ℝ ≤
            (1 / 2 : ℝ) * ⟪y - x, Lmat.toEuclideanLin (y - x)⟫_ℝ) := by
  rfl

@[simp, grind =]
theorem hasMatrixSmoothness_iff {d : ℕ} {Lmat : Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    HasMatrixSmoothness Lmat F gradF ↔
      Lmat.PosSemidef ∧ Lmat ≠ 0 ∧
        ∀ x y : EuclideanSpace ℝ (Fin d),
          F y - F x - ⟪gradF x, y - x⟫_ℝ ≤
            (1 / 2 : ℝ) * ⟪y - x, Lmat.toEuclideanLin (y - x)⟫_ℝ := by
  rw [hasMatrixSmoothness_def]

namespace HasMatrixSmoothness

variable {d : ℕ} {Lmat : Matrix (Fin d) (Fin d) ℝ}
  {F : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- The smoothness matrix `Lmat` is positive semidefinite. -/
theorem posSemidef (h : HasMatrixSmoothness Lmat F gradF) : Lmat.PosSemidef :=
  (hasMatrixSmoothness_iff.mp h).1

/-- The smoothness matrix `Lmat` is symmetric. -/
theorem isSymm (h : HasMatrixSmoothness Lmat F gradF) : Lmat.IsSymm :=
  h.posSemidef.1

/-- The smoothness matrix `Lmat` is nonzero. -/
theorem ne_zero (h : HasMatrixSmoothness Lmat F gradF) : Lmat ≠ 0 :=
  (hasMatrixSmoothness_iff.mp h).2.1

/-- The quadratic upper bound induced by `Lmat`. -/
theorem apply_sub_le (h : HasMatrixSmoothness Lmat F gradF)
    (x y : EuclideanSpace ℝ (Fin d)) :
    F y - F x - ⟪gradF x, y - x⟫_ℝ ≤ (1 / 2 : ℝ) * ⟪y - x, Lmat.toEuclideanLin (y - x)⟫_ℝ :=
  (hasMatrixSmoothness_iff.mp h).2.2 x y

end HasMatrixSmoothness

/-- Standard `L`-smoothness (`TauCeti.HasLipschitzGrad L F gradF` with `0 < L`) implies matrix
smoothness with `Lmat = L • 1` whenever `1 ≤ d` (`arxiv.tex:321-331`). -/
theorem hasMatrixSmoothness_smul_one {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : TauCeti.HasLipschitzGrad L F gradF) :
    HasMatrixSmoothness (L • (1 : Matrix (Fin d) (Fin d) ℝ)) F gradF := by
  have hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  rw [hasMatrixSmoothness_iff]
  refine ⟨Matrix.PosSemidef.one.smul hL.le, ?_, fun x y ↦ ?_⟩
  · intro hzero
    have h00 := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M ⟨0, hd⟩ ⟨0, hd⟩) hzero
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply]
      at h00
    exact hL.ne' h00
  · have hquad := h.apply_le_add_inner_add_div_norm_sq x y
    have hlin : (L • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (y - x) = L • (y - x) := by
      simp only [map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.smul_apply,
        LinearMap.id_apply]
    rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq]
    linarith

/-- **Lemma `lem:init-grad-bound`** (`arxiv.tex:2682-2709`): if `F` is bounded below and
`L`-smooth with `0 < L`, then `‖gradF x0‖ ≤ √(2 * deltaZero F x0 * L)`. -/
theorem lem_init_grad_bound {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hF : BddBelow (Set.range F)) (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (x0 : EuclideanSpace ℝ (Fin d)) :
    ‖gradF x0‖ ≤ Real.sqrt (2 * deltaZero F x0 * L) := by
  have hstep := hsmooth.apply_le_add_inner_add_div_norm_sq x0 (x0 - L⁻¹ • gradF x0)
  have hdiff : x0 - L⁻¹ • gradF x0 - x0 = -(L⁻¹ • gradF x0) := sub_sub_cancel_left x0 _
  rw [hdiff, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)] at hstep
  have h1 : F x0 - F (x0 - L⁻¹ • gradF x0) ≤ deltaZero F x0 :=
    sub_le_deltaZero hF x0 (x0 - L⁻¹ • gradF x0)
  have hsq : ‖gradF x0‖ ^ 2 ≤ 2 * deltaZero F x0 * L := by
    have h2 : L⁻¹ * ‖gradF x0‖ ^ 2 - L * (L⁻¹ * ‖gradF x0‖) ^ 2 / 2 ≤ deltaZero F x0 := by
      linarith
    have hcalc : L⁻¹ * ‖gradF x0‖ ^ 2 - L * (L⁻¹ * ‖gradF x0‖) ^ 2 / 2 =
        ‖gradF x0‖ ^ 2 / (2 * L) := by
      field_simp [hL.ne']
      ring
    rw [hcalc, div_le_iff₀ (by positivity)] at h2
    linarith
  exact Real.le_sqrt_of_sq_le hsq

end ObjectiveAssumptions

/-! ### 2. Stochastic Gradient Unbiasedness and Noise Assumptions (`ass:unbiased`–`ass:pBCM`) -/

section NoiseAssumptions

/-- Unbiased stochastic gradient (`ass:unbiased`): for every `x : E`, `ξ ↦ gradf x ξ` is
`D`-integrable with integral equal to `gradF x`. -/
def IsUnbiasedGrad {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace Ξ]
    (gradf : E → Ξ → E) (gradF : E → E) (D : Measure Ξ) : Prop :=
  ∀ x : E, Integrable (gradf x) D ∧ ∫ ξ, gradf x ξ ∂D = gradF x

theorem isUnbiasedGrad_def {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ξ] (gradf : E → Ξ → E) (gradF : E → E) (D : Measure Ξ) :
    IsUnbiasedGrad gradf gradF D =
      (∀ x : E, Integrable (gradf x) D ∧ ∫ ξ, gradf x ξ ∂D = gradF x) := by
  rfl

@[simp, grind =]
theorem isUnbiasedGrad_iff {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ξ] {gradf : E → Ξ → E} {gradF : E → E} {D : Measure Ξ} :
    IsUnbiasedGrad gradf gradF D ↔
      ∀ x : E, Integrable (gradf x) D ∧ ∫ ξ, gradf x ξ ∂D = gradF x := by
  rw [isUnbiasedGrad_def]

/-- Integrability of the stochastic gradient at `x` under `IsUnbiasedGrad`. -/
theorem IsUnbiasedGrad.integrable {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ξ] {gradf : E → Ξ → E} {gradF : E → E} {D : Measure Ξ}
    (h : IsUnbiasedGrad gradf gradF D) (x : E) : Integrable (gradf x) D :=
  ((isUnbiasedGrad_iff.mp h) x).1

/-- Expectation identity `∫ ξ, gradf x ξ ∂D = gradF x` under `IsUnbiasedGrad`. -/
theorem IsUnbiasedGrad.integral_eq {E Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ξ] {gradf : E → Ξ → E} {gradF : E → E} {D : Measure Ξ}
    (h : IsUnbiasedGrad gradf gradF D) (x : E) : ∫ ξ, gradf x ξ ∂D = gradF x :=
  ((isUnbiasedGrad_iff.mp h) x).2

/-- Norm-sub-Gaussian condition (`app:def:norm-subg`): `0 < σ` and for all `|lam| ≤ 1 / σ`,
`ω ↦ exp (lam ^ 2 * ‖X ω‖ ^ 2)` is `P`-integrable with integral at most `exp (lam ^ 2 * σ ^ 2)`. -/
def IsNormSubgaussian {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (X : Ω → E) (σ : ℝ) (P : Measure Ω := by volume_tac) : Prop :=
  0 < σ ∧ ∀ lam : ℝ, |lam| ≤ 1 / σ →
    Integrable (fun ω ↦ Real.exp (lam ^ 2 * ‖X ω‖ ^ 2)) P ∧
      ∫ ω, Real.exp (lam ^ 2 * ‖X ω‖ ^ 2) ∂P ≤ Real.exp (lam ^ 2 * σ ^ 2)

theorem isNormSubgaussian_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (X : Ω → E) (σ : ℝ) (P : Measure Ω) :
    IsNormSubgaussian X σ P =
      (0 < σ ∧ ∀ lam : ℝ, |lam| ≤ 1 / σ →
        Integrable (fun ω ↦ Real.exp (lam ^ 2 * ‖X ω‖ ^ 2)) P ∧
          ∫ ω, Real.exp (lam ^ 2 * ‖X ω‖ ^ 2) ∂P ≤ Real.exp (lam ^ 2 * σ ^ 2)) := by
  rfl

@[simp, grind =]
theorem isNormSubgaussian_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {X : Ω → E} {σ : ℝ} {P : Measure Ω} :
    IsNormSubgaussian X σ P ↔
      0 < σ ∧ ∀ lam : ℝ, |lam| ≤ 1 / σ →
        Integrable (fun ω ↦ Real.exp (lam ^ 2 * ‖X ω‖ ^ 2)) P ∧
          ∫ ω, Real.exp (lam ^ 2 * ‖X ω‖ ^ 2) ∂P ≤ Real.exp (lam ^ 2 * σ ^ 2) := by
  rw [isNormSubgaussian_def]

namespace IsNormSubgaussian

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {X : Ω → E} {σ : ℝ} {P : Measure Ω}

/-- Strict positivity of the norm-sub-Gaussian parameter `σ`. -/
theorem pos (h : IsNormSubgaussian X σ P) : 0 < σ :=
  (isNormSubgaussian_iff.mp h).1

/-- `P`-integrability of `ω ↦ exp (lam ^ 2 * ‖X ω‖ ^ 2)` for `|lam| ≤ 1 / σ`. -/
theorem integrable_exp (h : IsNormSubgaussian X σ P) {lam : ℝ} (hlam : |lam| ≤ 1 / σ) :
    Integrable (fun ω ↦ Real.exp (lam ^ 2 * ‖X ω‖ ^ 2)) P :=
  ((isNormSubgaussian_iff.mp h).2 lam hlam).1

/-- Integral bound `∫ exp (lam ^ 2 * ‖X‖ ^ 2) ≤ exp (lam ^ 2 * σ ^ 2)` for `|lam| ≤ 1 / σ`. -/
theorem integral_exp_le (h : IsNormSubgaussian X σ P) {lam : ℝ} (hlam : |lam| ≤ 1 / σ) :
    ∫ ω, Real.exp (lam ^ 2 * ‖X ω‖ ^ 2) ∂P ≤ Real.exp (lam ^ 2 * σ ^ 2) :=
  ((isNormSubgaussian_iff.mp h).2 lam hlam).2

/-- Conversion to PaperLib's canonical `ProbabilityTheory.HasNormSubgaussian`. -/
theorem to_hasNormSubgaussian (h : IsNormSubgaussian X σ P) :
    ProbabilityTheory.HasNormSubgaussian X σ P := by
  have hlam : |(1 / σ : ℝ)| ≤ 1 / σ := by rw [abs_of_pos (one_div_pos.mpr h.pos)]
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 h.pos.ne'
  have hint : Integrable (fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)) P := by
    have heq : (fun ω ↦ Real.exp ((1 / σ) ^ 2 * ‖X ω‖ ^ 2)) =
        fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2) := by
      ext ω
      congr 1
      rw [one_div, inv_pow, inv_mul_eq_div]
    rw [← heq]
    exact h.integrable_exp hlam
  have hle : ∫ ω, Real.exp (‖X ω‖ ^ 2 / σ ^ 2) ∂P ≤ Real.exp 1 := by
    have heq1 : (fun ω ↦ Real.exp ((1 / σ) ^ 2 * ‖X ω‖ ^ 2)) =
        fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2) := by
      ext ω
      congr 1
      rw [one_div, inv_pow, inv_mul_eq_div]
    have heq2 : (1 / σ) ^ 2 * σ ^ 2 = 1 := by
      rw [one_div, inv_pow, inv_mul_cancel₀ hσ2]
    have h0 := h.integral_exp_le hlam
    rwa [heq1, heq2] at h0
  exact ⟨h.pos, hint, hle⟩

/-- Conversion from `ProbabilityTheory.HasNormSubgaussian` on a probability space using
weighted AM–GM `(f / M)^t * 1^(1 - t) ≤ t * (f / M) + (1 - t) * 1` for `t = lam ^ 2 * σ ^ 2`. -/
theorem of_hasNormSubgaussian [IsProbabilityMeasure P]
    (h : ProbabilityTheory.HasNormSubgaussian X σ P) :
    IsNormSubgaussian X σ P := by
  rw [isNormSubgaussian_iff]
  refine ⟨h.pos, fun lam hlam ↦ ?_⟩
  have hσ_ne : σ ≠ 0 := h.pos.ne'
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos h.pos
  have ht0 : 0 ≤ lam ^ 2 * σ ^ 2 := mul_nonneg (sq_nonneg _) hσ2.le
  have ht1 : lam ^ 2 * σ ^ 2 ≤ 1 := by
    have hlam2 : lam ^ 2 ≤ (1 / σ) ^ 2 := by
      rw [← sq_abs lam]
      exact pow_le_pow_left₀ (abs_nonneg _) hlam 2
    calc lam ^ 2 * σ ^ 2 ≤ (1 / σ) ^ 2 * σ ^ 2 := mul_le_mul_of_nonneg_right hlam2 hσ2.le
      _ = 1 := by rw [one_div, inv_pow, inv_mul_cancel₀ hσ2.ne']
  set t : ℝ := lam ^ 2 * σ ^ 2
  let f : Ω → ℝ := fun ω ↦ Real.exp (‖X ω‖ ^ 2 / σ ^ 2)
  have hf_ge : ∀ ω, 1 ≤ f ω := fun ω ↦ Real.one_le_exp (div_nonneg (sq_nonneg _) hσ2.le)
  have hft_eq (ω : Ω) : Real.exp (lam ^ 2 * ‖X ω‖ ^ 2) = f ω ^ t := by
    dsimp only [f, t]
    rw [← Real.exp_mul]
    congr 1
    field_simp [hσ_ne]
  have hft_le (ω : Ω) : Real.exp (lam ^ 2 * ‖X ω‖ ^ 2) ≤ f ω := by
    rw [hft_eq ω]
    exact Real.rpow_le_self_of_one_le (hf_ge ω) ht1
  have hmeas_norm : AEMeasurable (fun ω ↦ ‖X ω‖) P := by
    have hfun : (fun ω ↦ ‖X ω‖) = fun ω ↦ Real.sqrt (σ ^ 2 * Real.log (f ω)) := by
      ext ω
      simp only [f, Real.log_exp, mul_div_cancel₀ _ hσ2.ne', Real.sqrt_sq (norm_nonneg _)]
    rw [hfun]
    exact ((h.integrable_exp.aemeasurable.log).const_mul (σ ^ 2)).sqrt
  have hmeas_ft : AEStronglyMeasurable (fun ω ↦ Real.exp (lam ^ 2 * ‖X ω‖ ^ 2)) P :=
    (((hmeas_norm.pow_const 2).const_mul (lam ^ 2)).exp).aestronglyMeasurable
  have hint_ft : Integrable (fun ω ↦ Real.exp (lam ^ 2 * ‖X ω‖ ^ 2)) P := by
    refine h.integrable_exp.mono' hmeas_ft (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hft_le ω
  refine ⟨hint_ft, ?_⟩
  set M : ℝ := ∫ ω, f ω ∂P
  have hM_ge : 1 ≤ M := by
    calc (1 : ℝ) = ∫ _ : Ω, (1 : ℝ) ∂P := by simp
      _ ≤ M := integral_mono (integrable_const 1) h.integrable_exp hf_ge
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
  have hM_le : M ≤ Real.exp 1 := h.integral_exp_le
  have hpt : ∀ ω, (f ω / M) ^ t ≤ 1 + t * (f ω / M - 1) := fun ω ↦ by
    have hgm := Real.geom_mean_le_arith_mean2_weighted ht0 (sub_nonneg.mpr ht1)
      (div_nonneg (Real.exp_pos (‖X ω‖ ^ 2 / σ ^ 2)).le hM_pos.le) zero_le_one (add_sub_cancel t 1)
    rw [Real.one_rpow, mul_one] at hgm
    linarith
  have h_int_div : ∫ ω, (f ω / M) ^ t ∂P ≤ 1 := by
    have hint_lhs : Integrable (fun ω ↦ (f ω / M) ^ t) P := by
      have heq : (fun ω ↦ (f ω / M) ^ t) =
          fun ω ↦ M ^ (-t) * Real.exp (lam ^ 2 * ‖X ω‖ ^ 2) := by
        ext ω
        rw [hft_eq ω, Real.div_rpow (Real.exp_pos (‖X ω‖ ^ 2 / σ ^ 2)).le hM_pos.le,
          div_eq_mul_inv, ← Real.rpow_neg hM_pos.le, mul_comm]
      rw [heq]
      exact hint_ft.const_mul _
    have hint_div_f : Integrable (fun ω ↦ f ω / M) P := by
      simpa only [f, div_eq_inv_mul, mul_comm] using h.integrable_exp.const_mul M⁻¹
    have hint_rhs : Integrable (fun ω ↦ 1 + t * (f ω / M - 1)) P :=
      (integrable_const 1).add ((hint_div_f.sub (integrable_const 1)).const_mul t)
    have h_int_div_eq : ∫ ω, f ω / M ∂P = 1 := by
      simp_rw [div_eq_inv_mul, integral_const_mul]
      exact inv_mul_cancel₀ hM_pos.ne'
    have hint_eq : (∫ ω, (1 + t * (f ω / M - 1)) ∂P) = 1 + t * (∫ ω, f ω / M ∂P - 1) := by
      have h1 := integral_add (integrable_const (1 : ℝ))
        ((hint_div_f.sub (integrable_const (1 : ℝ))).const_mul t)
      have h2 := integral_sub hint_div_f (integrable_const (1 : ℝ))
      simp only [Pi.sub_apply, integral_const, probReal_univ, smul_eq_mul, mul_one,
        integral_const_mul] at h1 h2
      rw [h1, h2]
    calc ∫ ω, (f ω / M) ^ t ∂P
        ≤ ∫ ω, (1 + t * (f ω / M - 1)) ∂P := integral_mono hint_lhs hint_rhs hpt
      _ = 1 + t * (∫ ω, f ω / M ∂P - 1) := hint_eq
      _ = 1 := by rw [h_int_div_eq, sub_self, mul_zero, add_zero]
  have heq_mul : (fun ω ↦ Real.exp (lam ^ 2 * ‖X ω‖ ^ 2)) =
      fun ω ↦ M ^ t * (f ω / M) ^ t := by
    ext ω
    rw [hft_eq ω, Real.div_rpow (Real.exp_pos _).le hM_pos.le,
      mul_div_cancel₀ _ (Real.rpow_pos_of_pos hM_pos t).ne']
  calc ∫ ω, Real.exp (lam ^ 2 * ‖X ω‖ ^ 2) ∂P
      = M ^ t * ∫ ω, (f ω / M) ^ t ∂P := by rw [heq_mul, integral_const_mul]
    _ ≤ M ^ t * 1 := mul_le_mul_of_nonneg_left h_int_div (Real.rpow_nonneg hM_pos.le t)
    _ = M ^ t := mul_one _
    _ ≤ (Real.exp 1) ^ t := Real.rpow_le_rpow hM_pos.le hM_le ht0
    _ = Real.exp t := by rw [← Real.exp_mul, one_mul]

end IsNormSubgaussian

/-- On a probability space, `IsNormSubgaussian` coincides with
`ProbabilityTheory.HasNormSubgaussian`. -/
theorem isNormSubgaussian_iff_hasNormSubgaussian {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {X : Ω → E} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P] :
    IsNormSubgaussian X σ P ↔ ProbabilityTheory.HasNormSubgaussian X σ P :=
  ⟨IsNormSubgaussian.to_hasNormSubgaussian, IsNormSubgaussian.of_hasNormSubgaussian⟩

/-- Sub-Gaussian stochastic gradient noise (`ass:subgauss`): for all `x`, the gradient noise
`ξ ↦ gradf x ξ - gradF x` is `σ`-norm-sub-Gaussian under `D`. -/
def HasSubgaussianGrad {E Ξ : Type*} [NormedAddCommGroup E] [MeasurableSpace Ξ]
    (gradf : E → Ξ → E) (gradF : E → E) (σ : ℝ) (D : Measure Ξ) : Prop :=
  ∀ x : E, IsNormSubgaussian (fun ξ ↦ gradf x ξ - gradF x) σ D

theorem hasSubgaussianGrad_def {E Ξ : Type*} [NormedAddCommGroup E] [MeasurableSpace Ξ]
    (gradf : E → Ξ → E) (gradF : E → E) (σ : ℝ) (D : Measure Ξ) :
    HasSubgaussianGrad gradf gradF σ D =
      (∀ x : E, IsNormSubgaussian (fun ξ ↦ gradf x ξ - gradF x) σ D) := by
  rfl

@[simp, grind =]
theorem hasSubgaussianGrad_iff {E Ξ : Type*} [NormedAddCommGroup E] [MeasurableSpace Ξ]
    {gradf : E → Ξ → E} {gradF : E → E} {σ : ℝ} {D : Measure Ξ} :
    HasSubgaussianGrad gradf gradF σ D ↔
      ∀ x : E, IsNormSubgaussian (fun ξ ↦ gradf x ξ - gradF x) σ D := by
  rw [hasSubgaussianGrad_def]

/-- Strict positivity of `σ` under `HasSubgaussianGrad` on nonempty `E`. -/
theorem HasSubgaussianGrad.pos {E Ξ : Type*} [Nonempty E] [NormedAddCommGroup E] [MeasurableSpace Ξ]
    {gradf : E → Ξ → E} {gradF : E → E} {σ : ℝ} {D : Measure Ξ}
    (h : HasSubgaussianGrad gradf gradF σ D) : 0 < σ := by
  obtain ⟨x0⟩ := ‹Nonempty E›
  exact (hasSubgaussianGrad_iff.mp h x0).pos

/-- Bounded-variance stochastic gradient noise (`ass:BV`). -/
def HasBoundedVarianceGrad {E Ξ : Type*} [NormedAddCommGroup E] [MeasurableSpace Ξ]
    (gradf : E → Ξ → E) (gradF : E → E) (σ : ℝ) (D : Measure Ξ) : Prop :=
  0 ≤ σ ∧ ∀ x : E,
    Integrable (fun ξ ↦ ‖gradf x ξ - gradF x‖ ^ 2) D ∧
      ∫ ξ, ‖gradf x ξ - gradF x‖ ^ 2 ∂D ≤ σ ^ 2

theorem hasBoundedVarianceGrad_def {E Ξ : Type*} [NormedAddCommGroup E] [MeasurableSpace Ξ]
    (gradf : E → Ξ → E) (gradF : E → E) (σ : ℝ) (D : Measure Ξ) :
    HasBoundedVarianceGrad gradf gradF σ D =
      (0 ≤ σ ∧ ∀ x : E,
        Integrable (fun ξ ↦ ‖gradf x ξ - gradF x‖ ^ 2) D ∧
          ∫ ξ, ‖gradf x ξ - gradF x‖ ^ 2 ∂D ≤ σ ^ 2) := by
  rfl

@[simp, grind =]
theorem hasBoundedVarianceGrad_iff {E Ξ : Type*} [NormedAddCommGroup E] [MeasurableSpace Ξ]
    {gradf : E → Ξ → E} {gradF : E → E} {σ : ℝ} {D : Measure Ξ} :
    HasBoundedVarianceGrad gradf gradF σ D ↔
      0 ≤ σ ∧ ∀ x : E,
        Integrable (fun ξ ↦ ‖gradf x ξ - gradF x‖ ^ 2) D ∧
          ∫ ξ, ‖gradf x ξ - gradF x‖ ^ 2 ∂D ≤ σ ^ 2 := by
  rw [hasBoundedVarianceGrad_def]

/-- Bounded `p`-th central moment (`ass:pBCM`): `p ∈ (1, 2]`, `0 ≤ σ`, and
`∫ ‖gradf x ξ - gradF x‖ ^ p ≤ σ ^ p` for all `x`. -/
def HasBoundedMomentGrad {E Ξ : Type*} [NormedAddCommGroup E] [MeasurableSpace Ξ]
    (gradf : E → Ξ → E) (gradF : E → E) (p σ : ℝ) (D : Measure Ξ) : Prop :=
  1 < p ∧ p ≤ 2 ∧ 0 ≤ σ ∧ ∀ x : E,
    Integrable (fun ξ ↦ ‖gradf x ξ - gradF x‖ ^ p) D ∧
      ∫ ξ, ‖gradf x ξ - gradF x‖ ^ p ∂D ≤ σ ^ p

theorem hasBoundedMomentGrad_def {E Ξ : Type*} [NormedAddCommGroup E] [MeasurableSpace Ξ]
    (gradf : E → Ξ → E) (gradF : E → E) (p σ : ℝ) (D : Measure Ξ) :
    HasBoundedMomentGrad gradf gradF p σ D =
      (1 < p ∧ p ≤ 2 ∧ 0 ≤ σ ∧ ∀ x : E,
        Integrable (fun ξ ↦ ‖gradf x ξ - gradF x‖ ^ p) D ∧
          ∫ ξ, ‖gradf x ξ - gradF x‖ ^ p ∂D ≤ σ ^ p) := by
  rfl

@[simp, grind =]
theorem hasBoundedMomentGrad_iff {E Ξ : Type*} [NormedAddCommGroup E] [MeasurableSpace Ξ]
    {gradf : E → Ξ → E} {gradF : E → E} {p σ : ℝ} {D : Measure Ξ} :
    HasBoundedMomentGrad gradf gradF p σ D ↔
      1 < p ∧ p ≤ 2 ∧ 0 ≤ σ ∧ ∀ x : E,
        Integrable (fun ξ ↦ ‖gradf x ξ - gradF x‖ ^ p) D ∧
          ∫ ξ, ‖gradf x ξ - gradF x‖ ^ p ∂D ≤ σ ^ p := by
  rw [hasBoundedMomentGrad_def]

/-- Inclusion `ass:subgauss ⊂ ass:BV` via Jensen's inequality on `exp` (`arxiv.tex:381`). -/
theorem HasSubgaussianGrad.hasBoundedVarianceGrad {E Ξ : Type*} [Nonempty E]
    [NormedAddCommGroup E] [MeasurableSpace Ξ] {gradf : E → Ξ → E} {gradF : E → E}
    {σ : ℝ} {D : Measure Ξ} [IsProbabilityMeasure D]
    (h : HasSubgaussianGrad gradf gradF σ D) :
    HasBoundedVarianceGrad gradf gradF σ D := by
  have hσ : 0 < σ := h.pos
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  rw [hasBoundedVarianceGrad_iff]
  refine ⟨hσ.le, fun x ↦ ?_⟩
  have hnsg : ProbabilityTheory.HasNormSubgaussian (fun ξ ↦ gradf x ξ - gradF x) σ D :=
    (hasSubgaussianGrad_iff.mp h x).to_hasNormSubgaussian
  have hint_sq : Integrable (fun ξ ↦ ‖gradf x ξ - gradF x‖ ^ 2) D := hnsg.integrable_norm_sq
  have hint_u : Integrable (fun ξ ↦ ‖gradf x ξ - gradF x‖ ^ 2 / σ ^ 2) D :=
    hint_sq.div_const (σ ^ 2)
  have hjensen := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all D fun _ ↦ Set.mem_univ _) hint_u hnsg.integrable_exp
  have hexp_le : Real.exp (∫ ξ, ‖gradf x ξ - gradF x‖ ^ 2 / σ ^ 2 ∂D) ≤ Real.exp 1 :=
    hjensen.trans hnsg.integral_exp_le
  have hle_one : (∫ ξ, ‖gradf x ξ - gradF x‖ ^ 2 ∂D) / σ ^ 2 ≤ 1 := by
    rw [← integral_div]
    exact Real.exp_le_exp.mp hexp_le
  exact ⟨hint_sq, (div_le_one hσ2).mp hle_one⟩

/-- Inclusion `ass:BV ⊂ ass:pBCM` with `p = 2` (`arxiv.tex:382`). -/
theorem HasBoundedVarianceGrad.hasBoundedMomentGrad_two {E Ξ : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ξ] {gradf : E → Ξ → E} {gradF : E → E} {σ : ℝ} {D : Measure Ξ}
    (h : HasBoundedVarianceGrad gradf gradF σ D) :
    HasBoundedMomentGrad gradf gradF 2 σ D := by
  rw [hasBoundedVarianceGrad_iff] at h
  rw [hasBoundedMomentGrad_iff]
  refine ⟨one_lt_two, le_rfl, h.1, fun x ↦ ?_⟩
  simpa only [Real.rpow_two] using h.2 x

/-- Monotonicity of `ass:pBCM` (`q ≤ p` via Jensen's inequality, `arxiv.tex:382`). -/
theorem HasBoundedMomentGrad.mono_exponent {E Ξ : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ξ] {gradf : E → Ξ → E} {gradF : E → E} {p q σ : ℝ}
    {D : Measure Ξ} [IsProbabilityMeasure D]
    (h : HasBoundedMomentGrad gradf gradF p σ D) (hq1 : 1 < q) (hqp : q ≤ p) :
    HasBoundedMomentGrad gradf gradF q σ D := by
  rw [hasBoundedMomentGrad_iff] at h ⊢
  have hp1 : 1 < p := h.1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hσ0 : 0 ≤ σ := h.2.2.1
  have hr1 : 1 ≤ p / q := (one_le_div hq0).mpr hqp
  refine ⟨hq1, hqp.trans h.2.1, hσ0, fun x ↦ ?_⟩
  have hx := h.2.2.2 x
  have hmeas_norm : AEMeasurable (fun ξ ↦ ‖gradf x ξ - gradF x‖) D := by
    have heq : (fun ξ ↦ ‖gradf x ξ - gradF x‖) =
        fun ξ ↦ (‖gradf x ξ - gradF x‖ ^ p) ^ (1 / p) := by
      ext ξ
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    rw [heq]
    exact hx.1.aemeasurable.pow_const (1 / p)
  have hmeas_q : AEStronglyMeasurable (fun ξ ↦ ‖gradf x ξ - gradF x‖ ^ q) D :=
    (hmeas_norm.pow_const q).aestronglyMeasurable
  have hint_q : Integrable (fun ξ ↦ ‖gradf x ξ - gradF x‖ ^ q) D := by
    refine ((integrable_const (1 : ℝ)).add hx.1).mono' hmeas_q (ae_of_all D fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q), Pi.add_apply]
    rcases le_or_gt ‖gradf x ξ - gradF x‖ 1 with hle1 | hgt1
    · have := Real.rpow_le_one (norm_nonneg _) hle1 hq0.le
      linarith [Real.rpow_nonneg (norm_nonneg (gradf x ξ - gradF x)) p]
    · have := Real.rpow_le_rpow_of_exponent_le hgt1.le hqp
      linarith
  have hcomp_eq : (fun ξ ↦ (‖gradf x ξ - gradF x‖ ^ q) ^ (p / q)) =
      fun ξ ↦ ‖gradf x ξ - gradF x‖ ^ p := by
    ext ξ
    rw [← Real.rpow_mul (norm_nonneg _), div_eq_mul_inv, mul_comm p q⁻¹, ← mul_assoc,
      mul_inv_cancel₀ hq0.ne', one_mul]
  have hint_comp : Integrable (fun ξ ↦ (‖gradf x ξ - gradF x‖ ^ q) ^ (p / q)) D := by
    simpa only [hcomp_eq] using hx.1
  have hjensen := (convexOn_rpow hr1).map_integral_le
    (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ p / q)).continuousOn
    isClosed_Ici (ae_of_all D fun ξ ↦ Real.rpow_nonneg (norm_nonneg _) q) hint_q hint_comp
  rw [hcomp_eq] at hjensen
  have hpow_le : (∫ ξ, ‖gradf x ξ - gradF x‖ ^ q ∂D) ^ (p / q) ≤ σ ^ p :=
    hjensen.trans hx.2
  have hq_nn : 0 ≤ ∫ ξ, ‖gradf x ξ - gradF x‖ ^ q ∂D :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) q
  have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hq_nn _) hpow_le (by positivity : 0 ≤ q / p)
  rw [← Real.rpow_mul hq_nn, show (p / q) * (q / p) = 1 by field_simp, Real.rpow_one,
    ← Real.rpow_mul hσ0, mul_div_cancel₀ _ hp0.ne'] at hfinal
  exact ⟨hint_q, hfinal⟩

/-- Bounded-variance stochastic gradients satisfy `ass:pBCM` for every `p ∈ (1, 2]`. -/
theorem HasBoundedVarianceGrad.hasBoundedMomentGrad {E Ξ : Type*} [NormedAddCommGroup E]
    [MeasurableSpace Ξ] {gradf : E → Ξ → E} {gradF : E → E} {σ : ℝ} {D : Measure Ξ}
    [IsProbabilityMeasure D] (h : HasBoundedVarianceGrad gradf gradF σ D)
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) :
    HasBoundedMomentGrad gradf gradF p σ D :=
  h.hasBoundedMomentGrad_two.mono_exponent hp1 hp2

end NoiseAssumptions

/-! ### 3. Effective Rank and `ℓ(S)` (`def:effective-rank`) -/

section EffectiveRank

/-- Effective rank `r_eff(S) := tr(S) / ‖S‖` of a `d × d` real matrix under the L2 operator norm
(`def:effective-rank`, `arxiv.tex:621`). -/
def effRank {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  open scoped Matrix.Norms.L2Operator in S.trace / ‖S‖

theorem effRank_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    effRank S = open scoped Matrix.Norms.L2Operator in S.trace / ‖S‖ := by
  rfl

/-- Parameter `ℓ(S)` from `def:effective-rank` (`arxiv.tex:625, 634`): equals `1` when `r = d`,
and `(d * (r - 1) + r_eff(S) * (d - r)) / (r * (d - 1))` otherwise. -/
def ellParam {d : ℕ} (r : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  if r = d then 1
  else ((d : ℝ) * ((r : ℝ) - 1) + effRank S * ((d : ℝ) - (r : ℝ))) /
    ((r : ℝ) * ((d : ℝ) - 1))

theorem ellParam_def {d : ℕ} (r : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    ellParam r S =
      if r = d then 1
      else ((d : ℝ) * ((r : ℝ) - 1) + effRank S * ((d : ℝ) - (r : ℝ))) /
        ((r : ℝ) * ((d : ℝ) - 1)) := by
  rfl

@[simp]
theorem ellParam_self {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : ellParam d S = 1 := by
  rw [ellParam_def]
  simp

theorem ellParam_of_ne {d r : ℕ} (hrd : r ≠ d) (S : Matrix (Fin d) (Fin d) ℝ) :
    ellParam r S =
      ((d : ℝ) * ((r : ℝ) - 1) + effRank S * ((d : ℝ) - (r : ℝ))) /
        ((r : ℝ) * ((d : ℝ) - 1)) := by
  rw [ellParam_def]
  simp [hrd]

/-- Any nonzero positive-semidefinite matrix has strictly positive L2 operator norm. -/
theorem l2_opNorm_pos_of_posSemidef_ne_zero {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hS0 : S ≠ 0) :
    open scoped Matrix.Norms.L2Operator in 0 < ‖S‖ := by
  open scoped Matrix.Norms.L2Operator in
  refine (norm_nonneg S).lt_of_ne' fun hnorm ↦ hS0 ?_
  have hev : ∀ i : Fin d, hS.isHermitian.eigenvalues i = 0 := by
    have hnorm_ev := hS.isHermitian.l2_opNorm_eq_norm_eigenvalues
    rw [hnorm, eq_comm, norm_eq_zero] at hnorm_ev
    exact fun i ↦ congrFun hnorm_ev i
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hS.isHermitian.eigenvalues) =
      (0 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, hev]
  have hspec := hS.isHermitian.spectral_theorem
  rw [hdiag, map_zero] at hspec
  exact hspec

/-- Any nonzero positive-semidefinite matrix has strictly positive trace. -/
theorem trace_pos_of_posSemidef_ne_zero {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hS0 : S ≠ 0) : 0 < S.trace :=
  open scoped Matrix.Norms.L2Operator in
  (l2_opNorm_pos_of_posSemidef_ne_zero hS hS0).trans_le hS.l2_opNorm_le_trace

/-- `1 ≤ r_eff(S)` for any nonzero PSD matrix `S`. -/
theorem one_le_effRank {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hS0 : S ≠ 0) : 1 ≤ effRank S := by
  open scoped Matrix.Norms.L2Operator in
  have hnorm_pos : 0 < ‖S‖ := l2_opNorm_pos_of_posSemidef_ne_zero hS hS0
  rw [effRank_def, one_le_div hnorm_pos]
  exact hS.l2_opNorm_le_trace

/-- `r_eff(S) ≤ d` for any nonzero PSD matrix `S`. -/
theorem effRank_le_dim {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hS0 : S ≠ 0) : effRank S ≤ (d : ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  have hnorm_pos : 0 < ‖S‖ := l2_opNorm_pos_of_posSemidef_ne_zero hS hS0
  rw [effRank_def, div_le_iff₀ hnorm_pos, hS.isHermitian.trace_eq_sum_eigenvalues,
    hS.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  calc ∑ i : Fin d, hS.isHermitian.eigenvalues i
      ≤ ∑ _i : Fin d, ‖hS.isHermitian.eigenvalues‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Real.norm_of_nonneg (hS.eigenvalues_nonneg i)]
        exact norm_le_pi_norm hS.isHermitian.eigenvalues i
    _ = (d : ℝ) * ‖hS.isHermitian.eigenvalues‖ := by simp

/-- `1 ≤ ℓ(S)` for `1 ≤ r ≤ d` and nonzero PSD `S`. -/
theorem one_le_ellParam {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hS0 : S ≠ 0) :
    1 ≤ ellParam r S := by
  rcases eq_or_lt_of_le hrd with h_eq | hr_lt
  · subst h_eq
    simp
  · have hrd_ne : r ≠ d := hr_lt.ne
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hdr_pos : (0 : ℝ) < (d : ℝ) - (r : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hr_lt)
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      linarith
    have hden : 0 < (r : ℝ) * ((d : ℝ) - 1) := mul_pos hr_pos hd1_pos
    rw [ellParam_of_ne hrd_ne, one_le_div hden]
    have heff : 1 ≤ effRank S := one_le_effRank hS hS0
    nlinarith

/-- `ℓ(S) ≤ d / r` for `1 ≤ r ≤ d` and nonzero PSD `S`. -/
theorem ellParam_le_div {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r ≤ d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hS0 : S ≠ 0) :
    ellParam r S ≤ (d : ℝ) / (r : ℝ) := by
  rcases eq_or_lt_of_le hrd with h_eq | hr_lt
  · subst h_eq
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [div_self hr_ne]
  · have hrd_ne : r ≠ d := hr_lt.ne
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hdr_pos : (0 : ℝ) < (d : ℝ) - (r : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hr_lt)
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      linarith
    have hden : 0 < (r : ℝ) * ((d : ℝ) - 1) := mul_pos hr_pos hd1_pos
    rw [ellParam_of_ne hrd_ne, div_le_div_iff₀ hden hr_pos]
    have heff : effRank S ≤ (d : ℝ) := effRank_le_dim hS hS0
    have hmul : (d : ℝ) * ((r : ℝ) - 1) + effRank S * ((d : ℝ) - (r : ℝ)) ≤
        (d : ℝ) * ((d : ℝ) - 1) := by
      nlinarith
    calc ((d : ℝ) * ((r : ℝ) - 1) + effRank S * ((d : ℝ) - (r : ℝ))) * (r : ℝ)
        ≤ ((d : ℝ) * ((d : ℝ) - 1)) * (r : ℝ) := mul_le_mul_of_nonneg_right hmul hr_pos.le
      _ = (d : ℝ) * ((r : ℝ) * ((d : ℝ) - 1)) := by ring

/-- When `1 ≤ r < d` and `S` is nonzero PSD, `ℓ(S) = d / r` iff `S` is a positive scalar multiple
of the identity matrix (`arxiv.tex:631-634`). -/
theorem ellParam_eq_div_iff_smul_one {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r < d)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hS0 : S ≠ 0) :
    ellParam r S = (d : ℝ) / (r : ℝ) ↔ ∃ c : ℝ, 0 < c ∧ S = c • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  open scoped Matrix.Norms.L2Operator in
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hdr_pos : (0 : ℝ) < (d : ℝ) - (r : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hrd)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    linarith
  have hden : 0 < (r : ℝ) * ((d : ℝ) - 1) := mul_pos hr_pos hd1_pos
  have heff_iff : ellParam r S = (d : ℝ) / (r : ℝ) ↔ effRank S = (d : ℝ) := by
    rw [ellParam_of_ne hrd.ne, div_eq_div_iff hden.ne' hr_pos.ne']
    constructor
    · intro h
      have h1 : ((d : ℝ) * ((r : ℝ) - 1) + effRank S * ((d : ℝ) - (r : ℝ))) =
          (d : ℝ) * ((d : ℝ) - 1) := by
        have : ((d : ℝ) * ((r : ℝ) - 1) + effRank S * ((d : ℝ) - (r : ℝ))) * (r : ℝ) =
            ((d : ℝ) * ((d : ℝ) - 1)) * (r : ℝ) := by linarith
        exact mul_right_cancel₀ hr_pos.ne' this
      nlinarith
    · intro h
      rw [h]
      ring
  rw [heff_iff]
  have hnorm_pos : 0 < ‖S‖ := l2_opNorm_pos_of_posSemidef_ne_zero hS hS0
  constructor
  · intro heff
    have htr_eq : S.trace = (d : ℝ) * ‖S‖ := by
      rwa [effRank_def, div_eq_iff hnorm_pos.ne'] at heff
    have htr_sum : ∑ i : Fin d, hS.isHermitian.eigenvalues i = (d : ℝ) * ‖S‖ := by
      have htr_ev := hS.isHermitian.trace_eq_sum_eigenvalues
      simpa [RCLike.ofReal_real_eq_id] using htr_ev.symm.trans htr_eq
    have hsum_zero : ∑ i : Fin d, (‖S‖ - hS.isHermitian.eigenvalues i) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, htr_sum, sub_self]
    have hnn : ∀ i : Fin d, 0 ≤ ‖S‖ - hS.isHermitian.eigenvalues i := fun i ↦ by
      rw [sub_nonneg, hS.isHermitian.l2_opNorm_eq_norm_eigenvalues,
        ← Real.norm_of_nonneg (hS.eigenvalues_nonneg i)]
      exact norm_le_pi_norm hS.isHermitian.eigenvalues i
    have hev_eq : ∀ i : Fin d, hS.isHermitian.eigenvalues i = ‖S‖ := fun i ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp hsum_zero i
        (Finset.mem_univ i)
      linarith
    refine ⟨‖S‖, hnorm_pos, ?_⟩
    have hspec := hS.isHermitian.spectral_theorem
    have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hS.isHermitian.eigenvalues) =
        ‖S‖ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, hev_eq]
    rw [hdiag, map_smul, map_one] at hspec
    exact hspec
  · rintro ⟨c, hc, rfl⟩
    have hne : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
    rw [effRank_def, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      Matrix.l2_opNorm_smul_one, Real.norm_of_nonneg hc.le, mul_div_cancel_left₀ _ hc.ne']

/-- Quadratic effective-rank trace combination used in `Lsmoothrnsgd`: for `2 ≤ d` and `1 ≤ r ≤ d`,
`(d*(r-1)/(r*(d-1))) * ‖S‖ + ((d-r)/(r*(d-1))) * tr(S) = ℓ(S) * ‖S‖`. -/
theorem coeff_norm_add_coeff_trace_eq_ellParam_mul {d r : ℕ} (hd : 2 ≤ d) (hr1 : 1 ≤ r)
    (hrd : r ≤ d) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (hS0 : S ≠ 0) :
    open scoped Matrix.Norms.L2Operator in
    ((d : ℝ) * ((r : ℝ) - 1) / ((r : ℝ) * ((d : ℝ) - 1))) * ‖S‖ +
      (((d : ℝ) - (r : ℝ)) / ((r : ℝ) * ((d : ℝ) - 1))) * S.trace = ellParam r S * ‖S‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hnorm_pos : 0 < ‖S‖ := l2_opNorm_pos_of_posSemidef_ne_zero hS hS0
  rcases eq_or_lt_of_le hrd with h_eq | hr_lt
  · subst h_eq
    have hr1_ne : (r : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hd
      linarith
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [ellParam_self, one_mul, sub_self, zero_div, zero_mul, add_zero]
    field_simp
  · rw [ellParam_of_ne hr_lt.ne, effRank_def]
    field_simp [hnorm_pos.ne']

end EffectiveRank

/-! ### 4. Haar Projection Matrices, Constants, and Algorithm Iterates -/

section HaarAndAlgorithms

/-- Random subspace projection matrix `P = √(d / r) * Q[:, 1:r]` constructed from a Haar-random
orthogonal matrix `Q ∈ O(d)` (`arxiv.tex:291-295`). -/
def haarProjectionMatrix (d r : ℕ) (hr : r ≤ d) (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    Matrix (Fin d) (Fin r) ℝ :=
  Real.sqrt ((d : ℝ) / (r : ℝ)) • Matrix.stiefelProj hr Q

theorem haarProjectionMatrix_def (d r : ℕ) (hr : r ≤ d) (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    haarProjectionMatrix d r hr Q =
      Real.sqrt ((d : ℝ) / (r : ℝ)) • Matrix.stiefelProj hr Q := by
  rfl

@[simp, grind =]
theorem haarProjectionMatrix_apply (d r : ℕ) (hr : r ≤ d) (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (i : Fin d) (k : Fin r) :
    haarProjectionMatrix d r hr Q i k =
      Real.sqrt ((d : ℝ) / (r : ℝ)) * (Q : Matrix (Fin d) (Fin d) ℝ) i (Fin.castLE hr k) := by
  rfl

/-- Continuity of `haarProjectionMatrix d r hr`. -/
theorem continuous_haarProjectionMatrix (d r : ℕ) (hr : r ≤ d) :
    Continuous (haarProjectionMatrix d r hr) := by
  rw [show haarProjectionMatrix d r hr =
      fun Q ↦ Real.sqrt ((d : ℝ) / (r : ℝ)) • Matrix.stiefelProj hr Q from
    funext (haarProjectionMatrix_def d r hr)]
  exact (continuous_const : Continuous fun _ : Matrix.orthogonalGroup (Fin d) ℝ ↦
    Real.sqrt ((d : ℝ) / (r : ℝ))).smul (Matrix.continuous_stiefelProj hr)

/-- Borel measurability of `haarProjectionMatrix d r hr`. -/
theorem measurable_haarProjectionMatrix (d r : ℕ) (hr : r ≤ d) :
    Measurable (haarProjectionMatrix d r hr) :=
  (continuous_haarProjectionMatrix d r hr).measurable

/-- Pushforward probability measure of `haarProjectionMatrix d r hr` under the normalized Haar
measure `ProbabilityTheory.haarOrthogonalMeasure d` on `O(d)`. -/
def haarSubspaceMeasure (d r : ℕ) (hr : r ≤ d) : Measure (Matrix (Fin d) (Fin r) ℝ) :=
  (ProbabilityTheory.haarOrthogonalMeasure d).map (haarProjectionMatrix d r hr)

theorem haarSubspaceMeasure_def (d r : ℕ) (hr : r ≤ d) :
    haarSubspaceMeasure d r hr =
      (ProbabilityTheory.haarOrthogonalMeasure d).map (haarProjectionMatrix d r hr) := by
  rfl

instance instIsProbabilityMeasureHaarSubspaceMeasure (d r : ℕ) (hr : r ≤ d) :
    IsProbabilityMeasure (haarSubspaceMeasure d r hr) := by
  rw [haarSubspaceMeasure_def]
  infer_instance

/-- Alignment constant `τ` from `prop:tau` (`arxiv.tex:575-585`). -/
def tauConst (d r : ℕ) : ℝ :=
  Real.sqrt ((d : ℝ) / (r : ℝ)) *
    (Real.Gamma (((r : ℝ) + 1) / 2) * Real.Gamma ((d : ℝ) / 2)) /
    (Real.Gamma ((r : ℝ) / 2) * Real.Gamma (((d : ℝ) + 1) / 2))

theorem tauConst_def (d r : ℕ) :
    tauConst d r =
      Real.sqrt ((d : ℝ) / (r : ℝ)) *
        (Real.Gamma (((r : ℝ) + 1) / 2) * Real.Gamma ((d : ℝ) / 2)) /
        (Real.Gamma ((r : ℝ) / 2) * Real.Gamma (((d : ℝ) + 1) / 2)) := by
  rfl

@[simp]
theorem tauConst_self {d : ℕ} (hd : 1 ≤ d) : tauConst d d = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hg1 : Real.Gamma (((d : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg2 : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [tauConst_def, div_self hd_pos.ne', Real.sqrt_one, one_mul]
  field_simp

/-- High-probability directional projection constant `μ` from `eq:def_mu` (`arxiv.tex:491-497`). -/
def muConst (d r : ℕ) : ℝ :=
  if r < d then
    1 - TauCeti.regularizedIncompleteBeta ((r : ℝ) / 2) (((d : ℝ) - (r : ℝ)) / 2)
      ((r : ℝ) / (2 * (d : ℝ)))
  else 1

theorem muConst_def (d r : ℕ) :
    muConst d r =
      if r < d then
        1 - TauCeti.regularizedIncompleteBeta ((r : ℝ) / 2) (((d : ℝ) - (r : ℝ)) / 2)
          ((r : ℝ) / (2 * (d : ℝ)))
      else 1 := by
  rfl

@[simp]
theorem muConst_self (d : ℕ) : muConst d d = 1 := by
  rw [muConst_def]
  simp

theorem muConst_of_lt {d r : ℕ} (hrd : r < d) :
    muConst d r =
      1 - TauCeti.regularizedIncompleteBeta ((r : ℝ) / 2) (((d : ℝ) - (r : ℝ)) / 2)
        ((r : ℝ) / (2 * (d : ℝ))) := by
  rw [muConst_def]
  simp [hrd]

/-- Universal constant `α = 24 √(e(e+1)/2)` from `thm:main_highprob` (`arxiv.tex:487`). -/
def alphaConst : ℝ := 24 * Real.sqrt (Real.exp 1 * (Real.exp 1 + 1) / 2)

theorem alphaConst_def :
    alphaConst = 24 * Real.sqrt (Real.exp 1 * (Real.exp 1 + 1) / 2) := by
  rfl

theorem alphaConst_pos : 0 < alphaConst := by
  rw [alphaConst_def]
  have h1 : 0 < Real.exp 1 := Real.exp_pos 1
  positivity

/-- Minibatch size `BBar = ⌈max 1 (B * T^q)⌉` (`arxiv.tex:486, 650`). -/
def minibatchSize (B q : ℝ) (T : ℕ) : ℕ := Nat.ceil (max 1 (B * (T : ℝ) ^ q))

theorem minibatchSize_def (B q : ℝ) (T : ℕ) :
    minibatchSize B q T = Nat.ceil (max 1 (B * (T : ℝ) ^ q)) := by
  rfl

theorem one_le_minibatchSize (B q : ℝ) (T : ℕ) : 1 ≤ minibatchSize B q T := by
  rw [minibatchSize_def]
  exact Nat.one_le_cast.mp ((le_max_left 1 _).trans (Nat.le_ceil _))

theorem max_le_minibatchSize (B q : ℝ) (T : ℕ) :
    max 1 (B * (T : ℝ) ^ q) ≤ (minibatchSize B q T : ℝ) := by
  rw [minibatchSize_def]
  exact Nat.le_ceil _

/-- Scaling function `φ(u) = 1` for RS-SGD (`arxiv.tex:429`). -/
def rsSGDPhi {r : ℕ} (_u : EuclideanSpace ℝ (Fin r)) : ℝ := 1

@[simp, grind =]
theorem rsSGDPhi_apply {r : ℕ} (u : EuclideanSpace ℝ (Fin r)) : rsSGDPhi u = 1 := by rfl

/-- Normalized scaling function `φ(u) = 1 / ‖u‖` with `φ(0) = 0` for RS-NSGD (`arxiv.tex:442`). -/
def rsNSGDPhi {r : ℕ} (u : EuclideanSpace ℝ (Fin r)) : ℝ := if u = 0 then 0 else ‖u‖⁻¹

theorem rsNSGDPhi_def {r : ℕ} (u : EuclideanSpace ℝ (Fin r)) :
    rsNSGDPhi u = if u = 0 then 0 else ‖u‖⁻¹ := by
  rfl

@[simp]
theorem rsNSGDPhi_zero {r : ℕ} : rsNSGDPhi (0 : EuclideanSpace ℝ (Fin r)) = 0 := by
  rw [rsNSGDPhi_def]
  simp

@[simp]
theorem rsNSGDPhi_of_ne_zero {r : ℕ} {u : EuclideanSpace ℝ (Fin r)} (hu : u ≠ 0) :
    rsNSGDPhi u = ‖u‖⁻¹ := by
  rw [rsNSGDPhi_def]
  simp [hu]

/-- Measurability of `rsNSGDPhi`. -/
theorem measurable_rsNSGDPhi {r : ℕ} : Measurable (rsNSGDPhi (r := r)) := by
  have heq : (rsNSGDPhi (r := r)) = fun u ↦ if u = 0 then 0 else ‖u‖⁻¹ :=
    funext rsNSGDPhi_def
  rw [heq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const continuous_norm.measurable.inv

/-- General Randomized Subspace Stochastic Optimization iterate `x_k` (`alg:rs-nsgd`,
`arxiv.tex:413-425`), parameterized by a scaling function `φ`, stepsize `ηBar`, minibatch size
`BBar`, stochastic gradient `gradf`, projection sequence `Pseq`, and sample batches `xiSeq`. -/
def rsIter {d r BBar : ℕ} {Ξ : Type*}
    (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ)
    (phi : EuclideanSpace ℝ (Fin r) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (Pseq : ℕ → Matrix (Fin d) (Fin r) ℝ)
    (xiSeq : ℕ → Fin BBar → Ξ) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x0
  | k + 1 =>
    let xk := rsIter x0 etaBar phi gradf Pseq xiSeq k
    let gBar : EuclideanSpace ℝ (Fin d) :=
      ((BBar : ℝ)⁻¹) • ∑ j : Fin BBar, gradf xk (xiSeq k j)
    let Pk := Pseq k
    let uk : EuclideanSpace ℝ (Fin r) := Pkᵀ.toEuclideanLin gBar
    xk - (etaBar * phi uk) • Pk.toEuclideanLin uk

@[simp, grind =]
theorem rsIter_zero {d r BBar : ℕ} {Ξ : Type*}
    (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ)
    (phi : EuclideanSpace ℝ (Fin r) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (Pseq : ℕ → Matrix (Fin d) (Fin r) ℝ)
    (xiSeq : ℕ → Fin BBar → Ξ) :
    rsIter x0 etaBar phi gradf Pseq xiSeq 0 = x0 := by
  rfl

theorem rsIter_succ {d r BBar : ℕ} {Ξ : Type*}
    (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ)
    (phi : EuclideanSpace ℝ (Fin r) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (Pseq : ℕ → Matrix (Fin d) (Fin r) ℝ)
    (xiSeq : ℕ → Fin BBar → Ξ) (k : ℕ) :
    rsIter x0 etaBar phi gradf Pseq xiSeq (k + 1) =
      let xk := rsIter x0 etaBar phi gradf Pseq xiSeq k
      let gBar : EuclideanSpace ℝ (Fin d) :=
        ((BBar : ℝ)⁻¹) • ∑ j : Fin BBar, gradf xk (xiSeq k j)
      let Pk := Pseq k
      let uk : EuclideanSpace ℝ (Fin r) := Pkᵀ.toEuclideanLin gBar
      xk - (etaBar * phi uk) • Pk.toEuclideanLin uk := by
  rfl

/-- `rsIter · · · · Pseq xiSeq k` depends only on the prefix `(Pseq j, xiSeq j)` for `j < k`. -/
theorem rsIter_prefix_eq {d r BBar : ℕ} {Ξ : Type*}
    (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ)
    (phi : EuclideanSpace ℝ (Fin r) → ℝ)
    (gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    {Pseq₁ Pseq₂ : ℕ → Matrix (Fin d) (Fin r) ℝ}
    {xiSeq₁ xiSeq₂ : ℕ → Fin BBar → Ξ} {k : ℕ}
    (hP : ∀ j < k, Pseq₁ j = Pseq₂ j) (hξ : ∀ j < k, xiSeq₁ j = xiSeq₂ j) :
    rsIter x0 etaBar phi gradf Pseq₁ xiSeq₁ k = rsIter x0 etaBar phi gradf Pseq₂ xiSeq₂ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [rsIter_succ, rsIter_succ,
        ih (fun j hj ↦ hP j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hξ j (Nat.lt_succ_of_lt hj)),
        hP k (Nat.lt_succ_self k), hξ k (Nat.lt_succ_self k)]

private lemma measurable_matrix_toEuclideanLin' {m n : ℕ} {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin m) (Fin n) ℝ} (hM : Measurable M)
    {v : α → EuclideanSpace ℝ (Fin n)} (hv : Measurable v) :
    Measurable (fun a ↦ (M a).toEuclideanLin (v a)) := by
  have hfun : (fun a ↦ (M a).toEuclideanLin (v a)) =
      fun a ↦ WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin n, M a i j * v a j) := by
    ext a i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hfun]
  refine (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact ((Matrix.measurable_apply (i := i) (j := j)).comp hM).mul
    ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp hv))

private lemma measurable_matrix_transpose_toEuclideanLin' {m n : ℕ} {α : Type*}
    [MeasurableSpace α] {M : α → Matrix (Fin m) (Fin n) ℝ} (hM : Measurable M)
    {v : α → EuclideanSpace ℝ (Fin m)} (hv : Measurable v) :
    Measurable (fun a ↦ (M a)ᵀ.toEuclideanLin (v a)) := by
  have hfun : (fun a ↦ (M a)ᵀ.toEuclideanLin (v a)) =
      fun a ↦ WithLp.toLp 2 (fun j : Fin n ↦ ∑ i : Fin m, M a i j * v a i) := by
    ext a j
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hfun]
  refine (WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (measurable_pi_iff.mpr fun j ↦ ?_)
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  exact ((Matrix.measurable_apply (i := i) (j := j)).comp hM).mul
    ((measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 (Fin m → ℝ)).comp hv))

/-- Measurability of `ω ↦ rsIter ... k` for jointly measurable `gradf` and measurable `phi`. -/
theorem measurable_rsIter {d r BBar : ℕ} {Ω Ξ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ)
    {phi : EuclideanSpace ℝ (Fin r) → ℝ} (hphi : Measurable phi)
    {gradf : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    (hgradf : Measurable (Function.uncurry gradf))
    {Pseq : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ} (hP : ∀ k, Measurable (Pseq k))
    {xiSeq : ℕ → Fin BBar → Ω → Ξ} (hξ : ∀ k j, Measurable (xiSeq k j)) (k : ℕ) :
    Measurable
      (fun ω ↦ rsIter x0 etaBar phi gradf (fun m ↦ Pseq m ω) (fun m j ↦ xiSeq m j ω) k) := by
  induction k with
  | zero => simp only [rsIter_zero]; exact measurable_const
  | succ k ih =>
      let xk : Ω → EuclideanSpace ℝ (Fin d) :=
        fun ω ↦ rsIter x0 etaBar phi gradf (fun m ↦ Pseq m ω) (fun m j ↦ xiSeq m j ω) k
      have hgBar : Measurable (fun ω ↦ ((BBar : ℝ)⁻¹) • ∑ j : Fin BBar,
          gradf (xk ω) (xiSeq k j ω)) := by
        have hsum : Measurable (fun ω ↦ ∑ j : Fin BBar, gradf (xk ω) (xiSeq k j ω)) :=
          Finset.measurable_sum Finset.univ fun j _ ↦ hgradf.comp (ih.prodMk (hξ k j))
        exact hsum.const_smul ((BBar : ℝ)⁻¹)
      have hT : Measurable (fun ω ↦ (Pseq k ω)ᵀ.toEuclideanLin
          (((BBar : ℝ)⁻¹) • ∑ j : Fin BBar, gradf (xk ω) (xiSeq k j ω))) :=
        measurable_matrix_transpose_toEuclideanLin' (hP k) hgBar
      have hupd : Measurable (fun ω ↦ xk ω - (etaBar * phi ((Pseq k ω)ᵀ.toEuclideanLin
          (((BBar : ℝ)⁻¹) • ∑ j : Fin BBar, gradf (xk ω) (xiSeq k j ω)))) •
          (Pseq k ω).toEuclideanLin ((Pseq k ω)ᵀ.toEuclideanLin
          (((BBar : ℝ)⁻¹) • ∑ j : Fin BBar, gradf (xk ω) (xiSeq k j ω)))) :=
        ih.sub ((measurable_const.mul (hphi.comp hT)).smul
          (measurable_matrix_toEuclideanLin' (hP k) hT))
      simpa only [rsIter_succ] using hupd

/-- Deterministic Randomized Subspace Normalized Gradient Descent iterate (`app:rngd`,
`arxiv.tex:3092-3101`). -/
def rsNGDIter {d r : ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ)
    (Pseq : ℕ → Matrix (Fin d) (Fin r) ℝ) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x0
  | k + 1 =>
    let xk := rsNGDIter gradF x0 etaBar Pseq k
    let uk : EuclideanSpace ℝ (Fin r) := (Pseq k)ᵀ.toEuclideanLin (gradF xk)
    xk - (etaBar * rsNSGDPhi uk) • (Pseq k).toEuclideanLin uk

@[simp, grind =]
theorem rsNGDIter_zero {d r : ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ)
    (Pseq : ℕ → Matrix (Fin d) (Fin r) ℝ) :
    rsNGDIter gradF x0 etaBar Pseq 0 = x0 := by
  rfl

theorem rsNGDIter_succ {d r : ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ)
    (Pseq : ℕ → Matrix (Fin d) (Fin r) ℝ) (k : ℕ) :
    rsNGDIter gradF x0 etaBar Pseq (k + 1) =
      let xk := rsNGDIter gradF x0 etaBar Pseq k
      let uk : EuclideanSpace ℝ (Fin r) := (Pseq k)ᵀ.toEuclideanLin (gradF xk)
      xk - (etaBar * rsNSGDPhi uk) • (Pseq k).toEuclideanLin uk := by
  rfl

/-- `rsNGDIter` is the noiseless specialization of `rsIter` with `BBar = 1` and
`phi = rsNSGDPhi`. -/
theorem rsNGDIter_eq_rsIter {d r : ℕ}
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ)
    (Pseq : ℕ → Matrix (Fin d) (Fin r) ℝ) (k : ℕ) :
    rsNGDIter gradF x0 etaBar Pseq k =
      rsIter (BBar := 1) x0 etaBar rsNSGDPhi (fun x (_ : Unit) ↦ gradF x) Pseq
        (fun _ _ ↦ ()) k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [rsNGDIter_succ, rsIter_succ]
      simp only [ih, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Nat.cast_one, inv_one, one_smul]

/-- Measurability of `ω ↦ rsNGDIter ... k` when `gradF` is measurable. -/
theorem measurable_rsNGDIter {d r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hgradF : Measurable gradF)
    (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ)
    {Pseq : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ} (hP : ∀ k, Measurable (Pseq k)) (k : ℕ) :
    Measurable (fun ω ↦ rsNGDIter gradF x0 etaBar (fun m ↦ Pseq m ω) k) := by
  have heq : (fun ω ↦ rsNGDIter gradF x0 etaBar (fun m ↦ Pseq m ω) k) =
      fun ω ↦ rsIter (BBar := 1) x0 etaBar rsNSGDPhi (fun x (_ : Unit) ↦ gradF x)
        (fun m ↦ Pseq m ω) (fun _ _ ↦ ()) k :=
    funext fun ω ↦ rsNGDIter_eq_rsIter gradF x0 etaBar (fun m ↦ Pseq m ω) k
  rw [heq]
  exact measurable_rsIter x0 etaBar measurable_rsNSGDPhi
    (gradf := fun x (_ : Unit) ↦ gradF x) (hgradF.comp measurable_fst)
    hP (fun _ _ ↦ measurable_const) k

end HaarAndAlgorithms

/-! ### 5. Probability Space Existence and Intended-Domain Non-Vacuity -/

section NonVacuity

/-- **Joint probability-space existence**: for any dimensions `r ≤ d`, minibatch size `BBar`,
and probability distribution `D` on `Ξ`, there exists a probability space `(Ω, P)` carrying i.i.d.
Haar projection matrices `Pseq k` and i.i.d. minibatch samples `xiSeq k j` satisfying step-level
mutual independence, within-step matrix-minibatch independence, and within-minibatch mutual
independence. -/
theorem exists_iid_haar_and_samples.{u} (d r BBar : ℕ) (hr : r ≤ d)
    {Ξ : Type u} [MeasurableSpace Ξ] (D : Measure Ξ) [IsProbabilityMeasure D] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Pseq : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ) (xiSeq : ℕ → Fin BBar → Ω → Ξ),
      (∀ k, Measurable (Pseq k)) ∧ (∀ k j, Measurable (xiSeq k j)) ∧
      (∀ k, ProbabilityTheory.HasLaw (Pseq k) (haarSubspaceMeasure d r hr) P) ∧
      (∀ k j, ProbabilityTheory.HasLaw (xiSeq k j) D P) ∧
      ProbabilityTheory.iIndepFun (fun k ω ↦ (Pseq k ω, fun j ↦ xiSeq k j ω)) P ∧
      (∀ k, ProbabilityTheory.IndepFun (Pseq k) (fun ω j ↦ xiSeq k j ω) P) ∧
      (∀ k, ProbabilityTheory.iIndepFun (fun j ω ↦ xiSeq k j ω) P) := by
  let S : Type u := Matrix (Fin d) (Fin r) ℝ × (Fin BBar → Ξ)
  let μstep : Measure S := (haarSubspaceMeasure d r hr).prod (Measure.pi fun _ : Fin BBar ↦ D)
  have hμstep : IsProbabilityMeasure μstep := inferInstance
  let Ω : Type u := ℕ → S
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ μstep)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let Pseq : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ := fun k ω ↦ (ω k).1
  let xiSeq : ℕ → Fin BBar → Ω → Ξ := fun k j ω ↦ (ω k).2 j
  have hP_meas : ∀ k, Measurable (Pseq k) := fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have hξ_meas : ∀ k j, Measurable (xiSeq k j) := fun k j ↦
    (measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply k))
  have hstep_law (k : ℕ) : P.map (fun ω ↦ ω k) = μstep :=
    Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ μstep) k
  have hP_law (k : ℕ) : ProbabilityTheory.HasLaw (Pseq k) (haarSubspaceMeasure d r hr) P := by
    refine ⟨(hP_meas k).aemeasurable, ?_⟩
    change P.map (Prod.fst ∘ fun ω : Ω ↦ ω k) = haarSubspaceMeasure d r hr
    rw [← Measure.map_map measurable_fst (measurable_pi_apply k), hstep_law k, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hbatch_law (k : ℕ) : P.map (fun ω ↦ (ω k).2) = Measure.pi fun _ : Fin BBar ↦ D := by
    change P.map (Prod.snd ∘ fun ω : Ω ↦ ω k) = Measure.pi fun _ : Fin BBar ↦ D
    rw [← Measure.map_map measurable_snd (measurable_pi_apply k), hstep_law k, Measure.map_snd_prod,
      measure_univ, one_smul]
  have hξ_law (k : ℕ) (j : Fin BBar) : ProbabilityTheory.HasLaw (xiSeq k j) D P := by
    refine ⟨(hξ_meas k j).aemeasurable, ?_⟩
    have hcomp : P.map (xiSeq k j) = (P.map (fun ω ↦ (ω k).2)).map (fun v : Fin BBar → Ξ ↦ v j) :=
      (Measure.map_map (measurable_pi_apply j)
        (measurable_snd.comp (measurable_pi_apply (X := fun _ : ℕ ↦ S) k))).symm
    rw [hcomp, hbatch_law k, (measurePreserving_eval (fun _ : Fin BBar ↦ D) j).map_eq]
  have hstep_indep :
      ProbabilityTheory.iIndepFun (fun k ω ↦ (Pseq k ω, fun j ↦ xiSeq k j ω)) P := by
    change ProbabilityTheory.iIndepFun (fun k (ω : Ω) ↦ id (ω k)) P
    exact ProbabilityTheory.iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hPξ_indep (k : ℕ) :
      ProbabilityTheory.IndepFun (Pseq k) (fun ω j ↦ xiSeq k j ω) P := by
    rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (hP_meas k).aemeasurable (measurable_pi_iff.mpr fun j ↦ hξ_meas k j).aemeasurable]
    change P.map (fun ω ↦ ω k) = (P.map (Pseq k)).prod (P.map (fun ω ↦ (ω k).2))
    rw [hstep_law k, (hP_law k).map_eq, hbatch_law k]
  have hξ_indep (k : ℕ) : ProbabilityTheory.iIndepFun (fun j ω ↦ xiSeq k j ω) P := by
    rw [ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun j ↦ (hξ_meas k j).aemeasurable]
    change P.map (fun ω ↦ (ω k).2) = Measure.pi fun j ↦ P.map (xiSeq k j)
    rw [hbatch_law k]
    exact congrArg Measure.pi (funext fun j ↦ (hξ_law k j).map_eq.symm)
  exact ⟨Ω, inferInstance, P, hP_prob, Pseq, xiSeq, hP_meas, hξ_meas, hP_law, hξ_law,
    hstep_indep, hPξ_indep, hξ_indep⟩

/-- **Non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)`**: the quadratic `F(x) = ‖x‖^2 / 2`
with additive bounded noise (`±1` Rademacher perturbation along `e₀`) jointly satisfies
lower-boundedness with `0 < Δ₀` at `x₀ = e₀`, `TauCeti.HasLipschitzGrad 1 F id`,
`HasMatrixSmoothness 1 F id` with `ellParam 1 1 = 2`, `IsUnbiasedGrad`, `HasSubgaussianGrad`,
`HasBoundedVarianceGrad`, and `HasBoundedMomentGrad` for all `p ∈ (1, 2]`. -/
theorem exists_nondegenerate_quadratic_problem :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x0 : EuclideanSpace ℝ (Fin 2))
      (D : Measure ℝ) (_ : IsProbabilityMeasure D)
      (gradf : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)),
      BddBelow (Set.range F) ∧ 0 < deltaZero F x0 ∧
        TauCeti.HasLipschitzGrad 1 F gradF ∧
        HasMatrixSmoothness (1 : Matrix (Fin 2) (Fin 2) ℝ) F gradF ∧
        ellParam (d := 2) 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 ∧
        Measurable (Function.uncurry gradf) ∧
        IsUnbiasedGrad gradf gradF D ∧
        HasSubgaussianGrad gradf gradF 1 D ∧
        HasBoundedVarianceGrad gradf gradF 1 D ∧
        (∀ p : ℝ, 1 < p → p ≤ 2 → HasBoundedMomentGrad gradf gradF p 1 D) := by
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let x0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let D : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let gradf : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun x ξ ↦ x + ξ • e0
  have hF_bdd : BddBelow (Set.range F) := ⟨0, by rintro _ ⟨x, rfl⟩; positivity⟩
  have hF_star : FStar F = 0 := by
    refine le_antisymm ?_ (by rw [FStar_def]; exact le_ciInf fun x ↦ by positivity)
    exact (FStar_le hF_bdd 0).trans_eq (by simp [F])
  have hx0_norm : ‖x0‖ = 1 := by simp [x0]
  have hdelta : 0 < deltaZero F x0 := by
    rw [deltaZero_def, hF_star, sub_zero]
    simp [F, hx0_norm]
  have hsmooth : TauCeti.HasLipschitzGrad 1 F gradF := TauCeti.hasLipschitzGrad_half_norm_sq
  have hmat : HasMatrixSmoothness (1 : Matrix (Fin 2) (Fin 2) ℝ) F gradF := by
    simpa only [one_smul] using hasMatrixSmoothness_smul_one (by decide : 1 ≤ 2) one_pos hsmooth
  have hell : ellParam (d := 2) 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := by
    rw [ellParam_of_ne (by decide : (1 : ℕ) ≠ 2), effRank_def, Matrix.trace_one,
      Fintype.card_fin]
    open scoped Matrix.Norms.L2Operator in
    have hnorm1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
      simp
    rw [hnorm1]
    norm_num
  have hmeas : Measurable (Function.uncurry gradf) :=
    (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
  have hunb : IsUnbiasedGrad gradf gradF D := by
    rw [isUnbiasedGrad_iff]
    intro x
    have hint : Integrable (fun ξ : ℝ ↦ x + ξ • e0) D :=
      (integrable_const x).add (TauCeti.Probability.integrable_rademacherMeasure _)
    refine ⟨hint, ?_⟩
    rw [integral_add (integrable_const x) (TauCeti.Probability.integrable_rademacherMeasure _),
      integral_const, probReal_univ, one_smul, TauCeti.Probability.integral_rademacherMeasure]
    simp [gradF]
  have hsubg : HasSubgaussianGrad gradf gradF 1 D := by
    rw [hasSubgaussianGrad_iff]
    intro x
    have hsub_eq : (fun ξ : ℝ ↦ gradf x ξ - gradF x) = fun ξ : ℝ ↦ ξ • e0 := by
      ext ξ
      simp [gradf, gradF]
    have hnsg : ProbabilityTheory.HasNormSubgaussian (fun ξ : ℝ ↦ ξ • e0) 1 D := by
      refine ProbabilityTheory.HasNormSubgaussian.of_norm_le one_pos
        (continuous_id.smul continuous_const).aestronglyMeasurable ?_
      filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (μ := D) (ε := id) Measure.map_id] with ξ hξ
      rcases hξ with rfl | rfl <;> simp [e0]
    rw [hsub_eq]
    exact IsNormSubgaussian.of_hasNormSubgaussian hnsg
  have hbv : HasBoundedVarianceGrad gradf gradF 1 D := hsubg.hasBoundedVarianceGrad
  have hpbcm : ∀ p : ℝ, 1 < p → p ≤ 2 → HasBoundedMomentGrad gradf gradF p 1 D :=
    fun p hp1 hp2 ↦ hbv.hasBoundedMomentGrad hp1 hp2
  exact ⟨F, gradF, x0, D, inferInstance, gradf, hF_bdd, hdelta, hsmooth, hmat, hell, hmeas, hunb,
    hsubg, hbv, hpbcm⟩

end NonVacuity

end Papers.arxiv_2601_20399

end
