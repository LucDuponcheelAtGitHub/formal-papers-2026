module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Nobile, Philipp Grohs, "Robust and
   Fast Training via Per-Sample Clipping", arXiv:2605.02701, https://arxiv.org/abs/2605.02701.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02701.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Intended-Domain Non-Vacuity Witnesses and Source Discrepancy Counterexamples

This module provides:
1. **Non-vacuity witness on a genuine non-degenerate smooth optimization problem**: instantiates
   `OracleAssumptions` on the smooth pseudo-Huber objective `F(x) = √(1 + ‖x‖^2) - 1` over
   `EuclideanSpace ℝ (Fin 2)` with symmetric nonzero stochastic gradient noise (`p = 3/2`, `σ = 2`,
   `L = 2`, `FStar = 0`, `Δ₁ = √2 - 1 > 0`), confirming joint satisfiability of the standing
   hypotheses of `Theorem 3.1`, `Corollary 3.2`, `Theorem 3.3`, `Corollary 3.4`, and `Remark 3.5`.
2. **Compiling counterexample for `Corollary 3.4`**:
   constructs a 1-smooth deterministic oracle satisfying `OracleAssumptions` (`L = 1`, `σ = 1`,
   `p = 101/100`, `Δ₁ > 0`, `T = 1`, `δ = exp(-1/100)`) where the literal displayed bound
   `(3 + 49 (log(δ⁻¹) + log(T)))^{2(p-1)/p} (Δ₁ L / T)` from line 320 of `neurips_2026.tex`
   is strictly violated on every sample realization, whereas the repaired bound
   `(4 + 49 (log(δ⁻¹) + log(T) + 1/4)^{2(p-1)/p}) (Δ₁ L / T)` holds.

## Main declarations

- `pseudoHuber`: smooth objective `F(x) = √(1 + ‖x‖^2) - 1` on `EuclideanSpace ℝ (Fin d)`.
- `exists_nontrivial_psClipSGD_witness`: joint satisfiability of `OracleAssumptions` with `d = 2`,
  `0 < initGap`, and strictly positive stochastic gradient noise moment.
- `corollary_3_4_literal_rhs_false`: compiling counterexample disproving the literal displayed
  right-hand side of `Corollary 3.4` under
  `OracleAssumptions`.

## Source correspondence

- `neurips_2026.tex`:
  - `Assumptions 2.1`:
    `exists_nontrivial_psClipSGD_witness`.
  - `Corollary 3.4` (lines 317–323):
    `corollary_3_4_literal_rhs_false`.

## Formalization Notes

- At `neurips_2026.tex`, line 320 (`Corollary 3.4`), the
  displayed upper bound `(3 + 49 (log(δ⁻¹) + log(T)))^{2(p-1)/p} (Δ₁ L / T)` is strictly smaller
  than `(1 / T) ∑_{t < T} ‖∇F(x_t)‖^2` when `T = 1`, `p = 101 / 100`, `δ = exp(-1 / 100)`,
  `L = 1`, and `F(x) = √(1 + ‖x‖^2) - 1` initialized at `x₁ = (1 / 10) e₀`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_02701

/-! ### 1. Smooth Pseudo-Huber Objective `F(x) = √(1 + ‖x‖^2) - 1` -/

/-- Smooth pseudo-Huber objective `F(x) = √(1 + ‖x‖^2) - 1` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose, nolint defsWithUnderscore]
def pseudoHuber (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (1 + ‖x‖ ^ 2) - 1

theorem pseudoHuber_nonneg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ pseudoHuber d x := by
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
  have h2 : (1 : ℝ) ≤ Real.sqrt (1 + ‖x‖ ^ 2) := by
    simp [h1]
  dsimp [pseudoHuber]
  linarith

theorem hasGradientAt_pseudoHuber (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (pseudoHuber d) ((Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x) x := by
  have hid : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    hasFDerivAt_id x
  have h_inner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫ from
      funext fun y ↦ (real_inner_self_eq_norm_sq y).symm]
    refine (hid.inner ℝ hid).congr_fderiv ?_
    ext v
    simp [real_inner_comm, two_mul]
  have h_quad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x :=
    h_inner.const_add 1
  have h_pos : 1 + ‖x‖ ^ 2 ≠ 0 := by positivity
  have h_sqrt : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (1 + ‖y‖ ^ 2))
      ((1 / (2 * Real.sqrt (1 + ‖x‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ x)) x :=
    h_quad.sqrt h_pos
  have h_sub : HasFDerivAt (pseudoHuber d)
      ((1 / (2 * Real.sqrt (1 + ‖x‖ ^ 2))) • ((2 : ℝ) • innerSL ℝ x)) x :=
    h_sqrt.sub_const 1
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h_sub.congr_fderiv ?_
  ext v
  change ((1 / (2 * Real.sqrt (1 + ‖x‖ ^ 2))) • 2 • innerSL ℝ x) v =
    (innerSL ℝ ((Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x)) v
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul]
  have hs_ne : Real.sqrt (1 + ‖x‖ ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  field_simp

theorem differentiable_pseudoHuber (d : ℕ) : Differentiable ℝ (pseudoHuber d) :=
  fun x ↦ (hasGradientAt_pseudoHuber d x).differentiableAt

theorem gradient_pseudoHuber (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (pseudoHuber d) x = (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x :=
  (hasGradientAt_pseudoHuber d x).gradient

theorem norm_gradient_pseudoHuber_le_one (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (pseudoHuber d) x‖ ≤ 1 := by
  rw [gradient_pseudoHuber, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  have hs_pos : 0 < Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hx_le : ‖x‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := by
    calc
      ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
      _ ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
  rw [inv_mul_eq_div, div_le_one hs_pos]
  exact hx_le

theorem gradient_pseudoHuber_two_lipschitz (d : ℕ) (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (pseudoHuber d) x₁ - gradient (pseudoHuber d) x₂‖ ≤ 2 * ‖x₁ - x₂‖ := by
  rw [gradient_pseudoHuber, gradient_pseudoHuber]
  set s₁ : ℝ := Real.sqrt (1 + ‖x₁‖ ^ 2)
  set s₂ : ℝ := Real.sqrt (1 + ‖x₂‖ ^ 2)
  have hs₁_ge : 1 ≤ s₁ := by simp [s₁]
  have hs₂_ge : 1 ≤ s₂ := by simp [s₂]
  have hs₁_pos : 0 < s₁ := by linarith
  have hs₂_pos : 0 < s₂ := by linarith
  have hs₁_sq : s₁ ^ 2 = 1 + ‖x₁‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hs₂_sq : s₂ ^ 2 = 1 + ‖x₂‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hx₂_le : ‖x₂‖ ≤ s₂ := by
    calc
      ‖x₂‖ = Real.sqrt (‖x₂‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x₂)).symm
      _ ≤ s₂ := Real.sqrt_le_sqrt (by linarith)
  have hs_diff : |s₂ - s₁| ≤ ‖x₁ - x₂‖ := by
    have h_prod : |s₂ - s₁| * (s₂ + s₁) = |‖x₂‖ - ‖x₁‖| * (‖x₂‖ + ‖x₁‖) := by
      rw [← abs_of_pos (by positivity : 0 < s₂ + s₁),
        ← abs_of_nonneg (by positivity : 0 ≤ ‖x₂‖ + ‖x₁‖), ← abs_mul, ← abs_mul]
      congr 1
      nlinarith [hs₁_sq, hs₂_sq]
    have h_sum_le : ‖x₂‖ + ‖x₁‖ ≤ s₂ + s₁ := by
      have hx₁_le : ‖x₁‖ ≤ s₁ := by
        calc
          ‖x₁‖ = Real.sqrt (‖x₁‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x₁)).symm
          _ ≤ s₁ := Real.sqrt_le_sqrt (by linarith)
      linarith
    have h1 : |s₂ - s₁| * (s₂ + s₁) ≤ ‖x₁ - x₂‖ * (s₂ + s₁) := by
      rw [h_prod]
      calc
        |‖x₂‖ - ‖x₁‖| * (‖x₂‖ + ‖x₁‖) ≤ ‖x₂ - x₁‖ * (s₂ + s₁) :=
          mul_le_mul (abs_norm_sub_norm_le x₂ x₁) h_sum_le (by positivity) (norm_nonneg _)
        _ = ‖x₁ - x₂‖ * (s₂ + s₁) := by rw [norm_sub_rev]
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hdecomp : s₁⁻¹ • x₁ - s₂⁻¹ • x₂ = s₁⁻¹ • (x₁ - x₂) + (s₁⁻¹ - s₂⁻¹) • x₂ := by
    rw [smul_sub, sub_smul]
    abel
  rw [hdecomp]
  have h_inv_diff : |s₁⁻¹ - s₂⁻¹| = |s₂ - s₁| / (s₁ * s₂) := by
    have hs₁_ne : s₁ ≠ 0 := hs₁_pos.ne'
    have hs₂_ne : s₂ ≠ 0 := hs₂_pos.ne'
    have h_eq : s₁⁻¹ - s₂⁻¹ = (s₂ - s₁) / (s₁ * s₂) := by field_simp
    rw [h_eq, abs_div, abs_of_pos (mul_pos hs₁_pos hs₂_pos)]
  have h_term1 : ‖s₁⁻¹ • (x₁ - x₂)‖ ≤ ‖x₁ - x₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs₁_pos.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hs₁_ge)
  have h_term2 : ‖(s₁⁻¹ - s₂⁻¹) • x₂‖ ≤ ‖x₁ - x₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, h_inv_diff]
    calc
      |s₂ - s₁| / (s₁ * s₂) * ‖x₂‖ ≤ |s₂ - s₁| / (1 * s₂) * s₂ := by
        refine mul_le_mul ?_ hx₂_le (norm_nonneg _) (by positivity)
        exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_right hs₁_ge hs₂_pos.le)
      _ = |s₂ - s₁| := by rw [one_mul, div_mul_cancel₀ _ hs₂_pos.ne']
      _ ≤ ‖x₁ - x₂‖ := hs_diff
  exact (norm_add_le _ _).trans (by linarith)

private lemma gradient_pseudoHuber_one_lipschitz_dim1 (x₁ x₂ : EuclideanSpace ℝ (Fin 1)) :
    ‖gradient (pseudoHuber 1) x₁ - gradient (pseudoHuber 1) x₂‖ ≤ 1 * ‖x₁ - x₂‖ := by
  let φ : ℝ → ℝ := fun t ↦ t * (Real.sqrt (1 + t ^ 2))⁻¹
  have hφ_deriv : ∀ t : ℝ,
      HasDerivAt φ (((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))⁻¹) t := by
    intro t
    have hq : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add 1
    have hpos : 1 + t ^ 2 ≠ 0 := by positivity
    have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2))
        (2 * t / (2 * Real.sqrt (1 + t ^ 2))) t :=
      hq.sqrt hpos
    have hs_ne : Real.sqrt (1 + t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hinv : HasDerivAt (fun s : ℝ ↦ (Real.sqrt (1 + s ^ 2))⁻¹)
        (-(2 * t / (2 * Real.sqrt (1 + t ^ 2))) / (Real.sqrt (1 + t ^ 2)) ^ 2) t :=
      hsqrt.inv hs_ne
    refine ((hasDerivAt_id t).mul hinv).congr_deriv ?_
    have hsq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
    have h1_ne : 1 + t ^ 2 ≠ 0 := by positivity
    dsimp
    rw [hsq]
    field_simp
    ring
  have hφ_lip : ‖φ (x₁ 0) - φ (x₂ 0)‖ ≤ 1 * ‖x₁ 0 - x₂ 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt) (fun t _ ↦ ?_) convex_univ
      (Set.mem_univ _) (Set.mem_univ _)
    have h1 : (1 : ℝ) ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg t]
    have h2 : (1 : ℝ) ≤ Real.sqrt (1 + t ^ 2) := by
      simp [h1]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
    exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le h1 h2)
  have h_grad_eq : ∀ x : EuclideanSpace ℝ (Fin 1),
      gradient (pseudoHuber 1) x = EuclideanSpace.single 0 (φ (x 0)) := by
    intro x
    ext i
    fin_cases i
    have hnorm : ‖x‖ = |x 0| := by
      rw [EuclideanSpace.norm_eq]
      simp [Finset.univ_unique, Real.sqrt_sq_eq_abs]
    simp [gradient_pseudoHuber, EuclideanSpace.single, φ, hnorm, sq_abs]
    ring
  have h_single_diff :
      EuclideanSpace.single (0 : Fin 1) (φ (x₁ 0)) - EuclideanSpace.single 0 (φ (x₂ 0)) =
        EuclideanSpace.single 0 (φ (x₁ 0) - φ (x₂ 0)) := by
    ext (i : Fin 1)
    fin_cases i
    simp [EuclideanSpace.single]
  rw [h_grad_eq x₁, h_grad_eq x₂, h_single_diff, PiLp.norm_single]
  have h0_le : ‖x₁ 0 - x₂ 0‖ ≤ ‖x₁ - x₂‖ := by
    simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x₁ - x₂) 0
  linarith

/-! ### 2. Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` with Nonzero Noise -/

private lemma integrable_two_point_dirac {E F : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [NormedAddCommGroup F] (a b : E) {g : E → F} :
    Integrable g (((1 / 2 : ℝ≥0) • Measure.dirac a) + ((1 / 2 : ℝ≥0) • Measure.dirac b)) :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top)

private lemma integral_two_point_dirac {E F : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (a b : E) (g : E → F) :
    ∫ z, g z ∂(((1 / 2 : ℝ≥0) • Measure.dirac a) + ((1 / 2 : ℝ≥0) • Measure.dirac b)) =
      (1 / 2 : ℝ) • g a + (1 / 2 : ℝ) • g b := by
  have ha : Integrable g ((1 / 2 : ℝ≥0) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have hb : Integrable g ((1 / 2 : ℝ≥0) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure ha hb, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    integral_dirac, integral_dirac]
  simp only [NNReal.smul_def, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]

/-- **Intended-domain non-vacuity witness.** On `EuclideanSpace ℝ (Fin 2)` (`d = 2`), the smooth
pseudo-Huber objective `F(x) = √(1 + ‖x‖^2) - 1` with symmetric two-point stochastic gradient noise
`gradF x ξ = ∇F(x) + ξ` (`ξ ∈ {+e₀, -e₀}` with probability `1/2` each) satisfies all conditions of
`OracleAssumptions` (`p = 3/2`, `σ = 2`, `L = 2`, `FStar = 0`) with strictly positive initialization
gap `Δ₁ = √2 - 1 > 0` and strictly positive noise `p`-th moment `𝔼[‖ξ‖^p] = 1 > 0`. -/
theorem exists_nontrivial_psClipSGD_witness :
    ∃ (𝒟 : Measure (EuclideanSpace ℝ (Fin 2)))
      (gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₁ : EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure 𝒟 ∧
      OracleAssumptions 𝒟 (pseudoHuber 2) gradF (3 / 2) 2 2 0 ∧
      0 < initGap (pseudoHuber 2) 0 x₁ ∧
      0 < ∫ z, ‖z‖ ^ (3 / 2 : ℝ) ∂𝒟 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let 𝒟 : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ((1 / 2 : ℝ≥0) • Measure.dirac e₀) + ((1 / 2 : ℝ≥0) • Measure.dirac (-e₀))
  have h𝒟_prob : IsProbabilityMeasure 𝒟 := by
    refine ⟨?_⟩
    simp [𝒟, ENNReal.inv_two_add_inv_two]
  let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x z ↦ gradient (pseudoHuber 2) x + z
  have hgradF_cont : Continuous (Function.uncurry gradF) := by
    have hg_eq : gradient (pseudoHuber 2) =
        fun x ↦ (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x :=
      funext (gradient_pseudoHuber 2)
    have hg_cont : Continuous (gradient (pseudoHuber 2)) := by
      rw [hg_eq]
      exact ((Real.continuous_sqrt.comp (continuous_const.add
        (continuous_norm.pow 2))).inv₀ fun x ↦
          Real.sqrt_ne_zero'.mpr (by dsimp; positivity)).smul
        continuous_id
    exact (hg_cont.comp continuous_fst).add continuous_snd
  have hass : OracleAssumptions 𝒟 (pseudoHuber 2) gradF (3 / 2) 2 2 0 := by
    refine
      { hp_gt := by norm_num
        hp_le := by norm_num
        hσ_pos := by norm_num
        hL_pos := by norm_num
        hF_diff := differentiable_pseudoHuber 2
        hF_smooth := gradient_pseudoHuber_two_lipschitz 2
        hF_bdd := pseudoHuber_nonneg 2
        hgrad_meas := hgradF_cont.measurable
        hgrad_moment_int := fun _ ↦ integrable_two_point_dirac e₀ (-e₀)
        hgrad_unbiased := fun x ↦ ?_
        hgrad_moment := fun x ↦ ?_ }
    · rw [integral_two_point_dirac e₀ (-e₀)]
      dsimp [gradF]
      module
    · rw [integral_two_point_dirac e₀ (-e₀)]
      have h_plus : ‖gradF x e₀‖ ≤ 2 := by
        calc
          ‖gradient (pseudoHuber 2) x + e₀‖ ≤ ‖gradient (pseudoHuber 2) x‖ + ‖e₀‖ := norm_add_le _ _
          _ ≤ 1 + 1 := add_le_add (norm_gradient_pseudoHuber_le_one 2 x) he₀_norm.le
          _ = 2 := by norm_num
      have h_minus : ‖gradF x (-e₀)‖ ≤ 2 := by
        calc
          ‖gradient (pseudoHuber 2) x + -e₀‖ ≤ ‖gradient (pseudoHuber 2) x‖ + ‖-e₀‖ :=
            norm_add_le _ _
          _ ≤ 1 + 1 := by
            rw [norm_neg, he₀_norm]
            exact add_le_add (norm_gradient_pseudoHuber_le_one 2 x) le_rfl
          _ = 2 := by norm_num
      have hp1 : ‖gradF x e₀‖ ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) h_plus (by norm_num)
      have hp2 : ‖gradF x (-e₀)‖ ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (norm_nonneg _) h_minus (by norm_num)
      simp only [smul_eq_mul]
      linarith
  refine ⟨𝒟, gradF, e₀, h𝒟_prob, hass, ?_, ?_⟩
  · rw [initGap_def, sub_zero]
    dsimp [pseudoHuber]
    rw [he₀_norm]
    have hsqrt2 : (1 : ℝ) < Real.sqrt (1 + 1 ^ 2) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  · rw [integral_two_point_dirac e₀ (-e₀)]
    simp only [norm_neg, he₀_norm, Real.one_rpow, smul_eq_mul]
    norm_num

/-! ### 3. Compiling Counterexample for `Corollary 3.4` (`neurips_2026.tex`, line 320) -/

/-- **Counterexample to the literal displayed bound of `Corollary 3.4` (`neurips_2026.tex`,
lines 317–323).** For the `1`-smooth deterministic oracle on `F(x) = √(1 + ‖x‖^2) - 1` (`d = 1`,
`L = 1`, `FStar = 0`, `σ = 1`, `p = 101 / 100`) initialized at `x₁ = (1 / 10) e₀`, `T = 1`, and
`δ = exp(-1 / 100) ∈ (0, 1)`, every sample realization violates
`(1 / T) ∑_{t < T} ‖∇F(x_t)‖^2 ≤ (3 + 49 (log(δ⁻¹) + log(T)))^{2(p-1)/p} (Δ₁ L / T)`. -/
theorem corollary_3_4_literal_rhs_false :
    let p : ℝ := 101 / 100
    let σ : ℝ := 1
    let L : ℝ := 1
    let FStar : ℝ := 0
    let T : ℕ := 1
    let δ : ℝ := Real.exp (-1 / 100)
    let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 10 : ℝ)
    let 𝒟 : Measure Unit := Measure.dirac ()
    let gradF : EuclideanSpace ℝ (Fin 1) → Unit → EuclideanSpace ℝ (Fin 1) :=
      fun x _ ↦ gradient (pseudoHuber 1) x
    let η : ℕ → ℝ := fun _ ↦ 1 / (2 * L)
    let n : ℕ := Nat.ceil (max 1 ((σ ^ 2 * (T : ℝ) / (initGap (pseudoHuber 1) FStar x₁ * L)) ^
      (p / (2 * (p - 1)))))
    let α : ℝ := σ / (Real.log (1 / δ) + 1 / 4) ^ (1 / p)
    OracleAssumptions 𝒟 (pseudoHuber 1) gradF p σ L FStar ∧
      0 < δ ∧ δ < 1 ∧ 0 < initGap (pseudoHuber 1) FStar x₁ ∧
      ∀ (samples : ℕ → Fin n → Unit),
        (3 + 49 * (Real.log δ⁻¹ + Real.log T)) ^ (2 * (p - 1) / p) *
          (initGap (pseudoHuber 1) FStar x₁ * L / (T : ℝ)) <
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ‖gradient (pseudoHuber 1) (psClipSGDIterate gradF α p η x₁ samples t)‖ ^ 2 := by
  intro p σ L FStar T δ x₁ 𝒟 gradF η n α
  have hx₁_norm : ‖x₁‖ = 1 / 10 := by
    simp [x₁]
  have hgradF_cont : Continuous (Function.uncurry gradF) := by
    have hg_eq : gradient (pseudoHuber 1) =
        fun x ↦ (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x :=
      funext (gradient_pseudoHuber 1)
    have hg_cont : Continuous (gradient (pseudoHuber 1)) := by
      rw [hg_eq]
      exact ((Real.continuous_sqrt.comp (continuous_const.add
        (continuous_norm.pow 2))).inv₀ fun x ↦
          Real.sqrt_ne_zero'.mpr (by dsimp; positivity)).smul
        continuous_id
    exact hg_cont.comp continuous_fst
  have hass : OracleAssumptions 𝒟 (pseudoHuber 1) gradF p σ L FStar :=
    { hp_gt := by norm_num [p]
      hp_le := by norm_num [p]
      hσ_pos := by norm_num [σ]
      hL_pos := by norm_num [L]
      hF_diff := differentiable_pseudoHuber 1
      hF_smooth := gradient_pseudoHuber_one_lipschitz_dim1
      hF_bdd := pseudoHuber_nonneg 1
      hgrad_meas := hgradF_cont.measurable
      hgrad_moment_int := fun _ ↦ integrable_dirac (by simp)
      hgrad_unbiased := fun x ↦ by
        dsimp [𝒟]
        rw [integral_dirac]
      hgrad_moment := fun x ↦ by
        dsimp [𝒟]
        rw [integral_dirac]
        dsimp [gradF, σ, p]
        rw [Real.one_rpow]
        exact Real.rpow_le_one (norm_nonneg _) (norm_gradient_pseudoHuber_le_one 1 x)
          (by norm_num) }
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_lt_one : δ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hΔ_pos : 0 < initGap (pseudoHuber 1) FStar x₁ := by
    rw [initGap_def]
    dsimp [pseudoHuber, FStar]
    rw [hx₁_norm]
    have h1 : (1 : ℝ) < Real.sqrt (1 + (1 / 10 : ℝ) ^ 2) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  refine ⟨hass, hδ_pos, hδ_lt_one, hΔ_pos, fun samples ↦ ?_⟩
  simp only [T, Finset.range_one, Finset.sum_singleton, psClipSGDIterate_zero, Nat.cast_one,
    inv_one, one_mul, div_one, Real.log_one, add_zero]
  have h_log_δ : Real.log δ⁻¹ = 1 / 100 := by
    dsimp [δ]
    rw [← Real.exp_neg, Real.log_exp]
    ring
  have h_base : 3 + 49 * Real.log δ⁻¹ = 349 / 100 := by
    rw [h_log_δ]; norm_num
  have h_exp : 2 * (p - 1) / p = 2 / 101 := by norm_num [p]
  have h_pow_lt : (3 + 49 * Real.log δ⁻¹) ^ (2 * (p - 1) / p) < 3 / 2 := by
    rw [h_base, h_exp]
    have h_rpow : ((349 / 100 : ℝ) ^ (2 / 101 : ℝ)) ^ (101 : ℝ) = (349 / 100 : ℝ) ^ (2 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    have h_lt_pow : ((349 / 100 : ℝ) ^ (2 / 101 : ℝ)) ^ (101 : ℝ) < (3 / 2 : ℝ) ^ (101 : ℝ) := by
      rw [h_rpow]
      norm_num
    by_contra h_ge
    push Not at h_ge
    have h_mono := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) h_ge
      (by norm_num : (0 : ℝ) ≤ 101)
    linarith
  have hΔ_lt : initGap (pseudoHuber 1) FStar x₁ * L < 1 / 200 := by
    rw [initGap_def]
    dsimp [pseudoHuber, FStar, L]
    rw [hx₁_norm, mul_one]
    have hsqrt_lt : Real.sqrt (1 + (1 / 10 : ℝ) ^ 2) < 201 / 200 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 201 / 200)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hlhs : ‖gradient (pseudoHuber 1) x₁‖ ^ 2 = 1 / 101 := by
    rw [gradient_pseudoHuber, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      hx₁_norm, mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h_prod_lt :
      (3 + 49 * Real.log δ⁻¹) ^ (2 * (p - 1) / p) * (initGap (pseudoHuber 1) FStar x₁ * L) <
        (3 / 2) * (1 / 200) :=
    mul_lt_mul'' h_pow_lt hΔ_lt
      (Real.rpow_nonneg (by rw [h_base]; norm_num) _) (by positivity)
  rw [hlhs]
  exact h_prod_lt.trans_le (by norm_num)

end Papers.arxiv_2605_02701

end

end
