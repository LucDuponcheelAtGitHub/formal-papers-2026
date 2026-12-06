module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroaki Nishikawa, "On Robust Alpha-Damping
   Viscous Scheme", arXiv:2608.17664, https://arxiv.org/abs/2608.17664. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17664.OneDimDiffusionScheme
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Fourier Stability Analysis of the Implicit Defect-Correction Solver

This module formalizes the one-dimensional Fourier stability analysis of the implicit
defect-correction solver for the alpha-damping viscous diffusion scheme (`arXiv:2608.17664`,
Section 3):

1. **Implicit defect-correction linearized system and complex operators**: `jacobianOp1D`,
   `IsDefectCorrectionStep1D`, and complex-valued operators on `ℤ → ℂ` (`jacobianOp1DC`,
   `fluxDiff1DC`, `fluxDiffQuad1DC`, `fluxDiffUnreconNoGrad1DC`, `fluxDiffUnreconWithGrad1DC`),
   bridged both to `OneDimDiffusionScheme` on real inputs and to
   `h • NumericalAnalysis.symmetricDiffComb`.
2. **Fourier mode action and exact Fourier symbols**: complex grid modes `fourierMode1D` and
   cell-center shifted modes `fourierModeShift1D`, exact symbols `lambdaLHS`, `lambdaRHSLin`,
   `lambdaRHSQuad`, `lambdaRHSUnreconNoGrad`, and `lambdaRHSUnreconWithGrad`, eigenfunction
   identities, bridges to `NumericalAnalysis.diffusionSymbol`, and the real-exponential witness
   `realExpMode1D`.
3. **Mode updates and simplified amplification factors**: exact one-step update formulas for
   complex Fourier modes and real cosine modes under `IsDefectCorrectionStep1D`, and exact
   simplifications of $1 - \lambda_{\mathrm{RHS}} / \lambda_{\mathrm{LHS}}$ on $(0, \pi]$ to
   `ampLin`, `ampQuad`, `ampUnreconNoGrad`, and `ampUnreconWithGrad`.
4. **Stability criteria, parameter benchmarks, and $h$-ellipticity**: the same-sign ratio
   criterion `abs_one_sub_div_lt_one_of_same_sign`, sharp stability characterizations on $[0, \pi]$
   and $(0, \pi]$, convex-combination bounds, $\alpha = 4/3$ and quadratic stabilization
   benchmarks, $h$-ellipticity equivalence `isHEllipticSymbol_alphaLinearWeights_iff`
   ($0 < \alpha$), unreconstructed stability thresholds, and witnesses for source discrepancies.

## Main declarations

* `jacobianOp1D`, `IsDefectCorrectionStep1D`, `jacobianOp1DC`, `fluxDiff1DC`,
  `fluxDiffQuad1DC`, `fluxDiffUnreconNoGrad1DC`, `fluxDiffUnreconWithGrad1DC`.
* `fourierMode1D`, `fourierModeShift1D`, `realExpMode1D`, `lambdaLHS`, `lambdaRHSLin`,
  `lambdaRHSQuad`, `lambdaRHSQuadPrinted`, `lambdaRHSUnreconNoGrad`, `lambdaRHSUnreconWithGrad`.
* `ampLin`, `ampQuad`, `ampUnreconNoGrad`, `ampUnreconWithGrad`.
* `abs_one_sub_div_lt_one_of_same_sign`, `not_stable_at_alpha_zero_despite_lt`,
  `stable_ampLin_iff`, `ampLin_abs_le_max`, `stable_ampLin_four_thirds_iff`,
  `stable_ampLin_four_thirds_Icc_iff`, `ampLin_zero_alpha_abs_le_one`,
  `stable_ampQuad_iff`, `isHEllipticSymbol_alphaLinearWeights_iff`,
  `stable_ampUnreconNoGrad_iff`.

## Source correspondence

`main.tex` (`arXiv:2608.17664`, Section 3):
* Defect-correction update and Fourier symbols: `jacobianOp1D`, `IsDefectCorrectionStep1D`,
  `fourierMode1D`, `fourierModeShift1D`, `lambdaLHS`, `lambdaRHSLin`, `ampLin`,
  `one_sub_div_lambdaLHS_eq_ampLin`, `abs_one_sub_div_lt_one_of_same_sign`, `stable_ampLin_iff`,
  `stable_ampLin_four_thirds_iff`, `stable_ampLin_four_thirds_Icc_iff`.
* Quadratic reconstruction, zero-damping, and unreconstructed schemes: `lambdaRHSQuad`, `ampQuad`,
  `one_sub_div_lambdaLHS_eq_ampQuad`, `stable_ampQuad_iff`, `ampQuad_four_thirds_three_fifths_le`,
  `not_stable_at_alpha_zero_despite_lt`, `ampLin_zero_alpha_abs_le_one`,
  `isHEllipticSymbol_alphaLinearWeights_iff`, `lambdaRHSUnreconNoGrad`, `ampUnreconNoGrad`,
  `stable_ampUnreconNoGrad_iff`.

## Formalization Notes

1. `arXiv:2608.17664` Section 3 writes the Fourier mode as the real exponential
   $U_0 \exp(x \beta / h)$ rather than the complex wave $U_0 \exp(i x \beta / h)$. On the real
   exponential `realExpMode1D`, `jacobianOp1D` has positive eigenvalue
   $2 \alpha_{\mathrm{Jac}}(\cosh \beta - 1) / h$ at $\beta = \pi$ instead of
   $\lambda_{\mathrm{LHS}}$ (`jacobianOp1D_realExpMode`, `realExpMode1D_eigenvalue_pos_at_pi`).
2. `arXiv:2608.17664` Section 3 prints the quadratic-reconstruction residual symbol with
   denominator $h$ instead of $2h$. The printed formula `lambdaRHSQuadPrinted` equals
   $2 \lambda_{\mathrm{RHS}}^{\mathrm{quad}}$ and yields amplification magnitude $11/9 > 1$ at
   $\alpha = 4/3$, $\alpha_{\mathrm{Jac}} = 3/5$, $\beta = \pi$
   (`lambdaRHSQuadPrinted_erratum_witness`), whereas the true quadratic symbol `lambdaRHSQuad`
   gives $|s(\beta)| \le 2/3 < 1$ on $[0, \pi]$.
3. `arXiv:2608.17664` Section 3 states that $|\lambda_{\mathrm{RHS}}| < |\lambda_{\mathrm{LHS}}|$
   implies stability without requiring nonzero same-sign symbols; at $\alpha = 0$,
   $\alpha_{\mathrm{Jac}} = 4/3$, the strict inequality holds on $(0, \pi]$ yet
   `ampLin 0 (4 / 3) Real.pi = 1` (`not_stable_at_alpha_zero_despite_lt`).
4. Retaining the averaged central gradient with the unreconstructed jump (`ampUnreconWithGrad`)
   gives amplification factor $-23/12$ at $\alpha = 1$, $\alpha_{\mathrm{Jac}} = 3/5 > 1/2$,
   $\beta = \pi / 3$ (`ampUnreconWithGrad_erratum_witness`).
-/

public section

open Set PaperLib

namespace Papers.arxiv_2608_17664

/-! ### 1. 1D Implicit Defect-Correction Linearized System and Complex Operators -/

/-- Left-hand-side tridiagonal Jacobian operator of the 1D implicit defect-correction solver:
`(α_Jac / h) * du (j - 1) - (2 * α_Jac / h) * du j + (α_Jac / h) * du (j + 1)`. -/
noncomputable def jacobianOp1D (α_Jac h : ℝ) (du : ℤ → ℝ) (j : ℤ) : ℝ :=
  (α_Jac / h) * du (j - 1) - (2 * α_Jac / h) * du j + (α_Jac / h) * du (j + 1)

theorem jacobianOp1D_def (α_Jac h : ℝ) (du : ℤ → ℝ) (j : ℤ) :
    jacobianOp1D α_Jac h du j =
      (α_Jac / h) * du (j - 1) - (2 * α_Jac / h) * du j + (α_Jac / h) * du (j + 1) := by rfl

@[simp, grind =]
theorem jacobianOp1D_apply (α_Jac h : ℝ) (du : ℤ → ℝ) (j : ℤ) :
    jacobianOp1D α_Jac h du j =
      (α_Jac / h) * du (j - 1) - (2 * α_Jac / h) * du j + (α_Jac / h) * du (j + 1) := by rfl

/-- `jacobianOp1D` equals the difference of adjacent unreconstructed no-gradient fluxes. -/
theorem jacobianOp1D_eq_alphaFluxUnreconNoGrad_diff (α_Jac h : ℝ) (du : ℤ → ℝ) (j : ℤ) :
    jacobianOp1D α_Jac h du j =
      alphaFluxUnreconNoGrad1D α_Jac h du j - alphaFluxUnreconNoGrad1D α_Jac h du (j - 1) := by
  simp only [jacobianOp1D_apply, alphaFluxUnreconNoGrad1D_apply, show j - 1 + 1 = j by ring]
  ring

/-- `jacobianOp1D` equals `h * α_Jac * centralDiffSecond1D h du j` whenever `h ≠ 0`. -/
theorem jacobianOp1D_eq_h_mul_centralDiffSecond1D (α_Jac : ℝ) {h : ℝ} (hh : h ≠ 0)
    (du : ℤ → ℝ) (j : ℤ) :
    jacobianOp1D α_Jac h du j = h * (α_Jac * centralDiffSecond1D h du j) := by
  simp only [jacobianOp1D_apply, centralDiffSecond1D_apply]
  field_simp [hh]
  ring

/-- Bridge from `jacobianOp1D` to `h * NumericalAnalysis.symmetricDiffComb`. -/
theorem jacobianOp1D_eq_h_mul_symmetricDiffComb (α_Jac h : ℝ) (du : ℤ → ℝ) (j : ℤ) :
    jacobianOp1D α_Jac h du j =
      h * NumericalAnalysis.symmetricDiffComb 1 (fun _ ↦ α_Jac) h du j := by
  by_cases hh : h = 0
  · subst hh; simp [jacobianOp1D_apply]
  · rw [NumericalAnalysis.symmetricDiffComb_apply, Finset.Icc_self, Finset.sum_singleton]
    simp only [jacobianOp1D_apply, Nat.cast_one, one_pow, div_one, smul_eq_mul]
    field_simp [hh]
    ring

/-- One step of the 1D implicit defect-correction solver on `3 ≤ j ≤ N - 2` with linear residual
and `uNext k = u k + du k` for all `k : ℤ` (`du = 0` at `k = 2, N - 1` for fixed BCs, and
`du k = (s - 1) * u k` across `ℤ` for Fourier modes). -/
def IsDefectCorrectionStep1D (α α_Jac : ℝ) (N : ℕ) (f : ℝ → ℝ) (u uNext : ℤ → ℝ) : Prop :=
  ∃ du : ℤ → ℝ,
    (∀ k : ℤ, uNext k = u k + du k) ∧
      ∀ j : ℤ, 3 ≤ j → j ≤ (N : ℤ) - 2 →
        jacobianOp1D α_Jac (gridStep1D N) du j =
          -residual1D f (alphaFlux1D α (gridStep1D N))
            (fun k : ℤ ↦ ((k : ℝ) - 1 / 2) * gridStep1D N) (gridStep1D N) u j

theorem isDefectCorrectionStep1D_def (α α_Jac : ℝ) (N : ℕ) (f : ℝ → ℝ) (u uNext : ℤ → ℝ) :
    IsDefectCorrectionStep1D α α_Jac N f u uNext =
      ∃ du : ℤ → ℝ,
        (∀ k : ℤ, uNext k = u k + du k) ∧
          ∀ j : ℤ, 3 ≤ j → j ≤ (N : ℤ) - 2 →
            jacobianOp1D α_Jac (gridStep1D N) du j =
              -residual1D f (alphaFlux1D α (gridStep1D N))
                (fun k : ℤ ↦ ((k : ℝ) - 1 / 2) * gridStep1D N) (gridStep1D N) u j := by rfl

theorem isDefectCorrectionStep1D_iff (α α_Jac : ℝ) (N : ℕ) (f : ℝ → ℝ) (u uNext : ℤ → ℝ) :
    IsDefectCorrectionStep1D α α_Jac N f u uNext ↔
      ∃ du : ℤ → ℝ,
        (∀ k : ℤ, uNext k = u k + du k) ∧
          ∀ j : ℤ, 3 ≤ j → j ≤ (N : ℤ) - 2 →
            jacobianOp1D α_Jac (gridStep1D N) du j =
              -residual1D f (alphaFlux1D α (gridStep1D N))
                (fun k : ℤ ↦ ((k : ℝ) - 1 / 2) * gridStep1D N) (gridStep1D N) u j := Iff.rfl

/-- Subtraction form of `IsDefectCorrectionStep1D`. -/
theorem isDefectCorrectionStep1D_iff_sub (α α_Jac : ℝ) (N : ℕ) (f : ℝ → ℝ) (u uNext : ℤ → ℝ) :
    IsDefectCorrectionStep1D α α_Jac N f u uNext ↔
      ∀ j : ℤ, 3 ≤ j → j ≤ (N : ℤ) - 2 →
        jacobianOp1D α_Jac (gridStep1D N) (fun k ↦ uNext k - u k) j =
          -residual1D f (alphaFlux1D α (gridStep1D N))
            (fun k : ℤ ↦ ((k : ℝ) - 1 / 2) * gridStep1D N) (gridStep1D N) u j :=
  ⟨fun ⟨du, hdu, hjac⟩ ↦ (funext fun k ↦ eq_sub_of_add_eq' (hdu k).symm :
      du = fun k ↦ uNext k - u k) ▸ hjac,
    fun h ↦ ⟨fun k ↦ uNext k - u k, fun _ ↦ (add_sub_cancel _ _).symm, h⟩⟩

/-- Fixed-point characterization of `IsDefectCorrectionStep1D`. -/
theorem isDefectCorrectionStep1D_fixedPoint_iff (α α_Jac : ℝ) (N : ℕ) (f : ℝ → ℝ) (u : ℤ → ℝ) :
    IsDefectCorrectionStep1D α α_Jac N f u u ↔
      ∀ j : ℤ, 3 ≤ j → j ≤ (N : ℤ) - 2 →
        residual1D f (alphaFlux1D α (gridStep1D N))
          (fun k : ℤ ↦ ((k : ℝ) - 1 / 2) * gridStep1D N) (gridStep1D N) u j = 0 := by
  rw [isDefectCorrectionStep1D_iff_sub]
  refine forall₃_congr fun _ _ _ ↦ ?_
  simp only [jacobianOp1D_apply, sub_self, mul_zero, add_zero, zero_eq_neg]

/-- Any exact discrete root on interior cells `3 ≤ j ≤ N - 2` is a fixed point of
`IsDefectCorrectionStep1D`. -/
theorem isDefectCorrectionStep1D_fixed_of_residual_zero (α α_Jac : ℝ) (N : ℕ) (f : ℝ → ℝ)
    (u : ℤ → ℝ)
    (hres : ∀ j : ℤ, 3 ≤ j → j ≤ (N : ℤ) - 2 →
      residual1D f (alphaFlux1D α (gridStep1D N))
        (fun k : ℤ ↦ ((k : ℝ) - 1 / 2) * gridStep1D N) (gridStep1D N) u j = 0) :
    IsDefectCorrectionStep1D α α_Jac N f u u :=
  (isDefectCorrectionStep1D_fixedPoint_iff α α_Jac N f u).mpr hres

/-- Non-vacuity witness: on any grid with `N ≠ 0`, `u(x) = x ^ 2 / 2` and `f(x) = 1` give a
fixed point of `IsDefectCorrectionStep1D` for every `α` and `α_Jac`. -/
theorem isDefectCorrectionStep1D_quadratic_fixed (α α_Jac : ℝ) {N : ℕ} (hN : N ≠ 0) :
    let u : ℤ → ℝ := fun k ↦ (((k : ℝ) - 1 / 2) * gridStep1D N) ^ 2 / 2
    IsDefectCorrectionStep1D α α_Jac N (fun _ ↦ 1) u u := by
  intro u
  refine isDefectCorrectionStep1D_fixed_of_residual_zero α α_Jac N (fun _ ↦ 1) u ?_
  intro j _ _
  have hh : gridStep1D N ≠ 0 := gridStep1D_ne_zero hN
  rw [residual1D_alphaFlux1D_eq (fun _ ↦ 1) _ α hh]
  have hflux : alphaFluxDiff1D α (gridStep1D N) u j = 1 := by
    rw [alphaFluxDiff1D_eq_symmetricDiffComb α hh, NumericalAnalysis.symmetricDiffComb_apply,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : 1 ≠ 2)]
    simp only [u, alphaLinearWeights_apply, Nat.cast_one, Nat.cast_ofNat, smul_eq_mul,
      Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_ofNat]
    norm_num
    field_simp [hh]
    ring
  rw [hflux, sub_self, mul_zero]

/-- Complex-valued central first derivative `(u (j + 1) - u (j - 1)) / (2 * h)` on `ℤ → ℂ`. -/
noncomputable def centralDiffGrad1DC (h : ℝ) (u : ℤ → ℂ) (j : ℤ) : ℂ :=
  (u (j + 1) - u (j - 1)) / (2 * (h : ℂ))

theorem centralDiffGrad1DC_def (h : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    centralDiffGrad1DC h u j = (u (j + 1) - u (j - 1)) / (2 * (h : ℂ)) := by rfl

@[simp, grind =]
theorem centralDiffGrad1DC_apply (h : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    centralDiffGrad1DC h u j = (u (j + 1) - u (j - 1)) / (2 * (h : ℂ)) := by rfl

/-- Complex-valued linear-reconstruction alpha-damping flux at face `j + 1/2`. -/
noncomputable def alphaFlux1DC (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) : ℂ :=
  (centralDiffGrad1DC h u j + centralDiffGrad1DC h u (j + 1)) / 2 +
    ((α : ℂ) / (h : ℂ)) *
      ((u (j + 1) - ((h : ℂ) / 2) * centralDiffGrad1DC h u (j + 1)) -
        (u j + ((h : ℂ) / 2) * centralDiffGrad1DC h u j))

theorem alphaFlux1DC_def (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    alphaFlux1DC α h u j =
      (centralDiffGrad1DC h u j + centralDiffGrad1DC h u (j + 1)) / 2 +
        ((α : ℂ) / (h : ℂ)) *
          ((u (j + 1) - ((h : ℂ) / 2) * centralDiffGrad1DC h u (j + 1)) -
            (u j + ((h : ℂ) / 2) * centralDiffGrad1DC h u j)) := by rfl

@[simp, grind =]
theorem alphaFlux1DC_apply (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    alphaFlux1DC α h u j =
      (centralDiffGrad1DC h u j + centralDiffGrad1DC h u (j + 1)) / 2 +
        ((α : ℂ) / (h : ℂ)) *
          ((u (j + 1) - ((h : ℂ) / 2) * centralDiffGrad1DC h u (j + 1)) -
            (u j + ((h : ℂ) / 2) * centralDiffGrad1DC h u j)) := by rfl

/-- Complex-valued homogeneous residual flux difference `f_{j+1/2} - f_{j-1/2}` (with `1/h`
scaling) for the linear-reconstruction alpha-damping flux. -/
noncomputable def fluxDiff1DC (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) : ℂ :=
  alphaFlux1DC α h u j - alphaFlux1DC α h u (j - 1)

theorem fluxDiff1DC_def (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    fluxDiff1DC α h u j = alphaFlux1DC α h u j - alphaFlux1DC α h u (j - 1) := by rfl

@[simp, grind =]
theorem fluxDiff1DC_apply (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    fluxDiff1DC α h u j = alphaFlux1DC α h u j - alphaFlux1DC α h u (j - 1) := by rfl

/-- Complex-valued quadratic-reconstruction alpha-damping flux at face `j + 1/2`. -/
noncomputable def alphaFluxQuad1DC (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) : ℂ :=
  (centralDiffGrad1DC h u j + centralDiffGrad1DC h u (j + 1)) / 2 +
    ((α : ℂ) / (h : ℂ)) *
      ((u (j + 1) - ((h : ℂ) / 2) * centralDiffGrad1DC h u (j + 1) +
          (1 / 2 : ℂ) * ((u (j + 2) - 2 * u (j + 1) + u j) / (h : ℂ) ^ 2) *
            ((h : ℂ) / 2) ^ 2) -
        (u j + ((h : ℂ) / 2) * centralDiffGrad1DC h u j +
          (1 / 2 : ℂ) * ((u (j + 1) - 2 * u j + u (j - 1)) / (h : ℂ) ^ 2) *
            ((h : ℂ) / 2) ^ 2))

theorem alphaFluxQuad1DC_def (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    alphaFluxQuad1DC α h u j =
      (centralDiffGrad1DC h u j + centralDiffGrad1DC h u (j + 1)) / 2 +
        ((α : ℂ) / (h : ℂ)) *
          ((u (j + 1) - ((h : ℂ) / 2) * centralDiffGrad1DC h u (j + 1) +
              (1 / 2 : ℂ) * ((u (j + 2) - 2 * u (j + 1) + u j) / (h : ℂ) ^ 2) *
                ((h : ℂ) / 2) ^ 2) -
            (u j + ((h : ℂ) / 2) * centralDiffGrad1DC h u j +
              (1 / 2 : ℂ) * ((u (j + 1) - 2 * u j + u (j - 1)) / (h : ℂ) ^ 2) *
                ((h : ℂ) / 2) ^ 2)) := by rfl

@[simp, grind =]
theorem alphaFluxQuad1DC_apply (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    alphaFluxQuad1DC α h u j =
      (centralDiffGrad1DC h u j + centralDiffGrad1DC h u (j + 1)) / 2 +
        ((α : ℂ) / (h : ℂ)) *
          ((u (j + 1) - ((h : ℂ) / 2) * centralDiffGrad1DC h u (j + 1) +
              (1 / 2 : ℂ) * ((u (j + 2) - 2 * u (j + 1) + u j) / (h : ℂ) ^ 2) *
                ((h : ℂ) / 2) ^ 2) -
            (u j + ((h : ℂ) / 2) * centralDiffGrad1DC h u j +
              (1 / 2 : ℂ) * ((u (j + 1) - 2 * u j + u (j - 1)) / (h : ℂ) ^ 2) *
                ((h : ℂ) / 2) ^ 2)) := by rfl

/-- Complex-valued homogeneous residual flux difference `f_{j+1/2} - f_{j-1/2}` (with `1/h`
scaling) for the quadratic-reconstruction alpha-damping flux. -/
noncomputable def fluxDiffQuad1DC (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) : ℂ :=
  alphaFluxQuad1DC α h u j - alphaFluxQuad1DC α h u (j - 1)

theorem fluxDiffQuad1DC_def (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    fluxDiffQuad1DC α h u j = alphaFluxQuad1DC α h u j - alphaFluxQuad1DC α h u (j - 1) := by rfl

@[simp, grind =]
theorem fluxDiffQuad1DC_apply (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    fluxDiffQuad1DC α h u j = alphaFluxQuad1DC α h u j - alphaFluxQuad1DC α h u (j - 1) := by rfl

/-- Complex-valued homogeneous residual flux difference `f_{j+1/2} - f_{j-1/2}` for the
unreconstructed flux retaining the averaged central gradient. -/
noncomputable def fluxDiffUnreconWithGrad1DC (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) : ℂ :=
  ((centralDiffGrad1DC h u j + centralDiffGrad1DC h u (j + 1)) / 2 +
      ((α : ℂ) / (h : ℂ)) * (u (j + 1) - u j)) -
    ((centralDiffGrad1DC h u (j - 1) + centralDiffGrad1DC h u j) / 2 +
      ((α : ℂ) / (h : ℂ)) * (u j - u (j - 1)))

theorem fluxDiffUnreconWithGrad1DC_def (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    fluxDiffUnreconWithGrad1DC α h u j =
      ((centralDiffGrad1DC h u j + centralDiffGrad1DC h u (j + 1)) / 2 +
          ((α : ℂ) / (h : ℂ)) * (u (j + 1) - u j)) -
        ((centralDiffGrad1DC h u (j - 1) + centralDiffGrad1DC h u j) / 2 +
          ((α : ℂ) / (h : ℂ)) * (u j - u (j - 1))) := by rfl

@[simp, grind =]
theorem fluxDiffUnreconWithGrad1DC_apply (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    fluxDiffUnreconWithGrad1DC α h u j =
      ((centralDiffGrad1DC h u j + centralDiffGrad1DC h u (j + 1)) / 2 +
          ((α : ℂ) / (h : ℂ)) * (u (j + 1) - u j)) -
        ((centralDiffGrad1DC h u (j - 1) + centralDiffGrad1DC h u j) / 2 +
          ((α : ℂ) / (h : ℂ)) * (u j - u (j - 1))) := by rfl

/-- Complex-valued homogeneous residual flux difference `f_{j+1/2} - f_{j-1/2}` for the
unreconstructed no-gradient flux. -/
noncomputable def fluxDiffUnreconNoGrad1DC (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) : ℂ :=
  ((α : ℂ) / (h : ℂ)) * (u (j + 1) - u j) - ((α : ℂ) / (h : ℂ)) * (u j - u (j - 1))

theorem fluxDiffUnreconNoGrad1DC_def (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    fluxDiffUnreconNoGrad1DC α h u j =
      ((α : ℂ) / (h : ℂ)) * (u (j + 1) - u j) - ((α : ℂ) / (h : ℂ)) * (u j - u (j - 1)) := by rfl

@[simp, grind =]
theorem fluxDiffUnreconNoGrad1DC_apply (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    fluxDiffUnreconNoGrad1DC α h u j =
      ((α : ℂ) / (h : ℂ)) * (u (j + 1) - u j) - ((α : ℂ) / (h : ℂ)) * (u j - u (j - 1)) := by rfl

/-- Complex-valued tridiagonal Jacobian operator on `ℤ → ℂ`. -/
noncomputable def jacobianOp1DC (α_Jac h : ℝ) (du : ℤ → ℂ) (j : ℤ) : ℂ :=
  ((α_Jac : ℂ) / (h : ℂ)) * du (j - 1) -
    (2 * (α_Jac : ℂ) / (h : ℂ)) * du j + ((α_Jac : ℂ) / (h : ℂ)) * du (j + 1)

theorem jacobianOp1DC_def (α_Jac h : ℝ) (du : ℤ → ℂ) (j : ℤ) :
    jacobianOp1DC α_Jac h du j =
      ((α_Jac : ℂ) / (h : ℂ)) * du (j - 1) -
        (2 * (α_Jac : ℂ) / (h : ℂ)) * du j + ((α_Jac : ℂ) / (h : ℂ)) * du (j + 1) := by rfl

@[simp, grind =]
theorem jacobianOp1DC_apply (α_Jac h : ℝ) (du : ℤ → ℂ) (j : ℤ) :
    jacobianOp1DC α_Jac h du j =
      ((α_Jac : ℂ) / (h : ℂ)) * du (j - 1) -
        (2 * (α_Jac : ℂ) / (h : ℂ)) * du j + ((α_Jac : ℂ) / (h : ℂ)) * du (j + 1) := by rfl

/-- Stencil weights for the 1D unreconstructed scheme retaining the averaged central gradient:
`α` at offset `1`, `1` at offset `2`, and `0` elsewhere. -/
def alphaUnreconWithGradWeights (α : ℝ) (m : ℕ) : ℝ :=
  if m = 1 then α else if m = 2 then 1 else 0

theorem alphaUnreconWithGradWeights_def (α : ℝ) (m : ℕ) :
    alphaUnreconWithGradWeights α m = if m = 1 then α else if m = 2 then 1 else 0 := by rfl

@[simp, grind =]
theorem alphaUnreconWithGradWeights_apply (α : ℝ) (m : ℕ) :
    alphaUnreconWithGradWeights α m = if m = 1 then α else if m = 2 then 1 else 0 := by rfl

/-! #### Bridges from complex operators to real `OneDimDiffusionScheme` operators -/

/-- On real grid inputs cast into `ℂ`, `jacobianOp1DC` agrees with `jacobianOp1D`. -/
theorem jacobianOp1DC_ofReal (α_Jac h : ℝ) (du : ℤ → ℝ) (j : ℤ) :
    jacobianOp1DC α_Jac h (fun k ↦ (du k : ℂ)) j = (jacobianOp1D α_Jac h du j : ℂ) := by
  simp only [jacobianOp1DC_apply, jacobianOp1D_apply]
  push_cast
  ring

/-- Real-part extraction for `jacobianOp1DC`. -/
theorem jacobianOp1DC_re (α_Jac h : ℝ) (du : ℤ → ℂ) (j : ℤ) :
    (jacobianOp1DC α_Jac h du j).re = jacobianOp1D α_Jac h (fun k ↦ (du k).re) j := by
  simp only [jacobianOp1DC_apply, jacobianOp1D_apply,
    show ((α_Jac : ℂ) / (h : ℂ)) = ((α_Jac / h : ℝ) : ℂ) by push_cast; rfl,
    show (2 * (α_Jac : ℂ) / (h : ℂ)) = ((2 * α_Jac / h : ℝ) : ℂ) by push_cast; rfl,
    Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]

/-- On real grid inputs cast into `ℂ`, `fluxDiff1DC` agrees with the real flux difference. -/
theorem fluxDiff1DC_ofReal (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    fluxDiff1DC α h (fun k ↦ (u k : ℂ)) j =
      ((alphaFlux1D α h u j - alphaFlux1D α h u (j - 1) : ℝ) : ℂ) := by
  simp only [fluxDiff1DC_apply, alphaFlux1DC_apply, centralDiffGrad1DC_apply, alphaFlux1D_apply,
    linReconJump1D_apply, linReconRight1D_apply, linReconLeft1D_apply, centralDiffGrad1D_apply]
  push_cast
  ring

/-- On real grid inputs cast into `ℂ`, `fluxDiff1DC` equals `h * alphaFluxDiff1D α h u j`. -/
theorem fluxDiff1DC_ofReal_eq_mul (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    fluxDiff1DC α h (fun k ↦ (u k : ℂ)) j = ((h * alphaFluxDiff1D α h u j : ℝ) : ℂ) := by
  rw [fluxDiff1DC_ofReal]
  by_cases hh : h = 0
  · subst hh; simp [alphaFlux1D_apply]
  · rw [alphaFluxDiff1D_apply, mul_div_cancel₀ _ hh]

/-- On real grid inputs cast into `ℂ`, `fluxDiffQuad1DC` agrees with the real quadratic flux
difference. -/
theorem fluxDiffQuad1DC_ofReal (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    fluxDiffQuad1DC α h (fun k ↦ (u k : ℂ)) j =
      ((alphaFluxQuad1D α h u j - alphaFluxQuad1D α h u (j - 1) : ℝ) : ℂ) := by
  simp only [fluxDiffQuad1DC_apply, alphaFluxQuad1DC_apply, centralDiffGrad1DC_apply,
    alphaFluxQuad1D_apply, quadReconJump1D_apply, quadReconRight1D_apply, quadReconLeft1D_apply,
    centralDiffGrad1D_apply, centralDiffSecond1D_apply, show j + 1 + 1 = j + 2 by ring,
    show j + 1 - 1 = j by ring, show j - 1 + 1 = j by ring, show j - 1 - 1 = j - 2 by ring,
    show j - 1 + 2 = j + 1 by ring]
  push_cast
  ring

/-- On real grid inputs cast into `ℂ`, `fluxDiffQuad1DC` equals `h * alphaFluxQuadDiff1D`. -/
theorem fluxDiffQuad1DC_ofReal_eq_mul (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    fluxDiffQuad1DC α h (fun k ↦ (u k : ℂ)) j =
      ((h * alphaFluxQuadDiff1D α h u j : ℝ) : ℂ) := by
  rw [fluxDiffQuad1DC_ofReal]
  by_cases hh : h = 0
  · subst hh; simp [alphaFluxQuad1D_apply]
  · rw [alphaFluxQuadDiff1D_apply, mul_div_cancel₀ _ hh]

/-- On real grid inputs cast into `ℂ`, `fluxDiffUnreconNoGrad1DC` agrees with the real
unreconstructed no-gradient flux difference. -/
theorem fluxDiffUnreconNoGrad1DC_ofReal (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    fluxDiffUnreconNoGrad1DC α h (fun k ↦ (u k : ℂ)) j =
      ((alphaFluxUnreconNoGrad1D α h u j - alphaFluxUnreconNoGrad1D α h u (j - 1) : ℝ) : ℂ) := by
  simp only [fluxDiffUnreconNoGrad1DC_apply, alphaFluxUnreconNoGrad1D_apply,
    show j - 1 + 1 = j by ring]
  push_cast
  ring

/-- On real grid inputs cast into `ℂ`, `fluxDiffUnreconNoGrad1DC` equals
`h * alphaFluxUnreconNoGradDiff1D`. -/
theorem fluxDiffUnreconNoGrad1DC_ofReal_eq_mul (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    fluxDiffUnreconNoGrad1DC α h (fun k ↦ (u k : ℂ)) j =
      ((h * alphaFluxUnreconNoGradDiff1D α h u j : ℝ) : ℂ) := by
  rw [fluxDiffUnreconNoGrad1DC_ofReal]
  by_cases hh : h = 0
  · subst hh; simp [alphaFluxUnreconNoGrad1D_apply]
  · rw [alphaFluxUnreconNoGradDiff1D_apply, mul_div_cancel₀ _ hh]

/-- On real grid inputs cast into `ℂ`, `fluxDiffUnreconWithGrad1DC` agrees with the real
unreconstructed with-gradient flux difference. -/
theorem fluxDiffUnreconWithGrad1DC_ofReal (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    fluxDiffUnreconWithGrad1DC α h (fun k ↦ (u k : ℂ)) j =
      ((alphaFluxUnreconWithGrad1D α h u j -
        alphaFluxUnreconWithGrad1D α h u (j - 1) : ℝ) : ℂ) := by
  simp only [fluxDiffUnreconWithGrad1DC_apply, centralDiffGrad1DC_apply,
    alphaFluxUnreconWithGrad1D_apply, centralDiffGrad1D_apply, show j - 1 + 1 = j by ring]
  push_cast
  ring

/-- On real grid inputs cast into `ℂ`, `fluxDiffUnreconWithGrad1DC` equals
`h * alphaFluxUnreconWithGradDiff1D`. -/
theorem fluxDiffUnreconWithGrad1DC_ofReal_eq_mul (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    fluxDiffUnreconWithGrad1DC α h (fun k ↦ (u k : ℂ)) j =
      ((h * alphaFluxUnreconWithGradDiff1D α h u j : ℝ) : ℂ) := by
  rw [fluxDiffUnreconWithGrad1DC_ofReal]
  by_cases hh : h = 0
  · subst hh; simp [alphaFluxUnreconWithGrad1D_apply]
  · rw [alphaFluxUnreconWithGradDiff1D_apply, mul_div_cancel₀ _ hh]

/-! #### Bridges from complex operators to `h • NumericalAnalysis.symmetricDiffComb` -/

private lemma symmetricDiffComb_complex_const_mul (M : ℕ) (D : ℕ → ℝ) (h : ℝ) (c : ℂ)
    (u : ℤ → ℂ) (j : ℤ) :
    NumericalAnalysis.symmetricDiffComb M D h (fun k ↦ c * u k) j =
      c * NumericalAnalysis.symmetricDiffComb M D h u j := by
  simp only [NumericalAnalysis.symmetricDiffComb_apply, Complex.real_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

/-- Bridge from `jacobianOp1DC` to `h • NumericalAnalysis.symmetricDiffComb`. -/
theorem jacobianOp1DC_eq_h_smul_symmetricDiffComb (α_Jac h : ℝ) (du : ℤ → ℂ) (j : ℤ) :
    jacobianOp1DC α_Jac h du j =
      h • NumericalAnalysis.symmetricDiffComb 1 (fun _ ↦ α_Jac) h du j := by
  by_cases hh : h = 0
  · subst hh; simp [jacobianOp1DC_apply]
  · have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    rw [NumericalAnalysis.symmetricDiffComb_apply, Finset.Icc_self, Finset.sum_singleton]
    simp only [jacobianOp1DC_apply, Complex.real_smul, Nat.cast_one, one_pow, div_one]
    push_cast
    field_simp [hhc]
    ring

/-- Bridge from `fluxDiff1DC` to `h • NumericalAnalysis.symmetricDiffComb`. -/
theorem fluxDiff1DC_eq_h_smul_symmetricDiffComb (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    fluxDiff1DC α h u j =
      h • NumericalAnalysis.symmetricDiffComb 2 (alphaLinearWeights α) h u j := by
  by_cases hh : h = 0
  · subst hh; simp [fluxDiff1DC_apply]
  · have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    rw [NumericalAnalysis.symmetricDiffComb_apply, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide : 1 ≠ 2)]
    simp only [fluxDiff1DC_apply, alphaFlux1DC_apply, centralDiffGrad1DC_apply,
      alphaLinearWeights_apply, Complex.real_smul, Nat.cast_one, Nat.cast_ofNat,
      show (j + 1 + 1 : ℤ) = j + 2 by ring, show (j + 1 - 1 : ℤ) = j by ring,
      show (j - 1 + 1 : ℤ) = j by ring, show (j - 1 - 1 : ℤ) = j - 2 by ring]
    norm_num
    field_simp [hhc]
    ring

/-- Real-part extraction for `fluxDiff1DC`. -/
theorem fluxDiff1DC_re (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    (fluxDiff1DC α h u j).re =
      alphaFlux1D α h (fun k ↦ (u k).re) j - alphaFlux1D α h (fun k ↦ (u k).re) (j - 1) := by
  by_cases hh : h = 0
  · subst hh; simp [fluxDiff1DC_apply, alphaFlux1D_apply]
  · rw [fluxDiff1DC_eq_h_smul_symmetricDiffComb, NumericalAnalysis.symmetricDiffComb_apply,
      show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : 1 ≠ 2)]
    simp only [Complex.real_smul, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul,
      Nat.cast_one, Nat.cast_ofNat]
    have hre : h * ((h ^ 2)⁻¹ *
        ((alphaLinearWeights α 1 / (1 : ℝ) ^ 2) *
            ((u (j + 1)).re - 2 * (u j).re + (u (j - 1)).re) +
          (alphaLinearWeights α 2 / (2 : ℝ) ^ 2) *
            ((u (j + 2)).re - 2 * (u j).re + (u (j - 2)).re))) =
        h * NumericalAnalysis.symmetricDiffComb 2 (alphaLinearWeights α) h
          (fun k ↦ (u k).re) j := by
      rw [NumericalAnalysis.symmetricDiffComb_apply, show Finset.Icc 1 2 = {1, 2} by decide,
        Finset.sum_pair (by decide : 1 ≠ 2)]
      simp only [Nat.cast_one, Nat.cast_ofNat, smul_eq_mul]
    rw [hre, ← alphaFluxDiff1D_eq_symmetricDiffComb α hh, alphaFluxDiff1D_apply,
      mul_div_cancel₀ _ hh]

/-- Bridge from `fluxDiffQuad1DC` to `h • NumericalAnalysis.symmetricDiffComb`. -/
theorem fluxDiffQuad1DC_eq_h_smul_symmetricDiffComb (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    fluxDiffQuad1DC α h u j =
      h • NumericalAnalysis.symmetricDiffComb 2 (alphaQuadWeights α) h u j := by
  by_cases hh : h = 0
  · subst hh; simp [fluxDiffQuad1DC_apply]
  · have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    rw [NumericalAnalysis.symmetricDiffComb_apply, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide : 1 ≠ 2)]
    simp only [fluxDiffQuad1DC_apply, alphaFluxQuad1DC_apply, centralDiffGrad1DC_apply,
      alphaQuadWeights_apply, Complex.real_smul, Nat.cast_one, Nat.cast_ofNat,
      show (j + 1 + 1 : ℤ) = j + 2 by ring, show (j + 1 - 1 : ℤ) = j by ring,
      show (j - 1 + 1 : ℤ) = j by ring, show (j - 1 - 1 : ℤ) = j - 2 by ring,
      show (j - 1 + 2 : ℤ) = j + 1 by ring]
    norm_num
    field_simp [hhc]
    ring

/-- Bridge from `fluxDiffUnreconNoGrad1DC` to `jacobianOp1DC`. -/
theorem fluxDiffUnreconNoGrad1DC_eq_jacobianOp1DC (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    fluxDiffUnreconNoGrad1DC α h u j = jacobianOp1DC α h u j := by
  simp only [fluxDiffUnreconNoGrad1DC_apply, jacobianOp1DC_apply]
  ring

/-- Bridge from `fluxDiffUnreconNoGrad1DC` to `h • NumericalAnalysis.symmetricDiffComb`. -/
theorem fluxDiffUnreconNoGrad1DC_eq_h_smul_symmetricDiffComb (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    fluxDiffUnreconNoGrad1DC α h u j =
      h • NumericalAnalysis.symmetricDiffComb 1 (fun _ ↦ α) h u j := by
  rw [fluxDiffUnreconNoGrad1DC_eq_jacobianOp1DC, jacobianOp1DC_eq_h_smul_symmetricDiffComb]

/-- Bridge from `fluxDiffUnreconWithGrad1DC` to `h • NumericalAnalysis.symmetricDiffComb`. -/
theorem fluxDiffUnreconWithGrad1DC_eq_h_smul_symmetricDiffComb (α h : ℝ) (u : ℤ → ℂ) (j : ℤ) :
    fluxDiffUnreconWithGrad1DC α h u j =
      h • NumericalAnalysis.symmetricDiffComb 2 (alphaUnreconWithGradWeights α) h u j := by
  by_cases hh : h = 0
  · subst hh; simp [fluxDiffUnreconWithGrad1DC_apply]
  · have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    rw [NumericalAnalysis.symmetricDiffComb_apply, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide : 1 ≠ 2)]
    simp only [fluxDiffUnreconWithGrad1DC_apply, centralDiffGrad1DC_apply,
      alphaUnreconWithGradWeights_apply, Complex.real_smul, Nat.cast_one, Nat.cast_ofNat,
      show (j + 1 + 1 : ℤ) = j + 2 by ring, show (j + 1 - 1 : ℤ) = j by ring,
      show (j - 1 + 1 : ℤ) = j by ring, show (j - 1 - 1 : ℤ) = j - 2 by ring]
    norm_num
    field_simp [hhc]
    ring

/-! ### 2. Fourier Mode Action and Exact Fourier Symbols -/

/-- Complex 1D Fourier mode `k ↦ U0 * exp(I * k * β)`. -/
noncomputable def fourierMode1D (U0 : ℂ) (β : ℝ) (k : ℤ) : ℂ :=
  U0 * Complex.exp (Complex.I * (k : ℂ) * (β : ℂ))

theorem fourierMode1D_def (U0 : ℂ) (β : ℝ) (k : ℤ) :
    fourierMode1D U0 β k = U0 * Complex.exp (Complex.I * (k : ℂ) * (β : ℂ)) := by rfl

@[simp, grind =]
theorem fourierMode1D_apply (U0 : ℂ) (β : ℝ) (k : ℤ) :
    fourierMode1D U0 β k = U0 * Complex.exp (Complex.I * (k : ℂ) * (β : ℂ)) := by rfl

/-- Cell-center shifted complex 1D Fourier mode `k ↦ U0 * exp(I * (k - 1/2) * β)`. -/
noncomputable def fourierModeShift1D (U0 : ℂ) (β : ℝ) (k : ℤ) : ℂ :=
  U0 * Complex.exp (Complex.I * (((k : ℝ) - 1 / 2 : ℝ) : ℂ) * (β : ℂ))

theorem fourierModeShift1D_def (U0 : ℂ) (β : ℝ) (k : ℤ) :
    fourierModeShift1D U0 β k =
      U0 * Complex.exp (Complex.I * (((k : ℝ) - 1 / 2 : ℝ) : ℂ) * (β : ℂ)) := by rfl

@[simp, grind =]
theorem fourierModeShift1D_apply (U0 : ℂ) (β : ℝ) (k : ℤ) :
    fourierModeShift1D U0 β k =
      U0 * Complex.exp (Complex.I * (((k : ℝ) - 1 / 2 : ℝ) : ℂ) * (β : ℂ)) := by rfl

/-- Cell-center shifted Fourier mode equals `fourierMode1D` with phase-shifted amplitude
`U0 * exp(-I * β / 2)`. -/
theorem fourierModeShift1D_eq_fourierMode (U0 : ℂ) (β : ℝ) (k : ℤ) :
    fourierModeShift1D U0 β k =
      fourierMode1D (U0 * Complex.exp (-Complex.I * (β : ℂ) / 2)) β k := by
  simp only [fourierModeShift1D_apply, fourierMode1D_apply, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Nonvanishing of `fourierMode1D U0 β k` whenever `U0 ≠ 0`. -/
theorem fourierMode1D_ne_zero {U0 : ℂ} (hU0 : U0 ≠ 0) (β : ℝ) (k : ℤ) :
    fourierMode1D U0 β k ≠ 0 :=
  mul_ne_zero hU0 (Complex.exp_ne_zero _)

/-- Fourier symbol of the implicit Jacobian operator: `2 * α_Jac * (cos β - 1) / h`. -/
noncomputable def lambdaLHS (α_Jac h β : ℝ) : ℝ :=
  2 * α_Jac * (Real.cos β - 1) / h

theorem lambdaLHS_def (α_Jac h β : ℝ) :
    lambdaLHS α_Jac h β = 2 * α_Jac * (Real.cos β - 1) / h := by rfl

@[simp, grind =]
theorem lambdaLHS_apply (α_Jac h β : ℝ) :
    lambdaLHS α_Jac h β = 2 * α_Jac * (Real.cos β - 1) / h := by rfl

/-- Fourier symbol of the linear-reconstruction residual operator:
`(α * (sin² β + 2 * cos β - 2) - sin² β) / h`. -/
noncomputable def lambdaRHSLin (α h β : ℝ) : ℝ :=
  (α * (Real.sin β ^ 2 + 2 * Real.cos β - 2) - Real.sin β ^ 2) / h

theorem lambdaRHSLin_def (α h β : ℝ) :
    lambdaRHSLin α h β = (α * (Real.sin β ^ 2 + 2 * Real.cos β - 2) - Real.sin β ^ 2) / h := by rfl

@[simp, grind =]
theorem lambdaRHSLin_apply (α h β : ℝ) :
    lambdaRHSLin α h β = (α * (Real.sin β ^ 2 + 2 * Real.cos β - 2) - Real.sin β ^ 2) / h := by rfl

/-- Fourier symbol of the quadratic-reconstruction residual operator:
`(α * (sin² β + 2 * cos β - 2) - 2 * sin² β) / (2 * h)`. -/
noncomputable def lambdaRHSQuad (α h β : ℝ) : ℝ :=
  (α * (Real.sin β ^ 2 + 2 * Real.cos β - 2) - 2 * Real.sin β ^ 2) / (2 * h)

theorem lambdaRHSQuad_def (α h β : ℝ) :
    lambdaRHSQuad α h β =
      (α * (Real.sin β ^ 2 + 2 * Real.cos β - 2) - 2 * Real.sin β ^ 2) / (2 * h) := by rfl

@[simp, grind =]
theorem lambdaRHSQuad_apply (α h β : ℝ) :
    lambdaRHSQuad α h β =
      (α * (Real.sin β ^ 2 + 2 * Real.cos β - 2) - 2 * Real.sin β ^ 2) / (2 * h) := by rfl

/-- Printed quadratic-reconstruction symbol from `arXiv:2608.17664` omitting the factor `2` in
the denominator: `(α * (sin² β + 2 * cos β - 2) - 2 * sin² β) / h`. -/
noncomputable def lambdaRHSQuadPrinted (α h β : ℝ) : ℝ :=
  (α * (Real.sin β ^ 2 + 2 * Real.cos β - 2) - 2 * Real.sin β ^ 2) / h

theorem lambdaRHSQuadPrinted_def (α h β : ℝ) :
    lambdaRHSQuadPrinted α h β =
      (α * (Real.sin β ^ 2 + 2 * Real.cos β - 2) - 2 * Real.sin β ^ 2) / h := by rfl

@[simp, grind =]
theorem lambdaRHSQuadPrinted_apply (α h β : ℝ) :
    lambdaRHSQuadPrinted α h β =
      (α * (Real.sin β ^ 2 + 2 * Real.cos β - 2) - 2 * Real.sin β ^ 2) / h := by rfl

/-- The printed quadratic symbol equals twice the true quadratic symbol `lambdaRHSQuad`. -/
theorem lambdaRHSQuadPrinted_eq_two_mul_lambdaRHSQuad (α h β : ℝ) :
    lambdaRHSQuadPrinted α h β = 2 * lambdaRHSQuad α h β := by
  simp only [lambdaRHSQuadPrinted_apply, lambdaRHSQuad_apply]
  ring

/-- Fourier symbol of the unreconstructed no-gradient residual operator:
`2 * α * (cos β - 1) / h`. -/
noncomputable def lambdaRHSUnreconNoGrad (α h β : ℝ) : ℝ :=
  2 * α * (Real.cos β - 1) / h

theorem lambdaRHSUnreconNoGrad_def (α h β : ℝ) :
    lambdaRHSUnreconNoGrad α h β = 2 * α * (Real.cos β - 1) / h := by rfl

@[simp, grind =]
theorem lambdaRHSUnreconNoGrad_apply (α h β : ℝ) :
    lambdaRHSUnreconNoGrad α h β = 2 * α * (Real.cos β - 1) / h := by rfl

/-- Fourier symbol of the unreconstructed with-gradient residual operator:
`(2 * α * (cos β - 1) - sin² β) / h`. -/
noncomputable def lambdaRHSUnreconWithGrad (α h β : ℝ) : ℝ :=
  (2 * α * (Real.cos β - 1) - Real.sin β ^ 2) / h

theorem lambdaRHSUnreconWithGrad_def (α h β : ℝ) :
    lambdaRHSUnreconWithGrad α h β = (2 * α * (Real.cos β - 1) - Real.sin β ^ 2) / h := by rfl

@[simp, grind =]
theorem lambdaRHSUnreconWithGrad_apply (α h β : ℝ) :
    lambdaRHSUnreconWithGrad α h β = (2 * α * (Real.cos β - 1) - Real.sin β ^ 2) / h := by rfl

/-! #### Bridges from 1D Fourier symbols to `NumericalAnalysis.diffusionSymbol` -/

/-- Bridge from `lambdaLHS` to `NumericalAnalysis.diffusionSymbol 1 (fun _ ↦ α_Jac) β / h`. -/
theorem lambdaLHS_eq_diffusionSymbol_div (α_Jac h β : ℝ) :
    lambdaLHS α_Jac h β = NumericalAnalysis.diffusionSymbol 1 (fun _ ↦ α_Jac) β / h := by
  rw [lambdaLHS_apply, NumericalAnalysis.diffusionSymbol_eq_cos, Finset.Icc_self,
    Finset.sum_singleton]
  simp only [Nat.cast_one, one_pow, div_one, one_mul]
  ring

/-- Bridge from `lambdaRHSLin` to
`NumericalAnalysis.diffusionSymbol 2 (alphaLinearWeights α) β / h`. -/
theorem lambdaRHSLin_eq_diffusionSymbol_div (α h β : ℝ) :
    lambdaRHSLin α h β = NumericalAnalysis.diffusionSymbol 2 (alphaLinearWeights α) β / h := by
  rw [lambdaRHSLin_apply, diffusionSymbol_alphaLinearWeights]

/-- Bridge from `lambdaRHSQuad` to
`NumericalAnalysis.diffusionSymbol 2 (alphaQuadWeights α) β / h`. -/
theorem lambdaRHSQuad_eq_diffusionSymbol_div (α h β : ℝ) :
    lambdaRHSQuad α h β = NumericalAnalysis.diffusionSymbol 2 (alphaQuadWeights α) β / h := by
  rw [lambdaRHSQuad_apply, diffusionSymbol_alphaQuadWeights]
  ring

/-- Bridge from `lambdaRHSUnreconNoGrad` to `lambdaLHS`. -/
theorem lambdaRHSUnreconNoGrad_eq_lambdaLHS (α h β : ℝ) :
    lambdaRHSUnreconNoGrad α h β = lambdaLHS α h β := by rfl

/-- Bridge from `lambdaRHSUnreconNoGrad` to `NumericalAnalysis.diffusionSymbol`. -/
theorem lambdaRHSUnreconNoGrad_eq_diffusionSymbol_div (α h β : ℝ) :
    lambdaRHSUnreconNoGrad α h β = NumericalAnalysis.diffusionSymbol 1 (fun _ ↦ α) β / h :=
  lambdaLHS_eq_diffusionSymbol_div α h β

/-- Bridge from `lambdaRHSUnreconWithGrad` to
`NumericalAnalysis.diffusionSymbol 2 (alphaUnreconWithGradWeights α) β / h`. -/
theorem lambdaRHSUnreconWithGrad_eq_diffusionSymbol_div (α h β : ℝ) :
    lambdaRHSUnreconWithGrad α h β =
      NumericalAnalysis.diffusionSymbol 2 (alphaUnreconWithGradWeights α) β / h := by
  rw [lambdaRHSUnreconWithGrad_apply, NumericalAnalysis.diffusionSymbol_apply,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : 1 ≠ 2)]
  simp only [alphaUnreconWithGradWeights_apply, Nat.cast_one, Nat.cast_ofNat]
  split_ifs <;> try contradiction
  have hhalf : Real.sin (β / 2) ^ 2 = (1 - Real.cos β) / 2 := by
    have h := Real.cos_two_mul' (β / 2)
    rw [show 2 * (β / 2) = β by ring] at h
    linarith [Real.sin_sq_add_cos_sq (β / 2)]
  rw [show (1 : ℝ) * β / 2 = β / 2 by ring, show (2 : ℝ) * β / 2 = β by ring, hhalf]
  ring

/-- Alternative decomposition of `lambdaRHSUnreconWithGrad` as the sum of the 3-point damping
symbol and the `2 * dx` central stencil symbol `NumericalAnalysis.twoDxCentralWeights`. -/
theorem lambdaRHSUnreconWithGrad_eq_add_twoDxCentral (α h β : ℝ) :
    lambdaRHSUnreconWithGrad α h β =
      (NumericalAnalysis.diffusionSymbol 1 (fun _ ↦ α) β +
        NumericalAnalysis.diffusionSymbol 2 NumericalAnalysis.twoDxCentralWeights β) / h := by
  have h1 := lambdaLHS_eq_diffusionSymbol_div α 1 β
  rw [div_one, lambdaLHS_apply, div_one] at h1
  rw [lambdaRHSUnreconWithGrad_apply, NumericalAnalysis.diffusionSymbol_twoDxCentral (by norm_num),
    ← h1]
  ring

/-! #### Eigenfunction identities on complex Fourier modes -/

private lemma fourierMode1D_action_of_sym (M : ℕ) (D : ℕ → ℝ) (h : ℝ) (U0 : ℂ) (β : ℝ)
    (j : ℤ) (op : (ℤ → ℂ) → ℤ → ℂ)
    (hop : ∀ u k, op u k = h • NumericalAnalysis.symmetricDiffComb M D h u k)
    (sym : ℝ) (hsym : sym = NumericalAnalysis.diffusionSymbol M D β / h) :
    op (fourierMode1D U0 β) j = (sym : ℂ) * fourierMode1D U0 β j := by
  rw [hop, hsym]
  by_cases hh : h = 0
  · subst hh; simp
  · have hhc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    have hmul : fourierMode1D U0 β =
        fun k : ℤ ↦ U0 * Complex.exp (Complex.I * (k : ℂ) * (β : ℂ)) := by rfl
    rw [hmul, symmetricDiffComb_complex_const_mul,
      NumericalAnalysis.symmetricDiffComb_fourierMode M D hh β j, Complex.real_smul]
    dsimp only
    push_cast
    field_simp [hhc]

/-- Exact eigenfunction identity for `jacobianOp1DC` on `fourierMode1D`. -/
theorem jacobianOp1DC_fourierMode (α_Jac h : ℝ) (U0 : ℂ) (β : ℝ) (j : ℤ) :
    jacobianOp1DC α_Jac h (fourierMode1D U0 β) j =
      (lambdaLHS α_Jac h β : ℂ) * fourierMode1D U0 β j :=
  fourierMode1D_action_of_sym 1 (fun _ ↦ α_Jac) h U0 β j (jacobianOp1DC α_Jac h)
    (jacobianOp1DC_eq_h_smul_symmetricDiffComb α_Jac h) (lambdaLHS α_Jac h β)
    (lambdaLHS_eq_diffusionSymbol_div α_Jac h β)

/-- Exact eigenfunction identity for `fluxDiff1DC` on `fourierMode1D`. -/
theorem fluxDiff1DC_fourierMode (α h : ℝ) (U0 : ℂ) (β : ℝ) (j : ℤ) :
    fluxDiff1DC α h (fourierMode1D U0 β) j =
      (lambdaRHSLin α h β : ℂ) * fourierMode1D U0 β j :=
  fourierMode1D_action_of_sym 2 (alphaLinearWeights α) h U0 β j (fluxDiff1DC α h)
    (fluxDiff1DC_eq_h_smul_symmetricDiffComb α h) (lambdaRHSLin α h β)
    (lambdaRHSLin_eq_diffusionSymbol_div α h β)

/-- Exact eigenfunction identity for `fluxDiffQuad1DC` on `fourierMode1D`. -/
theorem fluxDiffQuad1DC_fourierMode (α h : ℝ) (U0 : ℂ) (β : ℝ) (j : ℤ) :
    fluxDiffQuad1DC α h (fourierMode1D U0 β) j =
      (lambdaRHSQuad α h β : ℂ) * fourierMode1D U0 β j :=
  fourierMode1D_action_of_sym 2 (alphaQuadWeights α) h U0 β j (fluxDiffQuad1DC α h)
    (fluxDiffQuad1DC_eq_h_smul_symmetricDiffComb α h) (lambdaRHSQuad α h β)
    (lambdaRHSQuad_eq_diffusionSymbol_div α h β)

/-- Exact eigenfunction identity for `fluxDiffUnreconNoGrad1DC` on `fourierMode1D`. -/
theorem fluxDiffUnreconNoGrad1DC_fourierMode (α h : ℝ) (U0 : ℂ) (β : ℝ) (j : ℤ) :
    fluxDiffUnreconNoGrad1DC α h (fourierMode1D U0 β) j =
      (lambdaRHSUnreconNoGrad α h β : ℂ) * fourierMode1D U0 β j :=
  fourierMode1D_action_of_sym 1 (fun _ ↦ α) h U0 β j (fluxDiffUnreconNoGrad1DC α h)
    (fluxDiffUnreconNoGrad1DC_eq_h_smul_symmetricDiffComb α h) (lambdaRHSUnreconNoGrad α h β)
    (lambdaRHSUnreconNoGrad_eq_diffusionSymbol_div α h β)

/-- Exact eigenfunction identity for `fluxDiffUnreconWithGrad1DC` on `fourierMode1D`. -/
theorem fluxDiffUnreconWithGrad1DC_fourierMode (α h : ℝ) (U0 : ℂ) (β : ℝ) (j : ℤ) :
    fluxDiffUnreconWithGrad1DC α h (fourierMode1D U0 β) j =
      (lambdaRHSUnreconWithGrad α h β : ℂ) * fourierMode1D U0 β j :=
  fourierMode1D_action_of_sym 2 (alphaUnreconWithGradWeights α) h U0 β j
    (fluxDiffUnreconWithGrad1DC α h)
    (fluxDiffUnreconWithGrad1DC_eq_h_smul_symmetricDiffComb α h) (lambdaRHSUnreconWithGrad α h β)
    (lambdaRHSUnreconWithGrad_eq_diffusionSymbol_div α h β)

/-- Shifted-mode eigenfunction identity for `jacobianOp1DC` on `fourierModeShift1D`. -/
theorem jacobianOp1DC_fourierModeShift (α_Jac h : ℝ) (U0 : ℂ) (β : ℝ) (j : ℤ) :
    jacobianOp1DC α_Jac h (fourierModeShift1D U0 β) j =
      (lambdaLHS α_Jac h β : ℂ) * fourierModeShift1D U0 β j := by
  have hfn : fourierModeShift1D U0 β =
      fourierMode1D (U0 * Complex.exp (-Complex.I * (β : ℂ) / 2)) β :=
    funext (fourierModeShift1D_eq_fourierMode U0 β)
  rw [hfn, jacobianOp1DC_fourierMode]

/-- Shifted-mode eigenfunction identity for `fluxDiff1DC` on `fourierModeShift1D`. -/
theorem fluxDiff1DC_fourierModeShift (α h : ℝ) (U0 : ℂ) (β : ℝ) (j : ℤ) :
    fluxDiff1DC α h (fourierModeShift1D U0 β) j =
      (lambdaRHSLin α h β : ℂ) * fourierModeShift1D U0 β j := by
  have hfn : fourierModeShift1D U0 β =
      fourierMode1D (U0 * Complex.exp (-Complex.I * (β : ℂ) / 2)) β :=
    funext (fourierModeShift1D_eq_fourierMode U0 β)
  rw [hfn, fluxDiff1DC_fourierMode]

/-! #### Real exponential erratum witness -/

/-- Real exponential grid mode `k ↦ U0 * exp(k * β)`, matching the literal printed expression
`U0 * exp(x * β / h)` at `x = k * h` without the complex unit `i`. -/
noncomputable def realExpMode1D (U0 β : ℝ) (k : ℤ) : ℝ :=
  U0 * Real.exp ((k : ℝ) * β)

theorem realExpMode1D_def (U0 β : ℝ) (k : ℤ) :
    realExpMode1D U0 β k = U0 * Real.exp ((k : ℝ) * β) := by rfl

@[simp, grind =]
theorem realExpMode1D_apply (U0 β : ℝ) (k : ℤ) :
    realExpMode1D U0 β k = U0 * Real.exp ((k : ℝ) * β) := by rfl

/-- Exact action of `jacobianOp1D` on the real exponential `realExpMode1D`: the eigenvalue is
`2 * α_Jac * (cosh β - 1) / h` instead of `lambdaLHS α_Jac h β`. -/
theorem jacobianOp1D_realExpMode (α_Jac h U0 β : ℝ) (j : ℤ) :
    jacobianOp1D α_Jac h (realExpMode1D U0 β) j =
      (2 * α_Jac * (Real.cosh β - 1) / h) * realExpMode1D U0 β j := by
  simp only [jacobianOp1D_apply, realExpMode1D_apply]
  have hp : Real.exp (((j + 1 : ℤ) : ℝ) * β) = Real.exp ((j : ℝ) * β) * Real.exp β := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hm : Real.exp (((j - 1 : ℤ) : ℝ) * β) = Real.exp ((j : ℝ) * β) * Real.exp (-β) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hcosh : Real.exp β + Real.exp (-β) = 2 * Real.cosh β := by
    rw [Real.cosh_eq]; ring
  rw [hp, hm]
  calc
    (α_Jac / h) * (U0 * (Real.exp ((j : ℝ) * β) * Real.exp (-β))) -
        (2 * α_Jac / h) * (U0 * Real.exp ((j : ℝ) * β)) +
        (α_Jac / h) * (U0 * (Real.exp ((j : ℝ) * β) * Real.exp β))
      = (α_Jac / h) * ((Real.exp β + Real.exp (-β) - 2) * (U0 * Real.exp ((j : ℝ) * β))) := by
        ring
    _ = (α_Jac / h) * ((2 * Real.cosh β - 2) * (U0 * Real.exp ((j : ℝ) * β))) := by rw [hcosh]
    _ = (2 * α_Jac * (Real.cosh β - 1) / h) * (U0 * Real.exp ((j : ℝ) * β)) := by ring

/-- Erratum witness: at `β = π` with `0 < α_Jac`, `0 < h`, and `U0 ≠ 0`, the real exponential
mode has strictly positive Jacobian eigenvalue, contradicting `lambdaLHS α_Jac h π < 0`. -/
theorem realExpMode1D_eigenvalue_pos_at_pi {α_Jac h U0 : ℝ} (hJac : 0 < α_Jac) (hh : 0 < h)
    (hU0 : U0 ≠ 0) (j : ℤ) :
    0 < 2 * α_Jac * (Real.cosh Real.pi - 1) / h ∧
      lambdaLHS α_Jac h Real.pi < 0 ∧
      jacobianOp1D α_Jac h (realExpMode1D U0 Real.pi) j ≠
        lambdaLHS α_Jac h Real.pi * realExpMode1D U0 Real.pi j := by
  have hexp_gt : 1 < Real.exp Real.pi := Real.one_lt_exp_iff.mpr Real.pi_pos
  have hexp_pos : 0 < Real.exp Real.pi := Real.exp_pos Real.pi
  have hcosh_gt : 1 < Real.cosh Real.pi := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hdiff : 0 < (Real.exp Real.pi + (Real.exp Real.pi)⁻¹) / 2 - 1 := by
      have hid : (Real.exp Real.pi + (Real.exp Real.pi)⁻¹) / 2 - 1 =
          (Real.exp Real.pi - 1) ^ 2 / (2 * Real.exp Real.pi) := by
        field_simp [hexp_pos.ne']; ring
      rw [hid]
      exact div_pos (sq_pos_of_pos (sub_pos.mpr hexp_gt)) (by positivity)
    linarith
  have hpos : 0 < 2 * α_Jac * (Real.cosh Real.pi - 1) / h :=
    div_pos (mul_pos (mul_pos two_pos hJac) (sub_pos.mpr hcosh_gt)) hh
  have hneg : lambdaLHS α_Jac h Real.pi < 0 := by
    rw [lambdaLHS_apply, Real.cos_pi, show 2 * α_Jac * (-1 - 1) = -(4 * α_Jac) by ring]
    exact div_neg_of_neg_of_pos (by linarith) hh
  refine ⟨hpos, hneg, ?_⟩
  rw [jacobianOp1D_realExpMode]
  intro heq
  have hmode_ne : realExpMode1D U0 Real.pi j ≠ 0 :=
    mul_ne_zero hU0 (Real.exp_ne_zero _)
  have hlam : 2 * α_Jac * (Real.cosh Real.pi - 1) / h = lambdaLHS α_Jac h Real.pi :=
    mul_right_cancel₀ hmode_ne heq
  linarith

/-! ### 3. Defect-Correction Mode Update and Amplification Factors -/

private lemma fourierMode_update_aux {L R β : ℝ} {U0 U1 : ℂ} {j : ℤ}
    (hL : L ≠ 0)
    (heq : (L : ℂ) * fourierMode1D (U1 - U0) β j = -((R : ℂ) * fourierMode1D U0 β j)) :
    U1 = ((1 - R / L : ℝ) : ℂ) * U0 := by
  simp only [fourierMode1D_apply] at heq
  have hexp : Complex.exp (Complex.I * (j : ℂ) * (β : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have h2 : (L : ℂ) * (U1 - U0) = -((R : ℂ) * U0) :=
    mul_right_cancel₀ hexp (by simpa [mul_assoc] using heq)
  have h3 : U1 - U0 = -((R : ℂ) / (L : ℂ)) * U0 :=
    mul_left_cancel₀ hLc (by rw [h2]; field_simp [hLc])
  have h4 : U1 = (1 - (R : ℂ) / (L : ℂ)) * U0 := by
    calc U1 = U0 + (U1 - U0) := by ring
      _ = U0 + -((R : ℂ) / (L : ℂ)) * U0 := by rw [h3]
      _ = (1 - (R : ℂ) / (L : ℂ)) * U0 := by ring
  rw [h4]
  push_cast
  rfl

/-- One-step defect-correction Fourier mode update for the linear-reconstruction scheme. -/
theorem fourierMode_update_lin {α α_Jac h β : ℝ} {U0 U1 : ℂ} {j : ℤ}
    (hLHS : lambdaLHS α_Jac h β ≠ 0)
    (heq : jacobianOp1DC α_Jac h (fourierMode1D (U1 - U0) β) j =
      -fluxDiff1DC α h (fourierMode1D U0 β) j) :
    U1 = ((1 - lambdaRHSLin α h β / lambdaLHS α_Jac h β : ℝ) : ℂ) * U0 := by
  rw [jacobianOp1DC_fourierMode, fluxDiff1DC_fourierMode] at heq
  exact fourierMode_update_aux hLHS heq

/-- One-step defect-correction Fourier mode update for the quadratic-reconstruction scheme. -/
theorem fourierMode_update_quad {α α_Jac h β : ℝ} {U0 U1 : ℂ} {j : ℤ}
    (hLHS : lambdaLHS α_Jac h β ≠ 0)
    (heq : jacobianOp1DC α_Jac h (fourierMode1D (U1 - U0) β) j =
      -fluxDiffQuad1DC α h (fourierMode1D U0 β) j) :
    U1 = ((1 - lambdaRHSQuad α h β / lambdaLHS α_Jac h β : ℝ) : ℂ) * U0 := by
  rw [jacobianOp1DC_fourierMode, fluxDiffQuad1DC_fourierMode] at heq
  exact fourierMode_update_aux hLHS heq

/-- One-step defect-correction Fourier mode update for the unreconstructed no-gradient scheme. -/
theorem fourierMode_update_unreconNoGrad {α α_Jac h β : ℝ} {U0 U1 : ℂ} {j : ℤ}
    (hLHS : lambdaLHS α_Jac h β ≠ 0)
    (heq : jacobianOp1DC α_Jac h (fourierMode1D (U1 - U0) β) j =
      -fluxDiffUnreconNoGrad1DC α h (fourierMode1D U0 β) j) :
    U1 = ((1 - lambdaRHSUnreconNoGrad α h β / lambdaLHS α_Jac h β : ℝ) : ℂ) * U0 := by
  rw [jacobianOp1DC_fourierMode, fluxDiffUnreconNoGrad1DC_fourierMode] at heq
  exact fourierMode_update_aux hLHS heq

/-- One-step defect-correction Fourier mode update for the unreconstructed with-gradient scheme. -/
theorem fourierMode_update_unreconWithGrad {α α_Jac h β : ℝ} {U0 U1 : ℂ} {j : ℤ}
    (hLHS : lambdaLHS α_Jac h β ≠ 0)
    (heq : jacobianOp1DC α_Jac h (fourierMode1D (U1 - U0) β) j =
      -fluxDiffUnreconWithGrad1DC α h (fourierMode1D U0 β) j) :
    U1 = ((1 - lambdaRHSUnreconWithGrad α h β / lambdaLHS α_Jac h β : ℝ) : ℂ) * U0 := by
  rw [jacobianOp1DC_fourierMode, fluxDiffUnreconWithGrad1DC_fourierMode] at heq
  exact fourierMode_update_aux hLHS heq

/-- Shifted-mode defect-correction update for `fourierModeShift1D` on cell centers. -/
theorem fourierModeShift_update_lin {α α_Jac h β : ℝ} {U0 U1 : ℂ} {j : ℤ}
    (hLHS : lambdaLHS α_Jac h β ≠ 0)
    (heq : jacobianOp1DC α_Jac h (fourierModeShift1D (U1 - U0) β) j =
      -fluxDiff1DC α h (fourierModeShift1D U0 β) j) :
    U1 = ((1 - lambdaRHSLin α h β / lambdaLHS α_Jac h β : ℝ) : ℂ) * U0 := by
  let p : ℂ := Complex.exp (-Complex.I * (β : ℂ) / 2)
  have h1 : fourierModeShift1D (U1 - U0) β = fourierMode1D ((U1 - U0) * p) β :=
    funext (fourierModeShift1D_eq_fourierMode (U1 - U0) β)
  have h0 : fourierModeShift1D U0 β = fourierMode1D (U0 * p) β :=
    funext (fourierModeShift1D_eq_fourierMode U0 β)
  rw [h1, h0, show (U1 - U0) * p = U1 * p - U0 * p by ring] at heq
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (by
    simpa [mul_assoc] using fourierMode_update_lin hLHS heq)

/-- Simplified amplification factor of the linear-reconstruction scheme on `[0, π]`. -/
noncomputable def ampLin (α α_Jac β : ℝ) : ℝ :=
  1 - (α * (1 - Real.cos β) + (1 + Real.cos β)) / (2 * α_Jac)

theorem ampLin_def (α α_Jac β : ℝ) :
    ampLin α α_Jac β = 1 - (α * (1 - Real.cos β) + (1 + Real.cos β)) / (2 * α_Jac) := by rfl

@[simp, grind =]
theorem ampLin_apply (α α_Jac β : ℝ) :
    ampLin α α_Jac β = 1 - (α * (1 - Real.cos β) + (1 + Real.cos β)) / (2 * α_Jac) := by rfl

/-- Simplified amplification factor of the quadratic-reconstruction scheme on `[0, π]`. -/
noncomputable def ampQuad (α α_Jac β : ℝ) : ℝ :=
  1 - (α * (1 - Real.cos β) + 2 * (1 + Real.cos β)) / (4 * α_Jac)

theorem ampQuad_def (α α_Jac β : ℝ) :
    ampQuad α α_Jac β = 1 - (α * (1 - Real.cos β) + 2 * (1 + Real.cos β)) / (4 * α_Jac) := by rfl

@[simp, grind =]
theorem ampQuad_apply (α α_Jac β : ℝ) :
    ampQuad α α_Jac β = 1 - (α * (1 - Real.cos β) + 2 * (1 + Real.cos β)) / (4 * α_Jac) := by rfl

/-- Amplification factor of the unreconstructed no-gradient scheme: `1 - α / α_Jac`. -/
noncomputable def ampUnreconNoGrad (α α_Jac : ℝ) : ℝ :=
  1 - α / α_Jac

theorem ampUnreconNoGrad_def (α α_Jac : ℝ) :
    ampUnreconNoGrad α α_Jac = 1 - α / α_Jac := by rfl

@[simp, grind =]
theorem ampUnreconNoGrad_apply (α α_Jac : ℝ) :
    ampUnreconNoGrad α α_Jac = 1 - α / α_Jac := by rfl

/-- Simplified amplification factor of the unreconstructed scheme with the averaged gradient. -/
noncomputable def ampUnreconWithGrad (α α_Jac β : ℝ) : ℝ :=
  1 - (α + (1 + Real.cos β) / 2) / α_Jac

theorem ampUnreconWithGrad_def (α α_Jac β : ℝ) :
    ampUnreconWithGrad α α_Jac β = 1 - (α + (1 + Real.cos β) / 2) / α_Jac := by rfl

@[simp, grind =]
theorem ampUnreconWithGrad_apply (α α_Jac β : ℝ) :
    ampUnreconWithGrad α α_Jac β = 1 - (α + (1 + Real.cos β) / 2) / α_Jac := by rfl

private lemma cos_lt_one_of_mem_Ioc {β : ℝ} (hβ : β ∈ Set.Ioc 0 Real.pi) : Real.cos β < 1 := by
  rw [← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hβ.1.le, hβ.2⟩ hβ.1

/-- Nonvanishing of `lambdaLHS α_Jac h β` for `α_Jac ≠ 0`, `h ≠ 0`, and `β ∈ (0, π]`. -/
theorem lambdaLHS_ne_zero {α_Jac h β : ℝ} (hJac : α_Jac ≠ 0) (hh : h ≠ 0)
    (hβ : β ∈ Set.Ioc 0 Real.pi) :
    lambdaLHS α_Jac h β ≠ 0 := by
  rw [lambdaLHS_apply]
  have hcos : Real.cos β - 1 ≠ 0 := sub_ne_zero.mpr (cos_lt_one_of_mem_Ioc hβ).ne
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hJac) hcos) hh

/-- Exact identity `1 - λ_RHS^lin / λ_LHS = ampLin α α_Jac β` on `(0, π]`. -/
theorem one_sub_div_lambdaLHS_eq_ampLin (α : ℝ) {α_Jac h β : ℝ} (hβ : β ∈ Set.Ioc 0 Real.pi)
    (hh : h ≠ 0) (hJac : α_Jac ≠ 0) :
    1 - lambdaRHSLin α h β / lambdaLHS α_Jac h β = ampLin α α_Jac β := by
  have hcos : Real.cos β - 1 ≠ 0 := sub_ne_zero.mpr (cos_lt_one_of_mem_Ioc hβ).ne
  simp only [lambdaRHSLin_apply, lambdaLHS_apply, ampLin_apply, Real.sin_sq]
  field_simp [hh, hJac, hcos]
  ring

/-- Exact identity `1 - λ_RHS^quad / λ_LHS = ampQuad α α_Jac β` on `(0, π]`. -/
theorem one_sub_div_lambdaLHS_eq_ampQuad (α : ℝ) {α_Jac h β : ℝ} (hβ : β ∈ Set.Ioc 0 Real.pi)
    (hh : h ≠ 0) (hJac : α_Jac ≠ 0) :
    1 - lambdaRHSQuad α h β / lambdaLHS α_Jac h β = ampQuad α α_Jac β := by
  have hcos : Real.cos β - 1 ≠ 0 := sub_ne_zero.mpr (cos_lt_one_of_mem_Ioc hβ).ne
  simp only [lambdaRHSQuad_apply, lambdaLHS_apply, ampQuad_apply, Real.sin_sq]
  field_simp [hh, hJac, hcos]
  ring

/-- Exact identity `1 - λ_RHS^unrecon,0 / λ_LHS = ampUnreconNoGrad α α_Jac` on `(0, π]`. -/
theorem one_sub_div_lambdaLHS_eq_ampUnreconNoGrad (α : ℝ) {α_Jac h β : ℝ}
    (hβ : β ∈ Set.Ioc 0 Real.pi) (hh : h ≠ 0) (hJac : α_Jac ≠ 0) :
    1 - lambdaRHSUnreconNoGrad α h β / lambdaLHS α_Jac h β = ampUnreconNoGrad α α_Jac := by
  have hcos : Real.cos β - 1 ≠ 0 := sub_ne_zero.mpr (cos_lt_one_of_mem_Ioc hβ).ne
  simp only [lambdaRHSUnreconNoGrad_apply, lambdaLHS_apply, ampUnreconNoGrad_apply]
  field_simp [hh, hJac, hcos]

/-- Exact identity `1 - λ_RHS^unrecon,grad / λ_LHS = ampUnreconWithGrad α α_Jac β` on `(0, π]`.
-/
theorem one_sub_div_lambdaLHS_eq_ampUnreconWithGrad (α : ℝ) {α_Jac h β : ℝ}
    (hβ : β ∈ Set.Ioc 0 Real.pi) (hh : h ≠ 0) (hJac : α_Jac ≠ 0) :
    1 - lambdaRHSUnreconWithGrad α h β / lambdaLHS α_Jac h β =
      ampUnreconWithGrad α α_Jac β := by
  have hcos : Real.cos β - 1 ≠ 0 := sub_ne_zero.mpr (cos_lt_one_of_mem_Ioc hβ).ne
  simp only [lambdaRHSUnreconWithGrad_apply, lambdaLHS_apply, ampUnreconWithGrad_apply, Real.sin_sq]
  field_simp [hh, hJac, hcos]
  ring

/-- Real cosine mode step under `IsDefectCorrectionStep1D` (`f = 0`): the real part of
`fourierMode1D U0 β` is damped exactly by `ampLin α α_Jac β` across all interior cells. -/
theorem isDefectCorrectionStep1D_fourierMode_re (α : ℝ) {α_Jac β : ℝ} {N : ℕ}
    (hN : N ≠ 0) (hJac : α_Jac ≠ 0) (hβ : β ∈ Set.Ioc 0 Real.pi) (U0 : ℂ) :
    let u : ℤ → ℝ := fun k ↦ (fourierMode1D U0 β k).re
    IsDefectCorrectionStep1D α α_Jac N (fun _ ↦ 0) u (fun k ↦ ampLin α α_Jac β * u k) := by
  intro u
  let s : ℝ := ampLin α α_Jac β
  let du : ℤ → ℝ := fun k ↦ (fourierMode1D (((s : ℂ) - 1) * U0) β k).re
  have hh : gridStep1D N ≠ 0 := gridStep1D_ne_zero hN
  have hs : 1 - lambdaRHSLin α (gridStep1D N) β / lambdaLHS α_Jac (gridStep1D N) β = s :=
    one_sub_div_lambdaLHS_eq_ampLin α hβ hh hJac
  have hLHS : lambdaLHS α_Jac (gridStep1D N) β ≠ 0 := lambdaLHS_ne_zero hJac hh hβ
  have hm1 : ∀ k : ℤ, fourierMode1D (((s : ℂ) - 1) * U0) β k =
      ((s - 1 : ℝ) : ℂ) * fourierMode1D U0 β k := fun k ↦ by
    simp only [fourierMode1D_apply]; push_cast; ring
  have hstep : lambdaLHS α_Jac (gridStep1D N) β * (s - 1) = -lambdaRHSLin α (gridStep1D N) β := by
    have hs' : lambdaRHSLin α (gridStep1D N) β / lambdaLHS α_Jac (gridStep1D N) β = 1 - s := by
      linarith
    calc lambdaLHS α_Jac (gridStep1D N) β * (s - 1)
        = -(lambdaLHS α_Jac (gridStep1D N) β *
            (lambdaRHSLin α (gridStep1D N) β / lambdaLHS α_Jac (gridStep1D N) β)) := by
          rw [hs']; ring
      _ = -lambdaRHSLin α (gridStep1D N) β := by rw [mul_div_cancel₀ _ hLHS]
  refine ⟨du, fun k ↦ ?_, fun j _ _ ↦ ?_⟩
  · dsimp only [du, u]; rw [hm1 k, Complex.re_ofReal_mul]; ring
  · have hj : jacobianOp1D α_Jac (gridStep1D N) du j =
        (jacobianOp1DC α_Jac (gridStep1D N) (fourierMode1D (((s : ℂ) - 1) * U0) β) j).re :=
      (jacobianOp1DC_re α_Jac (gridStep1D N) (fourierMode1D (((s : ℂ) - 1) * U0) β) j).symm
    have hf : (fluxDiff1DC α (gridStep1D N) (fourierMode1D U0 β) j).re =
        residual1D (fun _ ↦ 0) (alphaFlux1D α (gridStep1D N))
          (fun k : ℤ ↦ ((k : ℝ) - 1 / 2) * gridStep1D N) (gridStep1D N) u j := by
      rw [fluxDiff1DC_re, residual1D_apply, zero_mul, sub_zero]
    rw [hj, jacobianOp1DC_fourierMode, ← hf, fluxDiff1DC_fourierMode, hm1 j, ← mul_assoc,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hstep, neg_mul]

/-! ### 4. Stability Theorems, Thresholds, Special Cases, and Errata Witnesses -/

/-- Same-sign strict inequality criterion: if `a` and `b` share the same sign and `|b| < |a|`,
then `|1 - b / a| < 1`. -/
theorem abs_one_sub_div_lt_one_of_same_sign {a b : ℝ}
    (h : (0 < a ∧ 0 < b ∧ b < a) ∨ (a < 0 ∧ b < 0 ∧ a < b)) : |1 - b / a| < 1 := by
  rw [abs_lt]
  rcases h with ⟨ha, hb, hba⟩ | ⟨ha, hb, hab⟩
  · have := div_pos hb ha; have := (div_lt_one ha).mpr hba; constructor <;> linarith
  · have := div_pos_of_neg_of_neg hb ha; have := (div_lt_one_of_neg ha).mpr hab
    constructor <;> linarith

/-- Zero-damping counterexample to the prose claim `|λ_RHS| < |λ_LHS| → stable`:
for `α = 0`, `α_Jac = 4/3`, `h = 1`, we have `|λ_RHS(β)| < |λ_LHS(β)|` for every `β ∈ (0, π]`,
yet `ampLin 0 (4 / 3) π = 1`. -/
theorem not_stable_at_alpha_zero_despite_lt :
    (∀ β ∈ Set.Ioc 0 Real.pi, |lambdaRHSLin 0 1 β| < |lambdaLHS (4 / 3) 1 β|) ∧
      ampLin 0 (4 / 3) Real.pi = 1 ∧ ¬ |ampLin 0 (4 / 3) Real.pi| < 1 := by
  refine ⟨fun β hβ ↦ ?_, by rw [ampLin_apply, Real.cos_pi]; norm_num,
    by rw [ampLin_apply, Real.cos_pi]; norm_num⟩
  have h1m : 0 < 1 - Real.cos β := sub_pos.mpr (cos_lt_one_of_mem_Ioc hβ)
  have hRHS : |lambdaRHSLin 0 1 β| = (1 - Real.cos β) * (1 + Real.cos β) := by
    rw [lambdaRHSLin_apply, div_one, zero_mul, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _),
      Real.sin_sq]; ring
  have hLHS : |lambdaLHS (4 / 3) 1 β| = (8 / 3 : ℝ) * (1 - Real.cos β) := by
    rw [lambdaLHS_apply, div_one,
      show 2 * (4 / 3 : ℝ) * (Real.cos β - 1) = -((8 / 3 : ℝ) * (1 - Real.cos β)) by ring,
      abs_neg, abs_of_pos (mul_pos (by norm_num) h1m)]
  rw [hRHS, hLHS]
  have : 1 + Real.cos β < (8 / 3 : ℝ) := by linarith [Real.cos_le_one β]
  nlinarith

private lemma abs_convex_comb_le_max {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |(1 - t) * a + t * b| ≤ max |a| |b| := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  calc |(1 - t) * a + t * b| ≤ |(1 - t) * a| + |t * b| := abs_add_le _ _
    _ = (1 - t) * |a| + t * |b| := by
      rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht0]
    _ ≤ (1 - t) * max |a| |b| + t * max |a| |b| := by
      gcongr; exacts [le_max_left _ _, le_max_right _ _]
    _ = max |a| |b| := by ring

private lemma convex_comb_abs_lt_one_of_pos {t a b : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (ha : |a| ≤ 1) (hb : |b| < 1) : |(1 - t) * a + t * b| < 1 := by
  have := sub_nonneg.mpr ht1; have := abs_le.mp ha; have := abs_lt.mp hb
  rw [abs_lt]; constructor <;> nlinarith

private lemma affine_cos_Icc_abs_lt_one_iff {a b : ℝ}
    (F : ℝ → ℝ) (hF : ∀ β, F β = ((1 + Real.cos β) / 2) * a + ((1 - Real.cos β) / 2) * b) :
    (∀ β ∈ Set.Icc 0 Real.pi, |F β| < 1) ↔ |a| < 1 ∧ |b| < 1 := by
  constructor
  · intro h
    have h0 := h 0 ⟨le_rfl, Real.pi_pos.le⟩; have hpi := h Real.pi ⟨Real.pi_pos.le, le_rfl⟩
    rw [hF 0, Real.cos_zero] at h0; rw [hF Real.pi, Real.cos_pi] at hpi
    norm_num at h0 hpi; exact ⟨h0, hpi⟩
  · rintro ⟨ha, hb⟩ β _; rw [hF β]
    rw [show (1 + Real.cos β) / 2 = 1 - (1 - Real.cos β) / 2 by ring]
    exact lt_of_le_of_lt (abs_convex_comb_le_max (by linarith [Real.cos_le_one β])
      (by linarith [Real.neg_one_le_cos β])) (max_lt ha hb)

private lemma affine_cos_Ioc_abs_lt_one_iff {a b : ℝ} (ha_le : a ≤ 1)
    (F : ℝ → ℝ) (hF : ∀ β, F β = ((1 + Real.cos β) / 2) * a + ((1 - Real.cos β) / 2) * b) :
    (∀ β ∈ Set.Ioc 0 Real.pi, |F β| < 1) ↔ -1 ≤ a ∧ |b| < 1 := by
  constructor
  · intro h
    have hpi := h Real.pi ⟨Real.pi_pos, le_rfl⟩
    rw [hF Real.pi, Real.cos_pi] at hpi; norm_num at hpi
    refine ⟨?_, hpi⟩; by_contra hlt; push Not at hlt
    have hcont : Continuous F := by
      rw [show F = fun β ↦ ((1 + Real.cos β) / 2) * a + ((1 - Real.cos β) / 2) * b from
        funext hF]; fun_prop
    have hF0 : F 0 = a := by rw [hF 0, Real.cos_zero]; ring
    rcases Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (-1 - a) (by linarith)
      with ⟨δ, hδ, hball⟩
    let β : ℝ := min (δ / 2) Real.pi
    have hβ_mem : β ∈ Set.Ioc 0 Real.pi := ⟨lt_min (half_pos hδ) Real.pi_pos, min_le_right _ _⟩
    have hβ_dist : dist β 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hβ_mem.1]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    have hd := hball hβ_dist; rw [Real.dist_eq, hF0, abs_lt] at hd
    linarith [(abs_lt.mp (h β hβ_mem)).1]
  · rintro ⟨ha_ge, hb⟩ β hβ; rw [hF β]
    rw [show (1 + Real.cos β) / 2 = 1 - (1 - Real.cos β) / 2 by ring]
    exact convex_comb_abs_lt_one_of_pos (half_pos (sub_pos.mpr (cos_lt_one_of_mem_Ioc hβ)))
      (by linarith [Real.neg_one_le_cos β]) (abs_le.mpr ⟨ha_ge, ha_le⟩) hb

private lemma one_sub_div_abs_lt_one_iff {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    |1 - c / d| < 1 ↔ c / 2 < d := by
  rw [abs_lt]; have := div_pos hc hd
  constructor
  · intro h; have h2 : c / d < 2 := by linarith
    rw [div_lt_iff₀ hd] at h2; linarith
  · intro h; have h2 : c / d < 2 := (div_lt_iff₀ hd).mpr (by linarith)
    constructor <;> linarith

private lemma one_sub_div_ge_neg_one_iff {d : ℝ} (hd : 0 < d) :
    (-1 ≤ 1 - 1 / d) ↔ 1 / 2 ≤ d := by
  constructor
  · intro h; have hle : 1 / d ≤ 2 := by linarith
    rw [div_le_iff₀ hd] at hle; linarith
  · intro h; have hle : 1 / d ≤ 2 := (div_le_iff₀ hd).mpr (by linarith); linarith

private lemma affine_cos_abs_le_max {a b : ℝ}
    (F : ℝ → ℝ) (hF : ∀ β, F β = ((1 + Real.cos β) / 2) * a + ((1 - Real.cos β) / 2) * b) :
    ∀ β, |F β| ≤ max |a| |b| := fun β ↦ by
  rw [hF β, show (1 + Real.cos β) / 2 = 1 - (1 - Real.cos β) / 2 by ring]
  exact abs_convex_comb_le_max (by linarith [Real.cos_le_one β])
    (by linarith [Real.neg_one_le_cos β])

/-- Convex-combination identity for `ampLin` between its endpoint values at `β = 0` and `β = π`. -/
theorem ampLin_eq_convex_comb (α α_Jac β : ℝ) :
    ampLin α α_Jac β =
      ((1 + Real.cos β) / 2) * (1 - 1 / α_Jac) +
        ((1 - Real.cos β) / 2) * (1 - α / α_Jac) := by
  rw [ampLin_apply]; ring

/-- Endpoint value of `ampLin` at `β = 0`: `1 - 1 / α_Jac`. -/
theorem ampLin_zero (α α_Jac : ℝ) : ampLin α α_Jac 0 = 1 - 1 / α_Jac := by
  rw [ampLin_apply, Real.cos_zero]; ring

/-- Endpoint value of `ampLin` at `β = π`: `1 - α / α_Jac`. -/
theorem ampLin_pi (α α_Jac : ℝ) : ampLin α α_Jac Real.pi = 1 - α / α_Jac := by
  rw [ampLin_apply, Real.cos_pi]; ring

/-- Global magnitude bound for `ampLin`: `|ampLin α α_Jac β| ≤ max |1 - 1 / α_Jac| |1 - α / α_Jac|`.
-/
theorem ampLin_abs_le_max (α α_Jac β : ℝ) :
    |ampLin α α_Jac β| ≤ max |1 - 1 / α_Jac| |1 - α / α_Jac| :=
  affine_cos_abs_le_max (ampLin α α_Jac) (ampLin_eq_convex_comb α α_Jac) β

/-- Exact stability characterization for `ampLin` on `[0, π]`: for `0 < α` and `0 < α_Jac`,
`|ampLin α α_Jac β| < 1` for all `β ∈ [0, π]` iff `1 / 2 < α_Jac ∧ α / 2 < α_Jac`. -/
theorem stable_ampLin_iff {α α_Jac : ℝ} (hα : 0 < α) (hJac : 0 < α_Jac) :
    (∀ β ∈ Set.Icc 0 Real.pi, |ampLin α α_Jac β| < 1) ↔
      1 / 2 < α_Jac ∧ α / 2 < α_Jac := by
  rw [affine_cos_Icc_abs_lt_one_iff (ampLin α α_Jac) (ampLin_eq_convex_comb α α_Jac),
    one_sub_div_abs_lt_one_iff zero_lt_one hJac, one_sub_div_abs_lt_one_iff hα hJac]

/-- Sharp stability characterization for `ampLin` on `(0, π]`: when `0 < α` and `0 < α_Jac`,
strict damping on `(0, π]` holds iff `1 / 2 ≤ α_Jac ∧ α / 2 < α_Jac`. -/
theorem stable_ampLin_Ioc_iff {α α_Jac : ℝ} (hα : 0 < α) (hJac : 0 < α_Jac) :
    (∀ β ∈ Set.Ioc 0 Real.pi, |ampLin α α_Jac β| < 1) ↔
      1 / 2 ≤ α_Jac ∧ α / 2 < α_Jac := by
  have ha_le : 1 - 1 / α_Jac ≤ 1 := sub_le_self 1 (div_nonneg zero_le_one hJac.le)
  rw [affine_cos_Ioc_abs_lt_one_iff ha_le (ampLin α α_Jac) (ampLin_eq_convex_comb α α_Jac),
    one_sub_div_ge_neg_one_iff hJac, one_sub_div_abs_lt_one_iff hα hJac]

/-- Exact stability characterization for `ampLin` at `α = 4 / 3` on `(0, π]`:
`|ampLin (4 / 3) α_Jac β| < 1` for all `β ∈ (0, π]` iff `2 / 3 < α_Jac`. -/
theorem stable_ampLin_four_thirds_iff {α_Jac : ℝ} (hJac : 0 < α_Jac) :
    (∀ β ∈ Set.Ioc 0 Real.pi, |ampLin (4 / 3) α_Jac β| < 1) ↔ 2 / 3 < α_Jac := by
  rw [stable_ampLin_Ioc_iff (by norm_num) hJac]
  exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- Exact stability characterization for `ampLin` at `α = 4 / 3` on `[0, π]`:
`|ampLin (4 / 3) α_Jac β| < 1` for all `β ∈ [0, π]` iff `2 / 3 < α_Jac`. -/
theorem stable_ampLin_four_thirds_Icc_iff {α_Jac : ℝ} (hJac : 0 < α_Jac) :
    (∀ β ∈ Set.Icc 0 Real.pi, |ampLin (4 / 3) α_Jac β| < 1) ↔ 2 / 3 < α_Jac := by
  rw [stable_ampLin_iff (by norm_num) hJac]
  exact ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨by linarith, by linarith⟩⟩

/-- At zero damping `α = 0` with `1 / 2 ≤ α_Jac`, `|ampLin 0 α_Jac β| ≤ 1` for every `β` and the
maximum `1` is attained at the Nyquist frequency `β = π`. -/
theorem ampLin_zero_alpha_abs_le_one {α_Jac : ℝ} (hJac : 1 / 2 ≤ α_Jac) :
    (∀ β : ℝ, |ampLin 0 α_Jac β| ≤ 1) ∧ ampLin 0 α_Jac Real.pi = 1 := by
  have hJac_pos : 0 < α_Jac := by linarith
  have h1 : |1 - 1 / α_Jac| ≤ 1 := by
    rw [abs_le]
    have hd_pos : 0 < 1 / α_Jac := div_pos zero_lt_one hJac_pos
    have hd_le : 1 / α_Jac ≤ 2 := (div_le_iff₀ hJac_pos).mpr (by linarith)
    constructor <;> linarith
  refine ⟨fun β ↦ ?_, by rw [ampLin_pi]; norm_num⟩
  calc |ampLin 0 α_Jac β| ≤ max |1 - 1 / α_Jac| |1 - 0 / α_Jac| := ampLin_abs_le_max _ _ _
    _ ≤ 1 := max_le h1 (by norm_num)

/-- At `α = 4 / 3` and `α_Jac > 0`, Nyquist instability `1 ≤ |ampLin (4 / 3) α_Jac π|` holds
if and only if `α_Jac ≤ 2 / 3`. -/
theorem ampLin_four_thirds_unstable_pi_iff {α_Jac : ℝ} (hJac : 0 < α_Jac) :
    1 ≤ |ampLin (4 / 3) α_Jac Real.pi| ↔ α_Jac ≤ 2 / 3 := by
  rw [ampLin_pi]
  constructor
  · intro h; by_contra hgt; push Not at hgt
    have hlt := (one_sub_div_abs_lt_one_iff (by norm_num : (0 : ℝ) < 4 / 3) hJac).mpr (by linarith)
    linarith
  · intro hle
    have hge : 2 ≤ (4 / 3 : ℝ) / α_Jac := (le_div_iff₀ hJac).mpr (by linarith)
    rw [abs_of_nonpos (by linarith)]; linarith

/-- Concrete benchmark: at `α = 4 / 3` and `α_Jac = 4 / 3`, `|ampLin (4 / 3) (4 / 3) β| ≤ 1 / 4`
for every `β`, with value `1 / 4` at `β = 0` and `0` at `β = π`. -/
theorem ampLin_four_thirds_four_thirds_le :
    (∀ β : ℝ, |ampLin (4 / 3) (4 / 3) β| ≤ 1 / 4) ∧
      ampLin (4 / 3) (4 / 3) 0 = 1 / 4 ∧
      ampLin (4 / 3) (4 / 3) Real.pi = 0 := by
  refine ⟨fun β ↦ ?_, by rw [ampLin_zero]; norm_num, by rw [ampLin_pi]; norm_num⟩
  calc |ampLin (4 / 3) (4 / 3) β|
      ≤ max |1 - 1 / (4 / 3 : ℝ)| |1 - (4 / 3 : ℝ) / (4 / 3)| := ampLin_abs_le_max _ _ _
    _ = 1 / 4 := by norm_num

/-- Concrete benchmark: at `α = 4 / 3` and `α_Jac = 5`, `|ampLin (4 / 3) 5 β| ≤ 4 / 5 < 1`
for every `β`, with slower damping (`4 / 5 > 1 / 4`) at `β = 0`. -/
theorem ampLin_four_thirds_five_le :
    (∀ β : ℝ, |ampLin (4 / 3) 5 β| ≤ 4 / 5) ∧
      ampLin (4 / 3) 5 0 = 4 / 5 ∧
      (1 / 4 : ℝ) < 4 / 5 := by
  refine ⟨fun β ↦ ?_, by rw [ampLin_zero]; norm_num, by norm_num⟩
  calc |ampLin (4 / 3) 5 β|
      ≤ max |1 - 1 / (5 : ℝ)| |1 - (4 / 3 : ℝ) / 5| := ampLin_abs_le_max _ _ _
    _ = 4 / 5 := by norm_num

/-- Concrete instability benchmark: at `α = 4 / 3` and `α_Jac = 3 / 5`, the Nyquist amplification
factor is `-(11 / 9)`, so `|ampLin (4 / 3) (3 / 5) π| = 11 / 9 > 1`. -/
theorem ampLin_four_thirds_three_fifths_pi :
    ampLin (4 / 3) (3 / 5) Real.pi = -(11 / 9) ∧
      |ampLin (4 / 3) (3 / 5) Real.pi| = 11 / 9 ∧
      1 < |ampLin (4 / 3) (3 / 5) Real.pi| := by
  rw [ampLin_pi]; norm_num

/-- Convex-combination identity for `ampQuad` between its endpoint values at `β = 0` and `β = π`.
-/
theorem ampQuad_eq_convex_comb (α α_Jac β : ℝ) :
    ampQuad α α_Jac β =
      ((1 + Real.cos β) / 2) * (1 - 1 / α_Jac) +
        ((1 - Real.cos β) / 2) * (1 - α / (2 * α_Jac)) := by
  rw [ampQuad_apply]; ring

/-- Endpoint value of `ampQuad` at `β = 0`: `1 - 1 / α_Jac`. -/
theorem ampQuad_zero (α α_Jac : ℝ) : ampQuad α α_Jac 0 = 1 - 1 / α_Jac := by
  rw [ampQuad_apply, Real.cos_zero]; ring

/-- Endpoint value of `ampQuad` at `β = π`: `1 - α / (2 * α_Jac)`. -/
theorem ampQuad_pi (α α_Jac : ℝ) : ampQuad α α_Jac Real.pi = 1 - α / (2 * α_Jac) := by
  rw [ampQuad_apply, Real.cos_pi]; ring

/-- Global magnitude bound for `ampQuad`:
`|ampQuad α α_Jac β| ≤ max |1 - 1 / α_Jac| |1 - α / (2 * α_Jac)|`. -/
theorem ampQuad_abs_le_max (α α_Jac β : ℝ) :
    |ampQuad α α_Jac β| ≤ max |1 - 1 / α_Jac| |1 - α / (2 * α_Jac)| :=
  affine_cos_abs_le_max (ampQuad α α_Jac) (ampQuad_eq_convex_comb α α_Jac) β

/-- Exact stability characterization for `ampQuad` on `[0, π]`: for `0 < α` and `0 < α_Jac`,
`|ampQuad α α_Jac β| < 1` for all `β ∈ [0, π]` iff `1 / 2 < α_Jac ∧ α / 4 < α_Jac`. -/
theorem stable_ampQuad_iff {α α_Jac : ℝ} (hα : 0 < α) (hJac : 0 < α_Jac) :
    (∀ β ∈ Set.Icc 0 Real.pi, |ampQuad α α_Jac β| < 1) ↔
      1 / 2 < α_Jac ∧ α / 4 < α_Jac := by
  rw [affine_cos_Icc_abs_lt_one_iff (ampQuad α α_Jac) (ampQuad_eq_convex_comb α α_Jac),
    one_sub_div_abs_lt_one_iff zero_lt_one hJac,
    one_sub_div_abs_lt_one_iff hα (by positivity : 0 < 2 * α_Jac)]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- Sharp stability characterization for `ampQuad` on `(0, π]`: when `0 < α` and `0 < α_Jac`,
strict damping on `(0, π]` holds iff `1 / 2 ≤ α_Jac ∧ α / 4 < α_Jac`. -/
theorem stable_ampQuad_Ioc_iff {α α_Jac : ℝ} (hα : 0 < α) (hJac : 0 < α_Jac) :
    (∀ β ∈ Set.Ioc 0 Real.pi, |ampQuad α α_Jac β| < 1) ↔
      1 / 2 ≤ α_Jac ∧ α / 4 < α_Jac := by
  have ha_le : 1 - 1 / α_Jac ≤ 1 := sub_le_self 1 (div_nonneg zero_le_one hJac.le)
  rw [affine_cos_Ioc_abs_lt_one_iff ha_le (ampQuad α α_Jac) (ampQuad_eq_convex_comb α α_Jac),
    one_sub_div_ge_neg_one_iff hJac,
    one_sub_div_abs_lt_one_iff hα (by positivity : 0 < 2 * α_Jac)]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- Concrete quadratic stabilization benchmark: at `α = 4 / 3` and `α_Jac = 3 / 5`,
`|ampQuad (4 / 3) (3 / 5) β| ≤ 2 / 3 < 1` for all `β ∈ [0, π]`, with
`ampQuad (4 / 3) (3 / 5) π = -(1 / 9)`. -/
theorem ampQuad_four_thirds_three_fifths_le :
    (∀ β ∈ Set.Icc 0 Real.pi, |ampQuad (4 / 3) (3 / 5) β| ≤ 2 / 3) ∧
      (∀ β ∈ Set.Icc 0 Real.pi, |ampQuad (4 / 3) (3 / 5) β| < 1) ∧
      ampQuad (4 / 3) (3 / 5) Real.pi = -(1 / 9) := by
  have hle : ∀ β : ℝ, |ampQuad (4 / 3) (3 / 5) β| ≤ 2 / 3 := fun β ↦ by
    calc |ampQuad (4 / 3) (3 / 5) β|
        ≤ max |1 - 1 / (3 / 5 : ℝ)| |1 - (4 / 3 : ℝ) / (2 * (3 / 5))| :=
          ampQuad_abs_le_max _ _ _
      _ = 2 / 3 := by norm_num
  exact ⟨fun β _ ↦ hle β, fun β _ ↦ lt_of_le_of_lt (hle β) (by norm_num),
    by rw [ampQuad_pi]; norm_num⟩

/-- Erratum witness for the printed quadratic Fourier symbol: omitting the factor `2` in the
denominator gives amplification magnitude `11 / 9 > 1` at `α = 4 / 3`, `α_Jac = 3 / 5`,
`β = π`. -/
theorem lambdaRHSQuadPrinted_erratum_witness :
    |1 - lambdaRHSQuadPrinted (4 / 3) 1 Real.pi / lambdaLHS (3 / 5) 1 Real.pi| = 11 / 9 ∧
      1 < |1 - lambdaRHSQuadPrinted (4 / 3) 1 Real.pi / lambdaLHS (3 / 5) 1 Real.pi| := by
  simp only [lambdaRHSQuadPrinted_apply, lambdaLHS_apply, Real.sin_pi, Real.cos_pi]
  norm_num

/-- Characterization of $h$-ellipticity for `alphaLinearWeights α`: the Fourier diffusion symbol
is $h$-elliptic if and only if `0 < α`. -/
theorem isHEllipticSymbol_alphaLinearWeights_iff (α : ℝ) :
    NumericalAnalysis.IsHEllipticSymbol
      (NumericalAnalysis.diffusionSymbol 2 (alphaLinearWeights α)) ↔ 0 < α := by
  constructor
  · intro hhell
    have hnyq := hhell.nyquist_neg
    rw [diffusionSymbol_alphaLinearWeights, Real.sin_pi, Real.cos_pi] at hnyq
    linarith
  · rw [NumericalAnalysis.isHEllipticSymbol_iff]
    intro hα θ hθ
    rw [diffusionSymbol_alphaLinearWeights, Real.sin_sq]
    have hid : α * (1 - Real.cos θ ^ 2 + 2 * Real.cos θ - 2) - (1 - Real.cos θ ^ 2) =
        -(1 - Real.cos θ) * (α * (1 - Real.cos θ) + (1 + Real.cos θ)) := by ring
    rw [hid]
    have hcos_le : Real.cos θ ≤ 0 := by
      rw [← Real.cos_pi_div_two]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩ hθ.1
    have h1m : 0 < 1 - Real.cos θ := by linarith
    have h1p : 0 ≤ 1 + Real.cos θ := by linarith [Real.neg_one_le_cos θ]
    have hfac : 0 < α * (1 - Real.cos θ) + (1 + Real.cos θ) := by nlinarith
    nlinarith

/-- At zero damping `α = 0`, `alphaLinearWeights 0` is not $h$-elliptic. -/
theorem not_isHEllipticSymbol_alphaLinearWeights_zero :
    ¬ NumericalAnalysis.IsHEllipticSymbol
      (NumericalAnalysis.diffusionSymbol 2 (alphaLinearWeights 0)) := by
  rw [alphaLinearWeights_zero]
  exact NumericalAnalysis.not_isHEllipticSymbol_twoDxCentral 2

/-- Stability threshold for the unreconstructed no-gradient scheme: when `0 < α` and `0 < α_Jac`,
`|ampUnreconNoGrad α α_Jac| < 1 ↔ α / 2 < α_Jac`. -/
theorem stable_ampUnreconNoGrad_iff {α α_Jac : ℝ} (hα : 0 < α) (hJac : 0 < α_Jac) :
    |ampUnreconNoGrad α α_Jac| < 1 ↔ α / 2 < α_Jac := by
  rw [ampUnreconNoGrad_apply]; exact one_sub_div_abs_lt_one_iff hα hJac

/-- Specialization of `stable_ampUnreconNoGrad_iff` at `α = 1`: `1 / 2 < α_Jac`. -/
theorem stable_ampUnreconNoGrad_one_iff {α_Jac : ℝ} (hJac : 0 < α_Jac) :
    |ampUnreconNoGrad 1 α_Jac| < 1 ↔ 1 / 2 < α_Jac :=
  stable_ampUnreconNoGrad_iff zero_lt_one hJac

/-- Unstable benchmark for the unreconstructed no-gradient scheme at `α = 1`, `α_Jac = 2 / 5`:
amplification factor `-(3 / 2)` with magnitude `3 / 2 > 1`. -/
theorem ampUnreconNoGrad_one_two_fifths :
    ampUnreconNoGrad 1 (2 / 5) = -(3 / 2) ∧ 1 < |ampUnreconNoGrad 1 (2 / 5)| := by
  rw [ampUnreconNoGrad_apply]; norm_num

/-- Stable benchmark for the unreconstructed no-gradient scheme at `α = 1`, `α_Jac = 3 / 2`:
amplification factor `1 / 3` with magnitude `1 / 3 < 1`. -/
theorem ampUnreconNoGrad_one_three_halves :
    ampUnreconNoGrad 1 (3 / 2) = 1 / 3 ∧ |ampUnreconNoGrad 1 (3 / 2)| < 1 := by
  rw [ampUnreconNoGrad_apply]; norm_num

/-- Convex-combination identity for `ampUnreconWithGrad`. -/
theorem ampUnreconWithGrad_eq_convex_comb (α α_Jac β : ℝ) :
    ampUnreconWithGrad α α_Jac β =
      ((1 + Real.cos β) / 2) * (1 - (α + 1) / α_Jac) +
        ((1 - Real.cos β) / 2) * (1 - α / α_Jac) := by
  rw [ampUnreconWithGrad_apply]; ring

/-- Global magnitude bound for `ampUnreconWithGrad`. -/
theorem ampUnreconWithGrad_abs_le_max (α α_Jac β : ℝ) :
    |ampUnreconWithGrad α α_Jac β| ≤ max |1 - (α + 1) / α_Jac| |1 - α / α_Jac| :=
  affine_cos_abs_le_max (ampUnreconWithGrad α α_Jac)
    (ampUnreconWithGrad_eq_convex_comb α α_Jac) β

/-- Exact stability characterization on `[0, π]` for `ampUnreconWithGrad`: for `0 < α` and
`0 < α_Jac`, `|ampUnreconWithGrad α α_Jac β| < 1` on `[0, π]` iff `(α + 1) / 2 < α_Jac`. -/
theorem stable_ampUnreconWithGrad_iff {α α_Jac : ℝ} (hα : 0 < α) (hJac : 0 < α_Jac) :
    (∀ β ∈ Set.Icc 0 Real.pi, |ampUnreconWithGrad α α_Jac β| < 1) ↔
      (α + 1) / 2 < α_Jac := by
  rw [affine_cos_Icc_abs_lt_one_iff (ampUnreconWithGrad α α_Jac)
      (ampUnreconWithGrad_eq_convex_comb α α_Jac),
    one_sub_div_abs_lt_one_iff (by linarith : 0 < α + 1) hJac,
    one_sub_div_abs_lt_one_iff hα hJac]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith⟩⟩

/-- Erratum witness for the unreconstructed scheme retaining the averaged gradient: at `α = 1`
and `α_Jac = 3 / 5 > 1 / 2`, the amplification factor at `β = π / 3` equals `-(23 / 12)`,
violating stability (`|-(23 / 12)| > 1`). -/
theorem ampUnreconWithGrad_erratum_witness :
    ampUnreconWithGrad 1 (3 / 5) (Real.pi / 3) = -(23 / 12) ∧
      1 < |ampUnreconWithGrad 1 (3 / 5) (Real.pi / 3)| := by
  rw [ampUnreconWithGrad_apply, Real.cos_pi_div_three]; norm_num

attribute [nolint defsWithUnderscore] jacobianOp1D IsDefectCorrectionStep1D centralDiffGrad1DC
  alphaFlux1DC fluxDiff1DC alphaFluxQuad1DC fluxDiffQuad1DC fluxDiffUnreconWithGrad1DC
  fluxDiffUnreconNoGrad1DC jacobianOp1DC alphaUnreconWithGradWeights fourierMode1D
  fourierModeShift1D lambdaLHS lambdaRHSLin lambdaRHSQuad lambdaRHSQuadPrinted
  lambdaRHSUnreconNoGrad lambdaRHSUnreconWithGrad realExpMode1D ampLin ampQuad ampUnreconNoGrad
  ampUnreconWithGrad
end Papers.arxiv_2608_17664
