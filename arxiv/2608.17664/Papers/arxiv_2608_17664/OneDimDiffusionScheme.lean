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

public import PaperLib.NumericalAnalysis.FiniteDifference.DiffusionDamping
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Dimensional Alpha-Damping Viscous Diffusion Schemes

This module formalizes the one-dimensional finite-volume alpha-damping discretizations of the
diffusion equation $\partial_{xx} u = f(x)$ on uniform grids (`arXiv:2608.17664`, Section 3):

1. **Uniform 1D grid and central difference operators**: uniform spacing `gridStep1D N = 1 / N`,
   cell centers `cellCenter1D N j = (j - 1/2) / N`, central first derivative
   `centralDiffGrad1D`, and three-point second derivative `centralDiffSecond1D`.
2. **Face reconstructions, fluxes, and residuals**: linear (`linReconLeft1D`, `linReconRight1D`,
   `linReconJump1D`, `alphaFlux1D`, `alphaFluxDiff1D`), quadratic (`quadReconLeft1D`,
   `quadReconRight1D`, `quadReconJump1D`, `alphaFluxQuad1D`, `alphaFluxQuadDiff1D`),
   unreconstructed (`alphaFluxUnreconWithGrad1D`, `alphaFluxUnreconNoGrad1D` and their flux
   differences), and general cell residuals `residual1D`.
3. **Stencil equivalences and bridges to `NumericalAnalysis`**: weight families
   `alphaLinearWeights` and `alphaQuadWeights`, equivalence of `alphaLinearWeights 0` with
   `NumericalAnalysis.twoDxCentralWeights`, reduction of `alphaFluxDiff1D` and
   `alphaFluxQuadDiff1D` to `NumericalAnalysis.symmetricDiffComb`, the five-point fourth-order
   stencil at $\alpha = 4 / 3$, exact Fourier diffusion symbol formulas via
   `NumericalAnalysis.diffusionSymbol`, and explicit stencil formulas for the unreconstructed
   schemes with and without the averaged gradient.
4. **Taylor asymptotic expansions**: $\mathcal{O}(h^5)$ leading jump expansions
   $-(1 / 4) u'''(x_m) h^3$ (linear) and $-(1 / 8) u'''(x_m) h^3$ (quadratic), strict reduction of
   the quadratic jump leading magnitude, $\mathcal{O}(h^2)$ consistency of `alphaFluxDiff1D` for
   all $\alpha$ ($C^4$ data), $\mathcal{O}(h^4)$ superconvergence at $\alpha = 4 / 3$ ($C^6$ data),
   $\mathcal{O}(h^2)$ consistency of `alphaFluxQuadDiff1D`, and consistency of
   `alphaFluxUnreconNoGradDiff1D` exclusively at $\alpha = 1$.

## Main declarations

* `Papers.arxiv_2608_17664.gridStep1D`, `Papers.arxiv_2608_17664.cellCenter1D`,
  `Papers.arxiv_2608_17664.centralDiffGrad1D`, `Papers.arxiv_2608_17664.centralDiffSecond1D`.
* `Papers.arxiv_2608_17664.linReconLeft1D`, `Papers.arxiv_2608_17664.linReconRight1D`,
  `Papers.arxiv_2608_17664.linReconJump1D`, `Papers.arxiv_2608_17664.alphaFlux1D`,
  `Papers.arxiv_2608_17664.alphaFluxDiff1D`, `Papers.arxiv_2608_17664.residual1D`.
* `Papers.arxiv_2608_17664.quadReconLeft1D`, `Papers.arxiv_2608_17664.quadReconRight1D`,
  `Papers.arxiv_2608_17664.quadReconJump1D`, `Papers.arxiv_2608_17664.alphaFluxQuad1D`,
  `Papers.arxiv_2608_17664.alphaFluxQuadDiff1D`.
* `Papers.arxiv_2608_17664.alphaFluxUnreconWithGrad1D`,
  `Papers.arxiv_2608_17664.alphaFluxUnreconNoGrad1D`,
  `Papers.arxiv_2608_17664.alphaLinearWeights`, `Papers.arxiv_2608_17664.alphaQuadWeights`,
  `Papers.arxiv_2608_17664.alphaLinearWeights_zero`,
  `Papers.arxiv_2608_17664.alphaFluxDiff1D_eq_symmetricDiffComb`,
  `Papers.arxiv_2608_17664.alphaFluxQuadDiff1D_eq_symmetricDiffComb`,
  `Papers.arxiv_2608_17664.alphaFluxDiff1D_four_thirds`,
  `Papers.arxiv_2608_17664.alphaFluxUnreconNoGradDiff1D_eq`,
  `Papers.arxiv_2608_17664.alphaFluxUnreconWithGradDiff1D_eq`.
* `Papers.arxiv_2608_17664.linReconJump1D_taylor_isBigO`,
  `Papers.arxiv_2608_17664.quadReconJump1D_taylor_isBigO`,
  `Papers.arxiv_2608_17664.quadReconJump_leading_le_linReconJump_leading`,
  `Papers.arxiv_2608_17664.alphaFluxDiff1D_sub_iteratedDeriv_isBigO_sq`,
  `Papers.arxiv_2608_17664.alphaFluxDiff1D_four_thirds_sub_iteratedDeriv_isBigO_pow_four`,
  `Papers.arxiv_2608_17664.alphaFluxUnreconNoGradDiff1D_one_sub_iteratedDeriv_isBigO_sq`,
  `Papers.arxiv_2608_17664.alphaFluxUnreconNoGradDiff1D_sub_iteratedDeriv_limit_eq`,
  `Papers.arxiv_2608_17664.uExact1D`,
  `Papers.arxiv_2608_17664.iteratedDeriv_two_uExact1D`,
  `Papers.arxiv_2608_17664.alphaFluxDiff1D_four_thirds_uExact1D_isBigO_pow_four`.

## Source correspondence

`main.tex` (`arXiv:2608.17664`, Section 3):
* Uniform grid, residual, linear alpha-damping flux, and central gradient:
  `gridStep1D`, `cellCenter1D`, `residual1D`, `alphaFlux1D`, `linReconLeft1D`, `linReconRight1D`,
  `centralDiffGrad1D`.
* Quadratic face reconstruction and jump magnitudes:
  `quadReconLeft1D`, `quadReconRight1D`, `quadReconJump1D`, `alphaFluxQuad1D`,
  `quadReconJump1D_taylor_isBigO`, `linReconJump1D_taylor_isBigO`,
  `quadReconJump_leading_le_linReconJump_leading`.
* Manufactured 1D test solution (`N = 16`): `uExact1D`, `iteratedDeriv_two_uExact1D`,
  `alphaFluxDiff1D_four_thirds_uExact1D_isBigO_pow_four`, `residual1D_uExact1D_N16`.
* Unreconstructed jump scheme and reduction at $\alpha = 1$:
  `alphaFluxUnreconNoGrad1D`, `alphaFluxUnreconWithGrad1D`, `alphaFluxUnreconNoGradDiff1D_eq`,
  `alphaFluxUnreconWithGradDiff1D_eq`,
  `alphaFluxUnreconNoGradDiff1D_one_sub_iteratedDeriv_isBigO_sq`,
  `alphaFluxUnreconNoGradDiff1D_sub_iteratedDeriv_limit_eq`.

## Formalization Notes

In `arXiv:2608.17664` Section 3 (unreconstructed jump discussion), replacing only the solution
jump $u_R - u_L$ by $u_{j+1} - u_j$ while keeping the averaged central-difference gradient yields
`alphaFluxUnreconWithGradDiff1D`, which evaluates to $2(1 + \alpha)$ (equal to $4 \neq 2$ at
$\alpha = 1$) on $u(x) = x^2$. The three-point diffusion scheme $(u_{j+1} - 2 u_j + u_{j-1}) / h^2$
at $\alpha = 1$ is recovered only when the averaged gradient is also dropped
(`alphaFluxUnreconNoGradDiff1D`).
-/

public section

open Filter Set PaperLib
open scoped Asymptotics Topology

namespace Papers.arxiv_2608_17664

/-! ### 1. 1D Uniform Grid and Central Finite Differences -/

/-- Uniform grid spacing `h = 1 / N` on `[0, 1]` with `N` cells. -/
noncomputable def gridStep1D (N : ℕ) : ℝ := 1 / (N : ℝ)

theorem gridStep1D_def (N : ℕ) : gridStep1D N = 1 / (N : ℝ) := by rfl

@[simp, grind =]
theorem gridStep1D_apply (N : ℕ) : gridStep1D N = 1 / (N : ℝ) := by rfl

/-- Positivity of `gridStep1D N` when `N ≠ 0`. -/
theorem gridStep1D_pos {N : ℕ} (hN : N ≠ 0) : 0 < gridStep1D N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [gridStep1D_apply]
  positivity

/-- Nonvanishing of `gridStep1D N` when `N ≠ 0`. -/
theorem gridStep1D_ne_zero {N : ℕ} (hN : N ≠ 0) : gridStep1D N ≠ 0 :=
  (gridStep1D_pos hN).ne'

/-- Product `(N : ℝ) * gridStep1D N = 1` when `N ≠ 0`. -/
theorem natCast_mul_gridStep1D {N : ℕ} (hN : N ≠ 0) : (N : ℝ) * gridStep1D N = 1 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [gridStep1D_apply, mul_one_div_cancel hNne]

/-- Cell center `x_j = (j - 1 / 2) * gridStep1D N` on an `N`-cell uniform grid on `[0, 1]`. -/
noncomputable def cellCenter1D (N j : ℕ) : ℝ := ((j : ℝ) - 1 / 2) * gridStep1D N

theorem cellCenter1D_def (N j : ℕ) :
    cellCenter1D N j = ((j : ℝ) - 1 / 2) * gridStep1D N := by rfl

@[simp, grind =]
theorem cellCenter1D_apply (N j : ℕ) :
    cellCenter1D N j = ((j : ℝ) - 1 / 2) * gridStep1D N := by rfl

/-- Adjacent cell centers on a uniform grid are separated by `gridStep1D N`. -/
theorem cellCenter1D_succ_sub (N j : ℕ) :
    cellCenter1D N (j + 1) - cellCenter1D N j = gridStep1D N := by
  simp only [cellCenter1D_apply, Nat.cast_succ]
  ring

/-- Interior cell centers `1 ≤ j` lie strictly to the right of `0` when `N ≠ 0`. -/
theorem cellCenter1D_pos {N j : ℕ} (hN : N ≠ 0) (hj : 1 ≤ j) : 0 < cellCenter1D N j := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hh : 0 < gridStep1D N := gridStep1D_pos hN
  rw [cellCenter1D_apply]
  exact mul_pos (by linarith) hh

/-- Cell centers `j ≤ N` lie strictly to the left of `1` when `N ≠ 0`. -/
theorem cellCenter1D_lt_one {N j : ℕ} (hN : N ≠ 0) (hj : j ≤ N) : cellCenter1D N j < 1 := by
  have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj
  have hh : 0 < gridStep1D N := gridStep1D_pos hN
  rw [cellCenter1D_apply]
  have hlt : ((j : ℝ) - 1 / 2) * gridStep1D N < (N : ℝ) * gridStep1D N :=
    mul_lt_mul_of_pos_right (by linarith) hh
  rwa [natCast_mul_gridStep1D hN] at hlt

/-- Cell centers `1 ≤ j ≤ N` lie in the open unit interval `(0, 1)` when `N ≠ 0`. -/
theorem cellCenter1D_mem_Ioo {N j : ℕ} (hN : N ≠ 0) (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    cellCenter1D N j ∈ Set.Ioo 0 1 :=
  ⟨cellCenter1D_pos hN hj1, cellCenter1D_lt_one hN hjN⟩

/-- Central finite-difference first derivative `(u (j + 1) - u (j - 1)) / (2 * h)`. -/
noncomputable def centralDiffGrad1D (h : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  (u (j + 1) - u (j - 1)) / (2 * h)

theorem centralDiffGrad1D_def (h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    centralDiffGrad1D h u j = (u (j + 1) - u (j - 1)) / (2 * h) := by rfl

@[simp, grind =]
theorem centralDiffGrad1D_apply (h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    centralDiffGrad1D h u j = (u (j + 1) - u (j - 1)) / (2 * h) := by rfl

/-- Shifted central gradient `(u (j + 2) - u j) / (2 * h)` at cell `j + 1`. -/
theorem centralDiffGrad1D_add_one (h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    centralDiffGrad1D h u (j + 1) = (u (j + 2) - u j) / (2 * h) := by
  rw [centralDiffGrad1D_apply, show j + 1 + 1 = j + 2 by ring, show j + 1 - 1 = j by ring]

/-- Central finite-difference first derivative annihilates constant grid functions. -/
theorem centralDiffGrad1D_const (h c : ℝ) (j : ℤ) :
    centralDiffGrad1D h (fun _ ↦ c) j = 0 := by
  simp only [centralDiffGrad1D_apply, sub_self, zero_div]

/-- Central finite-difference first derivative is exact on affine grid functions when `h ≠ 0`. -/
theorem centralDiffGrad1D_affine {h : ℝ} (hh : h ≠ 0) (a b : ℝ) (j : ℤ) :
    centralDiffGrad1D h (fun k ↦ a * ((k : ℝ) * h) + b) j = a := by
  simp only [centralDiffGrad1D_apply, Int.cast_add, Int.cast_sub, Int.cast_one]
  field_simp [hh]
  ring

/-- Three-point central second derivative `(u (j + 1) - 2 * u j + u (j - 1)) / h ^ 2`. -/
noncomputable def centralDiffSecond1D (h : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  (u (j + 1) - 2 * u j + u (j - 1)) / h ^ 2

theorem centralDiffSecond1D_def (h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    centralDiffSecond1D h u j = (u (j + 1) - 2 * u j + u (j - 1)) / h ^ 2 := by rfl

@[simp, grind =]
theorem centralDiffSecond1D_apply (h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    centralDiffSecond1D h u j = (u (j + 1) - 2 * u j + u (j - 1)) / h ^ 2 := by rfl

/-- Three-point central second derivative annihilates affine grid functions. -/
theorem centralDiffSecond1D_affine (h a b : ℝ) (j : ℤ) :
    centralDiffSecond1D h (fun k ↦ a * ((k : ℝ) * h) + b) j = 0 := by
  simp only [centralDiffSecond1D_apply, Int.cast_add, Int.cast_sub, Int.cast_one]
  have hnum : (a * (((j : ℝ) + 1) * h) + b) - 2 * (a * ((j : ℝ) * h) + b) +
      (a * (((j : ℝ) - 1) * h) + b) = 0 := by ring
  rw [hnum, zero_div]

/-- Three-point central second derivative is exact on `x ↦ x ^ 2` when `h ≠ 0`. -/
theorem centralDiffSecond1D_sq {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    centralDiffSecond1D h (fun k ↦ ((k : ℝ) * h) ^ 2) j = 2 := by
  simp only [centralDiffSecond1D_apply, Int.cast_add, Int.cast_sub, Int.cast_one]
  field_simp [hh]
  ring

/-- Bridge from `centralDiffSecond1D` to `NumericalAnalysis.symmetricDiffComb`. -/
theorem centralDiffSecond1D_eq_symmetricDiffComb (h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    centralDiffSecond1D h u j = NumericalAnalysis.symmetricDiffComb 1 (fun _ ↦ 1) h u j := by
  rw [centralDiffSecond1D_apply, NumericalAnalysis.symmetricDiffComb_apply]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_pow, div_one, smul_eq_mul]
  ring

/-- Bridge from `centralDiffSecond1D` on a uniform grid to `NumericalAnalysis.evenCenteredDiff 1`.
-/
theorem centralDiffSecond1D_grid_eq_evenCenteredDiff (h : ℝ) (u : ℝ → ℝ) (x₀ : ℝ) :
    centralDiffSecond1D h (fun k : ℤ ↦ u (x₀ + (k : ℝ) * h)) 0 =
      NumericalAnalysis.evenCenteredDiff 1 h u x₀ / h ^ 2 := by
  rw [centralDiffSecond1D_apply, NumericalAnalysis.evenCenteredDiff_one]
  simp only [zero_add, Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero, zero_sub,
    Int.cast_neg, neg_one_mul, ← sub_eq_add_neg, nsmul_eq_mul, Nat.cast_ofNat]

/-! ### 2. 1D Face Reconstructions, Alpha-Damping Fluxes, and Residuals -/

/-- Left-state linear reconstruction at face `j + 1/2`: `u_j + (h / 2) * (∂_x u)_j`. -/
noncomputable def linReconLeft1D (h : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  u j + (h / 2) * centralDiffGrad1D h u j

theorem linReconLeft1D_def (h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    linReconLeft1D h u j = u j + (h / 2) * centralDiffGrad1D h u j := by rfl

@[simp, grind =]
theorem linReconLeft1D_apply (h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    linReconLeft1D h u j = u j + (h / 2) * centralDiffGrad1D h u j := by rfl

/-- Right-state linear reconstruction at face `j + 1/2`: `u_{j+1} - (h / 2) * (∂_x u)_{j+1}`. -/
noncomputable def linReconRight1D (h : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  u (j + 1) - (h / 2) * centralDiffGrad1D h u (j + 1)

theorem linReconRight1D_def (h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    linReconRight1D h u j = u (j + 1) - (h / 2) * centralDiffGrad1D h u (j + 1) := by rfl

@[simp, grind =]
theorem linReconRight1D_apply (h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    linReconRight1D h u j = u (j + 1) - (h / 2) * centralDiffGrad1D h u (j + 1) := by rfl

/-- Linearly reconstructed solution jump `u_R - u_L` at face `j + 1/2`. -/
noncomputable def linReconJump1D (h : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  linReconRight1D h u j - linReconLeft1D h u j

theorem linReconJump1D_def (h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    linReconJump1D h u j = linReconRight1D h u j - linReconLeft1D h u j := by rfl

@[simp, grind =]
theorem linReconJump1D_apply (h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    linReconJump1D h u j = linReconRight1D h u j - linReconLeft1D h u j := by rfl

/-- Explicit four-point formula for `linReconJump1D` when `h ≠ 0`. -/
theorem linReconJump1D_eq {h : ℝ} (hh : h ≠ 0) (u : ℤ → ℝ) (j : ℤ) :
    linReconJump1D h u j =
      -(1 / 4 : ℝ) * u (j + 2) + (3 / 4 : ℝ) * u (j + 1) -
        (3 / 4 : ℝ) * u j + (1 / 4 : ℝ) * u (j - 1) := by
  simp only [linReconJump1D_apply, linReconRight1D_apply, linReconLeft1D_apply,
    centralDiffGrad1D_apply, show (j + 1 + 1 : ℤ) = j + 2 by ring,
    show (j + 1 - 1 : ℤ) = j by ring]
  field_simp [hh]
  ring

/-- Linearly reconstructed solution jump vanishes identically on quadratic grid functions. -/
theorem linReconJump1D_quadratic {h : ℝ} (hh : h ≠ 0) (a b c : ℝ) (j : ℤ) :
    linReconJump1D h (fun k ↦ a * ((k : ℝ) * h) ^ 2 + b * ((k : ℝ) * h) + c) j = 0 := by
  rw [linReconJump1D_eq hh]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_ofNat]
  ring

/-- 1D alpha-damping diffusive flux at face `j + 1/2` using linear face reconstruction. -/
noncomputable def alphaFlux1D (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  (centralDiffGrad1D h u j + centralDiffGrad1D h u (j + 1)) / 2 +
    (α / h) * linReconJump1D h u j

theorem alphaFlux1D_def (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    alphaFlux1D α h u j =
      (centralDiffGrad1D h u j + centralDiffGrad1D h u (j + 1)) / 2 +
        (α / h) * linReconJump1D h u j := by rfl

@[simp, grind =]
theorem alphaFlux1D_apply (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    alphaFlux1D α h u j =
      (centralDiffGrad1D h u j + centralDiffGrad1D h u (j + 1)) / 2 +
        (α / h) * linReconJump1D h u j := by rfl

/-- Divided flux difference `(f_{j+1/2} - f_{j-1/2}) / h` for the linear alpha-damping flux. -/
noncomputable def alphaFluxDiff1D (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  (alphaFlux1D α h u j - alphaFlux1D α h u (j - 1)) / h

theorem alphaFluxDiff1D_def (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    alphaFluxDiff1D α h u j = (alphaFlux1D α h u j - alphaFlux1D α h u (j - 1)) / h := by rfl

@[simp, grind =]
theorem alphaFluxDiff1D_apply (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    alphaFluxDiff1D α h u j = (alphaFlux1D α h u j - alphaFlux1D α h u (j - 1)) / h := by rfl

/-- Finite-volume cell residual `Res_j = flux u j - flux u (j - 1) - f (x j) * h`. -/
def residual1D (f : ℝ → ℝ) (flux : (ℤ → ℝ) → ℤ → ℝ) (x : ℤ → ℝ) (h : ℝ)
    (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  flux u j - flux u (j - 1) - f (x j) * h

theorem residual1D_def (f : ℝ → ℝ) (flux : (ℤ → ℝ) → ℤ → ℝ) (x : ℤ → ℝ) (h : ℝ)
    (u : ℤ → ℝ) (j : ℤ) :
    residual1D f flux x h u j = flux u j - flux u (j - 1) - f (x j) * h := by rfl

@[simp, grind =]
theorem residual1D_apply (f : ℝ → ℝ) (flux : (ℤ → ℝ) → ℤ → ℝ) (x : ℤ → ℝ) (h : ℝ)
    (u : ℤ → ℝ) (j : ℤ) :
    residual1D f flux x h u j = flux u j - flux u (j - 1) - f (x j) * h := by rfl

/-- Relationship between the finite-volume residual and the divided flux difference
`alphaFluxDiff1D` when `h ≠ 0`. -/
theorem residual1D_alphaFlux1D_eq (f : ℝ → ℝ) (x : ℤ → ℝ) (α : ℝ) {h : ℝ} (hh : h ≠ 0)
    (u : ℤ → ℝ) (j : ℤ) :
    residual1D f (alphaFlux1D α h) x h u j = h * (alphaFluxDiff1D α h u j - f (x j)) := by
  simp only [residual1D_apply, alphaFluxDiff1D_apply]
  field_simp [hh]

/-- Residual formula evaluated on `cellCenter1D N j` with grid spacing `h = gridStep1D N`. -/
theorem residual1D_cellCenter1D (f : ℝ → ℝ) (flux : (ℤ → ℝ) → ℤ → ℝ) (N j : ℕ)
    (u : ℤ → ℝ) :
    residual1D f flux (fun k : ℤ ↦ ((k : ℝ) - 1 / 2) * gridStep1D N) (gridStep1D N) u j =
      flux u j - flux u ((j : ℤ) - 1) - f (cellCenter1D N j) * gridStep1D N := by
  simp only [residual1D_apply, cellCenter1D_apply, Int.cast_natCast]

/-- Left-state quadratic reconstruction at face `j + 1/2`:
`u_j + (h / 2) * (∂_x u)_j + (1 / 2) * (∂_{xx} u)_j * (h / 2) ^ 2`. -/
noncomputable def quadReconLeft1D (h : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  u j + (h / 2) * centralDiffGrad1D h u j +
    (1 / 2 : ℝ) * centralDiffSecond1D h u j * (h / 2) ^ 2

theorem quadReconLeft1D_def (h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    quadReconLeft1D h u j = u j + (h / 2) * centralDiffGrad1D h u j +
      (1 / 2 : ℝ) * centralDiffSecond1D h u j * (h / 2) ^ 2 := by rfl

@[simp, grind =]
theorem quadReconLeft1D_apply (h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    quadReconLeft1D h u j = u j + (h / 2) * centralDiffGrad1D h u j +
      (1 / 2 : ℝ) * centralDiffSecond1D h u j * (h / 2) ^ 2 := by rfl

/-- Right-state quadratic reconstruction at face `j + 1/2`:
`u_{j+1} - (h / 2) * (∂_x u)_{j+1} + (1 / 2) * (∂_{xx} u)_{j+1} * (h / 2) ^ 2`. -/
noncomputable def quadReconRight1D (h : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  u (j + 1) - (h / 2) * centralDiffGrad1D h u (j + 1) +
    (1 / 2 : ℝ) * centralDiffSecond1D h u (j + 1) * (h / 2) ^ 2

theorem quadReconRight1D_def (h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    quadReconRight1D h u j = u (j + 1) - (h / 2) * centralDiffGrad1D h u (j + 1) +
      (1 / 2 : ℝ) * centralDiffSecond1D h u (j + 1) * (h / 2) ^ 2 := by rfl

@[simp, grind =]
theorem quadReconRight1D_apply (h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    quadReconRight1D h u j = u (j + 1) - (h / 2) * centralDiffGrad1D h u (j + 1) +
      (1 / 2 : ℝ) * centralDiffSecond1D h u (j + 1) * (h / 2) ^ 2 := by rfl

/-- Quadratically reconstructed solution jump `u_R - u_L` at face `j + 1/2`. -/
noncomputable def quadReconJump1D (h : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  quadReconRight1D h u j - quadReconLeft1D h u j

theorem quadReconJump1D_def (h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    quadReconJump1D h u j = quadReconRight1D h u j - quadReconLeft1D h u j := by rfl

@[simp, grind =]
theorem quadReconJump1D_apply (h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    quadReconJump1D h u j = quadReconRight1D h u j - quadReconLeft1D h u j := by rfl

/-- Exact halving identity: for `h ≠ 0`, `quadReconJump1D h u j = (1 / 2) * linReconJump1D h u j`.
-/
theorem quadReconJump1D_eq_half_linReconJump1D {h : ℝ} (hh : h ≠ 0) (u : ℤ → ℝ) (j : ℤ) :
    quadReconJump1D h u j = (1 / 2 : ℝ) * linReconJump1D h u j := by
  simp only [quadReconJump1D_apply, quadReconRight1D_apply, quadReconLeft1D_apply,
    centralDiffGrad1D_apply, centralDiffSecond1D_apply,
    show j + 1 + 1 = j + 2 by ring, show j + 1 - 1 = j by ring]
  rw [linReconJump1D_eq hh]
  field_simp [hh]
  ring

/-- 1D alpha-damping diffusive flux at face `j + 1/2` using quadratic face reconstruction. -/
noncomputable def alphaFluxQuad1D (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  (centralDiffGrad1D h u j + centralDiffGrad1D h u (j + 1)) / 2 +
    (α / h) * quadReconJump1D h u j

theorem alphaFluxQuad1D_def (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    alphaFluxQuad1D α h u j =
      (centralDiffGrad1D h u j + centralDiffGrad1D h u (j + 1)) / 2 +
        (α / h) * quadReconJump1D h u j := by rfl

@[simp, grind =]
theorem alphaFluxQuad1D_apply (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    alphaFluxQuad1D α h u j =
      (centralDiffGrad1D h u j + centralDiffGrad1D h u (j + 1)) / 2 +
        (α / h) * quadReconJump1D h u j := by rfl

/-- Divided flux difference `(f_{j+1/2} - f_{j-1/2}) / h` for the quadratic alpha-damping flux. -/
noncomputable def alphaFluxQuadDiff1D (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  (alphaFluxQuad1D α h u j - alphaFluxQuad1D α h u (j - 1)) / h

theorem alphaFluxQuadDiff1D_def (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    alphaFluxQuadDiff1D α h u j =
      (alphaFluxQuad1D α h u j - alphaFluxQuad1D α h u (j - 1)) / h := by rfl

@[simp, grind =]
theorem alphaFluxQuadDiff1D_apply (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    alphaFluxQuadDiff1D α h u j =
      (alphaFluxQuad1D α h u j - alphaFluxQuad1D α h u (j - 1)) / h := by rfl

/-- Quadratic reconstruction flux equals linear reconstruction flux with half damping `α / 2`
when `h ≠ 0`. -/
theorem alphaFluxQuad1D_eq_alphaFlux1D (α : ℝ) {h : ℝ} (hh : h ≠ 0) (u : ℤ → ℝ) (j : ℤ) :
    alphaFluxQuad1D α h u j = alphaFlux1D (α / 2) h u j := by
  simp only [alphaFluxQuad1D_apply, alphaFlux1D_apply, quadReconJump1D_eq_half_linReconJump1D hh]
  ring

/-- Quadratic reconstruction flux difference equals linear reconstruction flux difference with
half damping `α / 2` when `h ≠ 0`. -/
theorem alphaFluxQuadDiff1D_eq_alphaFluxDiff1D (α : ℝ) {h : ℝ} (hh : h ≠ 0) (u : ℤ → ℝ)
    (j : ℤ) : alphaFluxQuadDiff1D α h u j = alphaFluxDiff1D (α / 2) h u j := by
  simp only [alphaFluxQuadDiff1D_apply, alphaFluxDiff1D_apply, alphaFluxQuad1D_eq_alphaFlux1D α hh]

/-- Unreconstructed alpha-damping flux retaining the averaged central gradient:
`((∂_x u)_j + (∂_x u)_{j+1}) / 2 + (α / h) * (u_{j+1} - u_j)`. -/
noncomputable def alphaFluxUnreconWithGrad1D (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  (centralDiffGrad1D h u j + centralDiffGrad1D h u (j + 1)) / 2 +
    (α / h) * (u (j + 1) - u j)

theorem alphaFluxUnreconWithGrad1D_def (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    alphaFluxUnreconWithGrad1D α h u j =
      (centralDiffGrad1D h u j + centralDiffGrad1D h u (j + 1)) / 2 +
        (α / h) * (u (j + 1) - u j) := by rfl

@[simp, grind =]
theorem alphaFluxUnreconWithGrad1D_apply (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    alphaFluxUnreconWithGrad1D α h u j =
      (centralDiffGrad1D h u j + centralDiffGrad1D h u (j + 1)) / 2 +
        (α / h) * (u (j + 1) - u j) := by rfl

/-- Divided flux difference for `alphaFluxUnreconWithGrad1D`. -/
noncomputable def alphaFluxUnreconWithGradDiff1D (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  (alphaFluxUnreconWithGrad1D α h u j - alphaFluxUnreconWithGrad1D α h u (j - 1)) / h

theorem alphaFluxUnreconWithGradDiff1D_def (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    alphaFluxUnreconWithGradDiff1D α h u j =
      (alphaFluxUnreconWithGrad1D α h u j - alphaFluxUnreconWithGrad1D α h u (j - 1)) / h := by rfl

@[simp, grind =]
theorem alphaFluxUnreconWithGradDiff1D_apply (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    alphaFluxUnreconWithGradDiff1D α h u j =
      (alphaFluxUnreconWithGrad1D α h u j - alphaFluxUnreconWithGrad1D α h u (j - 1)) / h := by rfl

/-- Unreconstructed alpha-damping flux dropping both reconstruction and the averaged gradient:
`(α / h) * (u_{j+1} - u_j)`. -/
noncomputable def alphaFluxUnreconNoGrad1D (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  (α / h) * (u (j + 1) - u j)

theorem alphaFluxUnreconNoGrad1D_def (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    alphaFluxUnreconNoGrad1D α h u j = (α / h) * (u (j + 1) - u j) := by rfl

@[simp, grind =]
theorem alphaFluxUnreconNoGrad1D_apply (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    alphaFluxUnreconNoGrad1D α h u j = (α / h) * (u (j + 1) - u j) := by rfl

/-- Divided flux difference for `alphaFluxUnreconNoGrad1D`. -/
noncomputable def alphaFluxUnreconNoGradDiff1D (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  (alphaFluxUnreconNoGrad1D α h u j - alphaFluxUnreconNoGrad1D α h u (j - 1)) / h

theorem alphaFluxUnreconNoGradDiff1D_def (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    alphaFluxUnreconNoGradDiff1D α h u j =
      (alphaFluxUnreconNoGrad1D α h u j - alphaFluxUnreconNoGrad1D α h u (j - 1)) / h := by rfl

@[simp, grind =]
theorem alphaFluxUnreconNoGradDiff1D_apply (α h : ℝ) (u : ℤ → ℝ) (j : ℤ) :
    alphaFluxUnreconNoGradDiff1D α h u j =
      (alphaFluxUnreconNoGrad1D α h u j - alphaFluxUnreconNoGrad1D α h u (j - 1)) / h := by rfl

/-! ### 3. Stencil Equivalences and Bridges to `NumericalAnalysis` -/

/-- Stencil weights for the 1D linear-reconstruction alpha-damping scheme:
`α` at offset `1`, `1 - α` at offset `2`, and `0` elsewhere. -/
def alphaLinearWeights (α : ℝ) (m : ℕ) : ℝ :=
  if m = 1 then α else if m = 2 then 1 - α else 0

theorem alphaLinearWeights_def (α : ℝ) (m : ℕ) :
    alphaLinearWeights α m = if m = 1 then α else if m = 2 then 1 - α else 0 := by rfl

@[simp, grind =]
theorem alphaLinearWeights_apply (α : ℝ) (m : ℕ) :
    alphaLinearWeights α m = if m = 1 then α else if m = 2 then 1 - α else 0 := by rfl

/-- Stencil weights for the 1D quadratic-reconstruction alpha-damping scheme:
`α / 2` at offset `1`, `1 - α / 2` at offset `2`, and `0` elsewhere. -/
noncomputable def alphaQuadWeights (α : ℝ) (m : ℕ) : ℝ :=
  if m = 1 then α / 2 else if m = 2 then 1 - α / 2 else 0

theorem alphaQuadWeights_def (α : ℝ) (m : ℕ) :
    alphaQuadWeights α m = if m = 1 then α / 2 else if m = 2 then 1 - α / 2 else 0 := by rfl

@[simp, grind =]
theorem alphaQuadWeights_apply (α : ℝ) (m : ℕ) :
    alphaQuadWeights α m = if m = 1 then α / 2 else if m = 2 then 1 - α / 2 else 0 := by rfl

/-- Quadratic reconstruction weights coincide with linear reconstruction weights at `α / 2`. -/
theorem alphaQuadWeights_eq_alphaLinearWeights (α : ℝ) :
    alphaQuadWeights α = alphaLinearWeights (α / 2) :=
  funext fun m ↦ by simp only [alphaQuadWeights_apply, alphaLinearWeights_apply]

/-- At zero damping `α = 0`, `alphaLinearWeights 0` coincides with
`NumericalAnalysis.twoDxCentralWeights`. -/
theorem alphaLinearWeights_zero :
    alphaLinearWeights 0 = NumericalAnalysis.twoDxCentralWeights := by
  ext m
  rw [alphaLinearWeights_apply, NumericalAnalysis.twoDxCentralWeights_def]
  by_cases hm1 : m = 1
  · subst hm1
    norm_num
  · by_cases hm2 : m = 2
    · subst hm2
      norm_num
    · simp [hm1, hm2]

/-- At zero damping `α = 0`, `alphaQuadWeights 0` coincides with
`NumericalAnalysis.twoDxCentralWeights`. -/
theorem alphaQuadWeights_zero :
    alphaQuadWeights 0 = NumericalAnalysis.twoDxCentralWeights := by
  rw [alphaQuadWeights_eq_alphaLinearWeights, zero_div, alphaLinearWeights_zero]

/-- Bridge from `alphaFluxDiff1D` to `NumericalAnalysis.symmetricDiffComb` for `h ≠ 0`. -/
theorem alphaFluxDiff1D_eq_symmetricDiffComb (α : ℝ) {h : ℝ} (hh : h ≠ 0) (u : ℤ → ℝ)
    (j : ℤ) :
    alphaFluxDiff1D α h u j =
      NumericalAnalysis.symmetricDiffComb 2 (alphaLinearWeights α) h u j := by
  rw [NumericalAnalysis.symmetricDiffComb_apply,
    show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide : 1 ≠ 2)]
  simp only [alphaFluxDiff1D_apply, alphaFlux1D_apply, linReconJump1D_eq hh,
    centralDiffGrad1D_apply, alphaLinearWeights_apply, Nat.cast_one, Nat.cast_ofNat,
    smul_eq_mul]
  rw [show (j + 1 + 1 : ℤ) = j + 2 by ring, show (j + 1 - 1 : ℤ) = j by ring,
    show (j - 1 + 1 : ℤ) = j by ring, show (j - 1 - 1 : ℤ) = j - 2 by ring,
    show (j - 1 + 2 : ℤ) = j + 1 by ring]
  norm_num
  field_simp [hh]
  ring

/-- Bridge from `alphaFluxQuadDiff1D` to `NumericalAnalysis.symmetricDiffComb` for `h ≠ 0`. -/
theorem alphaFluxQuadDiff1D_eq_symmetricDiffComb (α : ℝ) {h : ℝ} (hh : h ≠ 0) (u : ℤ → ℝ)
    (j : ℤ) :
    alphaFluxQuadDiff1D α h u j =
      NumericalAnalysis.symmetricDiffComb 2 (alphaQuadWeights α) h u j := by
  rw [alphaFluxQuadDiff1D_eq_alphaFluxDiff1D α hh, alphaFluxDiff1D_eq_symmetricDiffComb (α / 2) hh,
    alphaQuadWeights_eq_alphaLinearWeights]

/-- Explicit five-point fourth-order diffusion stencil of `alphaFluxDiff1D` at `α = 4 / 3`
when `h ≠ 0`. -/
theorem alphaFluxDiff1D_four_thirds {h : ℝ} (hh : h ≠ 0) (u : ℤ → ℝ) (j : ℤ) :
    alphaFluxDiff1D (4 / 3) h u j =
      (-u (j + 2) + 16 * u (j + 1) - 30 * u j + 16 * u (j - 1) - u (j - 2)) /
        (12 * h ^ 2) := by
  rw [alphaFluxDiff1D_eq_symmetricDiffComb (4 / 3) hh, NumericalAnalysis.symmetricDiffComb_apply,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : 1 ≠ 2)]
  simp only [alphaLinearWeights_apply, Nat.cast_one, Nat.cast_ofNat, smul_eq_mul]
  norm_num
  field_simp [hh]
  ring

/-- Exact Fourier diffusion symbol of the linear alpha-damping scheme `alphaLinearWeights α`. -/
theorem diffusionSymbol_alphaLinearWeights (α β : ℝ) :
    NumericalAnalysis.diffusionSymbol 2 (alphaLinearWeights α) β =
      α * (Real.sin β ^ 2 + 2 * Real.cos β - 2) - Real.sin β ^ 2 := by
  rw [NumericalAnalysis.diffusionSymbol_apply, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide : 1 ≠ 2)]
  simp only [alphaLinearWeights_apply, Nat.cast_one, Nat.cast_ofNat]
  split_ifs <;> try contradiction
  have hhalf : Real.sin (β / 2) ^ 2 = (1 - Real.cos β) / 2 := by
    have h := Real.cos_two_mul' (β / 2)
    rw [show 2 * (β / 2) = β by ring] at h
    linarith [Real.sin_sq_add_cos_sq (β / 2)]
  rw [show (1 : ℝ) * β / 2 = β / 2 by ring, show (2 : ℝ) * β / 2 = β by ring, hhalf]
  ring

/-- Exact Fourier diffusion symbol of the quadratic alpha-damping scheme `alphaQuadWeights α`. -/
theorem diffusionSymbol_alphaQuadWeights (α β : ℝ) :
    NumericalAnalysis.diffusionSymbol 2 (alphaQuadWeights α) β =
      (α * (Real.sin β ^ 2 + 2 * Real.cos β - 2) - 2 * Real.sin β ^ 2) / 2 := by
  rw [alphaQuadWeights_eq_alphaLinearWeights, diffusionSymbol_alphaLinearWeights]
  ring

/-- Alternating checkerboard mode `(-1)^k` is annihilated by `alphaFluxDiff1D 0` when `h ≠ 0`. -/
theorem alphaFluxDiff1D_zero_alternating {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    alphaFluxDiff1D 0 h (fun k : ℤ ↦ (-1 : ℝ) ^ k) j = 0 := by
  rw [alphaFluxDiff1D_eq_symmetricDiffComb 0 hh, alphaLinearWeights_zero]
  exact NumericalAnalysis.symmetricDiffComb_twoDxCentral_alternating 2 h j

/-- Exact formula for `alphaFluxUnreconNoGradDiff1D` when `h ≠ 0`: it equals
`α * centralDiffSecond1D h u j`. -/
theorem alphaFluxUnreconNoGradDiff1D_eq (α : ℝ) {h : ℝ} (hh : h ≠ 0) (u : ℤ → ℝ) (j : ℤ) :
    alphaFluxUnreconNoGradDiff1D α h u j = α * centralDiffSecond1D h u j := by
  simp only [alphaFluxUnreconNoGradDiff1D_apply, alphaFluxUnreconNoGrad1D_apply,
    centralDiffSecond1D_apply, show j - 1 + 1 = j by ring]
  field_simp [hh]
  ring

/-- At `α = 1`, `alphaFluxUnreconNoGradDiff1D` reduces to the three-point second difference
`centralDiffSecond1D h u j` when `h ≠ 0`. -/
theorem alphaFluxUnreconNoGradDiff1D_one {h : ℝ} (hh : h ≠ 0) (u : ℤ → ℝ) (j : ℤ) :
    alphaFluxUnreconNoGradDiff1D 1 h u j = centralDiffSecond1D h u j := by
  rw [alphaFluxUnreconNoGradDiff1D_eq 1 hh, one_mul]

/-- Exact formula for `alphaFluxUnreconWithGradDiff1D` when `h ≠ 0`: keeping the averaged
gradient adds the `2 * h` second difference `centralDiffSecond1D (2 * h) (fun k ↦ u (j + 2 * k)) 0`
to `α * centralDiffSecond1D h u j`. -/
theorem alphaFluxUnreconWithGradDiff1D_eq (α : ℝ) {h : ℝ} (hh : h ≠ 0) (u : ℤ → ℝ) (j : ℤ) :
    alphaFluxUnreconWithGradDiff1D α h u j =
      centralDiffSecond1D (2 * h) (fun k : ℤ ↦ u (j + 2 * k)) 0 +
        α * centralDiffSecond1D h u j := by
  simp only [alphaFluxUnreconWithGradDiff1D_apply, alphaFluxUnreconWithGrad1D_apply,
    centralDiffGrad1D_apply, centralDiffSecond1D_apply, show (j + 1 + 1 : ℤ) = j + 2 by ring,
    show (j + 1 - 1 : ℤ) = j by ring, show (j - 1 + 1 : ℤ) = j by ring,
    show (j - 1 - 1 : ℤ) = j - 2 by ring, zero_add, zero_sub, mul_one, mul_zero, add_zero,
    show j + 2 * (-1 : ℤ) = j - 2 by ring]
  field_simp [hh]
  ring

/-- Evaluating `alphaFluxUnreconWithGradDiff1D` on `u k = ((k : ℝ) * h) ^ 2` gives `2 * (1 + α)`
whenever `h ≠ 0`. -/
theorem alphaFluxUnreconWithGradDiff1D_sq (α : ℝ) {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    alphaFluxUnreconWithGradDiff1D α h (fun k : ℤ ↦ ((k : ℝ) * h) ^ 2) j = 2 * (1 + α) := by
  rw [alphaFluxUnreconWithGradDiff1D_eq α hh]
  simp only [centralDiffSecond1D_apply, zero_add, zero_sub, mul_one,
    Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, Int.cast_neg, Int.cast_sub,
    Int.cast_zero]
  field_simp [hh]
  ring

/-- At `α = 1`, `alphaFluxUnreconWithGradDiff1D` evaluates to `4 ≠ 2 = d^2/dx^2 (x^2)` on
`u(x) = x^2` when `h ≠ 0`. -/
theorem alphaFluxUnreconWithGradDiff1D_one_sq_ne {h : ℝ} (hh : h ≠ 0) (j : ℤ) :
    alphaFluxUnreconWithGradDiff1D 1 h (fun k : ℤ ↦ ((k : ℝ) * h) ^ 2) j = 4 ∧
      alphaFluxUnreconWithGradDiff1D 1 h (fun k : ℤ ↦ ((k : ℝ) * h) ^ 2) j ≠
        iteratedDeriv 2 (fun x : ℝ ↦ x ^ 2) 0 := by
  have hval : alphaFluxUnreconWithGradDiff1D 1 h (fun k : ℤ ↦ ((k : ℝ) * h) ^ 2) j = 4 := by
    rw [alphaFluxUnreconWithGradDiff1D_sq 1 hh]
    norm_num
  have hd2 : iteratedDeriv 2 (fun x : ℝ ↦ x ^ 2) 0 = 2 := by
    rw [iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
  exact ⟨hval, by rw [hval, hd2]; norm_num⟩

/-! ### 4. Taylor Asymptotic Expansions for Smooth Solutions -/

/-- Cell-centered grid sampling `uGrid u x₀ h k = u (x₀ + k * h)`. -/
def uGrid (u : ℝ → ℝ) (x₀ h : ℝ) (k : ℤ) : ℝ := u (x₀ + (k : ℝ) * h)

theorem uGrid_def (u : ℝ → ℝ) (x₀ h : ℝ) (k : ℤ) :
    uGrid u x₀ h k = u (x₀ + (k : ℝ) * h) := by rfl

@[simp, grind =]
theorem uGrid_apply (u : ℝ → ℝ) (x₀ h : ℝ) (k : ℤ) :
    uGrid u x₀ h k = u (x₀ + (k : ℝ) * h) := by rfl

/-- Face-centered grid sampling `uFaceGrid u x_m h k = u (x_m + (k - 1 / 2) * h)`, so cell `0`
is at `x_m - h / 2` and cell `1` is at `x_m + h / 2`. -/
noncomputable def uFaceGrid (u : ℝ → ℝ) (x_m h : ℝ) (k : ℤ) : ℝ :=
  u (x_m + ((k : ℝ) - 1 / 2) * h)

theorem uFaceGrid_def (u : ℝ → ℝ) (x_m h : ℝ) (k : ℤ) :
    uFaceGrid u x_m h k = u (x_m + ((k : ℝ) - 1 / 2) * h) := by rfl

@[simp, grind =]
theorem uFaceGrid_apply (u : ℝ → ℝ) (x_m h : ℝ) (k : ℤ) :
    uFaceGrid u x_m h k = u (x_m + ((k : ℝ) - 1 / 2) * h) := by rfl

/-- Face-centered sampling at `0` with spacing `gridStep1D N` recovers `u (cellCenter1D N j)`. -/
theorem uFaceGrid_zero_gridStep1D (u : ℝ → ℝ) (N j : ℕ) :
    uFaceGrid u 0 (gridStep1D N) j = u (cellCenter1D N j) := by
  simp only [uFaceGrid_apply, cellCenter1D_apply, zero_add, Int.cast_natCast]

private lemma isBigO_comp_mul_pow {g : ℝ → ℝ} {m : ℕ} (c : ℝ)
    (hg : g =O[𝓝 0] (fun t : ℝ ↦ t ^ m)) :
    (fun h : ℝ ↦ g (c * h)) =O[𝓝 0] (fun h : ℝ ↦ h ^ m) := by
  have htend : Tendsto (fun h : ℝ ↦ c * h) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous (fun h : ℝ ↦ c * h) := continuous_const.mul continuous_id
    simpa using hcont.tendsto 0
  have hpow : (fun h : ℝ ↦ (c * h) ^ m) =O[𝓝 0] (fun h : ℝ ↦ h ^ m) := by
    refine ((Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ m) (𝓝 0)).const_mul_left (c ^ m)).congr_left
      fun h ↦ by ring
  exact (hg.comp_tendsto htend).trans hpow

private lemma isBigO_div_sq_of_isBigO_pow {F G : ℝ → ℝ} {L : ℝ} {k : ℕ}
    (hF : (fun h : ℝ ↦ F h - L * h ^ 2) =O[𝓝 0] (fun h : ℝ ↦ h ^ (k + 2)))
    (hFG : ∀ {h : ℝ}, h ≠ 0 → G h = (h ^ 2)⁻¹ * F h) :
    (fun h : ℝ ↦ G h - L) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ k) := by
  have hmul :=
    (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ (-2 : ℤ)) (𝓝[≠] 0)).mul
      (hF.mono nhdsWithin_le_nhds)
  refine hmul.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [hFG hh, zpow_neg, zpow_ofNat]
    field_simp [hh]
  · filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [zpow_neg, zpow_ofNat, pow_add]
    field_simp [hh]

private lemma alphaFluxDiff1D_grid_eq_evenCenteredDiff (α : ℝ) {h : ℝ} (hh : h ≠ 0) (u : ℝ → ℝ)
    (x₀ : ℝ) :
    alphaFluxDiff1D α h (fun k : ℤ ↦ u (x₀ + (k : ℝ) * h)) 0 =
      (h ^ 2)⁻¹ * (α * NumericalAnalysis.evenCenteredDiff 1 h u x₀ +
        ((1 - α) / 4 : ℝ) * NumericalAnalysis.evenCenteredDiff 1 (2 * h) u x₀) := by
  rw [alphaFluxDiff1D_eq_symmetricDiffComb α hh, NumericalAnalysis.symmetricDiffComb_apply,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : 1 ≠ 2),
    NumericalAnalysis.evenCenteredDiff_one, NumericalAnalysis.evenCenteredDiff_one]
  simp only [alphaLinearWeights_apply, Nat.cast_one, Nat.cast_ofNat, zero_add, zero_sub,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, Int.cast_neg, one_mul, zero_mul, add_zero,
    neg_one_mul, ← sub_eq_add_neg, smul_eq_mul, nsmul_eq_mul]
  split_ifs <;> try contradiction
  rw [show x₀ + (2 : ℝ) * h = x₀ + 2 * h by ring, show x₀ + (-2 : ℝ) * h = x₀ - 2 * h by ring]
  ring

/-- Taylor asymptotic expansion of the linearly reconstructed face jump around midpoint `x_m`:
for `ContDiff ℝ 5 u`,
`linReconJump1D h (fun k ↦ u (x_m + (k - 1 / 2) * h)) 0 - (-(1 / 4) * u'''(x_m) * h ^ 3) = O(h ^ 5)`
as `h → 0`, `h ≠ 0`. -/
theorem linReconJump1D_taylor_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 5 u) (x_m : ℝ) :
    (fun h : ℝ ↦
      linReconJump1D h (fun k : ℤ ↦ u (x_m + ((k : ℝ) - 1 / 2) * h)) 0 -
        -(1 / 4 : ℝ) * iteratedDeriv 3 u x_m * h ^ 3) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  have hodd := NumericalAnalysis.oddAvgDiff_taylor_isBigO hu x_m
  have h1 := (isBigO_comp_mul_pow (1 / 2 : ℝ) hodd).const_mul_left (3 / 2 : ℝ)
  have h2 := (isBigO_comp_mul_pow (3 / 2 : ℝ) hodd).const_mul_left (1 / 2 : ℝ)
  refine ((h1.sub h2).mono nhdsWithin_le_nhds).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [linReconJump1D_eq hh, NumericalAnalysis.oddAvgDiff_def, NumericalAnalysis.oddAvgDiff_def]
  simp only [zero_add, zero_sub, Int.cast_ofNat, Int.cast_one, Int.cast_zero, Int.cast_neg,
    smul_eq_mul]
  rw [show x_m + ((2 : ℝ) - 1 / 2) * h = x_m + (3 / 2 : ℝ) * h by ring,
    show x_m + ((1 : ℝ) - 1 / 2) * h = x_m + (1 / 2 : ℝ) * h by ring,
    show x_m + -(1 / 2 : ℝ) * h = x_m - (1 / 2 : ℝ) * h by ring,
    show x_m + (-1 - 1 / 2 : ℝ) * h = x_m - (3 / 2 : ℝ) * h by ring]
  ring

/-- Taylor asymptotic expansion of the quadratically reconstructed face jump around midpoint `x_m`:
for `ContDiff ℝ 5 u`, the jump minus `-(1 / 8) * u'''(x_m) * h ^ 3` is `O(h ^ 5)` as `h → 0`,
`h ≠ 0`. -/
theorem quadReconJump1D_taylor_isBigO {u : ℝ → ℝ} (hu : ContDiff ℝ 5 u) (x_m : ℝ) :
    (fun h : ℝ ↦
      quadReconJump1D h (fun k : ℤ ↦ u (x_m + ((k : ℝ) - 1 / 2) * h)) 0 -
        -(1 / 8 : ℝ) * iteratedDeriv 3 u x_m * h ^ 3) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 5) := by
  refine ((linReconJump1D_taylor_isBigO hu x_m).const_mul_left (1 / 2 : ℝ)).congr' ?_
    EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [quadReconJump1D_eq_half_linReconJump1D hh]
  ring

/-- The leading jump coefficient magnitude for quadratic reconstruction is at most that of linear
reconstruction: `|-(1 / 8) * c * h ^ 3| ≤ |-(1 / 4) * c * h ^ 3|`. -/
theorem quadReconJump_leading_le_linReconJump_leading (c h : ℝ) :
    |-(1 / 8 : ℝ) * c * h ^ 3| ≤ |-(1 / 4 : ℝ) * c * h ^ 3| := by
  have h1 : |-(1 / 8 : ℝ) * c * h ^ 3| = (1 / 8 : ℝ) * (|c| * |h ^ 3|) := by
    rw [mul_assoc, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_mul]
  have h2 : |-(1 / 4 : ℝ) * c * h ^ 3| = (1 / 4 : ℝ) * (|c| * |h ^ 3|) := by
    rw [mul_assoc, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_mul]
  have hnn : 0 ≤ |c| * |h ^ 3| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  linarith

/-- Strict leading jump magnitude reduction for quadratic vs. linear reconstruction whenever
`c ≠ 0` and `h ≠ 0`. -/
theorem quadReconJump_leading_lt_linReconJump_leading {c h : ℝ} (hc : c ≠ 0) (hh : h ≠ 0) :
    |-(1 / 8 : ℝ) * c * h ^ 3| < |-(1 / 4 : ℝ) * c * h ^ 3| := by
  have h1 : |-(1 / 8 : ℝ) * c * h ^ 3| = (1 / 8 : ℝ) * (|c| * |h ^ 3|) := by
    rw [mul_assoc, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), abs_mul]
  have h2 : |-(1 / 4 : ℝ) * c * h ^ 3| = (1 / 4 : ℝ) * (|c| * |h ^ 3|) := by
    rw [mul_assoc, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), abs_mul]
  have hpos : 0 < |c| * |h ^ 3| := mul_pos (abs_pos.mpr hc) (abs_pos.mpr (pow_ne_zero 3 hh))
  linarith

/-- Second-order spatial consistency of `alphaFluxDiff1D α` for every damping parameter `α : ℝ`
and `C^4` solution `u`. -/
theorem alphaFluxDiff1D_sub_iteratedDeriv_isBigO_sq (α : ℝ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (x₀ : ℝ) :
    (fun h : ℝ ↦
      alphaFluxDiff1D α h (fun k : ℤ ↦ u (x₀ + (k : ℝ) * h)) 0 -
        iteratedDeriv 2 u x₀) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 2) := by
  have hbase : (fun h : ℝ ↦ NumericalAnalysis.evenCenteredDiff 1 h u x₀ -
      iteratedDeriv 2 u x₀ * h ^ 2) =O[𝓝 0] (fun h : ℝ ↦ h ^ 4) := by
    have htay := NumericalAnalysis.evenCenteredDiff_taylor_isBigO (p := 1) (k := 1) hu le_rfl x₀
    simpa [NumericalAnalysis.evenCenteredDiffPolyCoeff_self] using htay
  have h1 := hbase.const_mul_left α
  have h2 := (isBigO_comp_mul_pow 2 hbase).const_mul_left ((1 - α) / 4 : ℝ)
  have hcomb : (fun h : ℝ ↦
      (α * NumericalAnalysis.evenCenteredDiff 1 h u x₀ +
        ((1 - α) / 4 : ℝ) * NumericalAnalysis.evenCenteredDiff 1 (2 * h) u x₀) -
        iteratedDeriv 2 u x₀ * h ^ 2) =O[𝓝 0] (fun h : ℝ ↦ h ^ (2 + 2)) := by
    refine (h1.add h2).congr_left fun h ↦ ?_
    ring
  exact isBigO_div_sq_of_isBigO_pow hcomb
    (fun {_} hh ↦ alphaFluxDiff1D_grid_eq_evenCenteredDiff α hh u x₀)

/-- Fourth-order superconvergence of `alphaFluxDiff1D (4 / 3)` for every `C^6` solution `u`. -/
theorem alphaFluxDiff1D_four_thirds_sub_iteratedDeriv_isBigO_pow_four {u : ℝ → ℝ}
    (hu : ContDiff ℝ 6 u) (x₀ : ℝ) :
    (fun h : ℝ ↦
      alphaFluxDiff1D (4 / 3) h (fun k : ℤ ↦ u (x₀ + (k : ℝ) * h)) 0 -
        iteratedDeriv 2 u x₀) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 4) := by
  have hbase := NumericalAnalysis.evenCenteredDiff_one_taylor_isBigO hu x₀
  have h1 := hbase.const_mul_left (4 / 3 : ℝ)
  have h2 := (isBigO_comp_mul_pow 2 hbase).const_mul_left ((1 - (4 / 3 : ℝ)) / 4 : ℝ)
  have hcomb : (fun h : ℝ ↦
      ((4 / 3 : ℝ) * NumericalAnalysis.evenCenteredDiff 1 h u x₀ +
        ((1 - (4 / 3 : ℝ)) / 4 : ℝ) * NumericalAnalysis.evenCenteredDiff 1 (2 * h) u x₀) -
        iteratedDeriv 2 u x₀ * h ^ 2) =O[𝓝 0] (fun h : ℝ ↦ h ^ (4 + 2)) := by
    refine (h1.add h2).congr_left fun h ↦ ?_
    ring
  exact isBigO_div_sq_of_isBigO_pow hcomb
    (fun {_} hh ↦ alphaFluxDiff1D_grid_eq_evenCenteredDiff (4 / 3) hh u x₀)

/-- Second-order spatial consistency of `alphaFluxQuadDiff1D α` for every damping parameter `α : ℝ`
and `C^4` solution `u`. -/
theorem alphaFluxQuadDiff1D_sub_iteratedDeriv_isBigO_sq (α : ℝ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (x₀ : ℝ) :
    (fun h : ℝ ↦
      alphaFluxQuadDiff1D α h (fun k : ℤ ↦ u (x₀ + (k : ℝ) * h)) 0 -
        iteratedDeriv 2 u x₀) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 2) := by
  refine (alphaFluxDiff1D_sub_iteratedDeriv_isBigO_sq (α / 2) hu x₀).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [alphaFluxQuadDiff1D_eq_alphaFluxDiff1D α hh]

/-- Second-order spatial consistency of `alphaFluxUnreconNoGradDiff1D 1` for every `C^4` solution
`u`. -/
theorem alphaFluxUnreconNoGradDiff1D_one_sub_iteratedDeriv_isBigO_sq {u : ℝ → ℝ}
    (hu : ContDiff ℝ 4 u) (x₀ : ℝ) :
    (fun h : ℝ ↦
      alphaFluxUnreconNoGradDiff1D 1 h (fun k : ℤ ↦ u (x₀ + (k : ℝ) * h)) 0 -
        iteratedDeriv 2 u x₀) =O[𝓝[≠] 0] (fun h : ℝ ↦ h ^ 2) := by
  have hbase : (fun h : ℝ ↦ NumericalAnalysis.evenCenteredDiff 1 h u x₀ -
      iteratedDeriv 2 u x₀ * h ^ 2) =O[𝓝 0] (fun h : ℝ ↦ h ^ (2 + 2)) := by
    have htay := NumericalAnalysis.evenCenteredDiff_taylor_isBigO (p := 1) (k := 1) hu le_rfl x₀
    simpa [NumericalAnalysis.evenCenteredDiffPolyCoeff_self] using htay
  refine isBigO_div_sq_of_isBigO_pow hbase fun {h} hh ↦ ?_
  rw [alphaFluxUnreconNoGradDiff1D_one hh, centralDiffSecond1D_grid_eq_evenCenteredDiff,
    div_eq_inv_mul]

/-- Exact error of `alphaFluxUnreconNoGradDiff1D α` on `u(x) = x^2` when `h ≠ 0`:
it equals `2 * (α - 1)` for every `x₀` and `h ≠ 0`. -/
theorem alphaFluxUnreconNoGradDiff1D_sq_sub_iteratedDeriv (α : ℝ) {h : ℝ} (hh : h ≠ 0) (x₀ : ℝ) :
    alphaFluxUnreconNoGradDiff1D α h (fun k : ℤ ↦ (x₀ + (k : ℝ) * h) ^ 2) 0 -
        iteratedDeriv 2 (fun x : ℝ ↦ x ^ 2) x₀ =
      2 * (α - 1) := by
  rw [alphaFluxUnreconNoGradDiff1D_eq α hh, centralDiffSecond1D_apply]
  simp only [zero_add, zero_sub, Int.cast_one, Int.cast_zero, Int.cast_neg, one_mul, zero_mul,
    add_zero, neg_one_mul, ← sub_eq_add_neg]
  have hd2 : iteratedDeriv 2 (fun x : ℝ ↦ x ^ 2) x₀ = 2 := by
    rw [iteratedDeriv_pow]
    norm_num [Nat.descFactorial]
  rw [hd2]
  field_simp [hh]
  ring

/-- Limit of the consistency error of `alphaFluxUnreconNoGradDiff1D α` on `u(x) = x^2` as
`h → 0`, `h ≠ 0`, is `2 * (α - 1)`, showing consistency fails whenever `α ≠ 1`. -/
theorem alphaFluxUnreconNoGradDiff1D_sub_iteratedDeriv_limit_eq (α x₀ : ℝ) :
    Tendsto (fun h : ℝ ↦
      alphaFluxUnreconNoGradDiff1D α h (fun k : ℤ ↦ (x₀ + (k : ℝ) * h) ^ 2) 0 -
        iteratedDeriv 2 (fun x : ℝ ↦ x ^ 2) x₀)
      (𝓝[≠] 0) (𝓝 (2 * (α - 1))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  exact (alphaFluxUnreconNoGradDiff1D_sq_sub_iteratedDeriv α hh x₀).symm

/-- Non-consistency witness: when `α ≠ 1`, `alphaFluxUnreconNoGradDiff1D α` does not converge to
`u''` on `u(x) = x^2` as `h → 0`, `h ≠ 0`. -/
theorem alphaFluxUnreconNoGradDiff1D_not_consistent_of_ne_one {α : ℝ} (hα : α ≠ 1) (x₀ : ℝ) :
    ¬ Tendsto (fun h : ℝ ↦
      alphaFluxUnreconNoGradDiff1D α h (fun k : ℤ ↦ (x₀ + (k : ℝ) * h) ^ 2) 0 -
        iteratedDeriv 2 (fun x : ℝ ↦ x ^ 2) x₀)
      (𝓝[≠] 0) (𝓝 0) := by
  intro hzero
  have hlim := alphaFluxUnreconNoGradDiff1D_sub_iteratedDeriv_limit_eq α x₀
  have heq : (2 : ℝ) * (α - 1) = 0 := tendsto_nhds_unique hlim hzero
  have hne : (2 : ℝ) * (α - 1) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hα)
  exact hne heq

/-- Manufactured smooth exact solution `u_{exact}(x) = sin(2π x) + x^2 / 2` for the 1D
verification problem. -/
noncomputable def uExact1D (x : ℝ) : ℝ := Real.sin (2 * Real.pi * x) + x ^ 2 / 2

theorem uExact1D_def (x : ℝ) : uExact1D x = Real.sin (2 * Real.pi * x) + x ^ 2 / 2 := by rfl

@[simp, grind =]
theorem uExact1D_apply (x : ℝ) : uExact1D x = Real.sin (2 * Real.pi * x) + x ^ 2 / 2 := by rfl

/-- `uExact1D` is `C^m` smooth for every smoothness order `m`. -/
theorem uExact1D_contDiff (m : WithTop ℕ∞) : ContDiff ℝ m uExact1D := by
  change ContDiff ℝ m (fun x : ℝ ↦ Real.sin (2 * Real.pi * x) + x ^ 2 / 2)
  fun_prop

/-- Exact second derivative of `uExact1D`: `uExact1D''(x) = -4 π^2 sin(2π x) + 1`. -/
theorem iteratedDeriv_two_uExact1D (x : ℝ) :
    iteratedDeriv 2 uExact1D x = -(4 * Real.pi ^ 2) * Real.sin (2 * Real.pi * x) + 1 := by
  have hd1 : ∀ t : ℝ, HasDerivAt uExact1D (2 * Real.pi * Real.cos (2 * Real.pi * t) + t) t := by
    intro t
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s))
        (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      exact (Real.hasDerivAt_sin (2 * Real.pi * t)).comp t hlin
    have hquad : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    have hsum := hsin.fun_add hquad
    rw [show Real.cos (2 * Real.pi * t) * (2 * Real.pi) + t =
        2 * Real.pi * Real.cos (2 * Real.pi * t) + t by ring] at hsum
    exact hsum
  have hd1_fun : deriv uExact1D = fun t : ℝ ↦ 2 * Real.pi * Real.cos (2 * Real.pi * t) + t :=
    funext fun t ↦ (hd1 t).deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * Real.cos (2 * Real.pi * t) + t)
      (-(4 * Real.pi ^ 2) * Real.sin (2 * Real.pi * x) + 1) x := by
    have hcos : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * Real.cos (2 * Real.pi * t))
        (2 * Real.pi * (-Real.sin (2 * Real.pi * x) * (2 * Real.pi))) x := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s) (2 * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
      exact ((Real.hasDerivAt_cos (2 * Real.pi * x)).comp x hlin).const_mul (2 * Real.pi)
    have hsum := hcos.fun_add (hasDerivAt_id x)
    rw [show 2 * Real.pi * (-Real.sin (2 * Real.pi * x) * (2 * Real.pi)) + 1 =
        -(4 * Real.pi ^ 2) * Real.sin (2 * Real.pi * x) + 1 by ring] at hsum
    exact hsum
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_fun, hd2.deriv]

/-- Fourth-order convergence of `alphaFluxDiff1D (4 / 3)` on the manufactured exact solution
`uExact1D`. -/
theorem alphaFluxDiff1D_four_thirds_uExact1D_isBigO_pow_four (x₀ : ℝ) :
    (fun h : ℝ ↦
      alphaFluxDiff1D (4 / 3) h (fun k : ℤ ↦ uExact1D (x₀ + (k : ℝ) * h)) 0 -
        (-(4 * Real.pi ^ 2) * Real.sin (2 * Real.pi * x₀) + 1)) =O[𝓝[≠] 0]
      (fun h : ℝ ↦ h ^ 4) := by
  simpa only [iteratedDeriv_two_uExact1D] using
    alphaFluxDiff1D_four_thirds_sub_iteratedDeriv_isBigO_pow_four (uExact1D_contDiff 6) x₀

/-- Discrete residual identity for `uExact1D` with forcing `f = uExact1D''` on the `N = 16`
uniform grid. -/
theorem residual1D_uExact1D_N16 (j : ℕ) :
    let h := gridStep1D 16
    let x : ℤ → ℝ := fun k ↦ ((k : ℝ) - 1 / 2) * h
    let uGridVal : ℤ → ℝ := fun k ↦ uExact1D (x k)
    residual1D (iteratedDeriv 2 uExact1D) (alphaFlux1D (4 / 3) h) x h uGridVal j =
      h * (alphaFluxDiff1D (4 / 3) h uGridVal j -
        (-(4 * Real.pi ^ 2) * Real.sin (2 * Real.pi * cellCenter1D 16 j) + 1)) := by
  intro h x uGridVal
  have hh : gridStep1D 16 ≠ 0 := gridStep1D_ne_zero (by decide)
  rw [residual1D_alphaFlux1D_eq (iteratedDeriv 2 uExact1D) x (4 / 3) hh]
  simp only [cellCenter1D_apply, iteratedDeriv_two_uExact1D, h, x, Int.cast_natCast]

attribute [nolint defsWithUnderscore] gridStep1D cellCenter1D centralDiffGrad1D
  centralDiffSecond1D linReconLeft1D linReconRight1D linReconJump1D alphaFlux1D alphaFluxDiff1D
  residual1D quadReconLeft1D quadReconRight1D quadReconJump1D alphaFluxQuad1D alphaFluxQuadDiff1D
  alphaFluxUnreconWithGrad1D alphaFluxUnreconWithGradDiff1D alphaFluxUnreconNoGrad1D
  alphaFluxUnreconNoGradDiff1D alphaLinearWeights alphaQuadWeights uGrid uFaceGrid uExact1D

end Papers.arxiv_2608_17664
