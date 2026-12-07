module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehsan Roohi and Christopher J. McDevitt,
   "Regional accuracy of physics-informed neural networks (PINNs) for recirculation in a deep
   lid-driven cavity", arXiv:2610.38814 (v2), https://arxiv.org/abs/2610.38814. Original paper
   copyright (c) 2026 Ehsan Roohi, Christopher J. McDevitt, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.StreamVorticity
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Papers.arxiv_2610_38814.CavityProblem
public import TauCeti.Analysis.SpecialFunctions.Sigmoid

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Hard-Constrained Streamfunction--Pressure Representation

This module formalizes Section 3.1 of Roohi and McDevitt, *Regional accuracy of physics-informed
neural networks (PINNs) for recirculation in a deep lid-driven cavity* (`arXiv:2610.38814v2`):

1. **Normalized cavity coordinates and wall-vanishing factor `B`**:
   `ξ = x / W`, `η = (y - (1 - D)) / D`, and `B(x, y) = 16 ξ(1 - ξ)η(1 - η)`, proving `C^∞`
   smoothness, unit range `0 ≤ B ≤ 1` on `[0, W] × [1 - D, 1]`, midpoint peak `B(W/2, 1 - D/2) = 1`,
   wall vanishing `B = 0`, and vanishing wall gradient `∇(B²) = 0`.
2. **Analytic lid lifting `ψ_lid`**:
   `ψ_lid(x, y) = (y - 1) η² [1 - exp(-(x - W)²/δ_x²)] [1 - exp(-x²/δ_x²)] exp(-(1 - y)²/δ_y²)`,
   proving `C^∞` smoothness, wall vanishing, exact recovery of the regularized lid speed
   `∂_y ψ_lid(x, 1) = U_lid(x)`, zero normal lid velocity `-∂_x ψ_lid(x, 1) = 0`, and no-slip
   vanishing on all three stationary walls.
3. **Smooth softplus and depth envelope `E(y)`**:
   `s_β(z) = β⁻¹ log(1 + exp(β z))`, its overflow-safe log-add-exp identity
   `log(1 + exp z) = max z 0 + log(1 + exp(-|z|))`, its logistic derivative `σ(β z)`, the depth
   envelope `E(y) = exp(-κ [s_β(1 - y - d₀) - s_β(-d₀)])`, lid normalization `E(1) = 1`, strict
   positivity, and exact derivative identity `E_y = κ σ(β(1 - y - d₀)) E(y)`.
4. **Six-layer width-64 `tanh` MLP and transformed fields `(ψ, p)`**:
   exact parameter count `21122`, `C^∞` regularity of `(ψ, p)`, product-rule velocity expansions,
   exact hard boundary conditions on all four walls for arbitrary network weights, and exact
   pointwise incompressibility `∂_x u + ∂_y v = 0`.

## Main declarations

* **Boundary factor & lid lifting**: `normXi`, `normEta`,
  `Papers.arxiv_2610_38814.boundaryFactor`, `Papers.arxiv_2610_38814.contDiff_boundaryFactor`,
  `boundaryFactor_nonneg_of_mem`, `boundaryFactor_le_one_of_mem`,
  `boundaryFactor_midpoint_eq_one`, `boundaryFactor_eq_zero_on_walls`,
  `Papers.arxiv_2610_38814.partialX_boundaryFactorSq_eq_zero_on_walls`,
  `partialY_boundaryFactorSq_eq_zero_on_walls`, `lidLifting`,
  `contDiff_lidLifting`, `lidLifting_eq_zero_on_walls`,
  `streamVelU_lidLifting_top`, `streamVelV_lidLifting_top`,
  `Papers.arxiv_2610_38814.streamVel_lidLifting_stationary_walls`.
* **Softplus & depth envelope**: `Papers.arxiv_2610_38814.softplusBeta`,
  `log_one_add_exp_eq_max_add`, `contDiff_softplusBeta`,
  `Papers.arxiv_2610_38814.hasDerivAt_softplusBeta`, `Papers.arxiv_2610_38814.depthEnvelope`,
  `Papers.arxiv_2610_38814.depthEnvelope_at_lid`, `Papers.arxiv_2610_38814.depthEnvelope_pos`,
  `contDiff_depthEnvelope`, `hasDerivAt_depthEnvelope`,
  `Papers.arxiv_2610_38814.depthEnvelope_le_one_of_le_one`.
* **MLP architecture & transformed fields**: `Papers.arxiv_2610_38814.IsDeepCavityMLP`,
  `paramCount_of_isDeepCavityMLP`, `CavityPINNConfig`,
  `Papers.arxiv_2610_38814.standardPINNConfig`, `Papers.arxiv_2610_38814.halfEnvelopePINNConfig`,
  `Papers.arxiv_2610_38814.netStreamOutput`, `Papers.arxiv_2610_38814.netPressureOutput`,
  `transformedStreamfunction`, `transformedPressure`,
  `Papers.arxiv_2610_38814.ansatzVelU`, `Papers.arxiv_2610_38814.ansatzVelV`,
  `ansatzVelU_eq_expanded`, `ansatzVelV_eq_expanded`,
  `ansatz_boundary_conditions`, `ansatz_div_eq_zero`.

## Source correspondence

* `main.tex`, Section 3.1 (Eqs. (9)--(13), Eq. (16), and Eq. (17)).
-/

public section

namespace Papers.arxiv_2610_38814

open scoped ContDiff

/-! ### Normalized Cavity Coordinates and Boundary Factor -/

/-- Normalized horizontal cavity coordinate `ξ = x / W` spanning `[0, 1]` across `[0, W]`. -/
@[expose] noncomputable def normXi (W x : ℝ) : ℝ := x / W

lemma normXi_def (W x : ℝ) : normXi W x = x / W := rfl

/-- Normalized vertical cavity coordinate `η = (y - (1 - D)) / D` spanning `[0, 1]` from
the cavity floor `y = 1 - D` to the lid `y = 1`. -/
@[expose] noncomputable def normEta (D y : ℝ) : ℝ := (y - (1 - D)) / D

lemma normEta_def (D y : ℝ) : normEta D y = (y - (1 - D)) / D := rfl

/-- Wall-vanishing boundary factor `B(x, y) = 16 ξ(1 - ξ)η(1 - η)`. -/
@[expose] noncomputable def boundaryFactor (W D x y : ℝ) : ℝ :=
  16 * normXi W x * (1 - normXi W x) * normEta D y * (1 - normEta D y)

lemma boundaryFactor_def (W D x y : ℝ) :
    boundaryFactor W D x y =
      16 * normXi W x * (1 - normXi W x) * normEta D y * (1 - normEta D y) := rfl

/-- The boundary factor `boundaryFactor W D` is `C^∞` smooth on `ℝ²`. -/
theorem contDiff_boundaryFactor (W D : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (boundaryFactor W D)) := by
  change ContDiff ℝ ⊤ fun q : ℝ × ℝ ↦
    16 * (q.1 / W) * (1 - q.1 / W) * ((q.2 - (1 - D)) / D) * (1 - (q.2 - (1 - D)) / D)
  fun_prop

private lemma normXi_mem_unit {G : CavityDomain} [IsPhysicalCavity G] {x y : ℝ}
    (hxy : (x, y) ∈ cavitySet G) :
    0 ≤ normXi G.W x ∧ normXi G.W x ≤ 1 := by
  rw [mem_cavitySet_iff] at hxy
  have hW : 0 < G.W := IsPhysicalCavity.W_pos
  rw [normXi_def]
  exact ⟨div_nonneg hxy.1 hW.le, (div_le_one hW).mpr hxy.2.1⟩

private lemma normEta_mem_unit {G : CavityDomain} [IsPhysicalCavity G] {x y : ℝ}
    (hxy : (x, y) ∈ cavitySet G) :
    0 ≤ normEta G.D y ∧ normEta G.D y ≤ 1 := by
  rw [mem_cavitySet_iff] at hxy
  have hD : 0 < G.D := IsPhysicalCavity.D_pos
  rw [normEta_def]
  exact ⟨div_nonneg (by linarith [hxy.2.2.1]) hD.le,
    (div_le_one hD).mpr (by linarith [hxy.2.2.2])⟩

/-- Nonnegativity `0 ≤ B(x, y)` throughout the closed cavity `[0, W] × [1 - D, 1]`. -/
theorem boundaryFactor_nonneg_of_mem {G : CavityDomain} [IsPhysicalCavity G] {x y : ℝ}
    (hxy : (x, y) ∈ cavitySet G) :
    0 ≤ boundaryFactor G.W G.D x y := by
  obtain ⟨hξ0, hξ1⟩ := normXi_mem_unit hxy
  obtain ⟨hη0, hη1⟩ := normEta_mem_unit hxy
  rw [boundaryFactor_def]
  have h1 : 0 ≤ 1 - normXi G.W x := sub_nonneg.mpr hξ1
  have h2 : 0 ≤ 1 - normEta G.D y := sub_nonneg.mpr hη1
  positivity

/-- Unit upper bound `B(x, y) ≤ 1` throughout the closed cavity `[0, W] × [1 - D, 1]`. -/
theorem boundaryFactor_le_one_of_mem {G : CavityDomain} [IsPhysicalCavity G] {x y : ℝ}
    (hxy : (x, y) ∈ cavitySet G) :
    boundaryFactor G.W G.D x y ≤ 1 := by
  obtain ⟨hξ0, hξ1⟩ := normXi_mem_unit hxy
  obtain ⟨hη0, hη1⟩ := normEta_mem_unit hxy
  set ξ := normXi G.W x
  set η := normEta G.D y
  have hx_bound : 4 * ξ * (1 - ξ) ≤ 1 := by nlinarith [sq_nonneg (2 * ξ - 1)]
  have hy_bound : 4 * η * (1 - η) ≤ 1 := by nlinarith [sq_nonneg (2 * η - 1)]
  have hx_nn : 0 ≤ 4 * ξ * (1 - ξ) := by nlinarith
  have hy_nn : 0 ≤ 4 * η * (1 - η) := by nlinarith
  have hprod : (4 * ξ * (1 - ξ)) * (4 * η * (1 - η)) ≤ 1 * 1 :=
    mul_le_mul hx_bound hy_bound hy_nn zero_le_one
  rw [boundaryFactor_def]
  linarith

/-- Midpoint peak `B(W / 2, 1 - D / 2) = 1` at the cavity center. -/
theorem boundaryFactor_midpoint_eq_one {G : CavityDomain} [IsPhysicalCavity G] :
    boundaryFactor G.W G.D (G.W / 2) (1 - G.D / 2) = 1 := by
  have hW : G.W ≠ 0 := IsPhysicalCavity.W_pos.ne'
  have hD : G.D ≠ 0 := IsPhysicalCavity.D_pos.ne'
  rw [boundaryFactor_def, normXi_def, normEta_def]
  field_simp
  ring

/-- Vanishing `B(x, y) = 0` on all four boundary walls `x = 0`, `x = W`, `y = 1 - D`, `y = 1`. -/
theorem boundaryFactor_eq_zero_on_walls {G : CavityDomain} [IsPhysicalCavity G] {x y : ℝ}
    (hwall : x = 0 ∨ x = G.W ∨ y = 1 - G.D ∨ y = 1) :
    boundaryFactor G.W G.D x y = 0 := by
  have hW : G.W ≠ 0 := IsPhysicalCavity.W_pos.ne'
  have hD : G.D ≠ 0 := IsPhysicalCavity.D_pos.ne'
  rw [boundaryFactor_def, normXi_def, normEta_def]
  rcases hwall with rfl | rfl | rfl | rfl <;>
    · field_simp
      ring

private lemma differentiableAt_curried_fst_c1 {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (x y : ℝ) :
    DifferentiableAt ℝ (fun x' ↦ f x' y) x := by
  change DifferentiableAt ℝ (Function.uncurry f ∘ fun x' : ℝ ↦ (x', y)) x
  exact (hf.differentiable one_ne_zero (x, y)).comp x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)).differentiableAt

private lemma differentiableAt_curried_snd_c1 {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (x y : ℝ) :
    DifferentiableAt ℝ (fun y' ↦ f x y') y := by
  change DifferentiableAt ℝ (Function.uncurry f ∘ fun y' : ℝ ↦ (x, y')) y
  exact (hf.differentiable one_ne_zero (x, y)).comp y
    ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)).differentiableAt

private lemma differentiableAt_curried_fst {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ (Function.uncurry f)) (x y : ℝ) :
    DifferentiableAt ℝ (fun x' ↦ f x' y) x :=
  differentiableAt_curried_fst_c1 (hf.of_le le_top) x y

private lemma differentiableAt_curried_snd {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ (Function.uncurry f)) (x y : ℝ) :
    DifferentiableAt ℝ (fun y' ↦ f x y') y :=
  differentiableAt_curried_snd_c1 (hf.of_le le_top) x y

private lemma hasDerivAt_sq {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ f t ^ 2) (2 * f x * f') x := by
  convert h.pow 2 using 1
  ring

/-- Vanishing of `∂_x(B²)` on all four cavity walls (`∂_x(B²) = 2 B ∂_x B = 0`). -/
theorem partialX_boundaryFactorSq_eq_zero_on_walls {G : CavityDomain} [IsPhysicalCavity G]
    {x y : ℝ} (hwall : x = 0 ∨ x = G.W ∨ y = 1 - G.D ∨ y = 1) :
    curriedPartialX (fun x' y' ↦ boundaryFactor G.W G.D x' y' ^ 2) x y = 0 := by
  have hd : DifferentiableAt ℝ (fun x' ↦ boundaryFactor G.W G.D x' y) x :=
    differentiableAt_curried_fst (contDiff_boundaryFactor G.W G.D) x y
  have hB0 : boundaryFactor G.W G.D x y = 0 := boundaryFactor_eq_zero_on_walls hwall
  rw [curriedPartialX_apply, (hasDerivAt_sq hd.hasDerivAt).deriv, hB0]
  ring

/-- Vanishing of `∂_y(B²)` on all four cavity walls (`∂_y(B²) = 2 B ∂_y B = 0`). -/
theorem partialY_boundaryFactorSq_eq_zero_on_walls {G : CavityDomain} [IsPhysicalCavity G]
    {x y : ℝ} (hwall : x = 0 ∨ x = G.W ∨ y = 1 - G.D ∨ y = 1) :
    curriedPartialY (fun x' y' ↦ boundaryFactor G.W G.D x' y' ^ 2) x y = 0 := by
  have hd : DifferentiableAt ℝ (fun y' ↦ boundaryFactor G.W G.D x y') y :=
    differentiableAt_curried_snd (contDiff_boundaryFactor G.W G.D) x y
  have hB0 : boundaryFactor G.W G.D x y = 0 := boundaryFactor_eq_zero_on_walls hwall
  rw [curriedPartialY_apply, (hasDerivAt_sq hd.hasDerivAt).deriv, hB0]
  ring

/-! ### Analytic Lid Lifting Function -/

/-- Analytic lid-lifting streamfunction
`ψ_lid(x, y) = (y - 1) η² [1 - exp(-(x - W)²/δ_x²)] [1 - exp(-x²/δ_x²)] exp(-(1 - y)²/δ_y²)`. -/
@[expose] noncomputable def lidLifting (W D dx dy x y : ℝ) : ℝ :=
  (y - 1) * normEta D y ^ 2 *
    (1 - Real.exp (-(x - W) ^ 2 / dx ^ 2)) *
    (1 - Real.exp (-x ^ 2 / dx ^ 2)) *
    Real.exp (-(1 - y) ^ 2 / dy ^ 2)

lemma lidLifting_def (W D dx dy x y : ℝ) :
    lidLifting W D dx dy x y =
      (y - 1) * normEta D y ^ 2 *
        (1 - Real.exp (-(x - W) ^ 2 / dx ^ 2)) *
        (1 - Real.exp (-x ^ 2 / dx ^ 2)) *
        Real.exp (-(1 - y) ^ 2 / dy ^ 2) := rfl

/-- The analytic lid-lifting streamfunction `lidLifting W D dx dy` is `C^∞` smooth on `ℝ²`. -/
theorem contDiff_lidLifting (W D dx dy : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (lidLifting W D dx dy)) := by
  change ContDiff ℝ ⊤ fun q : ℝ × ℝ ↦
    (q.2 - 1) * ((q.2 - (1 - D)) / D) ^ 2 *
      (1 - Real.exp (-(q.1 - W) ^ 2 / dx ^ 2)) *
      (1 - Real.exp (-q.1 ^ 2 / dx ^ 2)) *
      Real.exp (-(1 - q.2) ^ 2 / dy ^ 2)
  fun_prop

/-- Vanishing `ψ_lid(x, y) = 0` on all four cavity walls `x = 0`, `x = W`, `y = 1 - D`, `y = 1`. -/
theorem lidLifting_eq_zero_on_walls {G : CavityDomain} {x y : ℝ}
    (hwall : x = 0 ∨ x = G.W ∨ y = 1 - G.D ∨ y = 1) :
    lidLifting G.W G.D G.dx G.dy x y = 0 := by
  rw [lidLifting_def, normEta_def]
  rcases hwall with rfl | rfl | rfl | rfl <;> simp

/-- Exact tangential lid velocity `u_lid(x, 1) = ∂_y ψ_lid(x, 1) = U_lid(x)` along `y = 1`. -/
theorem streamVelU_lidLifting_top (W D dx dy x : ℝ) (hD : D ≠ 0) :
    streamVelU (lidLifting W D dx dy) x 1 = lidSpeed W dx x := by
  let g : ℝ → ℝ := fun y' ↦
    normEta D y' ^ 2 * (1 - Real.exp (-(x - W) ^ 2 / dx ^ 2)) *
      (1 - Real.exp (-x ^ 2 / dx ^ 2)) * Real.exp (-(1 - y') ^ 2 / dy ^ 2)
  have hg_diff : DifferentiableAt ℝ g 1 := by
    change DifferentiableAt ℝ (fun y' : ℝ ↦
      ((y' - (1 - D)) / D) ^ 2 * (1 - Real.exp (-(x - W) ^ 2 / dx ^ 2)) *
        (1 - Real.exp (-x ^ 2 / dx ^ 2)) * Real.exp (-(1 - y') ^ 2 / dy ^ 2)) 1
    fun_prop
  have hprod : HasDerivAt (fun y' ↦ (y' - 1) * g y')
      (1 * g 1 + (1 - 1) * deriv g 1) 1 :=
    ((hasDerivAt_id 1).sub_const 1).mul hg_diff.hasDerivAt
  have hfn : (fun y' ↦ lidLifting W D dx dy x y') = fun y' ↦ (y' - 1) * g y' := by
    ext y'
    simp only [lidLifting_def, g]
    ring
  have hη1 : normEta D 1 = 1 := by simp [normEta_def, div_self hD]
  have hexp0 : Real.exp (-(1 - (1 : ℝ)) ^ 2 / dy ^ 2) = 1 := by simp
  rw [streamVelU_apply, curriedPartialY_apply, hfn, hprod.deriv, lidSpeed_def]
  dsimp only [g]
  rw [hη1, hexp0]
  ring

/-- Vanishing vertical lid velocity `v_lid(x, 1) = -∂_x ψ_lid(x, 1) = 0` along `y = 1`. -/
theorem streamVelV_lidLifting_top (W D dx dy x : ℝ) :
    streamVelV (lidLifting W D dx dy) x 1 = 0 := by
  have hfn : (fun x' ↦ lidLifting W D dx dy x' 1) = fun _ ↦ 0 := by
    ext x'
    simp [lidLifting_def]
  rw [streamVelV_apply, curriedPartialX_apply, hfn, deriv_const, neg_zero]

/-- Vanishing of both lifting velocity components `(u_lid, v_lid) = (0, 0)` on all three
stationary walls `x = 0`, `x = W`, and `y = 1 - D`. -/
theorem streamVel_lidLifting_stationary_walls (W D dx dy x y : ℝ)
    (hstat : x = 0 ∨ x = W ∨ y = 1 - D) :
    streamVelU (lidLifting W D dx dy) x y = 0 ∧
      streamVelV (lidLifting W D dx dy) x y = 0 := by
  rcases hstat with rfl | hxW | rfl
  · have hu_fn : (fun y' ↦ lidLifting W D dx dy 0 y') = fun _ ↦ 0 := by
      ext y'
      simp [lidLifting_def]
    have hu : streamVelU (lidLifting W D dx dy) 0 y = 0 := by
      rw [streamVelU_apply, curriedPartialY_apply, hu_fn, deriv_const]
    let f : ℝ → ℝ := fun x' ↦ 1 - Real.exp (-x' ^ 2 / dx ^ 2)
    let g : ℝ → ℝ := fun x' ↦
      (y - 1) * normEta D y ^ 2 * (1 - Real.exp (-(x' - W) ^ 2 / dx ^ 2)) *
        Real.exp (-(1 - y) ^ 2 / dy ^ 2)
    have hf : HasDerivAt f 0 0 := by
      have h1 : HasDerivAt (fun x' : ℝ ↦ -x' ^ 2 / dx ^ 2) 0 0 := by
        simpa using (((hasDerivAt_pow 2 (0 : ℝ)).neg).div_const (dx ^ 2))
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1.exp using 1
      simp
    have hg : DifferentiableAt ℝ g 0 := by
      change DifferentiableAt ℝ (fun x' : ℝ ↦
        (y - 1) * ((y - (1 - D)) / D) ^ 2 * (1 - Real.exp (-(x' - W) ^ 2 / dx ^ 2)) *
          Real.exp (-(1 - y) ^ 2 / dy ^ 2)) 0
      fun_prop
    have hfn : (fun x' ↦ lidLifting W D dx dy x' y) = fun x' ↦ f x' * g x' := by
      ext x'
      simp only [lidLifting_def, f, g]
      ring
    have hf0 : f 0 = 0 := by simp [f]
    have hv : streamVelV (lidLifting W D dx dy) 0 y = 0 := by
      rw [streamVelV_apply, curriedPartialX_apply, hfn]
      change -deriv (f * g) 0 = 0
      rw [(hf.mul hg.hasDerivAt).deriv, hf0]
      ring
    exact ⟨hu, hv⟩
  · subst x
    have hu_fn : (fun y' ↦ lidLifting W D dx dy W y') = fun _ ↦ 0 := by
      ext y'
      simp [lidLifting_def]
    have hu : streamVelU (lidLifting W D dx dy) W y = 0 := by
      rw [streamVelU_apply, curriedPartialY_apply, hu_fn, deriv_const]
    let f : ℝ → ℝ := fun x' ↦ 1 - Real.exp (-(x' - W) ^ 2 / dx ^ 2)
    let g : ℝ → ℝ := fun x' ↦
      (y - 1) * normEta D y ^ 2 * (1 - Real.exp (-x' ^ 2 / dx ^ 2)) *
        Real.exp (-(1 - y) ^ 2 / dy ^ 2)
    have hf : HasDerivAt f 0 W := by
      have h1 : HasDerivAt (fun x' : ℝ ↦ -(x' - W) ^ 2 / dx ^ 2) 0 W := by
        simpa using ((((hasDerivAt_id W).sub_const W).pow 2).neg.div_const (dx ^ 2))
      convert (hasDerivAt_const W (1 : ℝ)).sub h1.exp using 1
      simp
    have hg : DifferentiableAt ℝ g W := by
      change DifferentiableAt ℝ (fun x' : ℝ ↦
        (y - 1) * ((y - (1 - D)) / D) ^ 2 * (1 - Real.exp (-x' ^ 2 / dx ^ 2)) *
          Real.exp (-(1 - y) ^ 2 / dy ^ 2)) W
      fun_prop
    have hfn : (fun x' ↦ lidLifting W D dx dy x' y) = fun x' ↦ f x' * g x' := by
      ext x'
      simp only [lidLifting_def, f, g]
      ring
    have hfW : f W = 0 := by simp [f]
    have hv : streamVelV (lidLifting W D dx dy) W y = 0 := by
      rw [streamVelV_apply, curriedPartialX_apply, hfn]
      change -deriv (f * g) W = 0
      rw [(hf.mul hg.hasDerivAt).deriv, hfW]
      ring
    exact ⟨hu, hv⟩
  · have hv_fn : (fun x' ↦ lidLifting W D dx dy x' (1 - D)) = fun _ ↦ 0 := by
      ext x'
      simp [lidLifting_def, normEta_def]
    have hv : streamVelV (lidLifting W D dx dy) x (1 - D) = 0 := by
      rw [streamVelV_apply, curriedPartialX_apply, hv_fn, deriv_const, neg_zero]
    let f : ℝ → ℝ := fun y' ↦ normEta D y' ^ 2
    let g : ℝ → ℝ := fun y' ↦
      (y' - 1) * (1 - Real.exp (-(x - W) ^ 2 / dx ^ 2)) *
        (1 - Real.exp (-x ^ 2 / dx ^ 2)) * Real.exp (-(1 - y') ^ 2 / dy ^ 2)
    have hf_diff : DifferentiableAt ℝ f (1 - D) := by
      change DifferentiableAt ℝ (fun y' : ℝ ↦ ((y' - (1 - D)) / D) ^ 2) (1 - D)
      fun_prop
    have hf : HasDerivAt f 0 (1 - D) := by
      have hlin : DifferentiableAt ℝ (normEta D) (1 - D) := by
        change DifferentiableAt ℝ (fun y' : ℝ ↦ (y' - (1 - D)) / D) (1 - D)
        fun_prop
      have h0 : normEta D (1 - D) = 0 := by simp [normEta_def]
      convert hlin.hasDerivAt.pow 2 using 1
      simp [h0]
    have hg : DifferentiableAt ℝ g (1 - D) := by
      change DifferentiableAt ℝ (fun y' : ℝ ↦
        (y' - 1) * (1 - Real.exp (-(x - W) ^ 2 / dx ^ 2)) *
          (1 - Real.exp (-x ^ 2 / dx ^ 2)) * Real.exp (-(1 - y') ^ 2 / dy ^ 2)) (1 - D)
      fun_prop
    have hfn : (fun y' ↦ lidLifting W D dx dy x y') = fun y' ↦ f y' * g y' := by
      ext y'
      simp only [lidLifting_def, f, g]
      ring
    have hf0 : f (1 - D) = 0 := by simp [f, normEta_def]
    have hu : streamVelU (lidLifting W D dx dy) x (1 - D) = 0 := by
      rw [streamVelU_apply, curriedPartialY_apply, hfn]
      change deriv (f * g) (1 - D) = 0
      rw [(hf.mul hg.hasDerivAt).deriv, hf0]
      ring
    exact ⟨hu, hv⟩

/-! ### Smooth Softplus and Depth Envelope -/

/-- Scaled smooth softplus activation `s_β(z) = β⁻¹ log(1 + exp(β z))`. -/
@[expose] noncomputable def softplusBeta (beta z : ℝ) : ℝ :=
  Real.log (1 + Real.exp (beta * z)) / beta

lemma softplusBeta_def (beta z : ℝ) :
    softplusBeta beta z = Real.log (1 + Real.exp (beta * z)) / beta := rfl

/-- Overflow-safe log-add-exp identity `log(1 + exp z) = max z 0 + log(1 + exp(-|z|))`
valid for every real `z ∈ ℝ`. -/
theorem log_one_add_exp_eq_max_add (z : ℝ) :
    Real.log (1 + Real.exp z) = max z 0 + Real.log (1 + Real.exp (-|z|)) := by
  by_cases hz : 0 ≤ z
  · rw [max_eq_left hz, abs_of_nonneg hz]
    have hfac : 1 + Real.exp z = Real.exp z * (1 + Real.exp (-z)) := by
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
    rw [hfac, Real.log_mul (Real.exp_ne_zero z) (by positivity), Real.log_exp]
  · have hz_lt : z < 0 := lt_of_not_ge hz
    rw [max_eq_right hz_lt.le, abs_of_neg hz_lt, neg_neg, zero_add]

/-- The scaled softplus `softplusBeta beta` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_softplusBeta (beta : ℝ) : ContDiff ℝ ⊤ (softplusBeta beta) := by
  change ContDiff ℝ ⊤ fun z : ℝ ↦ Real.log (1 + Real.exp (beta * z)) / beta
  exact ((contDiff_const.add (contDiff_const.mul contDiff_id).exp).log
    fun z ↦ by positivity).div_const beta

/-- Derivative of `softplusBeta beta`: `s_β'(z) = σ(β z)` for `β ≠ 0`. -/
theorem hasDerivAt_softplusBeta {beta : ℝ} (hbeta : beta ≠ 0) (z : ℝ) :
    HasDerivAt (softplusBeta beta) (Real.sigmoid (beta * z)) z := by
  have hlin : HasDerivAt (fun t : ℝ ↦ beta * t) beta z := by
    simpa using (hasDerivAt_id z).const_mul beta
  have hcomp : HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp (beta * t)))
      (Real.sigmoid (beta * z) * beta) z :=
    (Real.hasDerivAt_log_one_add_exp (beta * z)).comp z hlin
  convert hcomp.div_const beta using 1
  · rfl
  · exact (mul_div_cancel_right₀ _ hbeta).symm

/-- Depth attenuation envelope
`E(y) = exp(-κ [s_β(1 - y - d₀) - s_β(-d₀)])`. -/
@[expose] noncomputable def depthEnvelope (beta d0 kappa y : ℝ) : ℝ :=
  Real.exp (-kappa * (softplusBeta beta (1 - y - d0) - softplusBeta beta (-d0)))

lemma depthEnvelope_def (beta d0 kappa y : ℝ) :
    depthEnvelope beta d0 kappa y =
      Real.exp (-kappa * (softplusBeta beta (1 - y - d0) - softplusBeta beta (-d0))) := rfl

/-- Lid normalization `E(1) = 1` at `y = 1` (`d = 0`). -/
@[simp]
theorem depthEnvelope_at_lid (beta d0 kappa : ℝ) :
    depthEnvelope beta d0 kappa 1 = 1 := by
  simp [depthEnvelope_def]

/-- Strict positivity `0 < E(y)` for all `y ∈ ℝ`. -/
theorem depthEnvelope_pos (beta d0 kappa y : ℝ) :
    0 < depthEnvelope beta d0 kappa y :=
  Real.exp_pos _

/-- The depth envelope `depthEnvelope beta d0 kappa` is `C^∞` smooth on `ℝ`. -/
theorem contDiff_depthEnvelope (beta d0 kappa : ℝ) :
    ContDiff ℝ ⊤ (depthEnvelope beta d0 kappa) := by
  have hs : ContDiff ℝ ⊤ (fun y : ℝ ↦ softplusBeta beta (1 - y - d0)) :=
    (contDiff_softplusBeta beta).comp ((contDiff_const.sub contDiff_id).sub contDiff_const)
  exact (contDiff_const.mul (hs.sub contDiff_const)).exp

/-- Exact derivative identity `E_y = κ σ(β(1 - y - d₀)) E(y)` for `β ≠ 0`. -/
theorem hasDerivAt_depthEnvelope {beta : ℝ} (hbeta : beta ≠ 0) (d0 kappa y : ℝ) :
    HasDerivAt (depthEnvelope beta d0 kappa)
      (kappa * Real.sigmoid (beta * (1 - y - d0)) * depthEnvelope beta d0 kappa y) y := by
  have harg : HasDerivAt (fun y' : ℝ ↦ 1 - y' - d0) (-1) y := by
    simpa using ((hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id y)).sub_const d0
  have hs : HasDerivAt (softplusBeta beta ∘ fun y' : ℝ ↦ 1 - y' - d0)
      (Real.sigmoid (beta * (1 - y - d0)) * (-1)) y :=
    (hasDerivAt_softplusBeta hbeta (1 - y - d0)).comp y harg
  have hexp_arg : HasDerivAt
      (fun y' : ℝ ↦ -kappa * (softplusBeta beta (1 - y' - d0) - softplusBeta beta (-d0)))
      (-kappa * (Real.sigmoid (beta * (1 - y - d0)) * (-1))) y :=
    (hs.sub_const (softplusBeta beta (-d0))).const_mul (-kappa)
  convert hexp_arg.exp using 1
  · rfl
  · rw [depthEnvelope_def]
    ring

/-- Unit upper bound `E(y) ≤ 1` for all `y ≤ 1` (`d = 1 - y ≥ 0`) whenever `0 < β` and
`0 ≤ κ`. -/
theorem depthEnvelope_le_one_of_le_one {beta kappa : ℝ} (hbeta : 0 < beta) (hkappa : 0 ≤ kappa)
    (d0 : ℝ) {y : ℝ} (hy : y ≤ 1) :
    depthEnvelope beta d0 kappa y ≤ 1 := by
  rw [depthEnvelope_def, Real.exp_le_one_iff]
  have harg : -d0 ≤ 1 - y - d0 := by linarith
  have hexp : Real.exp (beta * (-d0)) ≤ Real.exp (beta * (1 - y - d0)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left harg hbeta.le)
  have hlog : Real.log (1 + Real.exp (beta * (-d0))) ≤
      Real.log (1 + Real.exp (beta * (1 - y - d0))) :=
    Real.log_le_log (by positivity) (by linarith)
  have hs_le : softplusBeta beta (-d0) ≤ softplusBeta beta (1 - y - d0) :=
    div_le_div_of_nonneg_right hlog hbeta.le
  have hdiff_nn : 0 ≤ softplusBeta beta (1 - y - d0) - softplusBeta beta (-d0) :=
    sub_nonneg.mpr hs_le
  nlinarith

/-! ### Deep-Cavity Neural Architecture and Transformed Fields -/

/-- Architecture predicate characterizing the 6-hidden-layer, width-64 two-output MLP
with dimension tuple `[2, 64, 64, 64, 64, 64, 64, 2]`. -/
@[expose] def IsDeepCavityMLP (Φ : NeuralNetwork.ANN) : Prop :=
  Φ.dims = [2, 64, 64, 64, 64, 64, 64, 2]

lemma isDeepCavityMLP_def (Φ : NeuralNetwork.ANN) :
    IsDeepCavityMLP Φ ↔ Φ.dims = [2, 64, 64, 64, 64, 64, 64, 2] := Iff.rfl

private def zeroLayer64 (m n : ℕ) : NeuralNetwork.AffineLayer m n where
  weight := 0
  bias := 0

private def canonicalDeepCavityNet : NeuralNetwork.ANN :=
  ⟨2, 2,
    .cons (zeroLayer64 2 64) <|
    .cons (zeroLayer64 64 64) <|
    .cons (zeroLayer64 64 64) <|
    .cons (zeroLayer64 64 64) <|
    .cons (zeroLayer64 64 64) <|
    .cons (zeroLayer64 64 64) <|
    .single (zeroLayer64 64 2)⟩

private lemma canonicalDeepCavityNet_dims :
    canonicalDeepCavityNet.dims = [2, 64, 64, 64, 64, 64, 64, 2] := rfl

private lemma canonicalDeepCavityNet_paramCount :
    canonicalDeepCavityNet.paramCount = 21122 := rfl

/-- Any network satisfying `IsDeepCavityMLP` has input dimension `2`. -/
theorem inDim_of_isDeepCavityMLP {Φ : NeuralNetwork.ANN} (h : IsDeepCavityMLP Φ) :
    Φ.inDim = 2 :=
  Φ.inDim_eq_of_dims_eq (h.trans canonicalDeepCavityNet_dims.symm)

/-- Any network satisfying `IsDeepCavityMLP` has output dimension `2`. -/
theorem outDim_of_isDeepCavityMLP {Φ : NeuralNetwork.ANN} (h : IsDeepCavityMLP Φ) :
    Φ.outDim = 2 :=
  Φ.outDim_eq_of_dims_eq (h.trans canonicalDeepCavityNet_dims.symm)

/-- Any network satisfying `IsDeepCavityMLP` has `6` hidden layers. -/
theorem hiddenLength_of_isDeepCavityMLP {Φ : NeuralNetwork.ANN} (h : IsDeepCavityMLP Φ) :
    Φ.hiddenLength = 6 := by
  have hlen : Φ.length = canonicalDeepCavityNet.length :=
    Φ.length_eq_of_dims_eq (h.trans canonicalDeepCavityNet_dims.symm)
  rw [Φ.hiddenLength_def, hlen]
  rfl

/-- Exact trainable parameter count `21122` for any network with architecture
`[2, 64, 64, 64, 64, 64, 64, 2]`. -/
theorem paramCount_of_isDeepCavityMLP {Φ : NeuralNetwork.ANN} (h : IsDeepCavityMLP Φ) :
    Φ.paramCount = 21122 := by
  rw [Φ.paramCount_eq_of_dims_eq (h.trans canonicalDeepCavityNet_dims.symm),
    canonicalDeepCavityNet_paramCount]

/-- Representation and scaling configuration `(domain, β, d₀, κ, r_m)` for the hard-constrained
streamfunction--pressure PINN ansatz. -/
@[ext]
structure CavityPINNConfig where
  /-- Physical cavity domain parameters `(W, D, Re, δ_x, δ_y)`. -/
  domain : CavityDomain
  /-- Softplus transition sharpness `β` (`10 / W`). -/
  beta : ℝ
  /-- Envelope transition depth `d₀` below the lid (`0.25 W`). -/
  d0 : ℝ
  /-- Exponential depth decay rate `κ` (`4.212 / W` or `2.106 / W`). -/
  kappa : ℝ
  /-- Upper-corner residual mask radius `r_m` (`0.01 W`). -/
  rm : ℝ

/-- Standard deep-cavity representation configuration with `D / W = 5`, `β = 10`, `d₀ = 0.25`,
`κ = 4.212`, and `r_m = 0.01` at Reynolds number `Re`. -/
@[expose] noncomputable def standardPINNConfig (Re : ℝ) : CavityPINNConfig where
  domain := standardCavityDomain Re
  beta := 10
  d0 := 0.25
  kappa := 4.212
  rm := 0.01

/-- Half-envelope representation configuration replacing `κ = 4.212` by `κ = 2.106`. -/
@[expose] noncomputable def halfEnvelopePINNConfig (Re : ℝ) : CavityPINNConfig where
  domain := standardCavityDomain Re
  beta := 10
  d0 := 0.25
  kappa := 2.106
  rm := 0.01

lemma halfEnvelopePINNConfig_domain (Re : ℝ) :
    (halfEnvelopePINNConfig Re).domain = standardCavityDomain Re := rfl

lemma halfEnvelopePINNConfig_beta (Re : ℝ) : (halfEnvelopePINNConfig Re).beta = 10 := rfl

lemma halfEnvelopePINNConfig_d0 (Re : ℝ) : (halfEnvelopePINNConfig Re).d0 = 0.25 := rfl

lemma halfEnvelopePINNConfig_kappa_eq (Re : ℝ) : (halfEnvelopePINNConfig Re).kappa = 2.106 := rfl

lemma halfEnvelopePINNConfig_rm (Re : ℝ) : (halfEnvelopePINNConfig Re).rm = 0.01 := rfl

lemma halfEnvelopePINNConfig_kappa (Re : ℝ) :
    (halfEnvelopePINNConfig Re).kappa = (standardPINNConfig Re).kappa / 2 := by
  norm_num [halfEnvelopePINNConfig, standardPINNConfig]

/-- Scalar neural streamfunction output `N_ψ(x, y; θ)` extracted from coordinate `0` of a
`Real.tanh`-activated `NeuralNetwork.ANN`. -/
@[expose] noncomputable def netStreamOutput (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2) (hout : Φ.outDim = 2) (x y : ℝ) : ℝ :=
  Φ.realizeAt Real.tanh hin hout ![x, y] 0

lemma netStreamOutput_def (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2) (hout : Φ.outDim = 2) (x y : ℝ) :
    netStreamOutput Φ hin hout x y = Φ.realizeAt Real.tanh hin hout ![x, y] 0 := rfl

/-- Scalar neural pressure output `N_p(x, y; θ)` extracted from coordinate `1` of a
`Real.tanh`-activated `NeuralNetwork.ANN`. -/
@[expose] noncomputable def netPressureOutput (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2) (hout : Φ.outDim = 2) (x y : ℝ) : ℝ :=
  Φ.realizeAt Real.tanh hin hout ![x, y] 1

lemma netPressureOutput_def (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2) (hout : Φ.outDim = 2) (x y : ℝ) :
    netPressureOutput Φ hin hout x y = Φ.realizeAt Real.tanh hin hout ![x, y] 1 := rfl

/-- Smoothness (`C^∞`) of the neural streamfunction output `N_ψ(x, y; θ)` on `ℝ²`. -/
theorem contDiff_netStreamOutput (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2) (hout : Φ.outDim = 2) :
    ContDiff ℝ ⊤ (Function.uncurry (netStreamOutput Φ hin hout)) := by
  have hpair : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ ![q.1, q.2]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd
  exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp
    ((Φ.contDiff_realizeAt NeuralNetwork.contDiff_tanh hin hout).comp hpair)

/-- Smoothness (`C^∞`) of the neural pressure output `N_p(x, y; θ)` on `ℝ²`. -/
theorem contDiff_netPressureOutput (Φ : NeuralNetwork.ANN)
    (hin : Φ.inDim = 2) (hout : Φ.outDim = 2) :
    ContDiff ℝ ⊤ (Function.uncurry (netPressureOutput Φ hin hout)) := by
  have hpair : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ ![q.1, q.2]) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd
  exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp
    ((Φ.contDiff_realizeAt NeuralNetwork.contDiff_tanh hin hout).comp hpair)

/-- Hard-constrained transformed streamfunction
`ψ(x, y) = ψ_lid(x, y) + B(x, y)² E(y) N_ψ(x, y; θ)`. -/
@[expose] noncomputable def transformedStreamfunction (cfg : CavityPINNConfig)
    (Npsi : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy x y +
    boundaryFactor cfg.domain.W cfg.domain.D x y ^ 2 *
      depthEnvelope cfg.beta cfg.d0 cfg.kappa y * Npsi x y

lemma transformedStreamfunction_def (cfg : CavityPINNConfig) (Npsi : ℝ → ℝ → ℝ) (x y : ℝ) :
    transformedStreamfunction cfg Npsi x y =
      lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy x y +
        boundaryFactor cfg.domain.W cfg.domain.D x y ^ 2 *
          depthEnvelope cfg.beta cfg.d0 cfg.kappa y * Npsi x y := rfl

/-- Depth-envelope-scaled neural pressure `p(x, y) = E(y) N_p(x, y; θ)`. -/
@[expose] noncomputable def transformedPressure (cfg : CavityPINNConfig)
    (Np : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  depthEnvelope cfg.beta cfg.d0 cfg.kappa y * Np x y

lemma transformedPressure_def (cfg : CavityPINNConfig) (Np : ℝ → ℝ → ℝ) (x y : ℝ) :
    transformedPressure cfg Np x y =
      depthEnvelope cfg.beta cfg.d0 cfg.kappa y * Np x y := rfl

/-- Horizontal physical velocity component `u = ∂_y ψ` derived from the transformed
streamfunction. -/
@[expose] noncomputable def ansatzVelU (cfg : CavityPINNConfig)
    (Npsi : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  streamVelU (transformedStreamfunction cfg Npsi) x y

lemma ansatzVelU_def (cfg : CavityPINNConfig) (Npsi : ℝ → ℝ → ℝ) (x y : ℝ) :
    ansatzVelU cfg Npsi x y = streamVelU (transformedStreamfunction cfg Npsi) x y := rfl

/-- Vertical physical velocity component `v = -∂_x ψ` derived from the transformed
streamfunction. -/
@[expose] noncomputable def ansatzVelV (cfg : CavityPINNConfig)
    (Npsi : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  streamVelV (transformedStreamfunction cfg Npsi) x y

lemma ansatzVelV_def (cfg : CavityPINNConfig) (Npsi : ℝ → ℝ → ℝ) (x y : ℝ) :
    ansatzVelV cfg Npsi x y = streamVelV (transformedStreamfunction cfg Npsi) x y := rfl

/-- Regularity preservation: if `N_ψ` is `ContDiff ℝ k`, then `transformedStreamfunction cfg Npsi`
is `ContDiff ℝ k` on `ℝ²`. -/
theorem contDiff_transformedStreamfunction (cfg : CavityPINNConfig) {k : WithTop ℕ∞}
    {Npsi : ℝ → ℝ → ℝ} (hN : ContDiff ℝ k (Function.uncurry Npsi)) :
    ContDiff ℝ k (Function.uncurry (transformedStreamfunction cfg Npsi)) := by
  have h1 : ContDiff ℝ k (Function.uncurry
      (lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy)) :=
    (contDiff_lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy).of_le le_top
  have h2 : ContDiff ℝ k (fun q : ℝ × ℝ ↦
      boundaryFactor cfg.domain.W cfg.domain.D q.1 q.2 ^ 2) :=
    ((contDiff_boundaryFactor cfg.domain.W cfg.domain.D).of_le le_top).pow 2
  have h3 : ContDiff ℝ k (fun q : ℝ × ℝ ↦ depthEnvelope cfg.beta cfg.d0 cfg.kappa q.2) :=
    ((contDiff_depthEnvelope cfg.beta cfg.d0 cfg.kappa).of_le le_top).comp contDiff_snd
  exact h1.add ((h2.mul h3).mul hN)

/-- Regularity preservation: if `N_p` is `ContDiff ℝ k`, then `transformedPressure cfg Np` is
`ContDiff ℝ k` on `ℝ²`. -/
theorem contDiff_transformedPressure (cfg : CavityPINNConfig) {k : WithTop ℕ∞}
    {Np : ℝ → ℝ → ℝ} (hN : ContDiff ℝ k (Function.uncurry Np)) :
    ContDiff ℝ k (Function.uncurry (transformedPressure cfg Np)) := by
  have hE : ContDiff ℝ k (fun q : ℝ × ℝ ↦ depthEnvelope cfg.beta cfg.d0 cfg.kappa q.2) :=
    ((contDiff_depthEnvelope cfg.beta cfg.d0 cfg.kappa).of_le le_top).comp contDiff_snd
  exact hE.mul hN

/-- Product-rule expansion of horizontal velocity
`u = ψ_{lid,y} + (B²)_y E N_ψ + B² E_y N_ψ + B² E ∂_y N_ψ`. -/
theorem ansatzVelU_eq_expanded (cfg : CavityPINNConfig) {Npsi : ℝ → ℝ → ℝ}
    (hN : ContDiff ℝ 1 (Function.uncurry Npsi)) (hbeta : cfg.beta ≠ 0) (x y : ℝ) :
    ansatzVelU cfg Npsi x y =
      curriedPartialY (lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy) x y +
        curriedPartialY (fun x' y' ↦ boundaryFactor cfg.domain.W cfg.domain.D x' y' ^ 2) x y *
          depthEnvelope cfg.beta cfg.d0 cfg.kappa y * Npsi x y +
        boundaryFactor cfg.domain.W cfg.domain.D x y ^ 2 *
          (cfg.kappa * Real.sigmoid (cfg.beta * (1 - y - cfg.d0)) *
            depthEnvelope cfg.beta cfg.d0 cfg.kappa y) * Npsi x y +
        boundaryFactor cfg.domain.W cfg.domain.D x y ^ 2 *
          depthEnvelope cfg.beta cfg.d0 cfg.kappa y * curriedPartialY Npsi x y := by
  have hψlid : HasDerivAt
      (fun y' ↦ lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy x y')
      (curriedPartialY (lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy) x y) y :=
    (differentiableAt_curried_snd
      (contDiff_lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy) x y).hasDerivAt
  have hB2 : HasDerivAt (fun y' ↦ boundaryFactor cfg.domain.W cfg.domain.D x y' ^ 2)
      (curriedPartialY (fun x' y' ↦ boundaryFactor cfg.domain.W cfg.domain.D x' y' ^ 2) x y) y :=
    (hasDerivAt_sq (differentiableAt_curried_snd
      (contDiff_boundaryFactor cfg.domain.W cfg.domain.D)
      x y).hasDerivAt).differentiableAt.hasDerivAt
  have hE : HasDerivAt (depthEnvelope cfg.beta cfg.d0 cfg.kappa)
      (cfg.kappa * Real.sigmoid (cfg.beta * (1 - y - cfg.d0)) *
        depthEnvelope cfg.beta cfg.d0 cfg.kappa y) y :=
    hasDerivAt_depthEnvelope hbeta cfg.d0 cfg.kappa y
  have hNy : HasDerivAt (fun y' ↦ Npsi x y') (curriedPartialY Npsi x y) y :=
    (differentiableAt_curried_snd_c1 hN x y).hasDerivAt
  have htot := hψlid.add ((hB2.mul hE).mul hNy)
  rw [ansatzVelU, streamVelU_apply, curriedPartialY_apply]
  have hfn : (fun y' ↦ transformedStreamfunction cfg Npsi x y') =
      (fun y' ↦ lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy x y') +
        (fun y' ↦ boundaryFactor cfg.domain.W cfg.domain.D x y' ^ 2) *
          depthEnvelope cfg.beta cfg.d0 cfg.kappa * fun y' ↦ Npsi x y' := rfl
  rw [hfn, htot.deriv]
  dsimp only [Pi.mul_apply]
  ring

/-- Product-rule expansion of vertical velocity
`v = -ψ_{lid,x} - (B²)_x E N_ψ - B² E ∂_x N_ψ`. -/
theorem ansatzVelV_eq_expanded (cfg : CavityPINNConfig) {Npsi : ℝ → ℝ → ℝ}
    (hN : ContDiff ℝ 1 (Function.uncurry Npsi)) (x y : ℝ) :
    ansatzVelV cfg Npsi x y =
      -curriedPartialX (lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy) x y -
        curriedPartialX (fun x' y' ↦ boundaryFactor cfg.domain.W cfg.domain.D x' y' ^ 2) x y *
          depthEnvelope cfg.beta cfg.d0 cfg.kappa y * Npsi x y -
        boundaryFactor cfg.domain.W cfg.domain.D x y ^ 2 *
          depthEnvelope cfg.beta cfg.d0 cfg.kappa y * curriedPartialX Npsi x y := by
  have hψlid : HasDerivAt
      (fun x' ↦ lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy x' y)
      (curriedPartialX (lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy) x y) x :=
    (differentiableAt_curried_fst
      (contDiff_lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy) x y).hasDerivAt
  have hB2 : HasDerivAt (fun x' ↦ boundaryFactor cfg.domain.W cfg.domain.D x' y ^ 2)
      (curriedPartialX (fun x' y' ↦ boundaryFactor cfg.domain.W cfg.domain.D x' y' ^ 2) x y) x :=
    (hasDerivAt_sq (differentiableAt_curried_fst
      (contDiff_boundaryFactor cfg.domain.W cfg.domain.D)
      x y).hasDerivAt).differentiableAt.hasDerivAt
  have hNx : HasDerivAt (fun x' ↦ Npsi x' y) (curriedPartialX Npsi x y) x :=
    (differentiableAt_curried_fst_c1 hN x y).hasDerivAt
  have htot := hψlid.add ((hB2.mul_const (depthEnvelope cfg.beta cfg.d0 cfg.kappa y)).mul hNx)
  rw [ansatzVelV, streamVelV_apply, curriedPartialX_apply]
  have hfn : (fun x' ↦ transformedStreamfunction cfg Npsi x' y) =
      (fun x' ↦ lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy x' y) +
        (fun x' ↦ boundaryFactor cfg.domain.W cfg.domain.D x' y ^ 2 *
          depthEnvelope cfg.beta cfg.d0 cfg.kappa y) * fun x' ↦ Npsi x' y := rfl
  rw [hfn, htot.deriv]
  ring

private lemma correction_partials_eq_zero_on_walls (cfg : CavityPINNConfig)
    [IsPhysicalCavity cfg.domain] {Npsi : ℝ → ℝ → ℝ}
    (hN : ContDiff ℝ 1 (Function.uncurry Npsi)) {x y : ℝ}
    (hwall : x = 0 ∨ x = cfg.domain.W ∨ y = 1 - cfg.domain.D ∨ y = 1) :
    curriedPartialX (fun x' y' ↦ boundaryFactor cfg.domain.W cfg.domain.D x' y' ^ 2 *
      depthEnvelope cfg.beta cfg.d0 cfg.kappa y' * Npsi x' y') x y = 0 ∧
    curriedPartialY (fun x' y' ↦ boundaryFactor cfg.domain.W cfg.domain.D x' y' ^ 2 *
      depthEnvelope cfg.beta cfg.d0 cfg.kappa y' * Npsi x' y') x y = 0 := by
  have hB0 : boundaryFactor cfg.domain.W cfg.domain.D x y = 0 :=
    boundaryFactor_eq_zero_on_walls hwall
  have hB2_x : HasDerivAt (fun x' ↦ boundaryFactor cfg.domain.W cfg.domain.D x' y ^ 2) 0 x := by
    have hd := hasDerivAt_sq (differentiableAt_curried_fst
      (contDiff_boundaryFactor cfg.domain.W cfg.domain.D) x y).hasDerivAt
    simpa [hB0] using hd
  have hB2_y : HasDerivAt (fun y' ↦ boundaryFactor cfg.domain.W cfg.domain.D x y' ^ 2) 0 y := by
    have hd := hasDerivAt_sq (differentiableAt_curried_snd
      (contDiff_boundaryFactor cfg.domain.W cfg.domain.D) x y).hasDerivAt
    simpa [hB0] using hd
  have hEN_x : DifferentiableAt ℝ
      (fun x' ↦ depthEnvelope cfg.beta cfg.d0 cfg.kappa y * Npsi x' y) x :=
    (differentiableAt_curried_fst_c1 hN x y).const_mul _
  have hEN_y : DifferentiableAt ℝ
      (fun y' ↦ depthEnvelope cfg.beta cfg.d0 cfg.kappa y' * Npsi x y') y := by
    have hEy : DifferentiableAt ℝ (depthEnvelope cfg.beta cfg.d0 cfg.kappa) y :=
      (contDiff_depthEnvelope cfg.beta cfg.d0 cfg.kappa).differentiable (by simp) y
    exact hEy.mul (differentiableAt_curried_snd_c1 hN x y)
  refine ⟨?_, ?_⟩
  · have hfn : (fun x' ↦ boundaryFactor cfg.domain.W cfg.domain.D x' y ^ 2 *
        depthEnvelope cfg.beta cfg.d0 cfg.kappa y * Npsi x' y) =
        (fun x' ↦ boundaryFactor cfg.domain.W cfg.domain.D x' y ^ 2) *
        (fun x' ↦ depthEnvelope cfg.beta cfg.d0 cfg.kappa y * Npsi x' y) := by
      ext x'; dsimp; ring
    rw [curriedPartialX_apply, hfn, (hB2_x.mul hEN_x.hasDerivAt).deriv, hB0]
    ring
  · have hfn : (fun y' ↦ boundaryFactor cfg.domain.W cfg.domain.D x y' ^ 2 *
        depthEnvelope cfg.beta cfg.d0 cfg.kappa y' * Npsi x y') =
        (fun y' ↦ boundaryFactor cfg.domain.W cfg.domain.D x y' ^ 2) *
        (fun y' ↦ depthEnvelope cfg.beta cfg.d0 cfg.kappa y' * Npsi x y') := by
      ext y'; dsimp; ring
    rw [curriedPartialY_apply, hfn, (hB2_y.mul hEN_y.hasDerivAt).deriv, hB0]
    ring

/-- **Hard-constrained boundary conditions**: for any `C¹` neural output `N_ψ` and any physical
cavity configuration, the derived velocity field `(u, v) = (∂_y ψ, -∂_x ψ)` satisfies
`(u(x, 1), v(x, 1)) = (U_lid(x), 0)` on the moving lid and `(u, v) = (0, 0)` on all three
stationary walls regardless of network weights. -/
theorem ansatz_boundary_conditions (cfg : CavityPINNConfig) [IsPhysicalCavity cfg.domain]
    {Npsi : ℝ → ℝ → ℝ} (hN : ContDiff ℝ 1 (Function.uncurry Npsi)) :
    (∀ x : ℝ, ansatzVelU cfg Npsi x 1 = lidSpeed cfg.domain.W cfg.domain.dx x ∧
      ansatzVelV cfg Npsi x 1 = 0) ∧
    (∀ x y : ℝ, x = 0 ∨ x = cfg.domain.W ∨ y = 1 - cfg.domain.D →
      ansatzVelU cfg Npsi x y = 0 ∧ ansatzVelV cfg Npsi x y = 0) := by
  have hψlid_x : ∀ x y, DifferentiableAt ℝ
      (fun x' ↦ lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy x' y) x :=
    fun x y ↦ differentiableAt_curried_fst
      (contDiff_lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy) x y
  have hψlid_y : ∀ x y, DifferentiableAt ℝ
      (fun y' ↦ lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy x y') y :=
    fun x y ↦ differentiableAt_curried_snd
      (contDiff_lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy) x y
  have hcorr_x : ∀ x y, DifferentiableAt ℝ
      (fun x' ↦ boundaryFactor cfg.domain.W cfg.domain.D x' y ^ 2 *
        depthEnvelope cfg.beta cfg.d0 cfg.kappa y * Npsi x' y) x := by
    intro x y
    have h1 := (differentiableAt_curried_fst
      (contDiff_boundaryFactor cfg.domain.W cfg.domain.D) x y).pow 2
    exact (h1.mul_const _).mul (differentiableAt_curried_fst_c1 hN x y)
  have hcorr_y : ∀ x y, DifferentiableAt ℝ
      (fun y' ↦ boundaryFactor cfg.domain.W cfg.domain.D x y' ^ 2 *
        depthEnvelope cfg.beta cfg.d0 cfg.kappa y' * Npsi x y') y := by
    intro x y
    have h1 := (differentiableAt_curried_snd
      (contDiff_boundaryFactor cfg.domain.W cfg.domain.D) x y).pow 2
    have h2 : DifferentiableAt ℝ (depthEnvelope cfg.beta cfg.d0 cfg.kappa) y :=
      (contDiff_depthEnvelope cfg.beta cfg.d0 cfg.kappa).differentiable (by simp) y
    exact (h1.mul h2).mul (differentiableAt_curried_snd_c1 hN x y)
  have hU_wall : ∀ x y, x = 0 ∨ x = cfg.domain.W ∨ y = 1 - cfg.domain.D ∨ y = 1 →
      ansatzVelU cfg Npsi x y =
        streamVelU (lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy) x y := by
    intro x y hw
    have hc0 := (correction_partials_eq_zero_on_walls cfg hN hw).2
    rw [ansatzVelU, streamVelU_apply, streamVelU_apply, curriedPartialY_apply]
    change deriv ((fun y' ↦ lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy x y') +
      (fun y' ↦ boundaryFactor cfg.domain.W cfg.domain.D x y' ^ 2 *
        depthEnvelope cfg.beta cfg.d0 cfg.kappa y' * Npsi x y')) y = _
    rw [((hψlid_y x y).hasDerivAt.add (hcorr_y x y).hasDerivAt).deriv]
    change curriedPartialY (lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy) x y +
      curriedPartialY (fun x' y' ↦ boundaryFactor cfg.domain.W cfg.domain.D x' y' ^ 2 *
        depthEnvelope cfg.beta cfg.d0 cfg.kappa y' * Npsi x' y') x y = _
    rw [hc0, add_zero]
  have hV_wall : ∀ x y, x = 0 ∨ x = cfg.domain.W ∨ y = 1 - cfg.domain.D ∨ y = 1 →
      ansatzVelV cfg Npsi x y =
        streamVelV (lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy) x y := by
    intro x y hw
    have hc0 := (correction_partials_eq_zero_on_walls cfg hN hw).1
    rw [ansatzVelV, streamVelV_apply, streamVelV_apply, curriedPartialX_apply]
    change -deriv
      ((fun x' ↦ lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy x' y) +
      (fun x' ↦ boundaryFactor cfg.domain.W cfg.domain.D x' y ^ 2 *
        depthEnvelope cfg.beta cfg.d0 cfg.kappa y * Npsi x' y)) x = _
    rw [((hψlid_x x y).hasDerivAt.add (hcorr_x x y).hasDerivAt).deriv]
    change -(curriedPartialX
        (lidLifting cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy) x y +
      curriedPartialX (fun x' y' ↦ boundaryFactor cfg.domain.W cfg.domain.D x' y' ^ 2 *
        depthEnvelope cfg.beta cfg.d0 cfg.kappa y' * Npsi x' y') x y) = _
    rw [hc0, add_zero]
  refine ⟨fun x ↦ ?_, fun x y hstat ↦ ?_⟩
  · have hD : cfg.domain.D ≠ 0 := IsPhysicalCavity.D_pos.ne'
    have hw : x = 0 ∨ x = cfg.domain.W ∨ (1 : ℝ) = 1 - cfg.domain.D ∨ (1 : ℝ) = 1 :=
      Or.inr (Or.inr (Or.inr rfl))
    rw [hU_wall x 1 hw, hV_wall x 1 hw]
    exact ⟨streamVelU_lidLifting_top cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy x hD,
      streamVelV_lidLifting_top cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy x⟩
  · have hw : x = 0 ∨ x = cfg.domain.W ∨ y = 1 - cfg.domain.D ∨ y = 1 := by
      rcases hstat with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
    rw [hU_wall x y hw, hV_wall x y hw]
    exact streamVel_lidLifting_stationary_walls
      cfg.domain.W cfg.domain.D cfg.domain.dx cfg.domain.dy x y hstat

/-- **Exact pointwise incompressibility**: for any `C²` neural output `N_ψ` (in particular any
`Real.tanh`-activated `NeuralNetwork.ANN`), the transformed velocity `(u, v) = (∂_y ψ, -∂_x ψ)`
satisfies `∂_x u + ∂_y v = 0` everywhere on `ℝ²`. -/
theorem ansatz_div_eq_zero (cfg : CavityPINNConfig) {Npsi : ℝ → ℝ → ℝ}
    (hN : ContDiff ℝ 2 (Function.uncurry Npsi)) (x y : ℝ) :
    curriedDiv2D (ansatzVelU cfg Npsi) (ansatzVelV cfg Npsi) x y = 0 :=
  div2D_streamVel_eq_zero_of_comm (transformedStreamfunction cfg Npsi) x y
    (curriedPartialXY_eq_curriedPartialYX (contDiff_transformedStreamfunction cfg hN) x y)

/-- Combined hard-constraint guarantee for any `Real.tanh`-activated `NeuralNetwork.ANN` `Φ`
with `Φ.inDim = 2` and `Φ.outDim = 2`: `C^∞` smoothness, exact lid and stationary-wall velocity
boundary conditions, and exact incompressibility throughout `ℝ²`. -/
theorem ansatz_net_hard_constraints (cfg : CavityPINNConfig) [IsPhysicalCavity cfg.domain]
    (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 2) (hout : Φ.outDim = 2) :
    let Npsi := netStreamOutput Φ hin hout
    ContDiff ℝ ⊤ (Function.uncurry (transformedStreamfunction cfg Npsi)) ∧
    (∀ x y : ℝ, curriedDiv2D (ansatzVelU cfg Npsi) (ansatzVelV cfg Npsi) x y = 0) ∧
    (∀ x : ℝ, ansatzVelU cfg Npsi x 1 = lidSpeed cfg.domain.W cfg.domain.dx x ∧
      ansatzVelV cfg Npsi x 1 = 0) ∧
    (∀ x y : ℝ, x = 0 ∨ x = cfg.domain.W ∨ y = 1 - cfg.domain.D →
      ansatzVelU cfg Npsi x y = 0 ∧ ansatzVelV cfg Npsi x y = 0) := by
  intro Npsi
  have hNtop : ContDiff ℝ ⊤ (Function.uncurry Npsi) := contDiff_netStreamOutput Φ hin hout
  have hN1 : ContDiff ℝ 1 (Function.uncurry Npsi) := hNtop.of_le le_top
  have hN2 : ContDiff ℝ 2 (Function.uncurry Npsi) := hNtop.of_le le_top
  obtain ⟨htop, hstat⟩ := ansatz_boundary_conditions cfg hN1
  exact ⟨contDiff_transformedStreamfunction cfg hNtop,
    fun x y ↦ ansatz_div_eq_zero cfg hN2 x y, htop, hstat⟩

attribute [nolint defsWithUnderscore]
  normXi normEta boundaryFactor lidLifting softplusBeta depthEnvelope IsDeepCavityMLP
  CavityPINNConfig.domain CavityPINNConfig.beta CavityPINNConfig.d0
  CavityPINNConfig.kappa CavityPINNConfig.rm
  standardPINNConfig halfEnvelopePINNConfig netStreamOutput netPressureOutput
  transformedStreamfunction transformedPressure ansatzVelU ansatzVelV

end Papers.arxiv_2610_38814
