module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, "The Multiple Timescales
   of Gradient Descent on the Edge of Stability: A Perturbative Derivation of the Central Flow",
   arXiv:2609.01034 (v1), https://arxiv.org/abs/2609.01034. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2609_01034.MultiscaleTaylor
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Minimal Example, Non-Transversal Failure, Energy Conservation, and Periodicity

This module formalizes Section 4.1--4.2 (excluding Section 4.3) of Raphaël Berthier,
*"The Multiple Timescales of Gradient Descent on the Edge of Stability: A Perturbative
Derivation of the Central Flow"* (`arXiv:2609.01034v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_01034.minimalG`, `minimalH`, `minimalNoTransversalH`,
  `minimalStableRegion`: the 2D minimal-example landscape
  $g(x,y) = \tfrac{1}{2}(y + \zeta x)x^2$, perturbations $h(x,y) = -x - y$ and
  $h_0(x,y) = -y$, and local valley region $\{y + \zeta x > 0\}$, with smoothness, local
  minimizer properties, exact gradients, Hessians, and Eq. (4.6).
* `Papers.arxiv_2609_01034.result_minimal` (`Result 4.1`): interior central flow
  $\partial_{t_3} y_0 = \eta$ and edge-of-stability self-stabilization ODEs
  Eq. (4.4).
* `Papers.arxiv_2609_01034.minimal_dichotomy_of_supercritical`,
  `gdIterates_minimalNoTransversalH`, `tendsto_rescaledIterates_minimalNoTransversalH`,
  `valleyX_gdIterates_minimalH_one` (`Remark 4.3`): supercritical collapse $x_1 \equiv 0$ and the
  concrete GD trajectory contrast between $h_0(x,y) = -y$ and $h(x,y) = -x - y$.
* `Papers.arxiv_2609_01034.selfStabEnergy`, `minimalEnergy`, `minimalEnergyMin`,
  `selfStabODE_energy_conserved`, `selfStabODE_periodic`, `minimalSelfStab_periodic`: exact energy
  conservation, global energy lower bound, boundedness, and unconditional periodicity for the
  general self-stabilization ODE $(\alpha, \beta, \gamma > 0)$, specialized to
  Eq. (4.4), plus a non-vacuous concrete `IsMultiscaleExpansion2` witness at EoS.

## Source correspondence

* `notes.tex`, Section 4.1 (lines 176--195):
  minimal example Eq. (4.1) and local valley geometry.
* `notes.tex`, Section 4.2 (lines 232--395):
  `Result 4.1` (Eq. (4.4), Eq. (4.6)) and `Remark 4.3`.
* `notes.tex`, lines 251--255, 407--411, 481: self-stabilization
  energy conservation and unconditional periodicity.

## Formalization Notes

* Consistent with `notes.tex:51, 114`, `result_minimal` and `result_minimal_eos_energy_and_periodic`
  are conditioned explicitly on `IsMultiscaleExpansion2`.
-/

public section

namespace Papers.arxiv_2609_01034

open Filter Topology Asymptotics InnerProductSpace
open scoped RealInnerProductSpace ContDiff

/-! ### 1. Minimal-Example Landscape, Derivatives, and Eq. (4.6) -/

/-- Minimal-example sharp-valley loss $g(x, y) = \tfrac{1}{2}(y + \zeta x)x^2$ (Eq. (4.1)). -/
noncomputable def minimalG (ζ : ℝ) (z : ValleySpace ℝ ℝ) : ℝ :=
  (1 / 2 : ℝ) * (valleyY z + ζ * valleyX z) * valleyX z ^ 2

/-- Unapplied definitional unfolding of `minimalG`. -/
theorem minimalG_def (ζ : ℝ) :
    minimalG ζ = fun z ↦ (1 / 2 : ℝ) * (valleyY z + ζ * valleyX z) * valleyX z ^ 2 := by rfl

/-- Pointwise evaluation formula for `minimalG`. -/
@[simp]
theorem minimalG_apply (ζ : ℝ) (z : ValleySpace ℝ ℝ) :
    minimalG ζ z = (1 / 2 : ℝ) * (valleyY z + ζ * valleyX z) * valleyX z ^ 2 := by rfl

/-- Evaluation of `minimalG` at `valleyPoint x y`. -/
theorem minimalG_valleyPoint (ζ x y : ℝ) :
    minimalG ζ (valleyPoint x y) = (1 / 2 : ℝ) * (y + ζ * x) * x ^ 2 := by simp

/-- Minimal-example perturbation $h(x, y) = -x - y$ (Eq. (4.1)). -/
def minimalH (z : ValleySpace ℝ ℝ) : ℝ :=
  -valleyX z - valleyY z

/-- Unapplied definitional unfolding of `minimalH`. -/
theorem minimalH_def : minimalH = fun z ↦ -valleyX z - valleyY z := by rfl

/-- Pointwise evaluation formula for `minimalH`. -/
@[simp]
theorem minimalH_apply (z : ValleySpace ℝ ℝ) : minimalH z = -valleyX z - valleyY z := by rfl

/-- Evaluation of `minimalH` at `valleyPoint x y`. -/
theorem minimalH_valleyPoint (x y : ℝ) : minimalH (valleyPoint x y) = -x - y := by simp

/-- Minimal-example perturbation without transversal drift, $h_0(x, y) = -y$
(`Remark 4.3`). -/
def minimalNoTransversalH (z : ValleySpace ℝ ℝ) : ℝ :=
  -valleyY z

/-- Unapplied definitional unfolding of `minimalNoTransversalH`. -/
theorem minimalNoTransversalH_def : minimalNoTransversalH = fun z ↦ -valleyY z := by rfl

/-- Pointwise evaluation formula for `minimalNoTransversalH`. -/
@[simp]
theorem minimalNoTransversalH_apply (z : ValleySpace ℝ ℝ) :
    minimalNoTransversalH z = -valleyY z := by rfl

/-- Evaluation of `minimalNoTransversalH` at `valleyPoint x y`. -/
theorem minimalNoTransversalH_valleyPoint (x y : ℝ) :
    minimalNoTransversalH (valleyPoint x y) = -y := by simp

/-- Open domain $\{(x, y) : y + \zeta x > 0\}$ where `minimalG ζ` is nonnegative with valley
$\{(0, y) : y > 0\}$ (`notes.tex:180`). -/
def minimalStableRegion (ζ : ℝ) : Set (ValleySpace ℝ ℝ) :=
  {z | 0 < valleyY z + ζ * valleyX z}

/-- Unapplied definitional unfolding of `minimalStableRegion`. -/
theorem minimalStableRegion_def (ζ : ℝ) :
    minimalStableRegion ζ = {z : ValleySpace ℝ ℝ | 0 < valleyY z + ζ * valleyX z} := by rfl

/-- Membership characterization for `minimalStableRegion`. -/
@[simp]
theorem mem_minimalStableRegion_iff (ζ : ℝ) (z : ValleySpace ℝ ℝ) :
    z ∈ minimalStableRegion ζ ↔ 0 < valleyY z + ζ * valleyX z := by rfl

/-- Coordinate membership characterization for `minimalStableRegion` at `valleyPoint x y`. -/
theorem valleyPoint_mem_minimalStableRegion_iff (ζ x y : ℝ) :
    valleyPoint x y ∈ minimalStableRegion ζ ↔ 0 < y + ζ * x := by simp

/-- Smoothness (`ContDiff ℝ n`) of `minimalG ζ` for every regularity order `n : WithTop ℕ∞`. -/
theorem contDiff_minimalG (ζ : ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (minimalG ζ) := by
  rw [minimalG_def, show (fun z : ValleySpace ℝ ℝ ↦ (1 / 2 : ℝ) * (valleyY z + ζ * valleyX z) *
      valleyX z ^ 2) = fun z ↦ (1 / 2 : ℝ) * (valleySnd ℝ ℝ z + ζ * valleyFst ℝ ℝ z) *
        (valleyFst ℝ ℝ z) ^ 2 from funext fun z ↦ by simp]
  exact (contDiff_const.mul ((valleySnd ℝ ℝ).contDiff.add
    (contDiff_const.mul (valleyFst ℝ ℝ).contDiff))).mul ((valleyFst ℝ ℝ).contDiff.pow 2)

/-- Smoothness (`ContDiff ℝ n`) of `minimalH` for every regularity order `n : WithTop ℕ∞`. -/
theorem contDiff_minimalH (n : WithTop ℕ∞) : ContDiff ℝ n minimalH := by
  rw [minimalH_def, show (fun z : ValleySpace ℝ ℝ ↦ -valleyX z - valleyY z) =
      fun z ↦ -valleyFst ℝ ℝ z - valleySnd ℝ ℝ z from funext fun z ↦ by simp]
  exact (valleyFst ℝ ℝ).contDiff.neg.sub (valleySnd ℝ ℝ).contDiff

/-- Smoothness (`ContDiff ℝ n`) of `minimalNoTransversalH` for every `n : WithTop ℕ∞`. -/
theorem contDiff_minimalNoTransversalH (n : WithTop ℕ∞) :
    ContDiff ℝ n minimalNoTransversalH := by
  rw [minimalNoTransversalH_def, show (fun z : ValleySpace ℝ ℝ ↦ -valleyY z) =
      fun z ↦ -valleySnd ℝ ℝ z from funext fun z ↦ by simp]
  exact (valleySnd ℝ ℝ).contDiff.neg

/-- On `minimalStableRegion ζ`, `minimalG ζ` is nonnegative. -/
theorem minimalG_nonneg_of_mem (ζ : ℝ) {z : ValleySpace ℝ ℝ} (hz : z ∈ minimalStableRegion ζ) :
    0 ≤ minimalG ζ z := by
  rw [mem_minimalStableRegion_iff] at hz; rw [minimalG_apply]; positivity

/-- Along the sharp-coordinate zero locus `{0} × ℝ`, `minimalG ζ` vanishes identically. -/
theorem minimalG_valleyPoint_zero (ζ y : ℝ) : minimalG ζ (valleyPoint 0 y) = 0 := by simp

/-- Inside `minimalStableRegion ζ`, `minimalG ζ z = 0` if and only if `valleyX z = 0`. -/
theorem minimalG_eq_zero_iff_of_mem (ζ : ℝ) {z : ValleySpace ℝ ℝ}
    (hz : z ∈ minimalStableRegion ζ) : minimalG ζ z = 0 ↔ valleyX z = 0 := by
  rw [mem_minimalStableRegion_iff] at hz; rw [minimalG_apply]
  refine ⟨fun h0 ↦ ?_, fun hx ↦ by simp [hx]⟩
  rcases mul_eq_zero.mp h0 with h1 | hx2
  · exact False.elim (by rcases mul_eq_zero.mp h1 with h | h <;> linarith)
  · exact sq_eq_zero_iff.mp hx2

/-- For `0 < y`, `valleyPoint 0 y` lies in `minimalStableRegion ζ` and minimizes `minimalG ζ`
over `minimalStableRegion ζ`. -/
theorem isMinOn_minimalG_valleyPoint_zero (ζ : ℝ) {y : ℝ} (hy : 0 < y) :
    valleyPoint 0 y ∈ minimalStableRegion ζ ∧
      IsMinOn (minimalG ζ) (minimalStableRegion ζ) (valleyPoint 0 y) :=
  ⟨by simpa [valleyPoint_mem_minimalStableRegion_iff] using hy, fun z hz ↦ by
    rw [minimalG_valleyPoint_zero]; exact minimalG_nonneg_of_mem ζ hz⟩

/-- The minimizer valley of `minimalG ζ` inside `minimalStableRegion ζ` is precisely
$\{(0, y) : y > 0\}$ (`notes.tex:180`). -/
theorem minimalG_valley_eq (ζ : ℝ) :
    {z ∈ minimalStableRegion ζ | IsMinOn (minimalG ζ) (minimalStableRegion ζ) z} =
      {z : ValleySpace ℝ ℝ | valleyX z = 0 ∧ 0 < valleyY z} := by
  ext z; simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨hz, hmin⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ ?_⟩
  · have hle : minimalG ζ z ≤ 0 := by simpa using hmin (show valleyPoint 0 1 ∈ _ by simp)
    have hx : valleyX z = 0 :=
      (minimalG_eq_zero_iff_of_mem ζ hz).mp (le_antisymm hle (minimalG_nonneg_of_mem ζ hz))
    rw [mem_minimalStableRegion_iff, hx, mul_zero, add_zero] at hz; exact ⟨hx, hz⟩
  · have hz_eq : z = valleyPoint 0 (valleyY z) := by rw [← hx, valleyPoint_valleyX_valleyY]
    simpa [← hz_eq] using isMinOn_minimalG_valleyPoint_zero ζ hy

/-- Sharp partial gradient $\partial_x g(x, y) = y x + \tfrac{3}{2} \zeta x^2$. -/
theorem gradX_minimalG (ζ x y : ℝ) :
    gradX (minimalG ζ) x y = y * x + (3 / 2 : ℝ) * ζ * x ^ 2 := by
  rw [gradX_def, gradient_eq_deriv', show (fun x' : ℝ ↦ minimalG ζ (valleyPoint x' y)) =
      fun x' ↦ (1 / 2 : ℝ) * (y + ζ * x') * x' ^ 2 from funext fun x' ↦ by simp]
  have h1 : HasDerivAt (fun x' : ℝ ↦ (1 / 2 : ℝ) * (y + ζ * x')) ((1 / 2 : ℝ) * ζ) x :=
    ((((hasDerivAt_id' x).const_mul ζ).const_add y).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x' : ℝ ↦ x' ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_id' x).fun_pow 2
  exact ((h1.fun_mul h2).congr_deriv (by ring)).deriv

/-- Valley partial gradient $\partial_y g(x, y) = \tfrac{1}{2} x^2$. -/
theorem gradY_minimalG (ζ x y : ℝ) : gradY (minimalG ζ) x y = (1 / 2 : ℝ) * x ^ 2 := by
  rw [gradY_def, gradient_eq_deriv', show (fun y' : ℝ ↦ minimalG ζ (valleyPoint x y')) =
      fun y' ↦ (1 / 2 : ℝ) * (y' + ζ * x) * x ^ 2 from funext fun y' ↦ by simp]
  have h1 : HasDerivAt (fun y' : ℝ ↦ y' + ζ * x) 1 y := (hasDerivAt_id' y).add_const (ζ * x)
  exact (((h1.const_mul (1 / 2 : ℝ)).mul_const (x ^ 2)).congr_deriv (by ring)).deriv

/-- Full Euclidean gradient
$\nabla g(x, y) = (y x + \tfrac{3}{2} \zeta x^2, \tfrac{1}{2} x^2)$. -/
theorem gradient_minimalG (ζ : ℝ) (z : ValleySpace ℝ ℝ) :
    gradient (minimalG ζ) z =
      valleyPoint (valleyY z * valleyX z + (3 / 2 : ℝ) * ζ * valleyX z ^ 2)
        ((1 / 2 : ℝ) * valleyX z ^ 2) := by
  nth_rw 1 [← valleyPoint_valleyX_valleyY z]
  rw [gradient_valleyPoint ((contDiff_minimalG ζ 1).differentiable one_ne_zero _),
    gradX_minimalG, gradY_minimalG]

/-- Coordinate form of `gradient (minimalG ζ)` at `valleyPoint x y`. -/
theorem gradient_minimalG_valleyPoint (ζ x y : ℝ) :
    gradient (minimalG ζ) (valleyPoint x y) =
      valleyPoint (y * x + (3 / 2 : ℝ) * ζ * x ^ 2) ((1 / 2 : ℝ) * x ^ 2) := by
  simp [gradient_minimalG]

/-- Along `{0} × ℝ`, the Euclidean gradient of `minimalG ζ` vanishes identically. -/
@[simp]
theorem gradient_minimalG_valleyPoint_zero (ζ y : ℝ) :
    gradient (minimalG ζ) (valleyPoint 0 y) = 0 := by
  simp [gradient_minimalG_valleyPoint]

/-- Sharp partial gradient $\partial_x h(x, y) = -1$ for `minimalH`. -/
theorem gradX_minimalH (x y : ℝ) : gradX minimalH x y = -1 := by
  rw [gradX_def, gradient_eq_deriv', show (fun x' : ℝ ↦ minimalH (valleyPoint x' y)) =
      fun x' ↦ -x' - y from funext fun x' ↦ by simp]
  exact ((hasDerivAt_id' x).fun_neg.sub_const y).deriv

/-- Valley partial gradient $\partial_y h(x, y) = -1$ for `minimalH`. -/
theorem gradY_minimalH (x y : ℝ) : gradY minimalH x y = -1 := by
  rw [gradY_def, gradient_eq_deriv', show (fun y' : ℝ ↦ minimalH (valleyPoint x y')) =
      fun y' ↦ -x - y' from funext fun y' ↦ by simp]
  exact ((hasDerivAt_id' y).const_sub (-x)).deriv

/-- Full Euclidean gradient $\nabla h(z) = (-1, -1)$ for `minimalH`. -/
theorem gradient_minimalH (z : ValleySpace ℝ ℝ) :
    gradient minimalH z = valleyPoint (-1) (-1) := by
  nth_rw 1 [← valleyPoint_valleyX_valleyY z]
  rw [gradient_valleyPoint ((contDiff_minimalH 1).differentiable one_ne_zero _),
    gradX_minimalH, gradY_minimalH]

/-- Sharp partial gradient $\partial_x h_0(x, y) = 0$ for `minimalNoTransversalH`. -/
theorem gradX_minimalNoTransversalH (x y : ℝ) : gradX minimalNoTransversalH x y = 0 := by
  rw [gradX_def, gradient_eq_deriv',
    show (fun x' : ℝ ↦ minimalNoTransversalH (valleyPoint x' y)) = fun _ ↦ -y from
      funext fun x' ↦ by simp, deriv_const]

/-- Valley partial gradient $\partial_y h_0(x, y) = -1$ for `minimalNoTransversalH`. -/
theorem gradY_minimalNoTransversalH (x y : ℝ) : gradY minimalNoTransversalH x y = -1 := by
  rw [gradY_def, gradient_eq_deriv',
    show (fun y' : ℝ ↦ minimalNoTransversalH (valleyPoint x y')) = fun y' ↦ -y' from
      funext fun y' ↦ by simp]
  exact (hasDerivAt_id' y).fun_neg.deriv

/-- Full Euclidean gradient $\nabla h_0(z) = (0, -1)$ for `minimalNoTransversalH`. -/
theorem gradient_minimalNoTransversalH (z : ValleySpace ℝ ℝ) :
    gradient minimalNoTransversalH z = valleyPoint 0 (-1) := by
  nth_rw 1 [← valleyPoint_valleyX_valleyY z]
  rw [gradient_valleyPoint ((contDiff_minimalNoTransversalH 1).differentiable one_ne_zero _),
    gradX_minimalNoTransversalH, gradY_minimalNoTransversalH]

/-- Sharp-direction Hessian operator $S(x, y) = (y + 3 \zeta x)\,\mathrm{Id}_{\mathbb{R}}$. -/
theorem sharpHessianOp_minimalG (ζ : ℝ) (z : ValleySpace ℝ ℝ) :
    sharpHessianOp (minimalG ζ) z =
      (valleyY z + 3 * ζ * valleyX z) • ContinuousLinearMap.id ℝ ℝ := by
  rw [sharpHessianOp_def, show (fun x' : ℝ ↦ gradX (minimalG ζ) x' (valleyY z)) =
      fun x' ↦ valleyY z * x' + (3 / 2 : ℝ) * ζ * x' ^ 2 from
    funext fun x' ↦ gradX_minimalG ζ x' (valleyY z)]
  have h1 : HasDerivAt (fun x' : ℝ ↦ valleyY z * x') (valleyY z) (valleyX z) := by
    simpa using (hasDerivAt_id' (valleyX z)).const_mul (valleyY z)
  have h2 : HasDerivAt (fun x' : ℝ ↦ (3 / 2 : ℝ) * ζ * x' ^ 2) (3 * ζ * valleyX z) (valleyX z) :=
    (((hasDerivAt_id' (valleyX z)).fun_pow 2).const_mul ((3 / 2 : ℝ) * ζ)).congr_deriv (by ring)
  have hf : HasFDerivAt (fun x' : ℝ ↦ valleyY z * x' + (3 / 2 : ℝ) * ζ * x' ^ 2)
      ((valleyY z + 3 * ζ * valleyX z) • ContinuousLinearMap.id ℝ ℝ) (valleyX z) := by
    convert (h1.fun_add h2).hasFDerivAt using 1; ext; simp [mul_comm]
  exact hf.fderiv

/-- Along $V$, `sharpHessianOp (minimalG ζ) (valleyPoint 0 y₀) = y₀ • id`. -/
theorem sharpHessianOp_minimalG_valleyPoint_zero (ζ y₀ : ℝ) :
    sharpHessianOp (minimalG ζ) (valleyPoint 0 y₀) = y₀ • ContinuousLinearMap.id ℝ ℝ := by
  simp [sharpHessianOp_minimalG]

/-- Scalar sharp-direction curvature $S(x, y) = \partial_x^2 g(x, y) = y + 3 \zeta x$. -/
theorem sharpScalar_minimalG (ζ : ℝ) (z : ValleySpace ℝ ℝ) :
    sharpScalar (minimalG ζ) z = valleyY z + 3 * ζ * valleyX z := by
  have hop := sharpHessianOp_eq_sharpScalar_smul_id (Module.finrank_self ℝ)
    (contDiff_minimalG ζ 2) z
  have h1 := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1) hop
  rw [sharpHessianOp_minimalG] at h1
  simpa using h1.symm

/-- Along `{0} × ℝ`, the scalar sharpness of `minimalG ζ` equals $y_0$. -/
@[simp]
theorem sharpScalar_minimalG_valleyPoint_zero (ζ y₀ : ℝ) :
    sharpScalar (minimalG ζ) (valleyPoint 0 y₀) = y₀ := by
  simp [sharpScalar_minimalG]

private noncomputable def minimalHessianBilinear (ζ : ℝ) :
    ValleySpace ℝ ℝ →L[ℝ] (ValleySpace ℝ ℝ →L[ℝ] ValleySpace ℝ ℝ) :=
  let L₀ := valleyFst ℝ ℝ
  let L₁ := valleySnd ℝ ℝ
  let cInl := ContinuousLinearMap.compL ℝ (ValleySpace ℝ ℝ) ℝ (ValleySpace ℝ ℝ) (valleyInl ℝ ℝ)
  let cInr := ContinuousLinearMap.compL ℝ (ValleySpace ℝ ℝ) ℝ (ValleySpace ℝ ℝ) (valleyInr ℝ ℝ)
  cInl.comp ((L₁ + (3 * ζ) • L₀).smulRight L₀ + L₀.smulRight L₁) + cInr.comp (L₀.smulRight L₀)

private theorem minimalHessianBilinear_apply (ζ : ℝ) (z dz : ValleySpace ℝ ℝ) :
    minimalHessianBilinear ζ z dz =
      valleyPoint ((valleyY z + 3 * ζ * valleyX z) * valleyX dz + valleyX z * valleyY dz)
        (valleyX z * valleyX dz) := by
  apply ValleySpace.ext <;>
    simp [minimalHessianBilinear, ContinuousLinearMap.compL_apply, smul_eq_mul]

private theorem hasFDerivAt_gradient_minimalG (ζ : ℝ) (z : ValleySpace ℝ ℝ) :
    HasFDerivAt (gradient (minimalG ζ)) (minimalHessianBilinear ζ z) z := by
  let L₀ := valleyFst ℝ ℝ
  let L₁ := valleySnd ℝ ℝ
  have hsq : HasFDerivAt (fun w : ValleySpace ℝ ℝ ↦ valleyX w ^ 2) ((2 * valleyX z) • L₀) z := by
    have h0 := (L₀.hasFDerivAt (x := z)).fun_mul (L₀.hasFDerivAt (x := z))
    rw [show (fun w ↦ L₀ w * L₀ w) = fun w ↦ valleyX w ^ 2 from funext fun w ↦ by simp [L₀, sq]]
      at h0
    exact h0.congr_fderiv (by ext dw; simp [L₀, smul_eq_mul]; ring)
  have hx : HasFDerivAt
      (fun w : ValleySpace ℝ ℝ ↦ valleyY w * valleyX w + (3 / 2 : ℝ) * ζ * valleyX w ^ 2)
      ((valleyY z + 3 * ζ * valleyX z) • L₀ + valleyX z • L₁) z := by
    have hmul : HasFDerivAt (fun w ↦ valleyY w * valleyX w) (L₁ z • L₀ + L₀ z • L₁) z := by
      have h0 := (L₁.hasFDerivAt (x := z)).fun_mul (L₀.hasFDerivAt (x := z))
      rwa [show (fun w ↦ L₁ w * L₀ w) = fun w ↦ valleyY w * valleyX w from
        funext fun w ↦ by simp [L₀, L₁]] at h0
    exact (hmul.fun_add (hsq.const_mul ((3 / 2 : ℝ) * ζ))).congr_fderiv
      (by ext dw; simp [L₀, L₁, smul_eq_mul]; ring)
  have hy : HasFDerivAt (fun w : ValleySpace ℝ ℝ ↦ (1 / 2 : ℝ) * valleyX w ^ 2)
      (valleyX z • L₀) z :=
    (hsq.const_mul (1 / 2 : ℝ)).congr_fderiv (by ext dw; simp [L₀, smul_eq_mul]; ring)
  have hsum := ((valleyInl ℝ ℝ).hasFDerivAt.comp z hx).fun_add
    ((valleyInr ℝ ℝ).hasFDerivAt.comp z hy)
  have heq : gradient (minimalG ζ) =ᶠ[𝓝 z]
      (fun i ↦ (⇑(valleyInl ℝ ℝ) ∘
          fun w ↦ valleyY w * valleyX w + (3 / 2 : ℝ) * ζ * valleyX w ^ 2) i +
        (⇑(valleyInr ℝ ℝ) ∘ fun w ↦ (1 / 2 : ℝ) * valleyX w ^ 2) i) :=
    Eventually.of_forall fun w ↦ by apply ValleySpace.ext <;> simp [gradient_minimalG]
  refine (hsum.congr_of_eventuallyEq heq).congr_fderiv ?_
  ext dz <;> simp [minimalHessianBilinear_apply, L₀, L₁, smul_eq_mul]

/-- Exact Hessian $\nabla^2 g(z) dz$ of `minimalG ζ` on `ValleySpace ℝ ℝ`. -/
theorem fderiv_gradient_minimalG_apply (ζ : ℝ) (z dz : ValleySpace ℝ ℝ) :
    fderiv ℝ (gradient (minimalG ζ)) z dz =
      valleyPoint ((valleyY z + 3 * ζ * valleyX z) * valleyX dz + valleyX z * valleyY dz)
        (valleyX z * valleyX dz) := by
  rw [(hasFDerivAt_gradient_minimalG ζ z).fderiv, minimalHessianBilinear_apply]

/-- Along $\{0\} \times \mathbb{R}$, $\nabla^2 g(0, y_0) dz = (y_0 \cdot dz_x, 0)$. -/
theorem fderiv_gradient_minimalG_valleyPoint_zero (ζ y₀ : ℝ) (dz : ValleySpace ℝ ℝ) :
    fderiv ℝ (gradient (minimalG ζ)) (valleyPoint 0 y₀) dz = valleyPoint (y₀ * valleyX dz) 0 := by
  simp [fderiv_gradient_minimalG_apply]

/-- Exact third derivative $\nabla^3 g(z)[z_1, z_2]$ of `minimalG ζ` on `ValleySpace ℝ ℝ`. -/
theorem fderiv2_gradient_minimalG_apply (ζ : ℝ) (z z₁ z₂ : ValleySpace ℝ ℝ) :
    fderiv ℝ (fderiv ℝ (gradient (minimalG ζ))) z z₁ z₂ =
      valleyPoint ((valleyY z₁ + 3 * ζ * valleyX z₁) * valleyX z₂ + valleyX z₁ * valleyY z₂)
        (valleyX z₁ * valleyX z₂) := by
  have hfn : fderiv ℝ (gradient (minimalG ζ)) = minimalHessianBilinear ζ :=
    funext fun w ↦ (hasFDerivAt_gradient_minimalG ζ w).fderiv
  rw [hfn, (minimalHessianBilinear ζ).hasFDerivAt.fderiv, minimalHessianBilinear_apply]

/-- Quadratic evaluation of $\tfrac{1}{2} \nabla^3 g(0, y_0)[z_1, z_1]$ on `ValleySpace ℝ ℝ`. -/
theorem fderiv2_gradient_minimalG_valleyPoint_zero (ζ y₀ : ℝ) (z₁ : ValleySpace ℝ ℝ) :
    (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ (gradient (minimalG ζ))) (valleyPoint 0 y₀) z₁ z₁ =
      valleyPoint ((3 / 2 : ℝ) * ζ * valleyX z₁ ^ 2 + valleyX z₁ * valleyY z₁)
        (valleyX z₁ ^ 2 / 2) := by
  rw [fderiv2_gradient_minimalG_apply, ← valleyPoint_smul]
  apply ValleySpace.ext <;> simp <;> ring

/-- Exact RHS multiscale Taylor expansion Eq. (4.6) (`notes.tex:273-277`) for
`perturbedLoss (minimalG ζ) minimalH ε` along $x_0 \equiv 0$. -/
theorem rhs_minimal_multiscaleApprox2_isLittleO (ζ η : ℝ)
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ} {t₁ : ℕ} {t₂ t₃ : ℝ}
    (hx₀ : valleyX (z₀ t₁ t₂ t₃) = 0) :
    (fun ε : ℝ ↦
      (-η • gradient (perturbedLoss (minimalG ζ) minimalH ε)
        (multiscaleApprox2 z₀ z₁ z₂ ε t₁ t₂ t₃)) -
      (Real.sqrt ε • valleyPoint (-η * valleyY (z₀ t₁ t₂ t₃) * valleyX (z₁ t₁ t₂ t₃)) 0 +
        ε • valleyPoint
          (-η * (valleyY (z₀ t₁ t₂ t₃) * valleyX (z₂ t₁ t₂ t₃) +
            (3 / 2 : ℝ) * ζ * valleyX (z₁ t₁ t₂ t₃) ^ 2 +
            valleyX (z₁ t₁ t₂ t₃) * valleyY (z₁ t₁ t₂ t₃) - 1))
          (-η * (valleyX (z₁ t₁ t₂ t₃) ^ 2 / 2 - 1))))
      =o[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε) := by
  have hrhs := rhs_perturbedLoss_multiscaleApprox2_isLittleO (contDiff_minimalG ζ 3)
    (contDiff_minimalH 1) η z₀ z₁ z₂ t₁ t₂ t₃
  have hz₀ : z₀ t₁ t₂ t₃ = valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) := by
    nth_rw 1 [← valleyPoint_valleyX_valleyY (z₀ t₁ t₂ t₃), hx₀]
  rw [hz₀] at hrhs
  simp only [gradient_minimalG_valleyPoint_zero, smul_zero, zero_add,
    fderiv_gradient_minimalG_valleyPoint_zero, fderiv2_gradient_minimalG_valleyPoint_zero,
    gradient_minimalH] at hrhs
  refine hrhs.congr' (Eventually.of_forall fun ε ↦ ?_) EventuallyEq.rfl
  have hrew :
      Real.sqrt ε • -η • valleyPoint (valleyY (z₀ t₁ t₂ t₃) * valleyX (z₁ t₁ t₂ t₃)) 0 +
        ε • -η • (valleyPoint (valleyY (z₀ t₁ t₂ t₃) * valleyX (z₂ t₁ t₂ t₃)) 0 +
          valleyPoint ((3 / 2 : ℝ) * ζ * valleyX (z₁ t₁ t₂ t₃) ^ 2 +
            valleyX (z₁ t₁ t₂ t₃) * valleyY (z₁ t₁ t₂ t₃)) (valleyX (z₁ t₁ t₂ t₃) ^ 2 / 2) +
          valleyPoint (-1) (-1)) =
      Real.sqrt ε • valleyPoint (-η * valleyY (z₀ t₁ t₂ t₃) * valleyX (z₁ t₁ t₂ t₃)) 0 +
        ε • valleyPoint (-η * (valleyY (z₀ t₁ t₂ t₃) * valleyX (z₂ t₁ t₂ t₃) +
            (3 / 2 : ℝ) * ζ * valleyX (z₁ t₁ t₂ t₃) ^ 2 +
            valleyX (z₁ t₁ t₂ t₃) * valleyY (z₁ t₁ t₂ t₃) - 1))
          (-η * (valleyX (z₁ t₁ t₂ t₃) ^ 2 / 2 - 1)) := by
    apply ValleySpace.ext <;> simp [smul_eq_mul] <;> ring
  dsimp only; rw [hrew]

/-! ### 2. Result 4.1 (`notes.tex:232-246`, Derivation `259-390`) -/

private theorem clm_partialT2 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (w : ℝ → ℝ → E)
    (hw : Differentiable ℝ (fun p : ℝ × ℝ ↦ w p.1 p.2)) (t₂ t₃ : ℝ) :
    L (partialT2 w t₂ t₃) = partialT2 (fun u v ↦ L (w u v)) t₂ t₃ := by
  rw [partialT2_def, partialT2_def]
  have hd := (hw (t₂, t₃)).hasFDerivAt.comp_hasDerivAt t₂
    ((hasDerivAt_id' t₂).prodMk (hasDerivAt_const t₂ t₃))
  exact ((L.hasFDerivAt (x := w t₂ t₃)).comp_hasDerivAt t₂ (hd.deriv ▸ hd)).deriv.symm

private theorem clm_partialT3 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (w : ℝ → ℝ → E)
    (hw : Differentiable ℝ (fun p : ℝ × ℝ ↦ w p.1 p.2)) (t₂ t₃ : ℝ) :
    L (partialT3 w t₂ t₃) = partialT3 (fun u v ↦ L (w u v)) t₂ t₃ := by
  rw [partialT3_def, partialT3_def]
  have hd := (hw (t₂, t₃)).hasFDerivAt.comp_hasDerivAt t₃
    ((hasDerivAt_const t₃ t₂).prodMk (hasDerivAt_id' t₃))
  exact ((L.hasFDerivAt (x := w t₂ t₃)).comp_hasDerivAt t₃ (hd.deriv ▸ hd)).deriv.symm

private theorem isBounded_valleyX_range {α : Type*} {f : α → ValleySpace ℝ ℝ}
    (hf : Bornology.IsBounded (Set.range f)) :
    Bornology.IsBounded (Set.range fun x ↦ valleyX (f x)) :=
  ((valleyFst ℝ ℝ).lipschitzWith.isBounded_image hf).subset <| by
    rintro _ ⟨x, rfl⟩; exact ⟨f x, Set.mem_range_self x, valleyFst_apply ℝ ℝ _⟩

private theorem isBounded_valleyY_range {α : Type*} {f : α → ValleySpace ℝ ℝ}
    (hf : Bornology.IsBounded (Set.range f)) :
    Bornology.IsBounded (Set.range fun x ↦ valleyY (f x)) :=
  ((valleySnd ℝ ℝ).lipschitzWith.isBounded_image hf).subset <| by
    rintro _ ⟨x, rfl⟩; exact ⟨f x, Set.mem_range_self x, valleySnd_apply ℝ ℝ _⟩

private theorem diff_valleyX_t₂ {w : ℝ → ℝ → ValleySpace ℝ ℝ}
    (hw : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ w p.1 p.2)) (t₃ : ℝ) :
    Differentiable ℝ (fun s ↦ valleyX (w s t₃)) := by
  have h : Differentiable ℝ (fun s : ℝ ↦ valleyFst ℝ ℝ (w s t₃)) :=
    ((valleyFst ℝ ℝ).contDiff.comp
      (hw.comp (contDiff_id.prodMk (contDiff_const (c := t₃))))).differentiable one_ne_zero
  simpa only [valleyFst_apply] using h

private theorem diff_valleyY_t₂ {w : ℝ → ℝ → ValleySpace ℝ ℝ}
    (hw : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ w p.1 p.2)) (t₃ : ℝ) :
    Differentiable ℝ (fun s ↦ valleyY (w s t₃)) := by
  have h : Differentiable ℝ (fun s : ℝ ↦ valleySnd ℝ ℝ (w s t₃)) :=
    ((valleySnd ℝ ℝ).contDiff.comp
      (hw.comp (contDiff_id.prodMk (contDiff_const (c := t₃))))).differentiable one_ne_zero
  simpa only [valleySnd_apply] using h

private theorem minimal_z₀_and_z₁_indep {ζ η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he : IsMultiscaleExpansion2 (minimalG ζ) minimalH η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) :
    (∀ t₁ t₂ t₃, z₀ t₁ t₂ t₃ = z₀ 0 0 t₃) ∧
    (∀ t₂ t₃, partialT2 (fun u v ↦ valleyY (z₀ 0 u v)) t₂ t₃ = 0) ∧
    (∀ t₁ t₂ t₃, valleyY (z₁ t₁ t₂ t₃) = valleyY (z₁ 0 t₂ t₃)) := by
  have hg := contDiff_minimalG ζ 3
  have hh := contDiff_minimalH 1
  have hz₀_pt : ∀ t₁ t₂ t₃, z₀ t₁ t₂ t₃ = valleyPoint 0 (valleyY (z₀ t₁ t₂ t₃)) :=
    fun t₁ t₂ t₃ ↦ by nth_rw 1 [← valleyPoint_valleyX_valleyY (z₀ t₁ t₂ t₃), hx₀]
  have hz₀_t₁ : ∀ t₁ t₂ t₃, z₀ t₁ t₂ t₃ = z₀ 0 t₂ t₃ := fun t₁ t₂ t₃ ↦
    apply_eq_zero_of_discreteDiff_eq_zero (φ := fun k ↦ z₀ k t₂ t₃) (fun k ↦ by
      rw [he.order_zero hg hh k t₂ t₃, hz₀_pt, gradient_minimalG_valleyPoint_zero, smul_zero]) t₁
  have hdz₀ : ∀ t₁ u v, discreteDiff (fun k ↦ z₀ k u v) t₁ = 0 := fun t₁ u v ↦ by
    rw [discreteDiff_apply, hz₀_t₁ (t₁ + 1), hz₀_t₁ t₁, sub_self]
  have hy_step : ∀ t₂ t₃, partialT2 (fun u v ↦ valleyY (z₀ 0 u v)) t₂ t₃ = 0 ∧
      ∀ t₁, valleyY (z₁ t₁ t₂ t₃) = valleyY (z₁ 0 t₂ t₃) := fun t₂ t₃ ↦ by
    have hdiffY : ∀ k : ℕ, discreteDiff (fun m ↦ valleyY (z₁ m t₂ t₃)) k =
        -partialT2 (fun u v ↦ valleyY (z₀ 0 u v)) t₂ t₃ := fun k ↦ by
      have hh_eq := congrArg valleyY (he.order_half hg hh k t₂ t₃)
      have hp2_0 : partialT2 (fun u v ↦ discreteDiff (fun m ↦ z₀ m u v) k) t₂ t₃ = 0 := by
        simp_rw [hdz₀, partialT2_def, deriv_const]
      have hp2_y := clm_partialT2 (valleySnd ℝ ℝ) (z₀ k)
        ((he.contDiff_z₀ k).differentiable (by norm_num)) t₂ t₃
      simp only [valleySnd_apply] at hp2_y
      rw [hp2_0, add_zero, valleyY_add, discreteDiff_apply, valleyY_sub, hp2_y, hz₀_pt k t₂ t₃,
        fderiv_gradient_minimalG_valleyPoint_zero, valleyY_smul, valleyY_valleyPoint,
        smul_zero] at hh_eq
      simp_rw [hz₀_t₁ k] at hh_eq; rw [discreteDiff_apply]
      exact eq_neg_of_add_eq_zero_left hh_eq
    have hres := eq_zero_and_const_of_discreteDiff_eq_const_of_isBounded hdiffY
      (isBounded_valleyY_range (he.isBounded_t₁_z₁ t₂ t₃))
    exact ⟨neg_eq_zero.mp hres.1, hres.2⟩
  refine ⟨fun t₁ t₂ t₃ ↦ ?_, fun t₂ t₃ ↦ (hy_step t₂ t₃).1, fun t₁ t₂ t₃ ↦ (hy_step t₂ t₃).2 t₁⟩
  rw [hz₀_pt, hz₀_t₁ t₁ t₂ t₃, is_const_of_deriv_eq_zero
    (diff_valleyY_t₂ ((he.contDiff_z₀ 0).of_le one_le_two) t₃)
    (fun r ↦ (partialT2_def (fun u v ↦ valleyY (z₀ 0 u v)) r t₃).symm.trans (hy_step r t₃).1)
    t₂ 0, ← hz₀_pt 0 0 t₃]

/-- In the minimal example with $x_0 \equiv 0$, $y_0$ depends only on $t_3$. -/
theorem minimal_valleyY_z₀_eq {ζ η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he : IsMultiscaleExpansion2 (minimalG ζ) minimalH η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    valleyY (z₀ t₁ t₂ t₃) = valleyY (z₀ 0 0 t₃) := by
  rw [(minimal_z₀_and_z₁_indep he hx₀).1 t₁ t₂ t₃]

/-- In the minimal example with $x_0 \equiv 0$, $\partial_{t_2} y_0$ vanishes identically. -/
theorem minimal_partialT2_valleyY_z₀_eq_zero {ζ η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he : IsMultiscaleExpansion2 (minimalG ζ) minimalH η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) (t₂ t₃ : ℝ) :
    partialT2 (fun u v ↦ valleyY (z₀ 0 u v)) t₂ t₃ = 0 :=
  (minimal_z₀_and_z₁_indep he hx₀).2.1 t₂ t₃

/-- In the minimal example with $x_0 \equiv 0$, $y_1$ is independent of $t_1$. -/
theorem minimal_valleyY_z₁_eq {ζ η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he : IsMultiscaleExpansion2 (minimalG ζ) minimalH η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    valleyY (z₁ t₁ t₂ t₃) = valleyY (z₁ 0 t₂ t₃) :=
  (minimal_z₀_and_z₁_indep he hx₀).2.2 t₁ t₂ t₃

/-- Order-$\varepsilon^{1/2}$ sharp-coordinate equation $\Delta_{t_1} x_1 = -\eta y_0 x_1$ and its
closed-form geometric progression $x_1(t_1) = (1 - \eta y_0)^{t_1} x_1(0)$. -/
theorem minimal_order_half_x {ζ η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he : IsMultiscaleExpansion2 (minimalG ζ) minimalH η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    discreteDiff (fun k ↦ valleyX (z₁ k t₂ t₃)) t₁ =
        -η * valleyY (z₀ 0 0 t₃) * valleyX (z₁ t₁ t₂ t₃) ∧
      valleyX (z₁ t₁ t₂ t₃) = (1 - η * valleyY (z₀ 0 0 t₃)) ^ t₁ * valleyX (z₁ 0 t₂ t₃) := by
  have hz₀_eq := (minimal_z₀_and_z₁_indep he hx₀).1
  have hstep : ∀ k : ℕ, discreteDiff (fun m ↦ valleyX (z₁ m t₂ t₃)) k =
      -η * valleyY (z₀ 0 0 t₃) * valleyX (z₁ k t₂ t₃) := fun k ↦ by
    have hh_eq := congrArg valleyX (he.order_half (contDiff_minimalG ζ 3) (contDiff_minimalH 1)
      k t₂ t₃)
    have hdz₀ : ∀ u v, discreteDiff (fun m ↦ z₀ m u v) k = 0 := fun u v ↦ by
      rw [discreteDiff_apply, hz₀_eq (k + 1) u v, hz₀_eq k u v, sub_self]
    have hp2_d0 : partialT2 (fun u v ↦ discreteDiff (fun m ↦ z₀ m u v) k) t₂ t₃ = 0 := by
      simp_rw [hdz₀, partialT2_def, deriv_const]
    have hp2_x := clm_partialT2 (valleyFst ℝ ℝ) (z₀ k)
      ((he.contDiff_z₀ k).differentiable (by norm_num)) t₂ t₃
    simp only [valleyFst_apply] at hp2_x
    have hp2_x0 : partialT2 (fun u v ↦ valleyX (z₀ k u v)) t₂ t₃ = 0 := by
      simp_rw [hx₀, partialT2_def, deriv_const]
    have hz₀_pt : z₀ k t₂ t₃ = valleyPoint 0 (valleyY (z₀ 0 0 t₃)) := by
      rw [hz₀_eq k t₂ t₃]; nth_rw 1 [← valleyPoint_valleyX_valleyY (z₀ 0 0 t₃), hx₀]
    rw [hp2_d0, add_zero, valleyX_add, hp2_x, hp2_x0, add_zero, hz₀_pt,
      fderiv_gradient_minimalG_valleyPoint_zero, valleyX_smul, valleyX_valleyPoint] at hh_eq
    simpa [discreteDiff_apply, smul_eq_mul, mul_assoc] using hh_eq
  refine ⟨hstep t₁, ?_⟩
  induction t₁ with
  | zero => simp
  | succ k ih =>
    have hk := hstep k; rw [discreteDiff_apply, sub_eq_iff_eq_add] at hk
    rw [hk, ih, pow_succ']; ring

private theorem minimal_order_one_simplified {ζ η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he : IsMultiscaleExpansion2 (minimalG ζ) minimalH η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    discreteDiff (fun k ↦ z₂ k t₂ t₃) t₁ + partialT2 (z₁ t₁) t₂ t₃ +
        partialT2 (fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁) t₂ t₃ +
        partialT3 (z₀ t₁) t₂ t₃ =
      -η • (valleyPoint (valleyY (z₀ 0 0 t₃) * valleyX (z₂ t₁ t₂ t₃)) 0 +
        valleyPoint ((3 / 2 : ℝ) * ζ * valleyX (z₁ t₁ t₂ t₃) ^ 2 +
            valleyX (z₁ t₁ t₂ t₃) * valleyY (z₁ 0 t₂ t₃)) (valleyX (z₁ t₁ t₂ t₃) ^ 2 / 2) +
        valleyPoint (-1) (-1)) := by
  obtain ⟨hz₀_eq, _, hy₁_eq⟩ := minimal_z₀_and_z₁_indep he hx₀
  have hdz₀ : ∀ u v, discreteDiff (fun k ↦ z₀ k u v) t₁ = 0 := fun u v ↦ by
    rw [discreteDiff_apply, hz₀_eq (t₁ + 1) u v, hz₀_eq t₁ u v, sub_self]
  have hp2_z₀ : ∀ u v, partialT2 (z₀ t₁) u v = 0 := fun u v ↦ by
    rw [partialT2_def, show (fun s ↦ z₀ t₁ s v) = fun _ ↦ z₀ 0 0 v from
      funext fun s ↦ hz₀_eq t₁ s v, deriv_const]
  have hp22_z₀ : partialT2 (partialT2 (z₀ t₁)) t₂ t₃ = 0 := by
    rw [partialT2_def]; simp_rw [hp2_z₀, deriv_const]
  have hp3_d0 : partialT3 (fun u v ↦ discreteDiff (fun k ↦ z₀ k u v) t₁) t₂ t₃ = 0 := by
    simp_rw [hdz₀, partialT3_def, deriv_const]
  have hp22_d0 :
      partialT2 (partialT2 (fun a b ↦ discreteDiff (fun k ↦ z₀ k a b) t₁)) t₂ t₃ = 0 := by
    rw [partialT2_def]; simp_rw [partialT2_def, hdz₀, deriv_const]
  have hz₀_pt : z₀ t₁ t₂ t₃ = valleyPoint 0 (valleyY (z₀ 0 0 t₃)) := by
    rw [hz₀_eq t₁ t₂ t₃]; nth_rw 1 [← valleyPoint_valleyX_valleyY (z₀ 0 0 t₃), hx₀]
  have hone := he.order_one (contDiff_minimalG ζ 3) (contDiff_minimalH 1) t₁ t₂ t₃
  simp only [hp22_z₀, hp3_d0, hp22_d0, smul_zero, add_zero] at hone
  rwa [hz₀_pt, fderiv_gradient_minimalG_valleyPoint_zero,
    fderiv2_gradient_minimalG_valleyPoint_zero, gradient_minimalH, hy₁_eq t₁ t₂ t₃] at hone

private theorem minimal_order_one_y_eq {ζ η : ℝ} {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he : IsMultiscaleExpansion2 (minimalG ζ) minimalH η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    discreteDiff (fun k ↦ valleyY (z₂ k t₂ t₃)) t₁ =
      -partialT2 (fun u v ↦ valleyY (z₁ 0 u v)) t₂ t₃ -
        deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃ -
        η * (valleyX (z₁ t₁ t₂ t₃) ^ 2 / 2 - 1) := by
  obtain ⟨hz₀_eq, _, hy₁_eq⟩ := minimal_z₀_and_z₁_indep he hx₀
  have hd_dz₁ : Differentiable ℝ (fun p : ℝ × ℝ ↦ discreteDiff (fun k ↦ z₁ k p.1 p.2) t₁) := by
    simp_rw [discreteDiff_apply]
    exact ((he.contDiff_z₁ (t₁ + 1)).sub (he.contDiff_z₁ t₁)).differentiable one_ne_zero
  have hone := congrArg (valleySnd ℝ ℝ) (minimal_order_one_simplified he hx₀ t₁ t₂ t₃)
  simp only [map_add, map_smul, clm_partialT2 (valleySnd ℝ ℝ) (z₁ t₁)
      ((he.contDiff_z₁ t₁).differentiable one_ne_zero),
    clm_partialT2 (valleySnd ℝ ℝ) (fun u v ↦ discreteDiff (fun k ↦ z₁ k u v) t₁) hd_dz₁,
    clm_partialT3 (valleySnd ℝ ℝ) (z₀ t₁) ((he.contDiff_z₀ t₁).differentiable (by norm_num)),
    valleySnd_apply, valleyY_valleyPoint, zero_add, smul_eq_mul] at hone
  have hp2_dy1 :
      partialT2 (fun u v ↦ valleyY (discreteDiff (fun k ↦ z₁ k u v) t₁)) t₂ t₃ = 0 := by
    rw [show (fun u v ↦ valleyY (discreteDiff (fun k ↦ z₁ k u v) t₁)) = fun _ _ ↦ (0 : ℝ) from
        funext fun u ↦ funext fun v ↦ by simp [discreteDiff_apply, hy₁_eq],
      partialT2_def, deriv_const]
  have hp3_y0 : partialT3 (fun u v ↦ valleyY (z₀ t₁ u v)) t₂ t₃ =
      deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃ := by
    rw [partialT3_def, show (fun s ↦ valleyY (z₀ t₁ t₂ s)) = fun s ↦ valleyY (z₀ 0 0 s) from
      funext fun s ↦ congrArg valleyY (hz₀_eq t₁ t₂ s)]
  have hp2_y1 : partialT2 (fun u v ↦ valleyY (z₁ t₁ u v)) t₂ t₃ =
      partialT2 (fun u v ↦ valleyY (z₁ 0 u v)) t₂ t₃ := by
    rw [show (fun u v ↦ valleyY (z₁ t₁ u v)) = fun u v ↦ valleyY (z₁ 0 u v) from
      funext fun u ↦ funext fun v ↦ hy₁_eq t₁ u v]
  rw [hp2_dy1, add_zero, hp3_y0, hp2_y1,
    show valleyY (discreteDiff (fun k ↦ z₂ k t₂ t₃) t₁) =
      discreteDiff (fun k ↦ valleyY (z₂ k t₂ t₃)) t₁ from by simp [discreteDiff_apply]] at hone
  linarith

/-- Result 4.1(i): in the relative interior $0 < \eta y_0 < 2$,
$x_1(t_1, t_2, t_3) \to 0$ as $t_1 \to \infty$ and $\partial_{t_3} y_0 = \eta =
-\eta \partial_y h(0, y_0)$. -/
theorem minimal_interior {ζ η : ℝ} (hη : 0 < η) {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he : IsMultiscaleExpansion2 (minimalG ζ) minimalH η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hy₀_pos : ∀ t₃, 0 < valleyY (z₀ 0 0 t₃))
    {t₃ : ℝ} (hlt : η * valleyY (z₀ 0 0 t₃) < 2) :
    (∀ t₂ : ℝ, Tendsto (fun t₁ : ℕ ↦ valleyX (z₁ t₁ t₂ t₃)) atTop (𝓝 0)) ∧
      deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃ = η ∧
      deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃ = -η * gradY minimalH 0 (valleyY (z₀ 0 0 t₃)) := by
  have hx_tendsto : ∀ t₂ : ℝ, Tendsto (fun t₁ : ℕ ↦ valleyX (z₁ t₁ t₂ t₃)) atTop (𝓝 0) := by
    intro t₂
    rw [show (fun t₁ : ℕ ↦ valleyX (z₁ t₁ t₂ t₃)) =
        fun t₁ ↦ (1 - η * valleyY (z₀ 0 0 t₃)) ^ t₁ * valleyX (z₁ 0 t₂ t₃) from
      funext fun t₁ ↦ (minimal_order_half_x he hx₀ t₁ t₂ t₃).2]
    have hpos : 0 < η * valleyY (z₀ 0 0 t₃) := mul_pos hη (hy₀_pos t₃)
    have hnorm : ‖1 - η * valleyY (z₀ 0 0 t₃)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_lt]; constructor <;> linarith
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm).mul_const
      (valleyX (z₁ 0 t₂ t₃))
  have hderiv : ∀ t₂ : ℝ, partialT2 (fun u v ↦ valleyY (z₁ 0 u v)) t₂ t₃ +
      deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃ - η = 0 := fun t₂ ↦ by
    have hlim : Tendsto (discreteDiff fun k ↦ valleyY (z₂ k t₂ t₃)) atTop
        (𝓝 (-(partialT2 (fun u v ↦ valleyY (z₁ 0 u v)) t₂ t₃ +
          deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃ - η))) := by
      rw [show discreteDiff (fun k ↦ valleyY (z₂ k t₂ t₃)) = fun k ↦
          -(partialT2 (fun u v ↦ valleyY (z₁ 0 u v)) t₂ t₃ +
            deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃ - η) - (η / 2) * valleyX (z₁ k t₂ t₃) ^ 2 from
        funext fun k ↦ by rw [minimal_order_one_y_eq he hx₀ k t₂ t₃]; ring]
      simpa using tendsto_const_nhds.sub (((hx_tendsto t₂).pow 2).const_mul (η / 2))
    linarith [eq_zero_of_tendsto_discreteDiff_of_isBounded hlim
      (isBounded_valleyY_range (he.isBounded_t₁_z₂ t₂ t₃))]
  have hd_y₁ := diff_valleyY_t₂ (he.contDiff_z₁ 0) t₃
  set c := η - deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃
  have hlin : ∀ s : ℝ, valleyY (z₁ 0 s t₃) = valleyY (z₁ 0 0 t₃) + c * s := fun s ↦ by
    have hc : valleyY (z₁ 0 s t₃) - c * s = valleyY (z₁ 0 0 t₃) - c * 0 :=
      is_const_of_deriv_eq_zero (hd_y₁.sub (differentiable_id.const_mul c)) (fun r ↦ by
        have hs := ((hd_y₁ r).hasDerivAt.fun_sub ((hasDerivAt_id' r).const_mul c)).deriv
        have hds := hderiv r; rw [partialT2_def] at hds
        change deriv (fun u ↦ valleyY (z₁ 0 u t₃) - c * u) r = 0
        rw [hs]; linarith) s 0
    linarith
  have hc0 : c = 0 := by
    obtain ⟨M, hM⟩ := (isBounded_valleyY_range (he.isBounded_t₂_z₁ 0 t₃)).exists_norm_le
    by_contra hne
    obtain ⟨N, hN⟩ := exists_nat_gt ((M + |valleyY (z₁ 0 0 t₃)|) / |c|)
    have hle : |valleyY (z₁ 0 (N : ℝ) t₃)| ≤ M := by
      simpa [Real.norm_eq_abs] using hM (valleyY (z₁ 0 (N : ℝ) t₃)) ⟨(N : ℝ), rfl⟩
    have htri : |c| * (N : ℝ) ≤ M + |valleyY (z₁ 0 0 t₃)| := by
      calc |c| * (N : ℝ) = |valleyY (z₁ 0 (N : ℝ) t₃) - valleyY (z₁ 0 0 t₃)| := by
              rw [hlin (N : ℝ), add_sub_cancel_left, abs_mul, Nat.abs_cast]
        _ ≤ |valleyY (z₁ 0 (N : ℝ) t₃)| + |valleyY (z₁ 0 0 t₃)| := abs_sub _ _
        _ ≤ M + |valleyY (z₁ 0 0 t₃)| := add_le_add hle le_rfl
    linarith [(div_lt_iff₀' (abs_pos.mpr hne)).mp hN]
  have hdy₀ : deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃ = η := by dsimp only [c] at hc0; linarith
  exact ⟨hx_tendsto, hdy₀, by rw [gradY_minimalH]; linarith⟩

/-- Result 4.1(ii): at the edge of stability $\eta y_0 = 2$,
$x_1(t_1, t_2, t_3) = (-1)^{t_1} a_1(t_2, t_3)$, $\partial_{t_3} y_0 = 0$, and $(a_1, y_1)$ solves
the self-stabilization ODEs Eq. (4.4). -/
theorem minimal_eos {ζ η : ℝ} (hη : 0 < η) {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he : IsMultiscaleExpansion2 (minimalG ζ) minimalH η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hy₀_le : ∀ t₃, η * valleyY (z₀ 0 0 t₃) ≤ 2)
    {t₃ : ℝ} (heos : η * valleyY (z₀ 0 0 t₃) = 2) :
    let a₁ : ℝ → ℝ → ℝ := fun u v ↦ valleyX (z₁ 0 u v)
    let y₁p : ℝ → ℝ → ℝ := fun u v ↦ valleyY (z₁ 0 u v)
    (∀ (t₁ : ℕ) (t₂ : ℝ), valleyX (z₁ t₁ t₂ t₃) = (-1 : ℝ) ^ t₁ * a₁ t₂ t₃) ∧
      deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃ = 0 ∧
      (∀ t₂ : ℝ, HasDerivAt (fun s ↦ a₁ s t₃) (η * a₁ t₂ t₃ * y₁p t₂ t₃) t₂) ∧
      (∀ t₂ : ℝ, HasDerivAt (fun s ↦ y₁p s t₃) (η * (1 - a₁ t₂ t₃ ^ 2 / 2)) t₂) := by
  intro a₁ y₁p
  have hx₁_alt : ∀ (t₁ : ℕ) (t₂ : ℝ), valleyX (z₁ t₁ t₂ t₃) = (-1 : ℝ) ^ t₁ * a₁ t₂ t₃ := by
    intro t₁ t₂; have h := (minimal_order_half_x he hx₀ t₁ t₂ t₃).2; rw [heos] at h
    simpa [a₁] using h.trans (by norm_num)
  have hd_y₀ : Differentiable ℝ (fun s : ℝ ↦ valleyY (z₀ 0 0 s)) := by
    have h2 : Differentiable ℝ (fun s : ℝ ↦ valleySnd ℝ ℝ (z₀ 0 0 s)) :=
      ((valleySnd ℝ ℝ).contDiff.comp ((he.contDiff_z₀ 0).comp
        ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id))).differentiable (by norm_num)
    simpa only [valleySnd_apply] using h2
  have hmax : IsLocalMax (fun s : ℝ ↦ η * valleyY (z₀ 0 0 s)) t₃ :=
    Eventually.of_forall fun s ↦ by simpa [heos] using hy₀_le s
  have hdy₀_zero : deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃ = 0 :=
    (mul_eq_zero.mp
      (hmax.hasDerivAt_eq_zero ((hd_y₀ t₃).hasDerivAt.const_mul η))).resolve_left hη.ne'
  have hd_a₁ : Differentiable ℝ (fun s ↦ a₁ s t₃) := diff_valleyX_t₂ (he.contDiff_z₁ 0) t₃
  have hd_y₁p : Differentiable ℝ (fun s ↦ y₁p s t₃) := diff_valleyY_t₂ (he.contDiff_z₁ 0) t₃
  have ha₁_ode : ∀ t₂ : ℝ, HasDerivAt (fun s ↦ a₁ s t₃) (η * a₁ t₂ t₃ * y₁p t₂ t₃) t₂ := by
    intro t₂
    have hsec : ∀ k : ℕ, discreteDiff (fun m ↦ valleyX (z₂ m t₂ t₃)) k +
        2 * valleyX (z₂ k t₂ t₃) =
        -η * ((3 / 2 : ℝ) * ζ * a₁ t₂ t₃ ^ 2 - 1) +
          (deriv (fun s ↦ a₁ s t₃) t₂ - η * a₁ t₂ t₃ * y₁p t₂ t₃) * (-1 : ℝ) ^ k := fun k ↦ by
      have hd_dz₁ : Differentiable ℝ (fun p : ℝ × ℝ ↦ discreteDiff (fun m ↦ z₁ m p.1 p.2) k) := by
        simp_rw [discreteDiff_apply]
        exact ((he.contDiff_z₁ (k + 1)).sub (he.contDiff_z₁ k)).differentiable one_ne_zero
      have hone := congrArg (valleyFst ℝ ℝ) (minimal_order_one_simplified he hx₀ k t₂ t₃)
      simp only [map_add, map_smul, clm_partialT2 (valleyFst ℝ ℝ) (z₁ k)
          ((he.contDiff_z₁ k).differentiable one_ne_zero),
        clm_partialT2 (valleyFst ℝ ℝ) (fun u v ↦ discreteDiff (fun m ↦ z₁ m u v) k) hd_dz₁,
        clm_partialT3 (valleyFst ℝ ℝ) (z₀ k) ((he.contDiff_z₀ k).differentiable (by norm_num)),
        valleyFst_apply, valleyX_valleyPoint, smul_eq_mul] at hone
      have hp3_x0 : partialT3 (fun u v ↦ valleyX (z₀ k u v)) t₂ t₃ = 0 := by
        simp_rw [hx₀, partialT3_def, deriv_const]
      have hp2_x1 : partialT2 (fun u v ↦ valleyX (z₁ k u v)) t₂ t₃ =
          (-1 : ℝ) ^ k * deriv (fun s ↦ a₁ s t₃) t₂ := by
        rw [partialT2_def, show (fun s ↦ valleyX (z₁ k s t₃)) =
          fun s ↦ (-1 : ℝ) ^ k * a₁ s t₃ from funext fun s ↦ hx₁_alt k s]
        exact ((hd_a₁ t₂).hasDerivAt.const_mul ((-1 : ℝ) ^ k)).deriv
      have hp2_dx1 : partialT2 (fun u v ↦ valleyX (discreteDiff (fun m ↦ z₁ m u v) k)) t₂ t₃ =
          (-2 * (-1 : ℝ) ^ k) * deriv (fun s ↦ a₁ s t₃) t₂ := by
        rw [partialT2_def, show (fun s ↦ valleyX (discreteDiff (fun m ↦ z₁ m s t₃) k)) =
            fun s ↦ (-2 * (-1 : ℝ) ^ k) * a₁ s t₃ from funext fun s ↦ by
              simp only [discreteDiff_apply, valleyX_sub, hx₁_alt (k + 1) s, hx₁_alt k s,
                pow_succ]; ring]
        exact ((hd_a₁ t₂).hasDerivAt.const_mul (-2 * (-1 : ℝ) ^ k)).deriv
      have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hdx2 : valleyX (discreteDiff (fun m ↦ z₂ m t₂ t₃) k) =
          discreteDiff (fun m ↦ valleyX (z₂ m t₂ t₃)) k := by simp [discreteDiff_apply]
      rw [hp3_x0, add_zero, hp2_x1, hp2_dx1, hdx2, hx₁_alt k t₂] at hone
      have hηy : -η * (valleyY (z₀ 0 0 t₃) * valleyX (z₂ k t₂ t₃)) =
          -2 * valleyX (z₂ k t₂ t₃) := by rw [← mul_assoc, neg_mul, heos, neg_mul]
      rw [show ((-1 : ℝ) ^ k * a₁ t₂ t₃) ^ 2 = a₁ t₂ t₃ ^ 2 by rw [mul_pow, hsq, one_mul],
        mul_add, mul_add, hηy] at hone
      linarith
    have hbeta := beta_eq_zero_of_isBounded_secular hsec
      (isBounded_valleyX_range (he.isBounded_t₁_z₂ t₂ t₃))
    exact (hd_a₁ t₂).hasDerivAt.congr_deriv (by linarith)
  have hy₁_ode : ∀ t₂ : ℝ, HasDerivAt (fun s ↦ y₁p s t₃) (η * (1 - a₁ t₂ t₃ ^ 2 / 2)) t₂ := by
    intro t₂
    have hconst : ∀ k : ℕ, discreteDiff (fun m ↦ valleyY (z₂ m t₂ t₃)) k =
        -deriv (fun s ↦ y₁p s t₃) t₂ - η * (a₁ t₂ t₃ ^ 2 / 2 - 1) := fun k ↦ by
      have hsq : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [minimal_order_one_y_eq he hx₀ k t₂ t₃, hdy₀_zero, sub_zero,
        show valleyX (z₁ k t₂ t₃) ^ 2 = a₁ t₂ t₃ ^ 2 by
          rw [hx₁_alt k t₂, mul_pow, hsq, one_mul], partialT2_def]
    have hzero := eq_zero_of_discreteDiff_eq_const_of_isBounded hconst
      (isBounded_valleyY_range (he.isBounded_t₁_z₂ t₂ t₃))
    exact (hd_y₁p t₂).hasDerivAt.congr_deriv (by linarith)
  exact ⟨hx₁_alt, hdy₀_zero, ha₁_ode, hy₁_ode⟩

/-- Result 4.1 (`notes.tex:232-246`): complete characterization of the
minimal-example multiscale dynamics inside the stable valley $x_0 = 0$, $0 < \eta y_0 \le 2$. -/
theorem result_minimal {ζ η : ℝ} (hη : 0 < η) {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he : IsMultiscaleExpansion2 (minimalG ζ) minimalH η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hstable : ∀ t₁ t₂ t₃, 0 < valleyY (z₀ t₁ t₂ t₃) ∧ η * valleyY (z₀ t₁ t₂ t₃) ≤ 2) :
    (∀ t₁ t₂ t₃, valleyY (z₀ t₁ t₂ t₃) = valleyY (z₀ 0 0 t₃)) ∧
      (∀ t₂ t₃, partialT2 (fun u v ↦ valleyY (z₀ 0 u v)) t₂ t₃ = 0) ∧
      (∀ t₁ t₂ t₃, valleyY (z₁ t₁ t₂ t₃) = valleyY (z₁ 0 t₂ t₃)) ∧
      (∀ t₃, η * valleyY (z₀ 0 0 t₃) < 2 →
        (∀ t₂, Tendsto (fun t₁ ↦ valleyX (z₁ t₁ t₂ t₃)) atTop (𝓝 0)) ∧
          deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃ = η) ∧
      (∀ t₃, η * valleyY (z₀ 0 0 t₃) = 2 →
        let a₁ : ℝ → ℝ → ℝ := fun u v ↦ valleyX (z₁ 0 u v)
        let y₁p : ℝ → ℝ → ℝ := fun u v ↦ valleyY (z₁ 0 u v)
        (∀ (t₁ : ℕ) (t₂ : ℝ), valleyX (z₁ t₁ t₂ t₃) = (-1 : ℝ) ^ t₁ * a₁ t₂ t₃) ∧
          deriv (fun s ↦ valleyY (z₀ 0 0 s)) t₃ = 0 ∧
          (∀ t₂ : ℝ, HasDerivAt (fun s ↦ a₁ s t₃) (η * a₁ t₂ t₃ * y₁p t₂ t₃) t₂) ∧
          (∀ t₂ : ℝ, HasDerivAt (fun s ↦ y₁p s t₃) (η * (1 - a₁ t₂ t₃ ^ 2 / 2)) t₂)) := by
  refine ⟨minimal_valleyY_z₀_eq he hx₀, minimal_partialT2_valleyY_z₀_eq_zero he hx₀,
    minimal_valleyY_z₁_eq he hx₀, ?_, ?_⟩
  · intro t₃ hlt
    have hi := minimal_interior hη he hx₀ (fun s ↦ (hstable 0 0 s).1) hlt
    exact ⟨hi.1, hi.2.1⟩
  · intro t₃ heos; exact minimal_eos hη he hx₀ (fun s ↦ (hstable 0 0 s).2) heos

/-! ### 3. Remark 4.3 (`notes.tex:392-395`) and Concrete GD Contrast -/

/-- Remark 4.3: without assuming $\eta y_0 \le 2$, boundedness of
$z_1$ in $t_1$ forces the dichotomy $\eta y_0 \le 2$ or $x_1(t_1, t_2, t_3) = 0$ for all $t_1$;
in particular, when $\eta y_0 > 2$, $x_1$ vanishes identically in $t_1$. -/
theorem minimal_dichotomy_of_supercritical {ζ η : ℝ}
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he : IsMultiscaleExpansion2 (minimalG ζ) minimalH η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    {t₂ t₃ : ℝ} (hgt : 2 < η * valleyY (z₀ 0 0 t₃)) :
    ∀ t₁ : ℕ, valleyX (z₁ t₁ t₂ t₃) = 0 := by
  have hx₁0 : valleyX (z₁ 0 t₂ t₃) = 0 := by
    by_contra hne
    obtain ⟨M, hM⟩ := (isBounded_valleyX_range (he.isBounded_t₁_z₁ t₂ t₃)).exists_norm_le
    set r : ℝ := 1 - η * valleyY (z₀ 0 0 t₃)
    have hr_gt : 1 < |r| := by
      have hr_lt : r < -1 := by dsimp only [r]; linarith
      rw [abs_of_neg (by linarith)]; linarith
    have hlim : Tendsto (fun k : ℕ ↦ |r| ^ k * |valleyX (z₁ 0 t₂ t₃)|) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hr_gt).atTop_mul_const (abs_pos.mpr hne)
    obtain ⟨k, hk⟩ := (hlim.eventually_gt_atTop M).exists
    have hle : |valleyX (z₁ k t₂ t₃)| ≤ M := by
      simpa [Real.norm_eq_abs] using hM (valleyX (z₁ k t₂ t₃)) ⟨k, rfl⟩
    have hform : |valleyX (z₁ k t₂ t₃)| = |r| ^ k * |valleyX (z₁ 0 t₂ t₃)| := by
      rw [(minimal_order_half_x he hx₀ k t₂ t₃).2, abs_mul, abs_pow]
    linarith
  intro t₁; rw [(minimal_order_half_x he hx₀ t₁ t₂ t₃).2, hx₁0, mul_zero]

private theorem gradient_perturbedLoss_minimal {ζ : ℝ} (h : ValleySpace ℝ ℝ → ℝ)
    (hh : ContDiff ℝ 1 h) (ε : ℝ) (z : ValleySpace ℝ ℝ) :
    gradient (perturbedLoss (minimalG ζ) h ε) z = gradient (minimalG ζ) z + ε • gradient h z := by
  have heq : perturbedLoss (minimalG ζ) h ε = minimalG ζ + ε • h := by ext w; simp [smul_eq_mul]
  rw [heq, TauCeti.gradient_add ((contDiff_minimalG ζ 1).differentiable one_ne_zero z)
    ((hh.differentiable one_ne_zero z).const_smul ε), TauCeti.gradient_const_smul,
    RCLike.conj_to_real]

/-- Exact GD trajectory on `minimalNoTransversalH` ($h_0(x, y) = -y$) starting on the valley
$\{x = 0\}$: iterates never leave $\{x = 0\}$ and advance linearly in $y$ for all $k$. -/
theorem gdIterates_minimalNoTransversalH (ζ ε η yInit : ℝ) (k : ℕ) :
    gdIterates (perturbedLoss (minimalG ζ) minimalNoTransversalH ε) η (valleyPoint 0 yInit) k =
      valleyPoint 0 (yInit + (k : ℝ) * ε * η) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [gdIterates_succ, ih, gdStep_apply,
      gradient_perturbedLoss_minimal minimalNoTransversalH (contDiff_minimalNoTransversalH 1),
      gradient_minimalG_valleyPoint_zero, gradient_minimalNoTransversalH, zero_add,
      ← valleyPoint_smul, ← valleyPoint_smul, ← valleyPoint_sub]
    apply ValleySpace.ext <;> simp [Nat.cast_add, Nat.cast_one, smul_eq_mul]; ring

/-- On `minimalNoTransversalH` ($h_0(x, y) = -y$) starting from `(0, yInit)`, the slow-time
rescaled iterates converge to `(0, yInit + η * t₃)` as $\varepsilon \to 0^+$. -/
theorem tendsto_rescaledIterates_minimalNoTransversalH (ζ η yInit : ℝ)
    {t₃ : ℝ} (ht₃ : 0 ≤ t₃) :
    Tendsto
      (fun ε : ℝ ↦
        rescaledIterates (perturbedLoss (minimalG ζ) minimalNoTransversalH ε) η ε
          (valleyPoint 0 yInit) t₃)
      (𝓝[>] (0 : ℝ)) (𝓝 (valleyPoint 0 (yInit + η * t₃))) := by
  have hfloor : Tendsto (fun ε : ℝ ↦ (⌊t₃ / ε⌋₊ : ℝ) * ε) (𝓝[>] (0 : ℝ)) (𝓝 t₃) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (a := 0)))
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hmul_le : (⌊t₃ / ε⌋₊ : ℝ) * ε ≤ t₃ :=
      (le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg ht₃ hε.le))
    have hmul_lt : t₃ < ((⌊t₃ / ε⌋₊ : ℝ) + 1) * ε :=
      (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one (t₃ / ε))
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hmul_le)]
    dsimp only [id_eq]; linarith
  have hy_lim : Tendsto (fun ε : ℝ ↦ yInit + (⌊t₃ / ε⌋₊ : ℝ) * ε * η)
      (𝓝[>] (0 : ℝ)) (𝓝 (yInit + η * t₃)) := by
    simpa [mul_comm t₃ η] using tendsto_const_nhds.add (hfloor.mul_const η)
  have hcont : Continuous (fun y : ℝ ↦ valleyPoint (0 : ℝ) y) :=
    (valleyInr ℝ ℝ).continuous.congr fun y ↦ valleyInr_apply ℝ ℝ y
  refine (hcont.continuousAt.tendsto.comp hy_lim).congr' ?_
  filter_upwards with ε; rw [rescaledIterates_apply, gdIterates_minimalNoTransversalH]; rfl

/-- Without the $-x$ transversal term in $h$, iterates on `minimalNoTransversalH` exit
$\{z : \eta y \le 2\}$ once $t_3 > (2/\eta - y_{\mathrm{init}}) / \eta$. -/
theorem minimalNoTransversalH_exits_stable_region (ζ : ℝ) {η yInit t₃ : ℝ}
    (hη : 0 < η) (ht₃ : 0 ≤ t₃) (hexit : (2 / η - yInit) / η < t₃) :
    2 < η * valleyY (valleyPoint (0 : ℝ) (yInit + η * t₃)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        2 < η * valleyY (rescaledIterates (perturbedLoss (minimalG ζ) minimalNoTransversalH ε)
          η ε (valleyPoint 0 yInit) t₃) := by
  have hlim_gt : 2 < η * (yInit + η * t₃) := by
    have h1 : 2 / η - yInit < η * t₃ := (div_lt_iff₀' hη).mp hexit
    exact (div_lt_iff₀' hη).mp (by linarith)
  refine ⟨by simpa using hlim_gt, ?_⟩
  have htend := ((valleySnd ℝ ℝ).continuous.continuousAt.tendsto.comp
    (tendsto_rescaledIterates_minimalNoTransversalH ζ η yInit ht₃)).const_mul η
  simp only [Function.comp_def, valleySnd_apply, valleyY_valleyPoint] at htend
  exact htend.eventually (lt_mem_nhds hlim_gt)

/-- On `minimalH` ($h(x, y) = -x - y$), a single gradient descent step from
$(0, y_{\mathrm{init}})$ immediately produces transversal displacement $x(1) = \varepsilon \eta
\ne 0$, breaking metastability on $\{x = 0\}$. -/
theorem valleyX_gdIterates_minimalH_one (ζ ε η yInit : ℝ) :
    valleyX (gdIterates (perturbedLoss (minimalG ζ) minimalH ε) η (valleyPoint 0 yInit) 1) =
      ε * η := by
  rw [gdIterates_succ, gdIterates_zero, gdStep_apply,
    gradient_perturbedLoss_minimal minimalH (contDiff_minimalH 1),
    gradient_minimalG_valleyPoint_zero, gradient_minimalH, zero_add,
    ← valleyPoint_smul, ← valleyPoint_smul, ← valleyPoint_sub]
  simp [smul_eq_mul]; ring

/-- Non-vanishing transversal drift $x(1) \ne 0$ on `minimalH` for $\varepsilon \ne 0$,
$\eta \ne 0$. -/
theorem valleyX_gdIterates_minimalH_one_ne_zero (ζ : ℝ) {ε η : ℝ} (hε : ε ≠ 0) (hη : η ≠ 0)
    (yInit : ℝ) :
    valleyX (gdIterates (perturbedLoss (minimalG ζ) minimalH ε) η (valleyPoint 0 yInit) 1) ≠
      0 := by
  rw [valleyX_gdIterates_minimalH_one]; exact mul_ne_zero hε hη

/-! ### 4. Self-Stabilization Energy Conservation and Unconditional Periodicity -/

/-- General self-stabilization energy
$E_{\alpha,\beta,\gamma}(a, u) = \tfrac{u^2}{2} + \tfrac{\gamma}{2\alpha} a^2 -
\tfrac{\beta}{2\alpha} \log(a^2)$ for the system $a' = \alpha a u$, $u' = \beta - \gamma a^2$. -/
noncomputable def selfStabEnergy (α β γ a u : ℝ) : ℝ :=
  u ^ 2 / 2 + (γ / (2 * α)) * a ^ 2 - (β / (2 * α)) * Real.log (a ^ 2)

/-- Unapplied definitional unfolding of `selfStabEnergy`. -/
theorem selfStabEnergy_def (α β γ : ℝ) :
    selfStabEnergy α β γ =
      fun a u ↦ u ^ 2 / 2 + (γ / (2 * α)) * a ^ 2 - (β / (2 * α)) * Real.log (a ^ 2) := by rfl

/-- Pointwise evaluation formula for `selfStabEnergy`. -/
@[simp]
theorem selfStabEnergy_apply (α β γ a u : ℝ) :
    selfStabEnergy α β γ a u =
      u ^ 2 / 2 + (γ / (2 * α)) * a ^ 2 - (β / (2 * α)) * Real.log (a ^ 2) := by rfl

/-- Minimal-example self-stabilization energy
$E(a_1, y_1) = \tfrac{y_1^2}{2} + \tfrac{a_1^2}{4} - \tfrac{1}{2}\log(a_1^2)$
(`notes.tex:253, 409`). -/
noncomputable def minimalEnergy (a₁ y₁ : ℝ) : ℝ :=
  y₁ ^ 2 / 2 + a₁ ^ 2 / 4 - (1 / 2 : ℝ) * Real.log (a₁ ^ 2)

/-- Unapplied definitional unfolding of `minimalEnergy`. -/
theorem minimalEnergy_def :
    minimalEnergy = fun a₁ y₁ ↦ y₁ ^ 2 / 2 + a₁ ^ 2 / 4 - (1 / 2 : ℝ) * Real.log (a₁ ^ 2) := by
  rfl

/-- Pointwise evaluation formula for `minimalEnergy`. -/
@[simp]
theorem minimalEnergy_apply (a₁ y₁ : ℝ) :
    minimalEnergy a₁ y₁ = y₁ ^ 2 / 2 + a₁ ^ 2 / 4 - (1 / 2 : ℝ) * Real.log (a₁ ^ 2) := by rfl

/-- Compatibility between `minimalEnergy` and `selfStabEnergy` at $(\alpha, \beta, \gamma) =
(\eta, \eta, \eta / 2)$ for $\eta \ne 0$. -/
theorem minimalEnergy_eq_selfStabEnergy {η : ℝ} (hη : η ≠ 0) (a₁ y₁ : ℝ) :
    minimalEnergy a₁ y₁ = selfStabEnergy η η (η / 2) a₁ y₁ := by
  rw [minimalEnergy_apply, selfStabEnergy_apply]; field_simp; ring

/-- Global minimum energy $E_{\min} = \tfrac{1}{2}(1 - \log 2)$ of `minimalEnergy`
(`notes.tex:438`). -/
noncomputable def minimalEnergyMin : ℝ :=
  (1 - Real.log 2) / 2

/-- Definitional unfolding of `minimalEnergyMin`. -/
theorem minimalEnergyMin_def : minimalEnergyMin = (1 - Real.log 2) / 2 := by rfl

/-- Global minimum energy of `selfStabEnergy α β γ` for $\alpha, \beta, \gamma > 0$. -/
noncomputable def selfStabEnergyMin (α β γ : ℝ) : ℝ :=
  (β / (2 * α)) * (1 - Real.log (β / γ))

/-- Definitional unfolding of `selfStabEnergyMin`. -/
theorem selfStabEnergyMin_def (α β γ : ℝ) :
    selfStabEnergyMin α β γ = (β / (2 * α)) * (1 - Real.log (β / γ)) := by rfl

/-- Compatibility between `minimalEnergyMin` and `selfStabEnergyMin η η (η / 2)`. -/
theorem minimalEnergyMin_eq_selfStabEnergyMin {η : ℝ} (hη : η ≠ 0) :
    minimalEnergyMin = selfStabEnergyMin η η (η / 2) := by
  rw [minimalEnergyMin_def, selfStabEnergyMin_def]
  rw [show η / (η / 2) = 2 by field_simp]; field_simp

private theorem selfStabEnergy_sub_min {α β γ a u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (ha : a ≠ 0) :
    selfStabEnergy α β γ a u - selfStabEnergyMin α β γ =
      u ^ 2 / 2 + (β / (2 * α)) *
        ((γ / β) * a ^ 2 - 1 - Real.log ((γ / β) * a ^ 2)) := by
  rw [selfStabEnergy_apply, selfStabEnergyMin_def,
    Real.log_mul (div_pos hγ hβ).ne' (sq_pos_of_ne_zero ha).ne',
    Real.log_div hγ.ne' hβ.ne', Real.log_div hβ.ne' hγ.ne']
  field_simp [hα.ne', hβ.ne']; ring

/-- Global lower bound `selfStabEnergyMin α β γ ≤ selfStabEnergy α β γ a u` for `a ≠ 0`. -/
theorem selfStabEnergyMin_le_selfStabEnergy {α β γ a u : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (ha : a ≠ 0) :
    selfStabEnergyMin α β γ ≤ selfStabEnergy α β γ a u := by
  have hlog := Real.log_le_sub_one_of_pos (mul_pos (div_pos hγ hβ) (sq_pos_of_ne_zero ha))
  have hdiff := selfStabEnergy_sub_min (u := u) hα hβ hγ ha
  have : 0 ≤ (β / (2 * α)) * ((γ / β) * a ^ 2 - 1 - Real.log ((γ / β) * a ^ 2)) :=
    mul_nonneg (by positivity) (by linarith)
  linarith [sq_nonneg u]

/-- Characterization of the global energy minimizers of `selfStabEnergy`. -/
theorem selfStabEnergy_eq_min_iff {α β γ a u : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (ha : a ≠ 0) :
    selfStabEnergy α β γ a u = selfStabEnergyMin α β γ ↔ γ * a ^ 2 = β ∧ u = 0 := by
  have hw : 0 < (γ / β) * a ^ 2 := mul_pos (div_pos hγ hβ) (sq_pos_of_ne_zero ha)
  have hdiff := selfStabEnergy_sub_min (u := u) hα hβ hγ ha
  constructor
  · intro heq
    have hlog := Real.log_le_sub_one_of_pos hw
    have hp : 0 ≤ (β / (2 * α)) * ((γ / β) * a ^ 2 - 1 - Real.log ((γ / β) * a ^ 2)) :=
      mul_nonneg (by positivity) (by linarith)
    have hu : u = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg u])
    have hw_eq : (γ / β) * a ^ 2 = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos hw hne
      have : 0 < (β / (2 * α)) * ((γ / β) * a ^ 2 - 1 - Real.log ((γ / β) * a ^ 2)) :=
        mul_pos (by positivity) (by linarith)
      linarith [sq_nonneg u]
    have hmul : β * ((γ / β) * a ^ 2) = β * 1 := congrArg (β * ·) hw_eq
    have hcancel : β * ((γ / β) * a ^ 2) = γ * a ^ 2 := by field_simp [hβ.ne']
    exact ⟨by linarith, hu⟩
  · rintro ⟨hga, rfl⟩
    rw [← sub_eq_zero, hdiff, show (γ / β) * a ^ 2 = 1 by field_simp [hβ.ne']; exact hga,
      Real.log_one]; ring

/-- Global lower bound `minimalEnergyMin ≤ minimalEnergy a₁ y₁` for `a₁ ≠ 0`. -/
theorem minimalEnergyMin_le_minimalEnergy {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (y₁ : ℝ) :
    minimalEnergyMin ≤ minimalEnergy a₁ y₁ := by
  rw [minimalEnergyMin_eq_selfStabEnergyMin one_ne_zero,
    minimalEnergy_eq_selfStabEnergy one_ne_zero]
  exact selfStabEnergyMin_le_selfStabEnergy one_pos one_pos (by norm_num) ha₁

/-- Equality `minimalEnergy a₁ y₁ = minimalEnergyMin` holds iff `a₁ ^ 2 = 2 ∧ y₁ = 0`. -/
theorem minimalEnergy_eq_min_iff {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (y₁ : ℝ) :
    minimalEnergy a₁ y₁ = minimalEnergyMin ↔ a₁ ^ 2 = 2 ∧ y₁ = 0 := by
  rw [minimalEnergyMin_eq_selfStabEnergyMin one_ne_zero,
    minimalEnergy_eq_selfStabEnergy one_ne_zero,
    selfStabEnergy_eq_min_iff one_pos one_pos (by norm_num) ha₁]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

/-- Explicit integrating-factor formula, nonvanishing, and constant sign along global solutions of
`a'(t) = α a(t) u(t)`, `u'(t) = β - γ a(t)^2`. -/
theorem selfStabODE_ne_zero_and_sign {α β γ : ℝ} {a u : ℝ → ℝ}
    (ha₀ : a 0 ≠ 0) (ha : ∀ t : ℝ, HasDerivAt a (α * a t * u t) t)
    (hu : ∀ t : ℝ, HasDerivAt u (β - γ * a t ^ 2) t) :
    (∀ t : ℝ, a t = a 0 * Real.exp (α * ∫ s in (0 : ℝ)..t, u s)) ∧
      (∀ t : ℝ, a t ≠ 0) ∧
      (0 < a 0 → ∀ t : ℝ, 0 < a t) ∧
      (a 0 < 0 → ∀ t : ℝ, a t < 0) := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦ (hu t).continuousAt
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, u s
  have hG : ∀ t : ℝ, HasDerivAt G (u t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hu_cont.intervalIntegrable 0 t)
      (hu_cont.stronglyMeasurableAtFilter _ (𝓝 t)) hu_cont.continuousAt
  let F : ℝ → ℝ := fun t ↦ a t * Real.exp (-α * G t)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := fun t ↦
    ((ha t).fun_mul (((hG t).const_mul (-α)).exp)).congr_deriv (by ring)
  have hF_const : ∀ t : ℝ, F t = a 0 := fun t ↦ by
    simpa [F, G] using is_const_of_deriv_eq_zero (fun s ↦ (hF_deriv s).differentiableAt)
      (fun s ↦ (hF_deriv s).deriv) t 0
  have hform : ∀ t : ℝ, a t = a 0 * Real.exp (α * G t) := fun t ↦ by
    calc a t = (a t * Real.exp (-α * G t)) * Real.exp (α * G t) := by
          rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
      _ = a 0 * Real.exp (α * G t) := by change F t * _ = _; rw [hF_const t]
  exact ⟨hform, fun t ↦ by rw [hform t]; exact mul_ne_zero ha₀ (Real.exp_pos _).ne',
    fun hp t ↦ by rw [hform t]; exact mul_pos hp (Real.exp_pos _),
    fun hn t ↦ by rw [hform t]; exact mul_neg_of_neg_of_pos hn (Real.exp_pos _)⟩

/-- Energy conservation along global solutions of `a'(t) = α a(t) u(t)`,
`u'(t) = β - γ a(t)^2` for `α ≠ 0` and `a 0 ≠ 0`. -/
theorem selfStabODE_energy_conserved {α β γ : ℝ} (hα : α ≠ 0) {a u : ℝ → ℝ}
    (ha₀ : a 0 ≠ 0) (ha : ∀ t : ℝ, HasDerivAt a (α * a t * u t) t)
    (hu : ∀ t : ℝ, HasDerivAt u (β - γ * a t ^ 2) t) (t : ℝ) :
    selfStabEnergy α β γ (a t) (u t) = selfStabEnergy α β γ (a 0) (u 0) := by
  have ha_ne := (selfStabODE_ne_zero_and_sign ha₀ ha hu).2.1
  let E : ℝ → ℝ := fun s ↦ selfStabEnergy α β γ (a s) (u s)
  have hE_deriv : ∀ s : ℝ, HasDerivAt E 0 s := fun s ↦ by
    have h1 : HasDerivAt (fun r ↦ u r ^ 2 / 2) (u s * (β - γ * a s ^ 2)) s :=
      (((hu s).fun_pow 2).div_const 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun r ↦ (γ / (2 * α)) * a r ^ 2) (γ * a s ^ 2 * u s) s :=
      (((ha s).fun_pow 2).const_mul (γ / (2 * α))).congr_deriv (by field_simp [hα]; ring)
    have hlog : HasDerivAt (fun r ↦ Real.log (a r ^ 2)) (2 * α * u s) s :=
      (((ha s).fun_pow 2).log (pow_ne_zero 2 (ha_ne s))).congr_deriv
        (by field_simp [ha_ne s]; ring)
    have h3 : HasDerivAt (fun r ↦ (β / (2 * α)) * Real.log (a r ^ 2)) (β * u s) s :=
      (hlog.const_mul (β / (2 * α))).congr_deriv (by field_simp [hα])
    exact ((h1.fun_add h2).fun_sub h3).congr_deriv (by ring)
  exact is_const_of_deriv_eq_zero (fun s ↦ (hE_deriv s).differentiableAt)
    (fun s ↦ (hE_deriv s).deriv) t 0

/-- Uniform positive lower/upper bounds on `|a t|` and uniform boundedness of `|u t|` along any
global solution of the self-stabilization ODE with `α > 0, β > 0, γ > 0, a 0 ≠ 0`. -/
theorem selfStabODE_bounded {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {a u : ℝ → ℝ} (ha₀ : a 0 ≠ 0) (ha : ∀ t : ℝ, HasDerivAt a (α * a t * u t) t)
    (hu : ∀ t : ℝ, HasDerivAt u (β - γ * a t ^ 2) t) :
    ∃ δ > 0, ∃ R > 0, ∃ M ≥ 0, ∀ t : ℝ, δ ≤ |a t| ∧ |a t| ≤ R ∧ |u t| ≤ M := by
  have ha_ne := (selfStabODE_ne_zero_and_sign ha₀ ha hu).2.1
  have hcons := selfStabODE_energy_conserved hα.ne' ha₀ ha hu
  set E₀ := selfStabEnergy α β γ (a 0) (u 0)
  set Emin := selfStabEnergyMin α β γ
  have hE_ge : Emin ≤ E₀ := selfStabEnergyMin_le_selfStabEnergy hα hβ hγ ha₀
  set C : ℝ := (2 * α / β) * (E₀ - Emin)
  let δ := Real.sqrt ((β / γ) * Real.exp (-1 - C))
  let R := Real.sqrt ((β / γ) * (2 * (C + Real.log 2)))
  let M := Real.sqrt (2 * (E₀ - Emin))
  have hC : 0 ≤ C := mul_nonneg (by positivity) (sub_nonneg.mpr hE_ge)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨δ, Real.sqrt_pos.mpr (mul_pos (div_pos hβ hγ) (Real.exp_pos _)),
    R, Real.sqrt_pos.mpr (mul_pos (div_pos hβ hγ) (by linarith)), M, Real.sqrt_nonneg _,
    fun t ↦ ?_⟩
  have hw : 0 < (γ / β) * a t ^ 2 := mul_pos (div_pos hγ hβ) (sq_pos_of_ne_zero (ha_ne t))
  have hdiff := selfStabEnergy_sub_min (u := u t) hα hβ hγ (ha_ne t)
  rw [hcons t] at hdiff
  have hw_log : 0 ≤ (γ / β) * a t ^ 2 - 1 - Real.log ((γ / β) * a t ^ 2) :=
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos hw)
  have hu2_le : u t ^ 2 ≤ 2 * (E₀ - Emin) := by
    have : 0 ≤ (β / (2 * α)) * ((γ / β) * a t ^ 2 - 1 - Real.log ((γ / β) * a t ^ 2)) :=
      mul_nonneg (by positivity) hw_log
    linarith
  have hw_le_C : (γ / β) * a t ^ 2 - 1 - Real.log ((γ / β) * a t ^ 2) ≤ C := by
    have h1 := mul_le_mul_of_nonneg_left (show (β / (2 * α)) * ((γ / β) * a t ^ 2 - 1 -
        Real.log ((γ / β) * a t ^ 2)) ≤ E₀ - Emin by linarith [sq_nonneg (u t)])
      (by positivity : 0 ≤ 2 * α / β)
    have hl : (2 * α / β) * ((β / (2 * α)) *
        ((γ / β) * a t ^ 2 - 1 - Real.log ((γ / β) * a t ^ 2))) =
        (γ / β) * a t ^ 2 - 1 - Real.log ((γ / β) * a t ^ 2) := by field_simp [hα.ne', hβ.ne']
    rwa [hl] at h1
  have hcancel : (β / γ) * ((γ / β) * a t ^ 2) = a t ^ 2 := by field_simp [hβ.ne', hγ.ne']
  have hlow_w : (β / γ) * Real.exp (-1 - C) ≤ a t ^ 2 := by
    have hexp := Real.exp_le_exp.mpr (show -1 - C ≤ Real.log ((γ / β) * a t ^ 2) by linarith)
    rw [Real.exp_log hw] at hexp
    simpa only [hcancel] using mul_le_mul_of_nonneg_left hexp (div_pos hβ hγ).le
  have hupp_w : a t ^ 2 ≤ (β / γ) * (2 * (C + Real.log 2)) := by
    have hw2 : 0 < ((γ / β) * a t ^ 2) / 2 := half_pos hw
    have hhalf := Real.log_le_sub_one_of_pos hw2
    have hlog_eq : Real.log ((γ / β) * a t ^ 2) =
        Real.log (((γ / β) * a t ^ 2) / 2) + Real.log 2 := by
      rw [← Real.log_mul hw2.ne' (by norm_num)]; ring_nf
    simpa only [hcancel] using mul_le_mul_of_nonneg_left
      (show (γ / β) * a t ^ 2 ≤ 2 * (C + Real.log 2) by linarith) (div_pos hβ hγ).le
  rw [← Real.sqrt_sq_eq_abs (a t), ← Real.sqrt_sq_eq_abs (u t)]; dsimp only [δ, R, M]
  exact ⟨Real.sqrt_le_sqrt hlow_w, Real.sqrt_le_sqrt hupp_w, Real.sqrt_le_sqrt hu2_le⟩

private theorem eq_zero_of_hasDerivAt_tendsto_of_tendsto {F φ : ℝ → ℝ} {M L : ℝ}
    (hF_deriv : ∀ t : ℝ, HasDerivAt F (φ t) t)
    (hF_lim : Tendsto F atTop (𝓝 M)) (hφ_lim : Tendsto φ atTop (𝓝 L)) : L = 0 := by
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (hF_deriv t).continuousAt
  have hdiff_zero : Tendsto (fun t : ℝ ↦ F (t + 1) - F t) atTop (𝓝 0) := by
    simpa using (hF_lim.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub hF_lim
  have hdiff_L : Tendsto (fun t : ℝ ↦ F (t + 1) - F t) atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop] at hφ_lim ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hφ_lim ε hε
    refine ⟨N, fun t ht ↦ ?_⟩
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F φ (by linarith : t < t + 1)
      hF_cont.continuousOn (fun x _ ↦ hF_deriv x)
    rw [show F (t + 1) - F t = φ ξ from by rw [hslope]; ring]
    exact hN ξ (ht.trans hξ.1.le)
  exact tendsto_nhds_unique hdiff_L hdiff_zero

private theorem selfStabODE_exists_zero_ge {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {a u : ℝ → ℝ} (ha₀ : a 0 ≠ 0) (ha : ∀ t : ℝ, HasDerivAt a (α * a t * u t) t)
    (hu : ∀ t : ℝ, HasDerivAt u (β - γ * a t ^ 2) t)
    (hgt : selfStabEnergyMin α β γ < selfStabEnergy α β γ (a 0) (u 0))
    (T₀ : ℝ) : ∃ t ≥ T₀, u t = 0 := by
  obtain ⟨δ, hδ, R, hR, _, _, hbdd⟩ := selfStabODE_bounded hα hβ hγ ha₀ ha hu
  have ha_ne := (selfStabODE_ne_zero_and_sign ha₀ ha hu).2.1
  have hcons := selfStabODE_energy_conserved hα.ne' ha₀ ha hu
  set E₀ := selfStabEnergy α β γ (a 0) (u 0)
  let q : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.log (a t ^ 2)
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (α * u t) t := fun t ↦
    ((((ha t).fun_pow 2).log (pow_ne_zero 2 (ha_ne t))).const_mul (1 / 2 : ℝ)).congr_deriv
      (by field_simp [ha_ne t]; ring)
  have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun t ↦ (hq_deriv t).continuousAt
  have hq_exp : ∀ t : ℝ, Real.exp (2 * q t) = a t ^ 2 := fun t ↦ by
    rw [show 2 * q t = Real.log (a t ^ 2) from by dsimp only [q]; ring,
      Real.exp_log (sq_pos_of_ne_zero (ha_ne t))]
  have hq_eq : ∀ t : ℝ, q t = Real.log |a t| := fun t ↦ by
    dsimp only [q]; rw [Real.log_pow, Real.log_abs]; norm_num; ring
  let V : ℝ → ℝ := fun x ↦ (γ / (2 * α)) * Real.exp (2 * x) - (β / α) * x
  have hV_cont : Continuous V :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub
      (continuous_const.mul continuous_id)
  have hV_eq : ∀ t : ℝ, u t ^ 2 / 2 + V (q t) = E₀ := fun t ↦ by
    have ht := hcons t; rw [selfStabEnergy_apply] at ht
    dsimp only [V]; rw [hq_exp t, show (β / α) * q t = (β / (2 * α)) * Real.log (a t ^ 2) from by
      dsimp only [q]; ring]; linarith
  by_contra hno; push Not at hno
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦ (hu t).continuousAt
  have hsign : (∀ t ≥ T₀, 0 < u t) ∨ (∀ t ≥ T₀, u t < 0) := by
    rcases lt_or_gt_of_ne (hno T₀ le_rfl) with hlt0 | hgt0
    · refine Or.inr fun t ht ↦ lt_of_not_ge fun hge ↦ ?_
      obtain ⟨s, hs_mem, hs⟩ := intermediate_value_Icc ht hu_cont.continuousOn ⟨hlt0.le, hge⟩
      exact hno s hs_mem.1 hs
    · refine Or.inl fun t ht ↦ lt_of_not_ge fun hle ↦ ?_
      obtain ⟨s, hs_mem, hs⟩ := intermediate_value_Icc' ht hu_cont.continuousOn ⟨hle, hgt0.le⟩
      exact hno s hs_mem.1 hs
  have hq_lim : ∃ L : ℝ, Tendsto q atTop (𝓝 L) := by
    rcases hsign with hpos | hneg
    · have hmono : MonotoneOn q (Set.Ici T₀) := monotoneOn_of_deriv_nonneg (convex_Ici T₀)
        hq_cont.continuousOn (fun x _ ↦ (hq_deriv x).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by rw [(hq_deriv x).deriv]; exact (mul_pos hα (hpos x (interior_subset hx))).le
      exact ⟨_, TauCeti.tendsto_atTop_ciSup_of_monotoneOn_Ici hmono ⟨Real.log R, by
        rintro _ ⟨t, _, rfl⟩; rw [hq_eq t]
        exact Real.log_le_log (abs_pos.mpr (ha_ne t)) (hbdd t).2.1⟩⟩
    · have hanti : AntitoneOn q (Set.Ici T₀) := antitoneOn_of_deriv_nonpos (convex_Ici T₀)
        hq_cont.continuousOn (fun x _ ↦ (hq_deriv x).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [(hq_deriv x).deriv]
          exact (mul_neg_of_pos_of_neg hα (hneg x (interior_subset hx))).le
      exact ⟨_, TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici hanti ⟨Real.log δ, by
        rintro _ ⟨t, _, rfl⟩; rw [hq_eq t]; exact Real.log_le_log hδ (hbdd t).1⟩⟩
  obtain ⟨L, hq_L⟩ := hq_lim
  have hu2_lim : Tendsto (fun t : ℝ ↦ u t ^ 2) atTop (𝓝 (2 * (E₀ - V L))) := by
    rw [show (fun t : ℝ ↦ u t ^ 2) = fun t ↦ 2 * (E₀ - V (q t)) from
      funext fun t ↦ by linarith [hV_eq t]]
    exact (tendsto_const_nhds.sub (hV_cont.continuousAt.tendsto.comp hq_L)).const_mul 2
  have hc_nonneg : 0 ≤ 2 * (E₀ - V L) :=
    ge_of_tendsto hu2_lim (Eventually.of_forall fun t ↦ sq_nonneg (u t))
  have hu_lim : Tendsto u atTop (𝓝 0) ∧ 2 * (E₀ - V L) = 0 := by
    have finish : ∀ U : ℝ, Tendsto u atTop (𝓝 U) → U ^ 2 = 2 * (E₀ - V L) →
        Tendsto u atTop (𝓝 0) ∧ 2 * (E₀ - V L) = 0 := fun U hU hU_eq ↦ by
      have hU0 : U = 0 := (mul_eq_zero.mp (eq_zero_of_hasDerivAt_tendsto_of_tendsto hq_deriv hq_L
        (hU.const_mul α))).resolve_left hα.ne'
      rw [hU0] at hU hU_eq; exact ⟨hU, by linarith⟩
    rcases hsign with hpos | hneg
    · exact finish (Real.sqrt (2 * (E₀ - V L)))
        ((Real.continuous_sqrt.continuousAt.tendsto.comp hu2_lim).congr' (by
          filter_upwards [eventually_ge_atTop T₀] with t ht
          exact Real.sqrt_sq (hpos t ht).le))
        (Real.sq_sqrt hc_nonneg)
    · exact finish (-Real.sqrt (2 * (E₀ - V L)))
        ((Real.continuous_sqrt.continuousAt.tendsto.comp hu2_lim).neg.congr' (by
          filter_upwards [eventually_ge_atTop T₀] with t ht
          change -Real.sqrt (u t ^ 2) = u t
          rw [Real.sqrt_sq_eq_abs, abs_of_neg (hneg t ht), neg_neg]))
        (by rw [neg_sq, Real.sq_sqrt hc_nonneg])
  have hbg : β - γ * Real.exp (2 * L) = 0 :=
    eq_zero_of_hasDerivAt_tendsto_of_tendsto
      (fun t ↦ by dsimp only [Function.comp_def]; rw [hq_exp t]; exact hu t) hu_lim.1
      (tendsto_const_nhds.sub
        ((Real.continuous_exp.continuousAt.tendsto.comp (hq_L.const_mul 2)).const_mul γ))
  have hexp_L : Real.exp (2 * L) = β / γ := (eq_div_iff hγ.ne').mpr (by linarith)
  have hL_eq : L = (1 / 2 : ℝ) * Real.log (β / γ) := by
    rw [← hexp_L, Real.log_exp]; ring
  have hVL : V L = selfStabEnergyMin α β γ := by
    dsimp only [V]; rw [hexp_L, hL_eq, selfStabEnergyMin_def]; field_simp [hα.ne', hγ.ne']
  linarith [hu_lim.2]

/-- Unconditional periodicity of every global solution `(a, u)` of the general self-stabilization
ODE `a'(t) = α a(t) u(t)`, `u'(t) = β - γ a(t)^2` with `α > 0, β > 0, γ > 0` and `a 0 ≠ 0`. -/
theorem selfStabODE_periodic {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    {a u : ℝ → ℝ} (ha₀ : a 0 ≠ 0) (ha : ∀ t : ℝ, HasDerivAt a (α * a t * u t) t)
    (hu : ∀ t : ℝ, HasDerivAt u (β - γ * a t ^ 2) t) :
    ∃ T > 0, Function.Periodic a T ∧ Function.Periodic u T := by
  obtain ⟨_, _, R, hR, M, hM, hbdd⟩ := selfStabODE_bounded hα hβ hγ ha₀ ha hu
  set S : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-M) M
  let v : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun _ p ↦ (α * p.1 * p.2, β - γ * p.1 ^ 2)
  set Knn : NNReal := ⟨max (α * (R + M)) (2 * γ * R),
    le_max_of_le_left (mul_nonneg hα.le (add_nonneg hR.le hM))⟩
  have hv_lip : ∀ t : ℝ, LipschitzOnWith Knn (v t) S := fun _ p hp q hq ↦ by
    have hp1 : |p.1| ≤ R := abs_le.mpr hp.1; have hq1 : |q.1| ≤ R := abs_le.mpr hq.1
    have hq2 : |q.2| ≤ M := abs_le.mpr hq.2
    have hdp1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_left _ _
    have hdp2 : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq]; exact le_max_right _ _
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Knn.coe_nonneg]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Prod.dist_eq, max_le_iff]
    constructor
    · change |(α * p.1 * p.2) - (α * q.1 * q.2)| ≤ (Knn : ℝ) * dist p q
      rw [show α * p.1 * p.2 - α * q.1 * q.2 = α * (p.1 * (p.2 - q.2) + (p.1 - q.1) * q.2) by
        ring, abs_mul, abs_of_pos hα]
      calc α * |p.1 * (p.2 - q.2) + (p.1 - q.1) * q.2|
          ≤ α * (|p.1| * |p.2 - q.2| + |p.1 - q.1| * |q.2|) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by simp [abs_mul])) hα.le
        _ ≤ α * (R * dist p q + dist p q * M) :=
            mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hp1 hdp2 (abs_nonneg _) hR.le)
              (mul_le_mul hdp1 hq2 (abs_nonneg _) dist_nonneg)) hα.le
        _ ≤ (Knn : ℝ) * dist p q := by
            rw [show α * (R * dist p q + dist p q * M) = (α * (R + M)) * dist p q by ring]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
    · change |(β - γ * p.1 ^ 2) - (β - γ * q.1 ^ 2)| ≤ (Knn : ℝ) * dist p q
      rw [show (β - γ * p.1 ^ 2) - (β - γ * q.1 ^ 2) = -γ * (p.1 + q.1) * (p.1 - q.1) by ring,
        abs_mul, abs_mul, abs_neg, abs_of_pos hγ]
      calc γ * |p.1 + q.1| * |p.1 - q.1|
          ≤ γ * (|p.1| + |q.1|) * dist p q :=
            mul_le_mul (mul_le_mul_of_nonneg_left (abs_add_le _ _) hγ.le)
              hdp1 (abs_nonneg _) (mul_nonneg hγ.le (add_nonneg (abs_nonneg _) (abs_nonneg _)))
        _ ≤ (Knn : ℝ) * dist p q := by
            have h2γR : γ * (|p.1| + |q.1|) ≤ 2 * γ * R := by nlinarith
            exact (mul_le_mul_of_nonneg_right h2γR dist_nonneg).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  have hmemS : ∀ t : ℝ, (a t, u t) ∈ S := fun t ↦ ⟨abs_le.mp (hbdd t).2.1, abs_le.mp (hbdd t).2.2⟩
  have hsol : ∀ t : ℝ, HasDerivAt (fun s ↦ (a s, u s)) (v t (a t, u t)) t ∧ (a t, u t) ∈ S :=
    fun t ↦ ⟨(ha t).prodMk (hu t), hmemS t⟩
  rcases eq_or_lt_of_le (selfStabEnergyMin_le_selfStabEnergy hα hβ hγ ha₀) with heq | hgt
  · obtain ⟨hga, hu0⟩ := (selfStabEnergy_eq_min_iff hα hβ hγ ha₀).mp heq.symm
    change u 0 = 0 at hu0
    have hconst : (fun t : ℝ ↦ (a t, u t)) = fun _ : ℝ ↦ (a 0, (0 : ℝ)) := by
      refine ODE_solution_unique_univ hv_lip hsol (fun t ↦
        ⟨((hasDerivAt_const t (a 0)).congr_deriv (by ring)).prodMk
          ((hasDerivAt_const t (0 : ℝ)).congr_deriv (by linarith)), ?_⟩)
        (Prod.ext rfl hu0) (t₀ := 0)
      have h0 := hmemS 0; rw [hu0] at h0; exact h0
    exact ⟨1, one_pos,
      fun t ↦ (congrArg Prod.fst (congrFun hconst (t + 1))).trans
        (congrArg Prod.fst (congrFun hconst t)).symm,
      fun t ↦ (congrArg Prod.snd (congrFun hconst (t + 1))).trans
        (congrArg Prod.snd (congrFun hconst t)).symm⟩
  · obtain ⟨t₀, _, ht₀⟩ := selfStabODE_exists_zero_ge hα hβ hγ ha₀ ha hu hgt 0
    obtain ⟨t₁, ht₁_ge, ht₁⟩ := selfStabODE_exists_zero_ge hα hβ hγ ha₀ ha hu hgt (t₀ + 1)
    have hrefl : ∀ τ : ℝ, u τ = 0 →
        ∀ s : ℝ, a (2 * τ - s) = a s ∧ u (2 * τ - s) = -u s := fun τ hτ ↦ by
      have hf_eq : (fun s : ℝ ↦ (a (2 * τ - s), -u (2 * τ - s))) = fun s ↦ (a s, u s) := by
        refine ODE_solution_unique_univ hv_lip ?_ hsol (by simp [hτ, two_mul]) (t₀ := τ)
        intro s
        have hlin : HasDerivAt (fun r : ℝ ↦ 2 * τ - r) (-1) s :=
          ((hasDerivAt_id' s).const_sub (2 * τ)).congr_deriv (by ring)
        exact ⟨(((ha (2 * τ - s)).comp s hlin).congr_deriv (by ring)).prodMk
          ((((hu (2 * τ - s)).comp s hlin).fun_neg).congr_deriv (by ring)),
          ⟨(hmemS (2 * τ - s)).1, abs_le.mp
            (show |-u (2 * τ - s)| ≤ M by simpa [abs_neg] using (hbdd (2 * τ - s)).2.2)⟩⟩
      intro s; have hs := congrFun hf_eq s
      exact ⟨congrArg Prod.fst hs, by have hs2 := congrArg Prod.snd hs; linarith⟩
    refine ⟨2 * (t₁ - t₀), by linarith, fun s ↦ ?_, fun s ↦ ?_⟩
    · rw [show s + 2 * (t₁ - t₀) = 2 * t₁ - (2 * t₀ - s) by ring,
        (hrefl t₁ ht₁ (2 * t₀ - s)).1, (hrefl t₀ ht₀ s).1]
    · rw [show s + 2 * (t₁ - t₀) = 2 * t₁ - (2 * t₀ - s) by ring,
        (hrefl t₁ ht₁ (2 * t₀ - s)).2, (hrefl t₀ ht₀ s).2, neg_neg]

/-- Energy conservation along any global solution of the minimal-example self-stabilization ODEs
Eq. (4.4) (`notes.tex:251-255, 409`). -/
theorem minimalSelfStab_energy_conserved {η : ℝ} (hη : η ≠ 0) {a₁ y₁ : ℝ → ℝ}
    (ha₀ : a₁ 0 ≠ 0) (ha : ∀ t₂ : ℝ, HasDerivAt a₁ (η * a₁ t₂ * y₁ t₂) t₂)
    (hy : ∀ t₂ : ℝ, HasDerivAt y₁ (η * (1 - a₁ t₂ ^ 2 / 2)) t₂) (t₂ : ℝ) :
    minimalEnergy (a₁ t₂) (y₁ t₂) = minimalEnergy (a₁ 0) (y₁ 0) := by
  rw [minimalEnergy_eq_selfStabEnergy hη, minimalEnergy_eq_selfStabEnergy hη]
  exact selfStabODE_energy_conserved hη ha₀ ha (fun t ↦ (hy t).congr_deriv (by ring)) t₂

/-- Unconditional periodicity of every global solution of the minimal-example self-stabilization
ODEs Eq. (4.4) with `0 < η` and `a₁ 0 ≠ 0`. -/
theorem minimalSelfStab_periodic {η : ℝ} (hη : 0 < η) {a₁ y₁ : ℝ → ℝ}
    (ha₀ : a₁ 0 ≠ 0) (ha : ∀ t₂ : ℝ, HasDerivAt a₁ (η * a₁ t₂ * y₁ t₂) t₂)
    (hy : ∀ t₂ : ℝ, HasDerivAt y₁ (η * (1 - a₁ t₂ ^ 2 / 2)) t₂) :
    ∃ T > 0, Function.Periodic a₁ T ∧ Function.Periodic y₁ T :=
  selfStabODE_periodic hη hη (half_pos hη) ha₀ ha (fun t ↦ (hy t).congr_deriv (by ring))

/-- Combined energy conservation and unconditional periodicity directly for `Result 4.1(ii)` at
any fixed slow time $t_3$ at the edge of stability with $a_1(0, t_3) \ne 0$. -/
theorem result_minimal_eos_energy_and_periodic {ζ η : ℝ} (hη : 0 < η)
    {z₀ z₁ z₂ : ℕ → ℝ → ℝ → ValleySpace ℝ ℝ}
    (he : IsMultiscaleExpansion2 (minimalG ζ) minimalH η z₀ z₁ z₂)
    (hx₀ : ∀ t₁ t₂ t₃, valleyX (z₀ t₁ t₂ t₃) = 0)
    (hy₀_le : ∀ t₃, η * valleyY (z₀ 0 0 t₃) ≤ 2)
    {t₃ : ℝ} (heos : η * valleyY (z₀ 0 0 t₃) = 2) (ha₀ : valleyX (z₁ 0 0 t₃) ≠ 0) :
    (∀ t₂ : ℝ, minimalEnergy (valleyX (z₁ 0 t₂ t₃)) (valleyY (z₁ 0 t₂ t₃)) =
        minimalEnergy (valleyX (z₁ 0 0 t₃)) (valleyY (z₁ 0 0 t₃))) ∧
      (∃ T > 0, Function.Periodic (fun t₂ ↦ valleyX (z₁ 0 t₂ t₃)) T ∧
        Function.Periodic (fun t₂ ↦ valleyY (z₁ 0 t₂ t₃)) T) := by
  obtain ⟨_, _, ha_ode, hy_ode⟩ := minimal_eos hη he hx₀ hy₀_le heos
  exact ⟨minimalSelfStab_energy_conserved hη.ne' ha₀ ha_ode hy_ode,
    minimalSelfStab_periodic hη ha₀ ha_ode hy_ode⟩

/-! ### 5. Non-Vacuous Edge-of-Stability `IsMultiscaleExpansion2` Witness -/

/-- Concrete edge-of-stability leading term $z_0 = (0, 2/\eta)$ for `minimalG ζ` and
`minimalH`. -/
noncomputable def minimalEoSWitnessZ₀ (η : ℝ) (_t₁ : ℕ) (_t₂ _t₃ : ℝ) : ValleySpace ℝ ℝ :=
  valleyPoint 0 (2 / η)

/-- Pointwise evaluation formula for `minimalEoSWitnessZ₀`. -/
@[simp]
theorem minimalEoSWitnessZ₀_apply (η : ℝ) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    minimalEoSWitnessZ₀ η t₁ t₂ t₃ = valleyPoint 0 (2 / η) := by rfl

/-- Concrete edge-of-stability order-$\varepsilon^{1/2}$ equilibrium oscillation
$z_1 = ((-1)^{t_1} \sqrt{2}, 0)$. -/
noncomputable def minimalEoSWitnessZ₁ (t₁ : ℕ) (_t₂ _t₃ : ℝ) : ValleySpace ℝ ℝ :=
  valleyPoint ((-1 : ℝ) ^ t₁ * Real.sqrt 2) 0

/-- Pointwise evaluation formula for `minimalEoSWitnessZ₁`. -/
@[simp]
theorem minimalEoSWitnessZ₁_apply (t₁ : ℕ) (t₂ t₃ : ℝ) :
    minimalEoSWitnessZ₁ t₁ t₂ t₃ = valleyPoint ((-1 : ℝ) ^ t₁ * Real.sqrt 2) 0 := by rfl

/-- Concrete edge-of-stability order-$\varepsilon$ correction
$z_2 = (-\tfrac{\eta}{2}(3\zeta - 1), 0)$. -/
noncomputable def minimalEoSWitnessZ₂ (ζ η : ℝ) (_t₁ : ℕ) (_t₂ _t₃ : ℝ) : ValleySpace ℝ ℝ :=
  valleyPoint (-(η / 2) * (3 * ζ - 1)) 0

/-- Pointwise evaluation formula for `minimalEoSWitnessZ₂`. -/
@[simp]
theorem minimalEoSWitnessZ₂_apply (ζ η : ℝ) (t₁ : ℕ) (t₂ t₃ : ℝ) :
    minimalEoSWitnessZ₂ ζ η t₁ t₂ t₃ = valleyPoint (-(η / 2) * (3 * ζ - 1)) 0 := by rfl

/-- Joint non-vacuity witness: for any `ζ : ℝ` and `η > 0`, the explicit triple
`(minimalEoSWitnessZ₀ η, minimalEoSWitnessZ₁, minimalEoSWitnessZ₂ ζ η)` is a genuine
`IsMultiscaleExpansion2 (minimalG ζ) minimalH η` satisfying every hypothesis of `result_minimal`
and `result_minimal_eos_energy_and_periodic` at the edge of stability with minimal energy
`minimalEnergyMin`. -/
theorem isMultiscaleExpansion2_minimalEoSWitness (ζ : ℝ) {η : ℝ} (hη : 0 < η) :
    IsMultiscaleExpansion2 (minimalG ζ) minimalH η
      (minimalEoSWitnessZ₀ η) minimalEoSWitnessZ₁ (minimalEoSWitnessZ₂ ζ η) ∧
      (∀ t₁ t₂ t₃, valleyX (minimalEoSWitnessZ₀ η t₁ t₂ t₃) = 0) ∧
      (∀ t₁ t₂ t₃, 0 < valleyY (minimalEoSWitnessZ₀ η t₁ t₂ t₃) ∧
        η * valleyY (minimalEoSWitnessZ₀ η t₁ t₂ t₃) ≤ 2) ∧
      (∀ t₃, η * valleyY (minimalEoSWitnessZ₀ η 0 0 t₃) = 2) ∧
      (∀ t₃, valleyX (minimalEoSWitnessZ₁ 0 0 t₃) ≠ 0) := by
  have hmult : IsMultiscaleExpansion2 (minimalG ζ) minimalH η
      (minimalEoSWitnessZ₀ η) minimalEoSWitnessZ₁ (minimalEoSWitnessZ₂ ζ η) := by
    refine ⟨fun _ ↦ contDiff_const, fun _ ↦ contDiff_const, fun _ ↦ continuous_const,
      ?_, ?_, ?_, ?_⟩
    · intro t₁ t₂ t₃
      set s_amp : ℝ := (-1 : ℝ) ^ t₁ * Real.sqrt 2
      set c₂ : ℝ := -(η / 2) * (3 * ζ - 1)
      let approx := multiscaleApprox2 (minimalEoSWitnessZ₀ η) minimalEoSWitnessZ₁
        (minimalEoSWitnessZ₂ ζ η)
      have hs_sq : s_amp ^ 2 = 2 := by
        dsimp only [s_amp]; rw [mul_pow, ← pow_mul, mul_comm t₁ 2, pow_mul]; norm_num
      have hres : ∀ ε : ℝ, 0 < ε →
          (approx ε (t₁ + 1) (t₂ + Real.sqrt ε) (t₃ + ε) - approx ε t₁ t₂ t₃) -
          (-η • gradient (perturbedLoss (minimalG ζ) minimalH ε) (approx ε t₁ t₂ t₃)) =
          ε • (Real.sqrt ε • valleyPoint (3 * η * ζ * s_amp * c₂) (η * s_amp * c₂) +
            ε • valleyPoint ((3 / 2 : ℝ) * η * ζ * c₂ ^ 2) ((1 / 2 : ℝ) * η * c₂ ^ 2)) := by
        intro ε hε
        set z := approx ε t₁ t₂ t₃
        have hz_eq : z = valleyPoint (Real.sqrt ε * s_amp + ε * c₂) (2 / η) := by
          dsimp only [z, approx]; rw [multiscaleApprox2_apply]
          apply ValleySpace.ext <;> simp [s_amp, c₂, smul_eq_mul]
        have hz1_eq : approx ε (t₁ + 1) (t₂ + Real.sqrt ε) (t₃ + ε) =
            valleyPoint (-Real.sqrt ε * s_amp + ε * c₂) (2 / η) := by
          dsimp only [approx]; rw [multiscaleApprox2_apply]
          apply ValleySpace.ext <;> simp [s_amp, c₂, pow_succ, smul_eq_mul]
        rw [show gradient (perturbedLoss (minimalG ζ) minimalH ε) z =
            gradient (minimalG ζ) z + ε • gradient minimalH z from
            gradient_perturbedLoss_minimal minimalH (contDiff_minimalH 1) ε z,
          hz1_eq, hz_eq, gradient_minimalG_valleyPoint, gradient_minimalH]
        have hexp : (Real.sqrt ε * s_amp + ε * c₂) ^ 2 =
            ε * 2 + 2 * Real.sqrt ε * ε * s_amp * c₂ + ε ^ 2 * c₂ ^ 2 := by
          rw [add_sq, mul_pow, Real.sq_sqrt hε.le, hs_sq]; ring
        apply ValleySpace.ext <;> simp only [valleyX_sub, valleyY_sub, valleyX_smul, valleyY_smul,
          valleyX_add, valleyY_add, valleyX_valleyPoint, valleyY_valleyPoint, smul_eq_mul]
        · rw [hexp]; dsimp only [c₂]; field_simp [hη.ne']; ring
        · rw [hexp]; ring
      set v₁ : ValleySpace ℝ ℝ := valleyPoint (3 * η * ζ * s_amp * c₂) (η * s_amp * c₂)
      set v₂ : ValleySpace ℝ ℝ :=
        valleyPoint ((3 / 2 : ℝ) * η * ζ * c₂ ^ 2) ((1 / 2 : ℝ) * η * c₂ ^ 2)
      have hv_lim : Tendsto (fun ε : ℝ ↦ Real.sqrt ε • v₁ + ε • v₂) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hsq0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
          simpa [Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt
            (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using (hsq0.smul_const v₁).add
          ((tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0) (a := 0))).smul_const v₂)
      have hv_o : (fun ε : ℝ ↦ Real.sqrt ε • v₁ + ε • v₂) =o[𝓝[>] (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := by
        rw [isLittleO_iff]; intro c hc
        filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp hv_lim).eventually
          (gt_mem_nhds hc)] with ε hε
        simpa using hε.le
      refine ((Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ))).smul_isLittleO
        hv_o).congr' ?_ (by filter_upwards with ε; simp)
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hres ε hε).symm
    · intro _ _; rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨Real.sqrt 2, ?_⟩; rintro _ ⟨t₁, rfl⟩
      simp [abs_of_nonneg (Real.sqrt_nonneg 2)]
    · intro _ _; exact Bornology.isBounded_singleton.subset (by rintro _ ⟨_, rfl⟩; rfl)
    · intro _ _; exact Bornology.isBounded_singleton.subset (by rintro _ ⟨_, rfl⟩; rfl)
  refine ⟨hmult, ?_, ?_, ?_, ?_⟩
  · intro _ _ _; simp
  · intro _ _ _; simp only [minimalEoSWitnessZ₀_apply, valleyY_valleyPoint]
    exact ⟨div_pos two_pos hη, by field_simp [hη.ne']; linarith⟩
  · intro _; simp only [minimalEoSWitnessZ₀_apply, valleyY_valleyPoint]; field_simp [hη.ne']
  · intro _; simp only [minimalEoSWitnessZ₁_apply, pow_zero, one_mul, valleyX_valleyPoint]
    exact (Real.sqrt_pos.mpr two_pos).ne'

end Papers.arxiv_2609_01034
