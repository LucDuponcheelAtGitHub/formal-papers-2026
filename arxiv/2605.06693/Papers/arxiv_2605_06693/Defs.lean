module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irshadullah Khan, Bilal Khan, "A
   Quadratic-Form Representation of the Scalar Casimir Trace from Codimension-Three Riesz
   Reduction", arXiv:2605.06693 (v1), https://arxiv.org/abs/2605.06693. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Core Definitions for Codimension-Three Riesz Reduction and Scalar Casimir Trace

Foundational definitions and spectral-multiplier API for the formalization of
arXiv:2605.06693v1 (*A Quadratic-Form Representation of the Scalar Casimir Trace from
Codimension-Three Riesz Reduction*):
- Spectral multiplier functions `shiftedInvRpow`, `heatKernelFn`, and `rpowInvFn` on
  $[0, \infty)$ representing $(\lambda + |q|^2)^{-s}$, $e^{-t\lambda}$, and $\lambda^{-p}$ in
  terms of the resolvent variable $x = \lambda^{-1}$.
- Bounded functional-calculus operators `shiftedResolventPower`, `heatSemigroup`,
  `invPower`, `transverseReductionOp` ($T_{m,s}(L_B)$), and `braneRestrictedMediator` ($V_{B,s}$)
  on a complex Hilbert space $H$.
- Dimensional normalization constants `dimensionalConstant` ($C_{m,s}$), critical Riesz exponent
  `criticalRieszExponent` ($s_*(m) = 1 + m/2$), and brane coupling `couplingConstant`
  ($g = \kappa / (6\pi^2)$).
- Heat-kernel finite-part prescriptions (`FinitePartPrescription`, `minimalFinitePart`,
  `finitePart`), rectangular plate-compatible cells (`rectCell`, `aspectCell`, `unitCubeCell`,
  `scaledCubeCell`), mixed Neumann–Dirichlet spectral and heat-trace quantities
  (`firstTransverseDirichletScale`, `firstLateralNeumannScale`, `IsPlateScaleSaturated`,
  `neumannHeatSum`, `dirichletHeatSum`, `mixedCellHeatTrace`, `mixedCellSurfaceCoeff`,
  `lateralHeatCoeff`), and deterministic flat Green-energy functionals (`flatGreenEnergy`,
  `aspectGreenEnergy`, `cubeBoxIntegral`, `gaussianIntervalOverlap`, `refCellGreenEnergy`,
  `aspectRefEnergy`, `cubeRefEnergy`).

## Main declarations

- `Papers.arxiv_2605_06693.shiftedInvRpow`, `heatKernelFn`, `rpowInvFn`
- `Papers.arxiv_2605_06693.shiftedResolventPower`, `heatSemigroup`, `invPower`
- `Papers.arxiv_2605_06693.transverseReductionOp`, `braneRestrictedMediator`
- `Papers.arxiv_2605_06693.dimensionalConstant`, `criticalRieszExponent`, `couplingConstant`
- `Papers.arxiv_2605_06693.FinitePartPrescription`, `minimalFinitePart`, `finitePart`
- `Papers.arxiv_2605_06693.rectCell`, `aspectCell`, `unitCubeCell`, `scaledCubeCell`
- `Papers.arxiv_2605_06693.firstTransverseDirichletScale`, `firstLateralNeumannScale`,
  `IsPlateScaleSaturated`, `neumannHeatSum`, `dirichletHeatSum`, `mixedCellHeatTrace`,
  `mixedCellSurfaceCoeff`, `lateralHeatCoeff`
- `Papers.arxiv_2605_06693.flatGreenEnergy`, `aspectGreenEnergy`, `cubeBoxIntegral`,
  `gaussianIntervalOverlap`, `refCellGreenEnergy`, `aspectRefEnergy`, `cubeRefEnergy`

## Source correspondence

Corresponds to `brane_reisz_v18__1_.tex` (`arXiv:2605.06693v1`):
- Section 2: ambient mediator and brane restriction
  (brane restriction operator integral and quadratic form).
- Section 3: `dimensionalConstant` (`C_{3,s}`),
  `couplingConstant` (`g = \kappa / (6\pi^2)`).
- Section 4: `mollifierRescale`,
  `mollifiedBraneQuadraticForm`, `transverseReductionOp` ($T_{m,s}(L_B)$),
  `criticalRieszExponent` ($s_*(m) = 1 + m/2$).
- Section 6: `FinitePartPrescription`, `minimalFinitePart`,
  `finitePart` (minimal and $\mathcal{R}$-renormalized heat-kernel finite parts).
- Section 8: `rectCell`, `aspectCell`,
  `unitCubeCell`, `scaledCubeCell`, `firstTransverseDirichletScale`, `firstLateralNeumannScale`,
  `IsPlateScaleSaturated`, `neumannHeatSum`, `dirichletHeatSum`, `mixedCellHeatTrace`,
  `mixedCellSurfaceCoeff`, `lateralHeatCoeff`, `flatGreenEnergy`, `aspectGreenEnergy`,
  `cubeBoxIntegral`, `gaussianIntervalOverlap`, `refCellGreenEnergy`, `aspectRefEnergy`,
  `cubeRefEnergy`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ComplexInnerProductSpace ENNReal FourierTransform NNReal

namespace Papers.arxiv_2605_06693

/-! ### 1. Spectral Multiplier Functions and Functional-Calculus Operators -/

/-- Spectral multiplier function $x \mapsto x^s (1 + |q|^2 x)^{-s}$ on $[0, \infty)$ representing
$(\lambda + |q|^2)^{-s}$ in the resolvent coordinate $x = \lambda^{-1}$. -/
noncomputable def shiftedInvRpow (qNormSq s x : ℝ) : ℝ :=
  x ^ s * (1 + qNormSq * x) ^ (-s)

theorem shiftedInvRpow_def (qNormSq s x : ℝ) :
    shiftedInvRpow qNormSq s x = x ^ s * (1 + qNormSq * x) ^ (-s) := by
  unfold shiftedInvRpow; rfl

@[simp]
theorem shiftedInvRpow_zero_left (s x : ℝ) :
    shiftedInvRpow 0 s x = x ^ s := by
  simp [shiftedInvRpow]

@[simp]
theorem shiftedInvRpow_zero_right (qNormSq s : ℝ) (hs : s ≠ 0) :
    shiftedInvRpow qNormSq s 0 = 0 := by
  simp [shiftedInvRpow, Real.zero_rpow hs]

theorem shiftedInvRpow_inv_eq {lam qNormSq s : ℝ} (hlam : 0 < lam) (hq : 0 ≤ qNormSq) :
    shiftedInvRpow qNormSq s lam⁻¹ = (lam + qNormSq) ^ (-s) := by
  rw [shiftedInvRpow_def]
  have h1 : 1 + qNormSq * lam⁻¹ = (lam + qNormSq) * lam⁻¹ := by
    field_simp
  have hpos : 0 < lam + qNormSq := by linarith
  have hinv_s : lam⁻¹ ^ (-s) = lam ^ s := by
    rw [Real.inv_rpow hlam.le, Real.rpow_neg hlam.le, inv_inv]
  rw [h1, Real.mul_rpow hpos.le (inv_nonneg.mpr hlam.le), Real.inv_rpow hlam.le, hinv_s]
  have hne : lam ^ s ≠ 0 := (Real.rpow_pos_of_pos hlam s).ne'
  field_simp

theorem shiftedInvRpow_nonneg {qNormSq s x : ℝ} (hq : 0 ≤ qNormSq) (hx : 0 ≤ x) :
    0 ≤ shiftedInvRpow qNormSq s x :=
  mul_nonneg (Real.rpow_nonneg hx s) (Real.rpow_nonneg (by positivity) (-s))

theorem shiftedInvRpow_le_rpow {qNormSq s x : ℝ} (hq : 0 ≤ qNormSq) (hs : 0 ≤ s) (hx : 0 ≤ x) :
    shiftedInvRpow qNormSq s x ≤ x ^ s := by
  rw [shiftedInvRpow_def]
  have hge : 1 ≤ 1 + qNormSq * x := by nlinarith
  have hle : (1 + qNormSq * x) ^ (-s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hge (by linarith)
  exact mul_le_of_le_one_right (Real.rpow_nonneg hx s) hle

theorem shiftedInvRpow_le_gap {ellB qNormSq s x : ℝ}
    (hellB : 0 < ellB) (hq : 0 ≤ qNormSq) (hs : 0 < s) (hx0 : 0 ≤ x) (hx : x ≤ ellB⁻¹) :
    shiftedInvRpow qNormSq s x ≤ (ellB + qNormSq) ^ (-s) := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · rw [shiftedInvRpow_zero_right qNormSq s hs.ne']
    exact Real.rpow_nonneg (by linarith) (-s)
  · have hinv_ge : ellB ≤ x⁻¹ := (le_inv_comm₀ hellB hxpos).mpr hx
    have h1 : x = (x⁻¹)⁻¹ := (inv_inv x).symm
    rw [h1, shiftedInvRpow_inv_eq (inv_pos.mpr hxpos) hq]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

theorem continuousOn_shiftedInvRpow {qNormSq s : ℝ} (hq : 0 ≤ qNormSq) (hs : 0 ≤ s) :
    ContinuousOn (shiftedInvRpow qNormSq s) (Ici 0) := by
  unfold shiftedInvRpow
  refine (continuous_id.rpow_const fun _ ↦ Or.inr hs).continuousOn.mul ?_
  refine ContinuousOn.rpow_const ?_ fun x hx ↦ Or.inl ?_
  · fun_prop
  · have hx0 : 0 ≤ x := hx
    have hmul : 0 ≤ qNormSq * x := mul_nonneg hq hx0
    linarith

/-- Spectral heat-kernel function $x \mapsto e^{-t/x}$ (extended by $0$ at $x = 0$) representing
$e^{-t\lambda}$ in the resolvent coordinate $x = \lambda^{-1}$. -/
noncomputable def heatKernelFn (t x : ℝ) : ℝ :=
  if x = 0 then 0 else Real.exp (-t / x)

theorem heatKernelFn_def (t x : ℝ) :
    heatKernelFn t x = if x = 0 then 0 else Real.exp (-t / x) := by
  unfold heatKernelFn; rfl

@[simp]
theorem heatKernelFn_zero (t : ℝ) : heatKernelFn t 0 = 0 := by
  simp [heatKernelFn]

theorem heatKernelFn_of_ne_zero (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    heatKernelFn t x = Real.exp (-t / x) := by
  simp [heatKernelFn, hx]

theorem heatKernelFn_inv_eq (t : ℝ) {lam : ℝ} (hlam : lam ≠ 0) :
    heatKernelFn t lam⁻¹ = Real.exp (-t * lam) := by
  rw [heatKernelFn_of_ne_zero t (inv_ne_zero hlam), div_inv_eq_mul]

theorem heatKernelFn_nonneg (t x : ℝ) : 0 ≤ heatKernelFn t x := by
  rw [heatKernelFn_def]
  split_ifs
  · exact le_rfl
  · exact Real.exp_nonneg _

theorem heatKernelFn_le_exp_gap {ellB t x : ℝ}
    (hellB : 0 < ellB) (ht : 0 ≤ t) (hx0 : 0 ≤ x) (hx : x ≤ ellB⁻¹) :
    heatKernelFn t x ≤ Real.exp (-t * ellB) := by
  rcases eq_or_lt_of_le hx0 with rfl | hxpos
  · rw [heatKernelFn_zero]
    exact Real.exp_nonneg _
  · rw [heatKernelFn_of_ne_zero t hxpos.ne']
    have hinv_ge : ellB ≤ x⁻¹ := (le_inv_comm₀ hellB hxpos).mpr hx
    refine Real.exp_le_exp.mpr ?_
    rw [div_eq_mul_inv]
    nlinarith

theorem continuousOn_heatKernelFn {t : ℝ} (ht : 0 < t) :
    ContinuousOn (heatKernelFn t) (Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · have hlim_inv : Tendsto (fun y : ℝ ↦ y⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_inv_nhdsGT_zero
    have hlim_mul : Tendsto (fun y : ℝ ↦ -t * y⁻¹) (𝓝[>] (0 : ℝ)) atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ht) hlim_inv
    have hlim_exp : Tendsto (fun y : ℝ ↦ Real.exp (-t * y⁻¹)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hlim_mul
    have hlim_Ioi : ContinuousWithinAt (heatKernelFn t) (Ioi (0 : ℝ)) 0 := by
      rw [ContinuousWithinAt, heatKernelFn_zero]
      refine hlim_exp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      rw [heatKernelFn_of_ne_zero t hy.ne', div_eq_mul_inv]
    exact continuousWithinAt_Ioi_iff_Ici.mp hlim_Ioi
  · have hcont : ContinuousAt (fun y : ℝ ↦ Real.exp (-t / y)) x := by
      refine Real.continuous_exp.continuousAt.comp ?_
      exact continuousAt_const.div continuousAt_id hxpos.ne'
    have heq : (fun y : ℝ ↦ Real.exp (-t / y)) =ᶠ[𝓝 x] heatKernelFn t := by
      filter_upwards [Ioi_mem_nhds hxpos] with y (hy : 0 < y)
      exact (heatKernelFn_of_ne_zero t hy.ne').symm
    exact (hcont.congr_of_eventuallyEq heq.symm).continuousWithinAt

/-- Spectral power function $x \mapsto x^p$ representing $\lambda^{-p}$ in the resolvent
coordinate $x = \lambda^{-1}$. -/
noncomputable def rpowInvFn (p x : ℝ) : ℝ :=
  x ^ p

theorem rpowInvFn_def (p x : ℝ) : rpowInvFn p x = x ^ p := by
  unfold rpowInvFn; rfl

@[simp]
theorem rpowInvFn_zero (p : ℝ) (hp : p ≠ 0) : rpowInvFn p 0 = 0 := by
  simp [rpowInvFn, Real.zero_rpow hp]

theorem rpowInvFn_inv_eq (p : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    rpowInvFn p lam⁻¹ = lam ^ (-p) := by
  rw [rpowInvFn_def, Real.inv_rpow hlam, Real.rpow_neg hlam]

theorem continuousOn_rpowInvFn {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (rpowInvFn p) (Ici 0) :=
  (continuous_id.rpow_const fun _ ↦ Or.inr hp).continuousOn

section Operators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Shifted resolvent power $(L_B + |q|^2)^{-s}$ defined via continuous functional calculus on
the resolvent $R = L_B^{-1}$. -/
noncomputable def shiftedResolventPower (R : H →L[ℂ] H) (qNormSq s : ℝ) : H →L[ℂ] H :=
  cfc (p := IsSelfAdjoint) (shiftedInvRpow qNormSq s) R

theorem shiftedResolventPower_def (R : H →L[ℂ] H) (qNormSq s : ℝ) :
    shiftedResolventPower R qNormSq s = cfc (p := IsSelfAdjoint) (shiftedInvRpow qNormSq s) R := by
  unfold shiftedResolventPower; rfl

/-- Heat semigroup $e^{-t L_B}$ defined via continuous functional calculus on $R = L_B^{-1}$. -/
noncomputable def heatSemigroup (R : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  cfc (p := IsSelfAdjoint) (heatKernelFn t) R

theorem heatSemigroup_def (R : H →L[ℂ] H) (t : ℝ) :
    heatSemigroup R t = cfc (p := IsSelfAdjoint) (heatKernelFn t) R := by
  unfold heatSemigroup; rfl

/-- Negative fractional power $L_B^{-p}$ defined via continuous functional calculus on
$R = L_B^{-1}$. -/
noncomputable def invPower (R : H →L[ℂ] H) (p : ℝ) : H →L[ℂ] H :=
  cfc (p := IsSelfAdjoint) (rpowInvFn p) R

theorem invPower_def (R : H →L[ℂ] H) (p : ℝ) :
    invPower R p = cfc (p := IsSelfAdjoint) (rpowInvFn p) R := by
  unfold invPower; rfl

/-- Transverse momentum reduction operator
$T_{m,s}(L_B) = \int_{\mathbb{R}^m} \frac{d^m q}{(2\pi)^m} (L_B + |q|^2)^{-s}$. -/
noncomputable def transverseReductionOp (m : ℕ) (s : ℝ) (R : H →L[ℂ] H) : H →L[ℂ] H :=
  ∫ q : EuclideanSpace ℝ (Fin m),
    ((2 * Real.pi) ^ m)⁻¹ • shiftedResolventPower R (‖q‖ ^ 2) s

theorem transverseReductionOp_def (m : ℕ) (s : ℝ) (R : H →L[ℂ] H) :
    transverseReductionOp m s R =
      ∫ q : EuclideanSpace ℝ (Fin m),
        ((2 * Real.pi) ^ m)⁻¹ • shiftedResolventPower R (‖q‖ ^ 2) s := by
  unfold transverseReductionOp; rfl

/-- Brane-restricted codimension-three Riesz mediator
$V_{B,s} = \kappa_s T_{3,s}(L_B)$. -/
noncomputable def braneRestrictedMediator (κ_s s : ℝ) (R : H →L[ℂ] H) : H →L[ℂ] H :=
  κ_s • transverseReductionOp 3 s R

theorem braneRestrictedMediator_def (κ_s s : ℝ) (R : H →L[ℂ] H) :
    braneRestrictedMediator κ_s s R = κ_s • transverseReductionOp 3 s R := by
  unfold braneRestrictedMediator; rfl

/-- Isotropically rescaled transverse mollifier
$\eta_\varepsilon(y) = \varepsilon^{-m} \eta(y / \varepsilon)$. -/
noncomputable def mollifierRescale (m : ℕ) (η : EuclideanSpace ℝ (Fin m) → ℝ)
    (ε : ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ε ^ (-(m : ℝ)) * η (ε⁻¹ • y)

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem mollifierRescale_def (m : ℕ) (η : EuclideanSpace ℝ (Fin m) → ℝ)
    (ε : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    mollifierRescale m η ε y = ε ^ (-(m : ℝ)) * η (ε⁻¹ • y) := by
  unfold mollifierRescale; rfl

/-- Mollified transverse restriction quadratic form
$\langle R_\varepsilon J, L_M^{-s} R_\varepsilon K \rangle_{H_M}$ evaluated via transverse
Plancherel representation in angular-frequency coordinates ($w = (2\pi)^{-1} q$, so Mathlib's
unitary Fourier transform $\mathcal{F}f(w) = \int e^{-2\pi i \langle y, w \rangle} f(y)\,dy$
evaluated at $(2\pi)^{-1} q$ equals $\int e^{-i \langle y, q \rangle} f(y)\,dy$, matching
$(2\pi)^{-m}\,dq$ and $|q|^2$). -/
noncomputable def mollifiedBraneQuadraticForm (m : ℕ) (s : ℝ) (R : H →L[ℂ] H)
    (η : EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ) (J K : H) : ℂ :=
  ∫ q : EuclideanSpace ℝ (Fin m),
    (((2 * Real.pi) ^ m)⁻¹ *
      ‖𝓕 (fun y ↦ (mollifierRescale m η ε y : ℂ)) ((2 * Real.pi)⁻¹ • q)‖ ^ 2 : ℝ) •
      ⟪J, shiftedResolventPower R (‖q‖ ^ 2) s K⟫

theorem mollifiedBraneQuadraticForm_def (m : ℕ) (s : ℝ) (R : H →L[ℂ] H)
    (η : EuclideanSpace ℝ (Fin m) → ℝ) (ε : ℝ) (J K : H) :
    mollifiedBraneQuadraticForm m s R η ε J K =
      ∫ q : EuclideanSpace ℝ (Fin m),
        (((2 * Real.pi) ^ m)⁻¹ *
          ‖𝓕 (fun y ↦ (mollifierRescale m η ε y : ℂ)) ((2 * Real.pi)⁻¹ • q)‖ ^ 2 : ℝ) •
          ⟪J, shiftedResolventPower R (‖q‖ ^ 2) s K⟫ := by
  unfold mollifiedBraneQuadraticForm; rfl

end Operators

/-! ### 2. Dimensional Constants, Critical Exponents, and Coupling Normalization -/

/-- Dimensional reduction prefactor
$C_{m,s} = (4\pi)^{-m/2} \Gamma(s - m/2) / \Gamma(s)$. -/
noncomputable def dimensionalConstant (m : ℕ) (s : ℝ) : ℝ :=
  (4 * Real.pi) ^ (-(m : ℝ) / 2) * (Real.Gamma (s - (m : ℝ) / 2) / Real.Gamma s)

theorem dimensionalConstant_def (m : ℕ) (s : ℝ) :
    dimensionalConstant m s =
      (4 * Real.pi) ^ (-(m : ℝ) / 2) * (Real.Gamma (s - (m : ℝ) / 2) / Real.Gamma s) := by
  unfold dimensionalConstant; rfl

/-- Critical Riesz exponent $s_*(m) = 1 + m/2$ producing the brane Green power $L_B^{-1}$. -/
noncomputable def criticalRieszExponent (m : ℕ) : ℝ :=
  1 + (m : ℝ) / 2

theorem criticalRieszExponent_def (m : ℕ) :
    criticalRieszExponent m = 1 + (m : ℝ) / 2 := by
  unfold criticalRieszExponent; rfl

@[simp]
theorem criticalRieszExponent_three : criticalRieszExponent 3 = 5 / 2 := by
  rw [criticalRieszExponent_def]
  norm_num

/-- Induced brane coupling constant $g = \kappa / (6\pi^2)$ at $s = 5/2$ in codimension three. -/
noncomputable def couplingConstant (κ : ℝ) : ℝ :=
  κ / (6 * Real.pi ^ 2)

theorem couplingConstant_def (κ : ℝ) :
    couplingConstant κ = κ / (6 * Real.pi ^ 2) := by
  unfold couplingConstant; rfl

/-- Evaluation $\Gamma(5/2) = \frac{3}{4}\sqrt{\pi}$. -/
theorem gamma_five_half : Real.Gamma (5 / 2 : ℝ) = 3 * Real.sqrt Real.pi / 4 := by
  have h1 : (5 / 2 : ℝ) = (2 : ℕ) + (1 / 2 : ℝ) := by norm_num
  rw [h1, Real.Gamma_nat_add_half]
  norm_num [Nat.doubleFactorial]

/-- In codimension $m = 3$ and exponent $s = 5/2$, $C_{3, 5/2} = \frac{1}{6\pi^2}$. -/
theorem dimensionalConstant_three_five_half :
    dimensionalConstant 3 (5 / 2 : ℝ) = 1 / (6 * Real.pi ^ 2) := by
  rw [dimensionalConstant_def]
  have hsub : (5 / 2 : ℝ) - (3 : ℕ) / 2 = 1 := by norm_num
  rw [hsub, Real.Gamma_one, gamma_five_half]
  have hpow : (4 * Real.pi) ^ (-(3 : ℕ) / 2 : ℝ) = ((4 * Real.pi) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg (by positivity)]
    congr 1
    norm_num
  have h32 : (4 * Real.pi) ^ (3 / 2 : ℝ) = 8 * Real.pi * Real.sqrt Real.pi := by
    have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hsplit, Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  rw [hpow, h32]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le]
  ring

/-- In codimension $m = 1$ and exponent $s = 3$, $C_{1, 3} = \frac{3}{16}$. -/
theorem dimensionalConstant_one_three :
    dimensionalConstant 1 3 = 3 / 16 := by
  rw [dimensionalConstant_def]
  have hsub : (3 : ℝ) - (1 : ℕ) / 2 = 5 / 2 := by norm_num
  have h3 : Real.Gamma 3 = 2 := by
    have : (3 : ℝ) = (2 : ℕ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hsub, gamma_five_half, h3]
  have hpow : (4 * Real.pi) ^ (-(1 : ℕ) / 2 : ℝ) = (2 * Real.sqrt Real.pi)⁻¹ := by
    have hneg : (-(1 : ℕ) / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [hneg, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hpow]
  have hsq : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp
  norm_num

/-! ### 3. Heat-Kernel Finite-Part Prescriptions -/

/-- A heat-kernel finite-part prescription $\mathcal{R}$ specified by a finite set of positive
divergent powers $\beta \in \mathcal{D}$, counterterm coefficients $a_\beta$, a logarithmic
counterterm coefficient $a_{\log}$ at reference scale $\mu > 0$, and a finite local counterterm
$C_{\mathcal{R}}^{\mathrm{loc}}$. -/
structure FinitePartPrescription where
  /-- Finite set $\mathcal{D} \subset (0, \infty)$ of divergent power exponents. -/
  exponents : Finset ℝ
  /-- Strict positivity of every divergent exponent $\beta \in \mathcal{D}$. -/
  exponents_pos : ∀ β ∈ exponents, 0 < β
  /-- Power-law counterterm coefficients $a_\beta$. -/
  coeff : ℝ → ℝ
  /-- Logarithmic counterterm coefficient $a_{\log}$. -/
  logCoeff : ℝ
  /-- Positive reference scale $\mu > 0$ inside $\log(\mu^2 \tau)$. -/
  refScale : ℝ
  /-- Positivity of the reference scale $\mu$. -/
  refScale_pos : 0 < refScale
  /-- Finite local counterterm $C_{\mathcal{R}}^{\mathrm{loc}}$. -/
  localCounterterm : ℝ

/-- Minimal heat-kernel finite part
$\mathrm{FP}_{\min, \tau \to 0^+} f(\tau) = \lim_{\tau \to 0^+}
\bigl[f(\tau) - \sum_{\beta \in \mathcal{D}} a_\beta \tau^{-\beta}
- a_{\log} \log(\mu^2 \tau)\bigr]$. -/
noncomputable def minimalFinitePart (R : FinitePartPrescription) (f : ℝ → ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun τ ↦
    f τ - (∑ β ∈ R.exponents, R.coeff β * τ ^ (-β)) -
      R.logCoeff * Real.log (R.refScale ^ 2 * τ)

theorem minimalFinitePart_def (R : FinitePartPrescription) (f : ℝ → ℝ) :
    minimalFinitePart R f =
      limUnder (𝓝[>] (0 : ℝ)) fun τ ↦
        f τ - (∑ β ∈ R.exponents, R.coeff β * τ ^ (-β)) -
          R.logCoeff * Real.log (R.refScale ^ 2 * τ) := by
  unfold minimalFinitePart
  exact Eq.refl (limUnder (𝓝[>] (0 : ℝ)) fun τ ↦
    f τ - (∑ β ∈ R.exponents, R.coeff β * τ ^ (-β)) -
      R.logCoeff * Real.log (R.refScale ^ 2 * τ))

/-- Renormalized finite part $\mathrm{FP}_{\mathcal{R}, \tau \to 0^+} f(\tau)
= \mathrm{FP}_{\min, \tau \to 0^+} f(\tau) + C_{\mathcal{R}}^{\mathrm{loc}}$. -/
noncomputable def finitePart (R : FinitePartPrescription) (f : ℝ → ℝ) : ℝ :=
  minimalFinitePart R f + R.localCounterterm

theorem finitePart_def (R : FinitePartPrescription) (f : ℝ → ℝ) :
    finitePart R f = minimalFinitePart R f + R.localCounterterm := by
  unfold finitePart
  exact Eq.refl (minimalFinitePart R f + R.localCounterterm)

/-! ### 4. Plate-Compatible Rectangular Cells, Mixed Heat Trace, and Flat Green Energy -/

/-- Rectangular three-dimensional cell $R_{\ell_1, \ell_2, a} = [0, \ell_1] \times [0, \ell_2]
\times [0, a]$ in $\mathbb{R}^3$. -/
def rectCell (ℓ₁ ℓ₂ a : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 0 ∈ Icc 0 ℓ₁ ∧ x 1 ∈ Icc 0 ℓ₂ ∧ x 2 ∈ Icc 0 a}

theorem mem_rectCell_iff (ℓ₁ ℓ₂ a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ rectCell ℓ₁ ℓ₂ a ↔ x 0 ∈ Icc 0 ℓ₁ ∧ x 1 ∈ Icc 0 ℓ₂ ∧ x 2 ∈ Icc 0 a := by
  unfold rectCell; exact Iff.rfl

/-- Unit-volume aspect-ratio cell $D_\alpha = [0, \alpha] \times [0, \alpha^{-1}] \times [0, 1]$. -/
noncomputable def aspectCell (α : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  rectCell α α⁻¹ 1

theorem aspectCell_def (α : ℝ) :
    aspectCell α = rectCell α α⁻¹ 1 := by
  unfold aspectCell; rfl

/-- Unit cubical reference cell $C = [0, 1]^3$. -/
def unitCubeCell : Set (EuclideanSpace ℝ (Fin 3)) :=
  rectCell 1 1 1

theorem unitCubeCell_def : unitCubeCell = rectCell 1 1 1 := by
  unfold unitCubeCell; rfl

/-- Scaled cubical reference cell $C_a = [0, a]^3$. -/
def scaledCubeCell (a : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  rectCell a a a

theorem scaledCubeCell_def (a : ℝ) : scaledCubeCell a = rectCell a a a := by
  unfold scaledCubeCell; rfl

/-- First transverse Dirichlet eigenvalue $\lambda_\perp(a) = \pi^2 / a^2$. -/
noncomputable def firstTransverseDirichletScale (a : ℝ) : ℝ :=
  Real.pi ^ 2 / a ^ 2

theorem firstTransverseDirichletScale_def (a : ℝ) :
    firstTransverseDirichletScale a = Real.pi ^ 2 / a ^ 2 := by
  unfold firstTransverseDirichletScale; rfl

/-- First positive lateral Neumann eigenvalue
$\mu_\parallel(\ell_1, \ell_2) = \min\{\pi^2 / \ell_1^2, \pi^2 / \ell_2^2\}$. -/
noncomputable def firstLateralNeumannScale (ℓ₁ ℓ₂ : ℝ) : ℝ :=
  min (Real.pi ^ 2 / ℓ₁ ^ 2) (Real.pi ^ 2 / ℓ₂ ^ 2)

theorem firstLateralNeumannScale_def (ℓ₁ ℓ₂ : ℝ) :
    firstLateralNeumannScale ℓ₁ ℓ₂ = min (Real.pi ^ 2 / ℓ₁ ^ 2) (Real.pi ^ 2 / ℓ₂ ^ 2) := by
  unfold firstLateralNeumannScale; rfl

/-- Plate-scale saturation predicate for a plate-compatible rectangular cell
($\ell_1, \ell_2, a > 0$, $\ell_1 \ell_2 = a^2$, and
$\mu_\parallel(\ell_1, \ell_2) = \lambda_\perp(a)$). -/
def IsPlateScaleSaturated (ℓ₁ ℓ₂ a : ℝ) : Prop :=
  0 < ℓ₁ ∧ 0 < ℓ₂ ∧ 0 < a ∧ ℓ₁ * ℓ₂ = a ^ 2 ∧
    firstLateralNeumannScale ℓ₁ ℓ₂ = firstTransverseDirichletScale a

theorem isPlateScaleSaturated_iff (ℓ₁ ℓ₂ a : ℝ) :
    IsPlateScaleSaturated ℓ₁ ℓ₂ a ↔
      0 < ℓ₁ ∧ 0 < ℓ₂ ∧ 0 < a ∧ ℓ₁ * ℓ₂ = a ^ 2 ∧
        firstLateralNeumannScale ℓ₁ ℓ₂ = firstTransverseDirichletScale a := by
  unfold IsPlateScaleSaturated; exact Iff.rfl

/-- One-dimensional Neumann heat sum
$\Theta_N(\ell; t) = \sum_{m=0}^\infty e^{-\pi^2 m^2 t / \ell^2}$. -/
noncomputable def neumannHeatSum (ℓ t : ℝ) : ℝ :=
  ∑' m : ℕ, Real.exp (-Real.pi ^ 2 * (m : ℝ) ^ 2 * t / ℓ ^ 2)

theorem neumannHeatSum_def (ℓ t : ℝ) :
    neumannHeatSum ℓ t = ∑' m : ℕ, Real.exp (-Real.pi ^ 2 * (m : ℝ) ^ 2 * t / ℓ ^ 2) := by
  unfold neumannHeatSum; rfl

/-- One-dimensional Dirichlet heat sum
$\Theta_D(\ell; t) = \sum_{r=1}^\infty e^{-\pi^2 r^2 t / \ell^2}$. -/
noncomputable def dirichletHeatSum (ℓ t : ℝ) : ℝ :=
  ∑' r : ℕ, Real.exp (-Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 * t / ℓ ^ 2)

theorem dirichletHeatSum_def (ℓ t : ℝ) :
    dirichletHeatSum ℓ t =
      ∑' r : ℕ, Real.exp (-Real.pi ^ 2 * ((r + 1 : ℕ) : ℝ) ^ 2 * t / ℓ ^ 2) := by
  unfold dirichletHeatSum; rfl

/-- Mixed-cell heat trace
$K_{\ell_1, \ell_2, a}(t) = \Theta_N(\ell_1; t) \Theta_N(\ell_2; t) \Theta_D(a; t)$. -/
noncomputable def mixedCellHeatTrace (ℓ₁ ℓ₂ a t : ℝ) : ℝ :=
  neumannHeatSum ℓ₁ t * neumannHeatSum ℓ₂ t * dirichletHeatSum a t

theorem mixedCellHeatTrace_def (ℓ₁ ℓ₂ a t : ℝ) :
    mixedCellHeatTrace ℓ₁ ℓ₂ a t =
      neumannHeatSum ℓ₁ t * neumannHeatSum ℓ₂ t * dirichletHeatSum a t := by
  unfold mixedCellHeatTrace; rfl

/-- First shape-dependent surface heat-trace coefficient
$B(\ell_1, \ell_2, a) = (a(\ell_1 + \ell_2) - a^2) / (8\pi)$. -/
noncomputable def mixedCellSurfaceCoeff (ℓ₁ ℓ₂ a : ℝ) : ℝ :=
  (a * (ℓ₁ + ℓ₂) - a ^ 2) / (8 * Real.pi)

theorem mixedCellSurfaceCoeff_def (ℓ₁ ℓ₂ a : ℝ) :
    mixedCellSurfaceCoeff ℓ₁ ℓ₂ a = (a * (ℓ₁ + ℓ₂) - a ^ 2) / (8 * Real.pi) := by
  unfold mixedCellSurfaceCoeff; rfl

/-- Artificial lateral boundary heat-trace coefficient
$B_{\mathrm{lat}}(\ell_1, \ell_2, a) = a(\ell_1 + \ell_2) / (8\pi)$. -/
noncomputable def lateralHeatCoeff (ℓ₁ ℓ₂ a : ℝ) : ℝ :=
  a * (ℓ₁ + ℓ₂) / (8 * Real.pi)

theorem lateralHeatCoeff_def (ℓ₁ ℓ₂ a : ℝ) :
    lateralHeatCoeff ℓ₁ ℓ₂ a = a * (ℓ₁ + ℓ₂) / (8 * Real.pi) := by
  unfold lateralHeatCoeff; rfl

/-- Deterministic flat Green energy functional
$\Delta_D = \int_D \int_D \|x - y\|^{-1}\,d^3 x\,d^3 y$. -/
noncomputable def flatGreenEnergy (D : Set (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  ∫ x in D, ∫ y in D, ‖x - y‖⁻¹

theorem flatGreenEnergy_def (D : Set (EuclideanSpace ℝ (Fin 3))) :
    flatGreenEnergy D = ∫ x in D, ∫ y in D, ‖x - y‖⁻¹ := by
  unfold flatGreenEnergy; rfl

/-- Flat Green energy $\Delta(\alpha) = \Delta_{D_\alpha}$ along the plate-compatible
aspect-ratio family. -/
noncomputable def aspectGreenEnergy (α : ℝ) : ℝ :=
  flatGreenEnergy (aspectCell α)

theorem aspectGreenEnergy_def (α : ℝ) :
    aspectGreenEnergy α = flatGreenEnergy (aspectCell α) := by
  unfold aspectGreenEnergy; rfl

/-- Unit-cube inverse-distance box integral $\Delta_3(-1) = \Delta_C$. -/
noncomputable def cubeBoxIntegral : ℝ :=
  flatGreenEnergy unitCubeCell

theorem cubeBoxIntegral_def :
    cubeBoxIntegral = flatGreenEnergy unitCubeCell := by
  unfold cubeBoxIntegral; rfl

/-- One-dimensional Gaussian interval overlap
$I_L(t) = \int_0^L \int_0^L e^{-t(x - y)^2}\,dx\,dy$. -/
noncomputable def gaussianIntervalOverlap (L t : ℝ) : ℝ :=
  ∫ x in Icc (0 : ℝ) L, ∫ y in Icc (0 : ℝ) L, Real.exp (-t * (x - y) ^ 2)

theorem gaussianIntervalOverlap_def (L t : ℝ) :
    gaussianIntervalOverlap L t =
      ∫ x in Icc (0 : ℝ) L, ∫ y in Icc (0 : ℝ) L, Real.exp (-t * (x - y) ^ 2) := by
  unfold gaussianIntervalOverlap; rfl

/-- Additive deterministic reference Green energy for $n^2$ cells of shape $D$ scaled by $a$:
$U_D(\mathcal{Q}, n, a) = -(n^2 / a) \mathcal{Q} \Delta_D$. -/
noncomputable def refCellGreenEnergy (D : Set (EuclideanSpace ℝ (Fin 3)))
    (Qcal n a : ℝ) : ℝ :=
  -(n ^ 2 / a) * Qcal * flatGreenEnergy D

theorem refCellGreenEnergy_def (D : Set (EuclideanSpace ℝ (Fin 3))) (Qcal n a : ℝ) :
    refCellGreenEnergy D Qcal n a = -(n ^ 2 / a) * Qcal * flatGreenEnergy D := by
  unfold refCellGreenEnergy; rfl

/-- Aspect-ratio deterministic reference Green energy $U_\alpha(\mathcal{Q}, n, a)$. -/
noncomputable def aspectRefEnergy (α Qcal n a : ℝ) : ℝ :=
  refCellGreenEnergy (aspectCell α) Qcal n a

theorem aspectRefEnergy_def (α Qcal n a : ℝ) :
    aspectRefEnergy α Qcal n a = refCellGreenEnergy (aspectCell α) Qcal n a := by
  unfold aspectRefEnergy; rfl

/-- Cubical deterministic reference Green energy $U_\Delta(\mathcal{Q}, n, a)$. -/
noncomputable def cubeRefEnergy (Qcal n a : ℝ) : ℝ :=
  refCellGreenEnergy unitCubeCell Qcal n a

theorem cubeRefEnergy_def (Qcal n a : ℝ) :
    cubeRefEnergy Qcal n a = refCellGreenEnergy unitCubeCell Qcal n a := by
  unfold cubeRefEnergy; rfl

end Papers.arxiv_2605_06693
