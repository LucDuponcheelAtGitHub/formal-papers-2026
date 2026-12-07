module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Julia Kalosha, "Analytical
   and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation", arXiv:2607.15802v1,
   https://arxiv.org/abs/2607.15802. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Timoshenko Beam with Point Actuation: Physical Model, Energy Balance, and Laplace BVP

Formalization of Section 2 of Alexander Zuyev and Julia Kalosha,
*Analytical and Reduced-Order Modeling of a Timoshenko Beam with Point Actuation*
(`arXiv:2607.15802v1`, `Preprint.tex`).

## Main declarations

- `TimoshenkoBeamParams`: positive geometric, elastic, inertial, and shaker parameters of a
  simply supported Timoshenko beam with a point spring-mass-damper actuator at `ℓ₀ ∈ (0, ℓ)`
  and sensor at `ℓₖ ∈ [0, ℓ]`, together with `TimoshenkoBeamParams.ofPhysical` and the
  benchmark configuration `TimoshenkoBeamParams.benchmark` (eq. `(3.1)`).
- `ClassicalBeamSolution`: classical piecewise-smooth time-domain trajectory satisfying the
  Timoshenko PDE (eq. `(2.1)`), simply supported boundary conditions (eq. `(2.2)`),
  and interface transmission/shaker balance laws (eqs. `(2.3)`–`(2.4)`).
- `ClassicalBeamSolution.totalEnergy`, `ClassicalBeamSolution.hasDerivAt_totalEnergy`,
  `ClassicalBeamSolution.hasDerivAt_totalEnergy_unforced`: total mechanical energy `\mathcal{W}`
  and its dissipation identity `\dot{\mathcal{W}} = -d \dot w(\ell_0, t)^2 \le 0` for `F₀ = 0`.
- `LaplaceBVP`: frequency-domain boundary-value problem (eqs. `(2.5)`–`(2.7)`) at
  complex frequency `s ∈ ℂ` with input `U ∈ ℂ`, plus outputs `output₁` (`W(ℓₖ)`) and `output₂`
  (`Ψ'(ℓₖ)`).

## Source correspondence

- `Preprint.tex:116-151` (eqs. `(2.1)`–`(2.4)`):
  `TimoshenkoBeamParams`, `ClassicalBeamSolution`.
- `Preprint.tex:155-158`: `ClassicalBeamSolution.totalEnergy`, `hasDerivAt_totalEnergy_unforced`.
- `Preprint.tex:161-190` (eqs. `(2.5)`–`(2.7)`): `LaplaceBVP`.
- `Preprint.tex:413-418` (eq. `(3.1)`): `TimoshenkoBeamParams.benchmark`.

## Formalization Notes

None for the items formalized in this file.
-/

public section

namespace Papers.arxiv_2607_15802

open MeasureTheory Set

/-- Physical and geometric parameters of a simply supported Timoshenko beam of length `ℓ`
equipped with a spring-mass-damper shaker at `ℓ₀ ∈ (0, ℓ)` and a sensor at `ℓₖ ∈ [0, ℓ]`. -/
structure TimoshenkoBeamParams where
  /-- Length of the beam `ℓ > 0`. -/
  length : ℝ
  /-- Position of the point shaker `ℓ₀ ∈ (0, ℓ)`. -/
  shakerPos : ℝ
  /-- Position of the sensor `ℓₖ ∈ [0, ℓ]`. -/
  sensorPos : ℝ
  /-- Linear mass density `ρ = ρ₀ A > 0`. -/
  linearDensity : ℝ
  /-- Cross-sectional mass moment of inertia `I_ρ = ρ₀ I > 0`. -/
  rotaryInertia : ℝ
  /-- Bending stiffness `EI > 0`. -/
  bendingStiffness : ℝ
  /-- Shear stiffness `K = k G A > 0`. -/
  shearStiffness : ℝ
  /-- Rigid body mass of the shaker `m > 0`. -/
  shakerMass : ℝ
  /-- Spring stiffness of the shaker attachment `ϰ > 0`. -/
  springStiffness : ℝ
  /-- Local viscous damping coefficient `d > 0`. -/
  dampingCoeff : ℝ
  length_pos : 0 < length
  shakerPos_pos : 0 < shakerPos
  shakerPos_lt_length : shakerPos < length
  sensorPos_nonneg : 0 ≤ sensorPos
  sensorPos_le_length : sensorPos ≤ length
  linearDensity_pos : 0 < linearDensity
  rotaryInertia_pos : 0 < rotaryInertia
  bendingStiffness_pos : 0 < bendingStiffness
  shearStiffness_pos : 0 < shearStiffness
  shakerMass_pos : 0 < shakerMass
  springStiffness_pos : 0 < springStiffness
  dampingCoeff_pos : 0 < dampingCoeff

namespace TimoshenkoBeamParams

/-- Construct `TimoshenkoBeamParams` from volumetric density `ρ₀`, cross-sectional area `A`,
area moment of inertia `I`, Young modulus `E`, shear modulus `G`, and shear correction factor
`k` via `ρ = ρ₀ A`, `I_ρ = ρ₀ I`, `EI = E I`, and `K = k G A`. -/
def ofPhysical
    (length shakerPos sensorPos volDensity area inertiaMoment youngModulus shearModulus
      shearFactor shakerMass springStiffness dampingCoeff : ℝ)
    (hlen : 0 < length) (h0 : 0 < shakerPos) (h0l : shakerPos < length)
    (hk0 : 0 ≤ sensorPos) (hkl : sensorPos ≤ length)
    (hρ0 : 0 < volDensity) (hA : 0 < area) (hI : 0 < inertiaMoment)
    (hE : 0 < youngModulus) (hG : 0 < shearModulus) (hk : 0 < shearFactor)
    (hm : 0 < shakerMass) (hϰ : 0 < springStiffness) (hd : 0 < dampingCoeff) :
    TimoshenkoBeamParams where
  length := length
  shakerPos := shakerPos
  sensorPos := sensorPos
  linearDensity := volDensity * area
  rotaryInertia := volDensity * inertiaMoment
  bendingStiffness := youngModulus * inertiaMoment
  shearStiffness := shearFactor * shearModulus * area
  shakerMass := shakerMass
  springStiffness := springStiffness
  dampingCoeff := dampingCoeff
  length_pos := hlen
  shakerPos_pos := h0
  shakerPos_lt_length := h0l
  sensorPos_nonneg := hk0
  sensorPos_le_length := hkl
  linearDensity_pos := mul_pos hρ0 hA
  rotaryInertia_pos := mul_pos hρ0 hI
  bendingStiffness_pos := mul_pos hE hI
  shearStiffness_pos := mul_pos (mul_pos hk hG) hA
  shakerMass_pos := hm
  springStiffness_pos := hϰ
  dampingCoeff_pos := hd

/-- Benchmark mechanical parameter set (eq. `(3.1)`) with rectangular cross-section
`k = 5 / 6`, damping `d = 0.25`, and collocated sensor `ℓₖ = ℓ₀`. -/
noncomputable def benchmark : TimoshenkoBeamParams :=
  ofPhysical
    (length := 1.89)
    (shakerPos := 1.378)
    (sensorPos := 1.378)
    (volDensity := 2700)
    (area := 2.25e-4)
    (inertiaMoment := 1.6875e-10)
    (youngModulus := 69e9)
    (shearModulus := 25.5e9)
    (shearFactor := 5 / 6)
    (shakerMass := 0.1)
    (springStiffness := 7000)
    (dampingCoeff := 0.25)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

@[simp] theorem benchmark_length : benchmark.length = 1.89 := by
  unfold benchmark ofPhysical; rfl
@[simp] theorem benchmark_shakerPos : benchmark.shakerPos = 1.378 := by
  unfold benchmark ofPhysical; rfl
@[simp] theorem benchmark_sensorPos : benchmark.sensorPos = 1.378 := by
  unfold benchmark ofPhysical; rfl
@[simp] theorem benchmark_linearDensity : benchmark.linearDensity = 2700 * 2.25e-4 := by
  unfold benchmark ofPhysical; rfl
@[simp] theorem benchmark_rotaryInertia : benchmark.rotaryInertia = 2700 * 1.6875e-10 := by
  unfold benchmark ofPhysical; rfl
@[simp] theorem benchmark_bendingStiffness : benchmark.bendingStiffness = 69e9 * 1.6875e-10 := by
  unfold benchmark ofPhysical; rfl
@[simp] theorem benchmark_shearStiffness :
    benchmark.shearStiffness = (5 / 6) * 25.5e9 * 2.25e-4 := by
  unfold benchmark ofPhysical; rfl
@[simp] theorem benchmark_shakerMass : benchmark.shakerMass = 0.1 := by
  unfold benchmark ofPhysical; rfl
@[simp] theorem benchmark_springStiffness : benchmark.springStiffness = 7000 := by
  unfold benchmark ofPhysical; rfl
@[simp] theorem benchmark_dampingCoeff : benchmark.dampingCoeff = 0.25 := by
  unfold benchmark ofPhysical; rfl

end TimoshenkoBeamParams

/-- Classical piecewise-smooth time-domain solution `(w, ψ)` of the Timoshenko beam with point
shaker force `F₀(t)` (eqs. `(2.1)`–`(2.4)`), split into left (`[0, ℓ₀]`) and right
(`[ℓ₀, ℓ]`) spans so spatial slope jumps `w'(ℓ₀⁻, t) - w'(ℓ₀⁺, t)` are represented directly. -/
structure ClassicalBeamSolution (P : TimoshenkoBeamParams) (F₀ : ℝ → ℝ) where
  /-- Left-span transversal deflection `w(x, t)` for `x ∈ [0, ℓ₀]`. -/
  wL : ℝ → ℝ → ℝ
  /-- Left-span spatial slope `w'(x, t)` for `x ∈ [0, ℓ₀]`. -/
  wxL : ℝ → ℝ → ℝ
  /-- Left-span second spatial derivative `w''(x, t)` for `x ∈ [0, ℓ₀]`. -/
  wxxL : ℝ → ℝ → ℝ
  /-- Left-span velocity `\dot{w}(x, t)` for `x ∈ [0, ℓ₀]`. -/
  wtL : ℝ → ℝ → ℝ
  /-- Left-span mixed derivative `\dot{w}'(x, t)` for `x ∈ [0, ℓ₀]`. -/
  wxtL : ℝ → ℝ → ℝ
  /-- Left-span acceleration `\ddot{w}(x, t)` for `x ∈ [0, ℓ₀]`. -/
  wttL : ℝ → ℝ → ℝ
  /-- Left-span cross-sectional rotation `ψ(x, t)` for `x ∈ [0, ℓ₀]`. -/
  ψL : ℝ → ℝ → ℝ
  /-- Left-span curvature `ψ'(x, t)` for `x ∈ [0, ℓ₀]`. -/
  ψxL : ℝ → ℝ → ℝ
  /-- Left-span second spatial rotation derivative `ψ''(x, t)` for `x ∈ [0, ℓ₀]`. -/
  ψxxL : ℝ → ℝ → ℝ
  /-- Left-span angular velocity `\dot{ψ}(x, t)` for `x ∈ [0, ℓ₀]`. -/
  ψtL : ℝ → ℝ → ℝ
  /-- Left-span mixed rotation derivative `\dot{ψ}'(x, t)` for `x ∈ [0, ℓ₀]`. -/
  ψxtL : ℝ → ℝ → ℝ
  /-- Left-span angular acceleration `\ddot{ψ}(x, t)` for `x ∈ [0, ℓ₀]`. -/
  ψttL : ℝ → ℝ → ℝ
  /-- Right-span transversal deflection `w(x, t)` for `x ∈ [ℓ₀, ℓ]`. -/
  wR : ℝ → ℝ → ℝ
  /-- Right-span spatial slope `w'(x, t)` for `x ∈ [ℓ₀, ℓ]`. -/
  wxR : ℝ → ℝ → ℝ
  /-- Right-span second spatial derivative `w''(x, t)` for `x ∈ [ℓ₀, ℓ]`. -/
  wxxR : ℝ → ℝ → ℝ
  /-- Right-span velocity `\dot{w}(x, t)` for `x ∈ [ℓ₀, ℓ]`. -/
  wtR : ℝ → ℝ → ℝ
  /-- Right-span mixed derivative `\dot{w}'(x, t)` for `x ∈ [ℓ₀, ℓ]`. -/
  wxtR : ℝ → ℝ → ℝ
  /-- Right-span acceleration `\ddot{w}(x, t)` for `x ∈ [ℓ₀, ℓ]`. -/
  wttR : ℝ → ℝ → ℝ
  /-- Right-span cross-sectional rotation `ψ(x, t)` for `x ∈ [ℓ₀, ℓ]`. -/
  ψR : ℝ → ℝ → ℝ
  /-- Right-span curvature `ψ'(x, t)` for `x ∈ [ℓ₀, ℓ]`. -/
  ψxR : ℝ → ℝ → ℝ
  /-- Right-span second spatial rotation derivative `ψ''(x, t)` for `x ∈ [ℓ₀, ℓ]`. -/
  ψxxR : ℝ → ℝ → ℝ
  /-- Right-span angular velocity `\dot{ψ}(x, t)` for `x ∈ [ℓ₀, ℓ]`. -/
  ψtR : ℝ → ℝ → ℝ
  /-- Right-span mixed rotation derivative `\dot{ψ}'(x, t)` for `x ∈ [ℓ₀, ℓ]`. -/
  ψxtR : ℝ → ℝ → ℝ
  /-- Right-span angular acceleration `\ddot{ψ}(x, t)` for `x ∈ [ℓ₀, ℓ]`. -/
  ψttR : ℝ → ℝ → ℝ
  hasDerivAt_wL_x : ∀ x ∈ Icc 0 P.shakerPos, ∀ t,
    HasDerivAt (fun y ↦ wL y t) (wxL x t) x
  hasDerivAt_wxL_x : ∀ x ∈ Icc 0 P.shakerPos, ∀ t,
    HasDerivAt (fun y ↦ wxL y t) (wxxL x t) x
  hasDerivAt_wtL_x : ∀ x ∈ Icc 0 P.shakerPos, ∀ t,
    HasDerivAt (fun y ↦ wtL y t) (wxtL x t) x
  hasDerivAt_ψL_x : ∀ x ∈ Icc 0 P.shakerPos, ∀ t,
    HasDerivAt (fun y ↦ ψL y t) (ψxL x t) x
  hasDerivAt_ψxL_x : ∀ x ∈ Icc 0 P.shakerPos, ∀ t,
    HasDerivAt (fun y ↦ ψxL y t) (ψxxL x t) x
  hasDerivAt_ψtL_x : ∀ x ∈ Icc 0 P.shakerPos, ∀ t,
    HasDerivAt (fun y ↦ ψtL y t) (ψxtL x t) x
  hasDerivAt_wL_t : ∀ x ∈ Icc 0 P.shakerPos, ∀ t,
    HasDerivAt (fun s ↦ wL x s) (wtL x t) t
  hasDerivAt_wtL_t : ∀ x ∈ Icc 0 P.shakerPos, ∀ t,
    HasDerivAt (fun s ↦ wtL x s) (wttL x t) t
  hasDerivAt_wxL_t : ∀ x ∈ Icc 0 P.shakerPos, ∀ t,
    HasDerivAt (fun s ↦ wxL x s) (wxtL x t) t
  hasDerivAt_ψL_t : ∀ x ∈ Icc 0 P.shakerPos, ∀ t,
    HasDerivAt (fun s ↦ ψL x s) (ψtL x t) t
  hasDerivAt_ψtL_t : ∀ x ∈ Icc 0 P.shakerPos, ∀ t,
    HasDerivAt (fun s ↦ ψtL x s) (ψttL x t) t
  hasDerivAt_ψxL_t : ∀ x ∈ Icc 0 P.shakerPos, ∀ t,
    HasDerivAt (fun s ↦ ψxL x s) (ψxtL x t) t
  hasDerivAt_wR_x : ∀ x ∈ Icc P.shakerPos P.length, ∀ t,
    HasDerivAt (fun y ↦ wR y t) (wxR x t) x
  hasDerivAt_wxR_x : ∀ x ∈ Icc P.shakerPos P.length, ∀ t,
    HasDerivAt (fun y ↦ wxR y t) (wxxR x t) x
  hasDerivAt_wtR_x : ∀ x ∈ Icc P.shakerPos P.length, ∀ t,
    HasDerivAt (fun y ↦ wtR y t) (wxtR x t) x
  hasDerivAt_ψR_x : ∀ x ∈ Icc P.shakerPos P.length, ∀ t,
    HasDerivAt (fun y ↦ ψR y t) (ψxR x t) x
  hasDerivAt_ψxR_x : ∀ x ∈ Icc P.shakerPos P.length, ∀ t,
    HasDerivAt (fun y ↦ ψxR y t) (ψxxR x t) x
  hasDerivAt_ψtR_x : ∀ x ∈ Icc P.shakerPos P.length, ∀ t,
    HasDerivAt (fun y ↦ ψtR y t) (ψxtR x t) x
  hasDerivAt_wR_t : ∀ x ∈ Icc P.shakerPos P.length, ∀ t,
    HasDerivAt (fun s ↦ wR x s) (wtR x t) t
  hasDerivAt_wtR_t : ∀ x ∈ Icc P.shakerPos P.length, ∀ t,
    HasDerivAt (fun s ↦ wtR x s) (wttR x t) t
  hasDerivAt_wxR_t : ∀ x ∈ Icc P.shakerPos P.length, ∀ t,
    HasDerivAt (fun s ↦ wxR x s) (wxtR x t) t
  hasDerivAt_ψR_t : ∀ x ∈ Icc P.shakerPos P.length, ∀ t,
    HasDerivAt (fun s ↦ ψR x s) (ψtR x t) t
  hasDerivAt_ψtR_t : ∀ x ∈ Icc P.shakerPos P.length, ∀ t,
    HasDerivAt (fun s ↦ ψtR x s) (ψttR x t) t
  hasDerivAt_ψxR_t : ∀ x ∈ Icc P.shakerPos P.length, ∀ t,
    HasDerivAt (fun s ↦ ψxR x s) (ψxtR x t) t
  /-- Joint `(x, t)` continuity of first- and second-order energy fields on `[0, ℓ₀] × ℝ`. -/
  continuousOn_wxL : ContinuousOn (Function.uncurry fun t x ↦ wxL x t) (univ ×ˢ Icc 0 P.shakerPos)
  continuousOn_wtL : ContinuousOn (Function.uncurry fun t x ↦ wtL x t) (univ ×ˢ Icc 0 P.shakerPos)
  continuousOn_wxtL : ContinuousOn (Function.uncurry fun t x ↦ wxtL x t) (univ ×ˢ Icc 0 P.shakerPos)
  continuousOn_wttL : ContinuousOn (Function.uncurry fun t x ↦ wttL x t) (univ ×ˢ Icc 0 P.shakerPos)
  continuousOn_ψL : ContinuousOn (Function.uncurry fun t x ↦ ψL x t) (univ ×ˢ Icc 0 P.shakerPos)
  continuousOn_ψxL : ContinuousOn (Function.uncurry fun t x ↦ ψxL x t) (univ ×ˢ Icc 0 P.shakerPos)
  continuousOn_ψtL : ContinuousOn (Function.uncurry fun t x ↦ ψtL x t) (univ ×ˢ Icc 0 P.shakerPos)
  continuousOn_ψxtL : ContinuousOn (Function.uncurry fun t x ↦ ψxtL x t) (univ ×ˢ Icc 0 P.shakerPos)
  continuousOn_ψttL : ContinuousOn (Function.uncurry fun t x ↦ ψttL x t) (univ ×ˢ Icc 0 P.shakerPos)
  /-- Joint `(x, t)` continuity of first- and second-order energy fields on `[ℓ₀, ℓ] × ℝ`. -/
  continuousOn_wxR :
    ContinuousOn (Function.uncurry fun t x ↦ wxR x t) (univ ×ˢ Icc P.shakerPos P.length)
  continuousOn_wtR :
    ContinuousOn (Function.uncurry fun t x ↦ wtR x t) (univ ×ˢ Icc P.shakerPos P.length)
  continuousOn_wxtR :
    ContinuousOn (Function.uncurry fun t x ↦ wxtR x t) (univ ×ˢ Icc P.shakerPos P.length)
  continuousOn_wttR :
    ContinuousOn (Function.uncurry fun t x ↦ wttR x t) (univ ×ˢ Icc P.shakerPos P.length)
  continuousOn_ψR :
    ContinuousOn (Function.uncurry fun t x ↦ ψR x t) (univ ×ˢ Icc P.shakerPos P.length)
  continuousOn_ψxR :
    ContinuousOn (Function.uncurry fun t x ↦ ψxR x t) (univ ×ˢ Icc P.shakerPos P.length)
  continuousOn_ψtR :
    ContinuousOn (Function.uncurry fun t x ↦ ψtR x t) (univ ×ˢ Icc P.shakerPos P.length)
  continuousOn_ψxtR :
    ContinuousOn (Function.uncurry fun t x ↦ ψxtR x t) (univ ×ˢ Icc P.shakerPos P.length)
  continuousOn_ψttR :
    ContinuousOn (Function.uncurry fun t x ↦ ψttR x t) (univ ×ˢ Icc P.shakerPos P.length)
  /-- First Timoshenko equation on `[0, ℓ₀]` (eq. (2.1)). -/
  pde_wL : ∀ x ∈ Icc 0 P.shakerPos, ∀ t,
    P.linearDensity * wttL x t - P.shearStiffness * (wxxL x t - ψxL x t) = 0
  /-- Second Timoshenko equation on `[0, ℓ₀]` (eq. (2.1)). -/
  pde_ψL : ∀ x ∈ Icc 0 P.shakerPos, ∀ t,
    P.rotaryInertia * ψttL x t - P.bendingStiffness * ψxxL x t -
      P.shearStiffness * (wxL x t - ψL x t) = 0
  /-- First Timoshenko equation on `[ℓ₀, ℓ]` (eq. (2.1)). -/
  pde_wR : ∀ x ∈ Icc P.shakerPos P.length, ∀ t,
    P.linearDensity * wttR x t - P.shearStiffness * (wxxR x t - ψxR x t) = 0
  /-- Second Timoshenko equation on `[ℓ₀, ℓ]` (eq. (2.1)). -/
  pde_ψR : ∀ x ∈ Icc P.shakerPos P.length, ∀ t,
    P.rotaryInertia * ψttR x t - P.bendingStiffness * ψxxR x t -
      P.shearStiffness * (wxR x t - ψR x t) = 0
  /-- Left simply supported boundary conditions (eq. (2.2)). -/
  bc_w_zero : ∀ t, wL 0 t = 0
  bc_ψx_zero : ∀ t, ψxL 0 t = 0
  /-- Right simply supported boundary conditions (eq. (2.2)). -/
  bc_w_length : ∀ t, wR P.length t = 0
  bc_ψx_length : ∀ t, ψxR P.length t = 0
  /-- Continuity of `w`, `ψ`, and `ψ'` across `ℓ₀` (eq. (2.3)). -/
  ifc_w : ∀ t, wL P.shakerPos t = wR P.shakerPos t
  ifc_ψ : ∀ t, ψL P.shakerPos t = ψR P.shakerPos t
  ifc_ψx : ∀ t, ψxL P.shakerPos t = ψxR P.shakerPos t
  /-- Dynamic force balance at the shaker `ℓ₀` (eq. (2.4)). -/
  ifc_force : ∀ t,
    F₀ t - P.shakerMass * wttL P.shakerPos t - P.springStiffness * wL P.shakerPos t -
      P.dampingCoeff * wtL P.shakerPos t -
      P.shearStiffness * (wxL P.shakerPos t - wxR P.shakerPos t) = 0

namespace ClassicalBeamSolution

variable {P : TimoshenkoBeamParams} {F₀ : ℝ → ℝ}

/-- Trivial equilibrium solution `(w, ψ) = (0, 0)` for `F₀ = 0`, verifying non-vacuity of
`ClassicalBeamSolution`. -/
def equilibrium (P : TimoshenkoBeamParams) : ClassicalBeamSolution P (fun _ ↦ 0) where
  wL _ _ := 0
  wxL _ _ := 0
  wxxL _ _ := 0
  wtL _ _ := 0
  wxtL _ _ := 0
  wttL _ _ := 0
  ψL _ _ := 0
  ψxL _ _ := 0
  ψxxL _ _ := 0
  ψtL _ _ := 0
  ψxtL _ _ := 0
  ψttL _ _ := 0
  wR _ _ := 0
  wxR _ _ := 0
  wxxR _ _ := 0
  wtR _ _ := 0
  wxtR _ _ := 0
  wttR _ _ := 0
  ψR _ _ := 0
  ψxR _ _ := 0
  ψxxR _ _ := 0
  ψtR _ _ := 0
  ψxtR _ _ := 0
  ψttR _ _ := 0
  hasDerivAt_wL_x _ _ _ := hasDerivAt_const _ _
  hasDerivAt_wxL_x _ _ _ := hasDerivAt_const _ _
  hasDerivAt_wtL_x _ _ _ := hasDerivAt_const _ _
  hasDerivAt_ψL_x _ _ _ := hasDerivAt_const _ _
  hasDerivAt_ψxL_x _ _ _ := hasDerivAt_const _ _
  hasDerivAt_ψtL_x _ _ _ := hasDerivAt_const _ _
  hasDerivAt_wL_t _ _ _ := hasDerivAt_const _ _
  hasDerivAt_wtL_t _ _ _ := hasDerivAt_const _ _
  hasDerivAt_wxL_t _ _ _ := hasDerivAt_const _ _
  hasDerivAt_ψL_t _ _ _ := hasDerivAt_const _ _
  hasDerivAt_ψtL_t _ _ _ := hasDerivAt_const _ _
  hasDerivAt_ψxL_t _ _ _ := hasDerivAt_const _ _
  hasDerivAt_wR_x _ _ _ := hasDerivAt_const _ _
  hasDerivAt_wxR_x _ _ _ := hasDerivAt_const _ _
  hasDerivAt_wtR_x _ _ _ := hasDerivAt_const _ _
  hasDerivAt_ψR_x _ _ _ := hasDerivAt_const _ _
  hasDerivAt_ψxR_x _ _ _ := hasDerivAt_const _ _
  hasDerivAt_ψtR_x _ _ _ := hasDerivAt_const _ _
  hasDerivAt_wR_t _ _ _ := hasDerivAt_const _ _
  hasDerivAt_wtR_t _ _ _ := hasDerivAt_const _ _
  hasDerivAt_wxR_t _ _ _ := hasDerivAt_const _ _
  hasDerivAt_ψR_t _ _ _ := hasDerivAt_const _ _
  hasDerivAt_ψtR_t _ _ _ := hasDerivAt_const _ _
  hasDerivAt_ψxR_t _ _ _ := hasDerivAt_const _ _
  continuousOn_wxL := continuousOn_const
  continuousOn_wtL := continuousOn_const
  continuousOn_wxtL := continuousOn_const
  continuousOn_wttL := continuousOn_const
  continuousOn_ψL := continuousOn_const
  continuousOn_ψxL := continuousOn_const
  continuousOn_ψtL := continuousOn_const
  continuousOn_ψxtL := continuousOn_const
  continuousOn_ψttL := continuousOn_const
  continuousOn_wxR := continuousOn_const
  continuousOn_wtR := continuousOn_const
  continuousOn_wxtR := continuousOn_const
  continuousOn_wttR := continuousOn_const
  continuousOn_ψR := continuousOn_const
  continuousOn_ψxR := continuousOn_const
  continuousOn_ψtR := continuousOn_const
  continuousOn_ψxtR := continuousOn_const
  continuousOn_ψttR := continuousOn_const
  pde_wL _ _ _ := by ring
  pde_ψL _ _ _ := by ring
  pde_wR _ _ _ := by ring
  pde_ψR _ _ _ := by ring
  bc_w_zero _ := rfl
  bc_ψx_zero _ := rfl
  bc_w_length _ := rfl
  bc_ψx_length _ := rfl
  ifc_w _ := rfl
  ifc_ψ _ := rfl
  ifc_ψx _ := rfl
  ifc_force _ := by ring

noncomputable section

/-- Left-span mechanical energy density at `(x, t)`. -/
def energyDensityL (sol : ClassicalBeamSolution P F₀) (x t : ℝ) : ℝ :=
  (P.linearDensity * sol.wtL x t ^ 2 + P.rotaryInertia * sol.ψtL x t ^ 2 +
    P.bendingStiffness * sol.ψxL x t ^ 2 +
    P.shearStiffness * (sol.wxL x t - sol.ψL x t) ^ 2) / 2

/-- Right-span mechanical energy density at `(x, t)`. -/
def energyDensityR (sol : ClassicalBeamSolution P F₀) (x t : ℝ) : ℝ :=
  (P.linearDensity * sol.wtR x t ^ 2 + P.rotaryInertia * sol.ψtR x t ^ 2 +
    P.bendingStiffness * sol.ψxR x t ^ 2 +
    P.shearStiffness * (sol.wxR x t - sol.ψR x t) ^ 2) / 2

/-- Time derivative of the left-span mechanical energy density at `(x, t)`. -/
def energyDensityDtL (sol : ClassicalBeamSolution P F₀) (x t : ℝ) : ℝ :=
  P.linearDensity * sol.wtL x t * sol.wttL x t + P.rotaryInertia * sol.ψtL x t * sol.ψttL x t +
    P.bendingStiffness * sol.ψxL x t * sol.ψxtL x t +
    P.shearStiffness * (sol.wxL x t - sol.ψL x t) * (sol.wxtL x t - sol.ψtL x t)

/-- Time derivative of the right-span mechanical energy density at `(x, t)`. -/
def energyDensityDtR (sol : ClassicalBeamSolution P F₀) (x t : ℝ) : ℝ :=
  P.linearDensity * sol.wtR x t * sol.wttR x t + P.rotaryInertia * sol.ψtR x t * sol.ψttR x t +
    P.bendingStiffness * sol.ψxR x t * sol.ψxtR x t +
    P.shearStiffness * (sol.wxR x t - sol.ψR x t) * (sol.wxtR x t - sol.ψtR x t)

/-- Total mechanical energy `\mathcal{W}(t)` of the beam-shaker system (`Preprint.tex:156`). -/
@[expose] def totalEnergy (sol : ClassicalBeamSolution P F₀) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..P.shakerPos, sol.energyDensityL x t) +
    (∫ x in P.shakerPos..P.length, sol.energyDensityR x t) +
    (P.shakerMass * sol.wtL P.shakerPos t ^ 2 +
      P.springStiffness * sol.wL P.shakerPos t ^ 2) / 2

theorem totalEnergy_def (sol : ClassicalBeamSolution P F₀) (t : ℝ) :
    sol.totalEnergy t =
      (∫ x in (0 : ℝ)..P.shakerPos, sol.energyDensityL x t) +
        (∫ x in P.shakerPos..P.length, sol.energyDensityR x t) +
        (P.shakerMass * sol.wtL P.shakerPos t ^ 2 +
          P.springStiffness * sol.wL P.shakerPos t ^ 2) / 2 :=
  rfl

private lemma hasDerivAt_energyDensityL (sol : ClassicalBeamSolution P F₀)
    {x : ℝ} (hx : x ∈ Icc 0 P.shakerPos) (t : ℝ) :
    HasDerivAt (fun s ↦ sol.energyDensityL x s) (sol.energyDensityDtL x t) t := by
  unfold energyDensityL energyDensityDtL
  have h1 := ((sol.hasDerivAt_wtL_t x hx t).pow 2).const_mul P.linearDensity
  have h2 := ((sol.hasDerivAt_ψtL_t x hx t).pow 2).const_mul P.rotaryInertia
  have h3 := ((sol.hasDerivAt_ψxL_t x hx t).pow 2).const_mul P.bendingStiffness
  have h4 := (((sol.hasDerivAt_wxL_t x hx t).sub (sol.hasDerivAt_ψL_t x hx t)).pow 2).const_mul
    P.shearStiffness
  convert (((h1.add h2).add h3).add h4).div_const 2 using 1
  dsimp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  ring

private lemma hasDerivAt_energyDensityR (sol : ClassicalBeamSolution P F₀)
    {x : ℝ} (hx : x ∈ Icc P.shakerPos P.length) (t : ℝ) :
    HasDerivAt (fun s ↦ sol.energyDensityR x s) (sol.energyDensityDtR x t) t := by
  unfold energyDensityR energyDensityDtR
  have h1 := ((sol.hasDerivAt_wtR_t x hx t).pow 2).const_mul P.linearDensity
  have h2 := ((sol.hasDerivAt_ψtR_t x hx t).pow 2).const_mul P.rotaryInertia
  have h3 := ((sol.hasDerivAt_ψxR_t x hx t).pow 2).const_mul P.bendingStiffness
  have h4 := (((sol.hasDerivAt_wxR_t x hx t).sub (sol.hasDerivAt_ψR_t x hx t)).pow 2).const_mul
    P.shearStiffness
  convert (((h1.add h2).add h3).add h4).div_const 2 using 1
  dsimp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  ring

private lemma continuousOn_to_continuousLinearMap {s : Set ℝ} (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (Function.uncurry fun t x ↦ f x t) (univ ×ˢ s)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1 (f p.2 p.1))
      (univ ×ˢ s) :=
  (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp_continuousOn hf

private lemma continuousOn_energyDensityL (sol : ClassicalBeamSolution P F₀) :
    ContinuousOn (Function.uncurry fun t x ↦ sol.energyDensityL x t)
      (univ ×ˢ Icc 0 P.shakerPos) := by
  have ht := ((sol.continuousOn_wtL.pow 2).const_mul P.linearDensity)
  have hψt := ((sol.continuousOn_ψtL.pow 2).const_mul P.rotaryInertia)
  have hψx := ((sol.continuousOn_ψxL.pow 2).const_mul P.bendingStiffness)
  have hsh := (((sol.continuousOn_wxL.sub sol.continuousOn_ψL).pow 2).const_mul P.shearStiffness)
  exact (((ht.add hψt).add hψx).add hsh).div_const 2

private lemma continuousOn_energyDensityR (sol : ClassicalBeamSolution P F₀) :
    ContinuousOn (Function.uncurry fun t x ↦ sol.energyDensityR x t)
      (univ ×ˢ Icc P.shakerPos P.length) := by
  have ht := ((sol.continuousOn_wtR.pow 2).const_mul P.linearDensity)
  have hψt := ((sol.continuousOn_ψtR.pow 2).const_mul P.rotaryInertia)
  have hψx := ((sol.continuousOn_ψxR.pow 2).const_mul P.bendingStiffness)
  have hsh := (((sol.continuousOn_wxR.sub sol.continuousOn_ψR).pow 2).const_mul P.shearStiffness)
  exact (((ht.add hψt).add hψx).add hsh).div_const 2

private lemma continuousOn_energyDensityDtL (sol : ClassicalBeamSolution P F₀) :
    ContinuousOn (Function.uncurry fun t x ↦ sol.energyDensityDtL x t)
      (univ ×ˢ Icc 0 P.shakerPos) := by
  have h1 := (sol.continuousOn_wtL.const_mul P.linearDensity).mul sol.continuousOn_wttL
  have h2 := (sol.continuousOn_ψtL.const_mul P.rotaryInertia).mul sol.continuousOn_ψttL
  have h3 := (sol.continuousOn_ψxL.const_mul P.bendingStiffness).mul sol.continuousOn_ψxtL
  have h4 := ((sol.continuousOn_wxL.sub sol.continuousOn_ψL).const_mul P.shearStiffness).mul
    (sol.continuousOn_wxtL.sub sol.continuousOn_ψtL)
  exact ((h1.add h2).add h3).add h4

private lemma continuousOn_energyDensityDtR (sol : ClassicalBeamSolution P F₀) :
    ContinuousOn (Function.uncurry fun t x ↦ sol.energyDensityDtR x t)
      (univ ×ˢ Icc P.shakerPos P.length) := by
  have h1 := (sol.continuousOn_wtR.const_mul P.linearDensity).mul sol.continuousOn_wttR
  have h2 := (sol.continuousOn_ψtR.const_mul P.rotaryInertia).mul sol.continuousOn_ψttR
  have h3 := (sol.continuousOn_ψxR.const_mul P.bendingStiffness).mul sol.continuousOn_ψxtR
  have h4 := ((sol.continuousOn_wxR.sub sol.continuousOn_ψR).const_mul P.shearStiffness).mul
    (sol.continuousOn_wxtR.sub sol.continuousOn_ψtR)
  exact ((h1.add h2).add h3).add h4

private lemma hasDerivAt_integral_energyDensityL (sol : ClassicalBeamSolution P F₀) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..P.shakerPos, sol.energyDensityL x s)
      (∫ x in (0 : ℝ)..P.shakerPos, sol.energyDensityDtL x t) t := by
  have h0_le : (0 : ℝ) ≤ P.shakerPos := le_of_lt P.shakerPos_pos
  have hcont := continuousOn_to_continuousLinearMap (fun x s ↦ sol.energyDensityDtL x s)
    sol.continuousOn_energyDensityDtL
  have hf : HasFDerivAt
      (fun s ↦ ∫ x in Ioc (0 : ℝ) P.shakerPos, sol.energyDensityL x s)
      (∫ x in Ioc (0 : ℝ) P.shakerPos, fderiv ℝ (fun y ↦ sol.energyDensityL x y) t) t := by
    refine hasFDerivAt_integral_of_continuousOn_fderiv
      (𝕜 := ℝ) (μ := volume) (x₀ := t) (u := univ) Filter.univ_mem
      isCompact_Icc measurableSet_Ioc measure_Ioc_lt_top.ne Ioc_subset_Icc_self
      sol.continuousOn_energyDensityL
      (fun x hx s _ ↦ (sol.hasDerivAt_energyDensityL hx s).differentiableAt.differentiableWithinAt)
      ?_
    refine hcont.congr fun p hp ↦ ?_
    exact (sol.hasDerivAt_energyDensityL hp.2 p.1).hasFDerivAt.fderiv
  have hf_eq :
      (∫ x in Ioc (0 : ℝ) P.shakerPos, fderiv ℝ (fun y ↦ sol.energyDensityL x y) t) =
        ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
          (∫ x in Ioc (0 : ℝ) P.shakerPos, sol.energyDensityDtL x t) := by
    have hcongr : EqOn (fun x ↦ fderiv ℝ (fun y ↦ sol.energyDensityL x y) t)
        (fun x ↦ ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1 (sol.energyDensityDtL x t))
        (Ioc 0 P.shakerPos) := by
      intro x hx
      exact (sol.hasDerivAt_energyDensityL (Ioc_subset_Icc_self hx) t).hasFDerivAt.fderiv
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
    have hint : IntegrableOn (fun x ↦ sol.energyDensityDtL x t) (Ioc 0 P.shakerPos) volume := by
      refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
      exact sol.continuousOn_energyDensityDtL.comp
        (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨mem_univ _, hx⟩
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).integral_comp_comm hint
  rw [hf_eq] at hf
  have hd : HasDerivAt (fun s ↦ ∫ x in Ioc (0 : ℝ) P.shakerPos, sol.energyDensityL x s)
      (∫ x in Ioc (0 : ℝ) P.shakerPos, sol.energyDensityDtL x t) t := by
    simpa using hf.hasDerivAt
  simpa only [intervalIntegral.integral_of_le h0_le] using hd

private lemma hasDerivAt_integral_energyDensityR (sol : ClassicalBeamSolution P F₀) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x in P.shakerPos..P.length, sol.energyDensityR x s)
      (∫ x in P.shakerPos..P.length, sol.energyDensityDtR x t) t := by
  have hl_le : P.shakerPos ≤ P.length := le_of_lt P.shakerPos_lt_length
  have hcont := continuousOn_to_continuousLinearMap (fun x s ↦ sol.energyDensityDtR x s)
    sol.continuousOn_energyDensityDtR
  have hf : HasFDerivAt
      (fun s ↦ ∫ x in Ioc P.shakerPos P.length, sol.energyDensityR x s)
      (∫ x in Ioc P.shakerPos P.length, fderiv ℝ (fun y ↦ sol.energyDensityR x y) t) t := by
    refine hasFDerivAt_integral_of_continuousOn_fderiv
      (𝕜 := ℝ) (μ := volume) (x₀ := t) (u := univ) Filter.univ_mem
      isCompact_Icc measurableSet_Ioc measure_Ioc_lt_top.ne Ioc_subset_Icc_self
      sol.continuousOn_energyDensityR
      (fun x hx s _ ↦ (sol.hasDerivAt_energyDensityR hx s).differentiableAt.differentiableWithinAt)
      ?_
    refine hcont.congr fun p hp ↦ ?_
    exact (sol.hasDerivAt_energyDensityR hp.2 p.1).hasFDerivAt.fderiv
  have hf_eq :
      (∫ x in Ioc P.shakerPos P.length, fderiv ℝ (fun y ↦ sol.energyDensityR x y) t) =
        ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
          (∫ x in Ioc P.shakerPos P.length, sol.energyDensityDtR x t) := by
    have hcongr : EqOn (fun x ↦ fderiv ℝ (fun y ↦ sol.energyDensityR x y) t)
        (fun x ↦ ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1 (sol.energyDensityDtR x t))
        (Ioc P.shakerPos P.length) := by
      intro x hx
      exact (sol.hasDerivAt_energyDensityR (Ioc_subset_Icc_self hx) t).hasFDerivAt.fderiv
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
    have hint : IntegrableOn (fun x ↦ sol.energyDensityDtR x t)
        (Ioc P.shakerPos P.length) volume := by
      refine ContinuousOn.integrableOn_Icc ?_ |>.mono_set Ioc_subset_Icc_self
      exact sol.continuousOn_energyDensityDtR.comp
        (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨mem_univ _, hx⟩
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).integral_comp_comm hint
  rw [hf_eq] at hf
  have hd : HasDerivAt (fun s ↦ ∫ x in Ioc P.shakerPos P.length, sol.energyDensityR x s)
      (∫ x in Ioc P.shakerPos P.length, sol.energyDensityDtR x t) t := by
    simpa using hf.hasDerivAt
  simpa only [intervalIntegral.integral_of_le hl_le] using hd

private lemma energyDensityDtL_eq_flux_deriv (sol : ClassicalBeamSolution P F₀)
    {x : ℝ} (hx : x ∈ Icc 0 P.shakerPos) (t : ℝ) :
    HasDerivAt
      (fun y ↦ P.shearStiffness * (sol.wxL y t - sol.ψL y t) * sol.wtL y t +
        P.bendingStiffness * sol.ψxL y t * sol.ψtL y t)
      (sol.energyDensityDtL x t) x := by
  have hd1 := (((sol.hasDerivAt_wxL_x x hx t).sub (sol.hasDerivAt_ψL_x x hx t)).const_mul
    P.shearStiffness).mul (sol.hasDerivAt_wtL_x x hx t)
  have hd2 := ((sol.hasDerivAt_ψxL_x x hx t).const_mul P.bendingStiffness).mul
    (sol.hasDerivAt_ψtL_x x hx t)
  convert hd1.add hd2 using 1
  dsimp only [Pi.sub_apply, Pi.mul_apply]
  have hw := sol.pde_wL x hx t
  have hψ := sol.pde_ψL x hx t
  unfold energyDensityDtL
  linear_combination sol.wtL x t * hw + sol.ψtL x t * hψ

private lemma energyDensityDtR_eq_flux_deriv (sol : ClassicalBeamSolution P F₀)
    {x : ℝ} (hx : x ∈ Icc P.shakerPos P.length) (t : ℝ) :
    HasDerivAt
      (fun y ↦ P.shearStiffness * (sol.wxR y t - sol.ψR y t) * sol.wtR y t +
        P.bendingStiffness * sol.ψxR y t * sol.ψtR y t)
      (sol.energyDensityDtR x t) x := by
  have hd1 := (((sol.hasDerivAt_wxR_x x hx t).sub (sol.hasDerivAt_ψR_x x hx t)).const_mul
    P.shearStiffness).mul (sol.hasDerivAt_wtR_x x hx t)
  have hd2 := ((sol.hasDerivAt_ψxR_x x hx t).const_mul P.bendingStiffness).mul
    (sol.hasDerivAt_ψtR_x x hx t)
  convert hd1.add hd2 using 1
  dsimp only [Pi.sub_apply, Pi.mul_apply]
  have hw := sol.pde_wR x hx t
  have hψ := sol.pde_ψR x hx t
  unfold energyDensityDtR
  linear_combination sol.wtR x t * hw + sol.ψtR x t * hψ

/-- Exact power balance identity along classical trajectories of eqs. (2.1)–(2.4):
`\dot{\mathcal{W}}(t) = F₀(t) \dot{w}(\ell₀, t) - d \dot{w}(\ell₀, t)^2`. -/
theorem hasDerivAt_totalEnergy (sol : ClassicalBeamSolution P F₀) (t : ℝ) :
    HasDerivAt sol.totalEnergy
      (F₀ t * sol.wtL P.shakerPos t - P.dampingCoeff * sol.wtL P.shakerPos t ^ 2) t := by
  have h0_le_l0 : (0 : ℝ) ≤ P.shakerPos := le_of_lt P.shakerPos_pos
  have hl0_le_l : P.shakerPos ≤ P.length := le_of_lt P.shakerPos_lt_length
  have hIntL : HasDerivAt (fun s ↦ ∫ x in (0 : ℝ)..P.shakerPos, sol.energyDensityL x s)
      (∫ x in (0 : ℝ)..P.shakerPos, sol.energyDensityDtL x t) t :=
    sol.hasDerivAt_integral_energyDensityL t
  have hIntR : HasDerivAt (fun s ↦ ∫ x in P.shakerPos..P.length, sol.energyDensityR x s)
      (∫ x in P.shakerPos..P.length, sol.energyDensityDtR x t) t :=
    sol.hasDerivAt_integral_energyDensityR t
  have hDtIntL : IntervalIntegrable (fun x ↦ sol.energyDensityDtL x t) volume 0 P.shakerPos := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h0_le_l0]
    exact sol.continuousOn_energyDensityDtL.comp
      (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨mem_univ _, hx⟩
  have hDtIntR : IntervalIntegrable (fun x ↦ sol.energyDensityDtR x t) volume
      P.shakerPos P.length := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hl0_le_l]
    exact sol.continuousOn_energyDensityDtR.comp
      (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨mem_univ _, hx⟩
  have hftcL :
      (∫ x in (0 : ℝ)..P.shakerPos, sol.energyDensityDtL x t) =
        (P.shearStiffness * (sol.wxL P.shakerPos t - sol.ψL P.shakerPos t) *
            sol.wtL P.shakerPos t +
          P.bendingStiffness * sol.ψxL P.shakerPos t * sol.ψtL P.shakerPos t) -
        (P.shearStiffness * (sol.wxL 0 t - sol.ψL 0 t) * sol.wtL 0 t +
          P.bendingStiffness * sol.ψxL 0 t * sol.ψtL 0 t) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y ↦ P.shearStiffness * (sol.wxL y t - sol.ψL y t) * sol.wtL y t +
        P.bendingStiffness * sol.ψxL y t * sol.ψtL y t)
      (fun x hx ↦ ?_) hDtIntL
    rw [uIcc_of_le h0_le_l0] at hx
    exact sol.energyDensityDtL_eq_flux_deriv hx t
  have hftcR :
      (∫ x in P.shakerPos..P.length, sol.energyDensityDtR x t) =
        (P.shearStiffness * (sol.wxR P.length t - sol.ψR P.length t) * sol.wtR P.length t +
          P.bendingStiffness * sol.ψxR P.length t * sol.ψtR P.length t) -
        (P.shearStiffness * (sol.wxR P.shakerPos t - sol.ψR P.shakerPos t) *
            sol.wtR P.shakerPos t +
          P.bendingStiffness * sol.ψxR P.shakerPos t * sol.ψtR P.shakerPos t) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y ↦ P.shearStiffness * (sol.wxR y t - sol.ψR y t) * sol.wtR y t +
        P.bendingStiffness * sol.ψxR y t * sol.ψtR y t)
      (fun x hx ↦ ?_) hDtIntR
    rw [uIcc_of_le hl0_le_l] at hx
    exact sol.energyDensityDtR_eq_flux_deriv hx t
  have hwt0 : sol.wtL 0 t = 0 := by
    have h1 := sol.hasDerivAt_wL_t 0 ⟨le_rfl, h0_le_l0⟩ t
    have h2 : HasDerivAt (fun s ↦ sol.wL 0 s) 0 t := by
      simpa [sol.bc_w_zero] using hasDerivAt_const t (0 : ℝ)
    exact h1.unique h2
  have hwtl : sol.wtR P.length t = 0 := by
    have h1 := sol.hasDerivAt_wR_t P.length ⟨hl0_le_l, le_rfl⟩ t
    have h2 : HasDerivAt (fun s ↦ sol.wR P.length s) 0 t := by
      simpa [sol.bc_w_length] using hasDerivAt_const t (0 : ℝ)
    exact h1.unique h2
  have hwt_ifc : sol.wtL P.shakerPos t = sol.wtR P.shakerPos t := by
    have h1 := sol.hasDerivAt_wL_t P.shakerPos ⟨h0_le_l0, le_rfl⟩ t
    have h2 := sol.hasDerivAt_wR_t P.shakerPos ⟨le_rfl, hl0_le_l⟩ t
    have hfun : (fun s ↦ sol.wL P.shakerPos s) = (fun s ↦ sol.wR P.shakerPos s) :=
      funext sol.ifc_w
    rw [hfun] at h1
    exact h1.unique h2
  have hψt_ifc : sol.ψtL P.shakerPos t = sol.ψtR P.shakerPos t := by
    have h1 := sol.hasDerivAt_ψL_t P.shakerPos ⟨h0_le_l0, le_rfl⟩ t
    have h2 := sol.hasDerivAt_ψR_t P.shakerPos ⟨le_rfl, hl0_le_l⟩ t
    have hfun : (fun s ↦ sol.ψL P.shakerPos s) = (fun s ↦ sol.ψR P.shakerPos s) :=
      funext sol.ifc_ψ
    rw [hfun] at h1
    exact h1.unique h2
  have hshaker :
      HasDerivAt (fun s ↦ (P.shakerMass * sol.wtL P.shakerPos s ^ 2 +
          P.springStiffness * sol.wL P.shakerPos s ^ 2) / 2)
        (P.shakerMass * sol.wtL P.shakerPos t * sol.wttL P.shakerPos t +
          P.springStiffness * sol.wL P.shakerPos t * sol.wtL P.shakerPos t) t := by
    have hm := ((sol.hasDerivAt_wtL_t P.shakerPos ⟨h0_le_l0, le_rfl⟩ t).pow 2).const_mul
      P.shakerMass
    have hϰ := ((sol.hasDerivAt_wL_t P.shakerPos ⟨h0_le_l0, le_rfl⟩ t).pow 2).const_mul
      P.springStiffness
    convert (hm.add hϰ).div_const 2 using 1
    ring
  have hsum : HasDerivAt sol.totalEnergy
      ((∫ x in (0 : ℝ)..P.shakerPos, sol.energyDensityDtL x t) +
        (∫ x in P.shakerPos..P.length, sol.energyDensityDtR x t) +
        (P.shakerMass * sol.wtL P.shakerPos t * sol.wttL P.shakerPos t +
          P.springStiffness * sol.wL P.shakerPos t * sol.wtL P.shakerPos t)) t := by
    have hsum' := (hIntL.add hIntR).add hshaker
    convert hsum' using 1
    funext s
    exact totalEnergy_def sol s
  convert hsum using 1
  have hF0 : F₀ t =
      P.shakerMass * sol.wttL P.shakerPos t + P.springStiffness * sol.wL P.shakerPos t +
      P.dampingCoeff * sol.wtL P.shakerPos t +
      P.shearStiffness * (sol.wxL P.shakerPos t - sol.wxR P.shakerPos t) := by
    linear_combination sol.ifc_force t
  rw [hF0, hftcL, hftcR, hwt0, hwtl, sol.bc_ψx_zero, sol.bc_ψx_length,
    sol.ifc_ψ, sol.ifc_ψx, hwt_ifc, hψt_ifc]
  ring

/-- Energy dissipation law (`Preprint.tex:157-158`): when `F₀ = 0`, the total mechanical energy
satisfies `\dot{\mathcal{W}}(t) = -d \dot{w}(\ell₀, t)^2 ≤ 0`. -/
theorem hasDerivAt_totalEnergy_unforced (sol : ClassicalBeamSolution P (fun _ ↦ 0)) (t : ℝ) :
    HasDerivAt sol.totalEnergy (-P.dampingCoeff * sol.wtL P.shakerPos t ^ 2) t ∧
      -P.dampingCoeff * sol.wtL P.shakerPos t ^ 2 ≤ 0 := by
  refine ⟨?_, ?_⟩
  · simpa using sol.hasDerivAt_totalEnergy t
  · have hd : 0 ≤ P.dampingCoeff := le_of_lt P.dampingCoeff_pos
    have hsq : 0 ≤ sol.wtL P.shakerPos t ^ 2 := sq_nonneg _
    nlinarith

/-- Transversal deflection output `y₁(t) = w(ℓₖ, t)` (`Preprint.tex:162`). -/
def output₁ (sol : ClassicalBeamSolution P F₀) (t : ℝ) : ℝ :=
  if P.sensorPos ≤ P.shakerPos then sol.wL P.sensorPos t else sol.wR P.sensorPos t

/-- Mechanical curvature output `y₂(t) = ψ'(ℓₖ, t)` (`Preprint.tex:164`). -/
def output₂ (sol : ClassicalBeamSolution P F₀) (t : ℝ) : ℝ :=
  if P.sensorPos ≤ P.shakerPos then sol.ψxL P.sensorPos t else sol.ψxR P.sensorPos t

end

end ClassicalBeamSolution

/-- Frequency-domain spatial boundary-value problem (eqs. (2.5)–(2.7)) at Laplace parameter `s ∈ ℂ`
and scalar input `U ∈ ℂ`. -/
structure LaplaceBVP (P : TimoshenkoBeamParams) (s U : ℂ) where
  /-- Left-span Laplace deflection `W(x, s)` on `[0, ℓ₀]`. -/
  wL : ℝ → ℂ
  /-- Left-span derivative `W'(x, s)` on `[0, ℓ₀]`. -/
  wxL : ℝ → ℂ
  /-- Left-span second derivative `W''(x, s)` on `[0, ℓ₀]`. -/
  wxxL : ℝ → ℂ
  /-- Left-span Laplace rotation `Ψ(x, s)` on `[0, ℓ₀]`. -/
  ψL : ℝ → ℂ
  /-- Left-span derivative `Ψ'(x, s)` on `[0, ℓ₀]`. -/
  ψxL : ℝ → ℂ
  /-- Left-span second derivative `Ψ''(x, s)` on `[0, ℓ₀]`. -/
  ψxxL : ℝ → ℂ
  /-- Right-span Laplace deflection `W(x, s)` on `[ℓ₀, ℓ]`. -/
  wR : ℝ → ℂ
  /-- Right-span derivative `W'(x, s)` on `[ℓ₀, ℓ]`. -/
  wxR : ℝ → ℂ
  /-- Right-span second derivative `W''(x, s)` on `[ℓ₀, ℓ]`. -/
  wxxR : ℝ → ℂ
  /-- Right-span Laplace rotation `Ψ(x, s)` on `[ℓ₀, ℓ]`. -/
  ψR : ℝ → ℂ
  /-- Right-span derivative `Ψ'(x, s)` on `[ℓ₀, ℓ]`. -/
  ψxR : ℝ → ℂ
  /-- Right-span second derivative `Ψ''(x, s)` on `[ℓ₀, ℓ]`. -/
  ψxxR : ℝ → ℂ
  hasDerivAt_wL : ∀ x ∈ Icc 0 P.shakerPos, HasDerivAt wL (wxL x) x
  hasDerivAt_wxL : ∀ x ∈ Icc 0 P.shakerPos, HasDerivAt wxL (wxxL x) x
  hasDerivAt_ψL : ∀ x ∈ Icc 0 P.shakerPos, HasDerivAt ψL (ψxL x) x
  hasDerivAt_ψxL : ∀ x ∈ Icc 0 P.shakerPos, HasDerivAt ψxL (ψxxL x) x
  hasDerivAt_wR : ∀ x ∈ Icc P.shakerPos P.length, HasDerivAt wR (wxR x) x
  hasDerivAt_wxR : ∀ x ∈ Icc P.shakerPos P.length, HasDerivAt wxR (wxxR x) x
  hasDerivAt_ψR : ∀ x ∈ Icc P.shakerPos P.length, HasDerivAt ψR (ψxR x) x
  hasDerivAt_ψxR : ∀ x ∈ Icc P.shakerPos P.length, HasDerivAt ψxR (ψxxR x) x
  /-- First spatial ODE on `[0, ℓ₀]` (eq. (2.5)). -/
  ode_wL : ∀ x ∈ Icc 0 P.shakerPos,
    (P.shearStiffness : ℂ) * (wxxL x - ψxL x) - (P.linearDensity : ℂ) * s ^ 2 * wL x = 0
  /-- Second spatial ODE on `[0, ℓ₀]` (eq. (2.5)). -/
  ode_ψL : ∀ x ∈ Icc 0 P.shakerPos,
    (P.bendingStiffness : ℂ) * ψxxL x + (P.shearStiffness : ℂ) * (wxL x - ψL x) -
      (P.rotaryInertia : ℂ) * s ^ 2 * ψL x = 0
  /-- First spatial ODE on `[ℓ₀, ℓ]` (eq. (2.5)). -/
  ode_wR : ∀ x ∈ Icc P.shakerPos P.length,
    (P.shearStiffness : ℂ) * (wxxR x - ψxR x) - (P.linearDensity : ℂ) * s ^ 2 * wR x = 0
  /-- Second spatial ODE on `[ℓ₀, ℓ]` (eq. (2.5)). -/
  ode_ψR : ∀ x ∈ Icc P.shakerPos P.length,
    (P.bendingStiffness : ℂ) * ψxxR x + (P.shearStiffness : ℂ) * (wxR x - ψR x) -
      (P.rotaryInertia : ℂ) * s ^ 2 * ψR x = 0
  /-- Left boundary conditions (eq. (2.6)). -/
  bc_w_zero : wL 0 = 0
  bc_ψx_zero : ψxL 0 = 0
  /-- Right boundary conditions (eq. (2.6)). -/
  bc_w_length : wR P.length = 0
  bc_ψx_length : ψxR P.length = 0
  /-- Interface continuity at `ℓ₀` (eq. (2.7)). -/
  ifc_w : wL P.shakerPos = wR P.shakerPos
  ifc_ψ : ψL P.shakerPos = ψR P.shakerPos
  ifc_ψx : ψxL P.shakerPos = ψxR P.shakerPos
  /-- Interface force condition at `ℓ₀` (eq. (2.7)). -/
  ifc_force :
    (P.shearStiffness : ℂ) * (wxL P.shakerPos - wxR P.shakerPos) +
      ((P.shakerMass : ℂ) * s ^ 2 + (P.springStiffness : ℂ) +
        (P.dampingCoeff : ℂ) * s) * wL P.shakerPos = U

namespace LaplaceBVP

variable {P : TimoshenkoBeamParams} {s U : ℂ}

/-- Laplace-domain deflection output `Y₁(s) = W(ℓₖ, s)` (`Preprint.tex:307`). -/
noncomputable def output₁ (sol : LaplaceBVP P s U) : ℂ :=
  if P.sensorPos ≤ P.shakerPos then sol.wL P.sensorPos else sol.wR P.sensorPos

theorem output₁_def (sol : LaplaceBVP P s U) :
    sol.output₁ =
      if P.sensorPos ≤ P.shakerPos then sol.wL P.sensorPos else sol.wR P.sensorPos :=
  (by unfold output₁; rfl : sol.output₁ = _)

/-- Laplace-domain curvature output `Y₂(s) = Ψ'(ℓₖ, s)` (`Preprint.tex:307`). -/
noncomputable def output₂ (sol : LaplaceBVP P s U) : ℂ :=
  if P.sensorPos ≤ P.shakerPos then sol.ψxL P.sensorPos else sol.ψxR P.sensorPos

theorem output₂_def (sol : LaplaceBVP P s U) :
    sol.output₂ =
      if P.sensorPos ≤ P.shakerPos then sol.ψxL P.sensorPos else sol.ψxR P.sensorPos :=
  (by unfold output₂; rfl : sol.output₂ = _)

end LaplaceBVP

end Papers.arxiv_2607_15802

end
