module

/- Source paper attribution (adapted work):
   Adapted from: A. I. Komech, E. A. Kopylova, "On single-frequency asymptotics
   for the Maxwell-Bloch equations: pure states", arXiv:2603.17888 (2026-03-30),
   https://arxiv.org/abs/2603.17888v5. Copyright (c) 2026 A. I. Komech and
   E. A. Kopylova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties. Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.ODE.Averaging
public import Papers.arxiv_2603_17888.HopfReduction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Maxwell--Bloch Interaction Picture and Quasiperiodic Averaged Equations

Formalization of Sections 3 (`\ref{syst}`--`\ref{aveq}`) and 4 (Remark `\ref{runif}` and Section
4.3) of A. I. Komech and E. A. Kopylova, *On single-frequency asymptotics for the Maxwell--Bloch
equations: pure states* (`arXiv:2603.17888v5`, 2026-03-30):

1. **Interaction picture (`\ref{intr}`--`\ref{P1}`)**:
   complex rotating frames `rotComplex`, `rotPair`, `unrotPair`, Euclidean `(0, 1)`-plane rotation
   `xyRot`, parameter-independent interaction fields `northIntF`, `northIntG`, `northIntField`,
   `southIntField`, and `sphereIntField` invariant under `MBEParams.withRatio`, plus ODE pullback
   theorems from `northReducedField`, `southReducedField`, and `sphereMBEField`.
2. **Quasiperiodic Cesàro averages (`\ref{Apav}`--`\ref{aveq}`, Remark `\ref{runif}`)**:
   resonant averaged fields `avgResF`, `avgResG`, `avgResField`, `avgSouthField`, `avgSphereField`,
   non-resonant field `avgNonResF`, `U(1)` equivariance (`\ref{runif}`), exponential decay for
   `avgNonResF` (`\ref{avrnr2}`), explicit Lipschitz bounds on bounded sets, and the resonant
   pumping Cesàro average `pumping_cesaro_tendsto` (`\ref{Apav}`).

## Main declarations

- **Interaction picture**: `rotComplex`, `rotPair`, `unrotPair`, `xyRot`, `xyRot_mem_sphere`,
  `northStereoOfSphere_xyRot`, `southStereoOfSphere_xyRot`, `northIntF`, `northIntG`,
  `northIntField`, `southIntField`, `sphereIntField`, `hasDerivWithinAt_northInt_of_northReduced`,
  `hasDerivWithinAt_southInt_of_southReduced`, `hasDerivWithinAt_sphereInt_of_sphereMBE`.
- **Averaged fields, Lipschitz, & pumping average**: `avgResF`, `avgResG`, `avgResField`,
  `avgSouthField`, `avgSphereField`, `avgNonResF`, `avgResField_rot`, `avgSouthField_rot`,
  `avgSphereField_rot`, `hasDerivWithinAt_avgResField_rot`,
  `eq_exp_mul_of_hasDerivWithinAt_avgNonResF`, `lipschitzWith_avgResF`,
  `lipschitzOnWith_avgResField`, `lipschitzOnWith_avgSouthField`, `lipschitzOnWith_avgSphereField`,
  `lipschitzOnWith_northIntField`, `lipschitzOnWith_southIntField`,
  `lipschitzOnWith_sphereIntField`, `IntTrigIdx`, `intTrigFreq`, `intTrigFreq_ne_zero`,
  `pumping_cesaro_tendsto`.

## Source correspondence

- `\label{intr}`, `\label{P1}`:
  `rotComplex`, `rotPair`, `xyRot`, `northIntF`, `northIntG`, `northIntField`, `southIntField`,
  `sphereIntField`, `hasDerivWithinAt_northInt_of_northReduced`,
  `hasDerivWithinAt_southInt_of_southReduced`, `hasDerivWithinAt_sphereInt_of_sphereMBE`.
- `\label{Apav}`, `\label{aveq}`:
  `pumping_cesaro_tendsto`, `avgResF`, `avgResG`, `avgResField`, `avgSouthField`, `avgSphereField`,
  `avgNonResF`, `eq_exp_mul_of_hasDerivWithinAt_avgNonResF`.
- `\label{runif}`: `avgResField_rot`, `avgSouthField_rot`, `avgSphereField_rot`,
  `hasDerivWithinAt_avgResField_rot`.

## Formalization Notes

None (uses the corrected `\ref{ItS1s}` South Pole sign from `HopfReduction`).
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set Topology
open scoped ComplexConjugate NNReal

namespace Papers.arxiv_2603_17888

/-! ### 1. Interaction Picture Rotations (`rotComplex`, `rotPair`, `xyRot`) -/

section Rotations

/-- Complex rotating-frame action `z ↦ e^{i ω t} z` (`\ref{intr}`). -/
noncomputable def rotComplex (ω t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * z

lemma rotComplex_def (ω t : ℝ) (z : ℂ) :
    rotComplex ω t z = Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * z := rfl
@[simp, grind =] theorem rotComplex_zero (ω : ℝ) (z : ℂ) : rotComplex ω 0 z = z := by
  simp [rotComplex_def]
@[simp, grind =] theorem rotComplex_add (ω t₁ t₂ : ℝ) (z : ℂ) :
    rotComplex ω (t₁ + t₂) z = rotComplex ω t₁ (rotComplex ω t₂ z) := by
  simp only [rotComplex_def, Complex.ofReal_add, mul_add, Complex.exp_add, mul_assoc]
@[simp, grind =] theorem rotComplex_neg_cancel (ω t : ℝ) (z : ℂ) :
    rotComplex ω (-t) (rotComplex ω t z) = z := by
  rw [← rotComplex_add, neg_add_cancel, rotComplex_zero]
@[simp, grind =] theorem rotComplex_cancel_neg (ω t : ℝ) (z : ℂ) :
    rotComplex ω t (rotComplex ω (-t) z) = z := by
  rw [← rotComplex_add, add_neg_cancel, rotComplex_zero]
@[simp, grind =] theorem norm_rotComplex (ω t : ℝ) (z : ℂ) : ‖rotComplex ω t z‖ = ‖z‖ := by
  rw [rotComplex_def, norm_mul, show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Pair rotating-frame map `(M, Q) ↦ (e^{i Ω t} M, e^{i ω t} Q)` (`\ref{intr}`). -/
noncomputable def rotPair (P : MBEParams) (t : ℝ) (M Q : ℂ) : ℂ × ℂ :=
  (rotComplex P.Ω t M, rotComplex P.ω t Q)
/-- Inverse pair rotating-frame map `(𝔐, 𝔔) ↦ (e^{-i Ω t} 𝔐, e^{-i ω t} 𝔔)`. -/
noncomputable def unrotPair (P : MBEParams) (t : ℝ) (M Q : ℂ) : ℂ × ℂ :=
  (rotComplex P.Ω (-t) M, rotComplex P.ω (-t) Q)
@[simp, grind =] theorem unrotPair_rotPair (P : MBEParams) (t : ℝ) (M Q : ℂ) :
    unrotPair P t (rotPair P t M Q).1 (rotPair P t M Q).2 = (M, Q) := by simp [rotPair, unrotPair]
@[simp, grind =] theorem rotPair_unrotPair (P : MBEParams) (t : ℝ) (M Q : ℂ) :
    rotPair P t (unrotPair P t M Q).1 (unrotPair P t M Q).2 = (M, Q) := by simp [rotPair, unrotPair]

theorem hasDerivWithinAt_rotComplex_mul {f : ℝ → ℂ} {f' : ℂ} {s : Set ℝ} {r t : ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun τ ↦ rotComplex r τ (f τ))
      (Complex.I * (r : ℂ) * rotComplex r t (f t) + rotComplex r t f') s t := by
  have he : HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (r : ℂ) * (τ : ℂ)))
      (Complex.I * (r : ℂ) * Complex.exp (Complex.I * (r : ℂ) * (t : ℂ))) t := by
    simpa [mul_comm] using (((hasDerivAt_id t).ofReal_comp).const_mul (Complex.I * (r : ℂ))).cexp
  refine (he.hasDerivWithinAt.mul hf).congr_deriv ?_; simp only [rotComplex_def]; ring

/-- Euclidean `(y 0, y 1)`-plane rotation by `+ω t` fixing `y 2`. -/
noncomputable def xyRot (ω t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos (ω * t) * y 0 - Real.sin (ω * t) * y 1,
    Real.sin (ω * t) * y 0 + Real.cos (ω * t) * y 1, y 2]
lemma xyRot_def (ω t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : xyRot ω t y =
    WithLp.toLp 2 ![Real.cos (ω * t) * y 0 - Real.sin (ω * t) * y 1,
      Real.sin (ω * t) * y 0 + Real.cos (ω * t) * y 1, y 2] := rfl
@[simp, grind =] theorem xyRot_apply_zero (ω t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    xyRot ω t y 0 = Real.cos (ω * t) * y 0 - Real.sin (ω * t) * y 1 := rfl
@[simp, grind =] theorem xyRot_apply_one (ω t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    xyRot ω t y 1 = Real.sin (ω * t) * y 0 + Real.cos (ω * t) * y 1 := rfl
@[simp, grind =] theorem xyRot_apply_two (ω t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    xyRot ω t y 2 = y 2 := rfl
@[simp, grind =] theorem xyRot_zero (ω : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : xyRot ω 0 y = y := by
  ext i; fin_cases i <;> simp [xyRot_def]
theorem xyRot_add (ω t₁ t₂ : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    xyRot ω (t₁ + t₂) y = xyRot ω t₁ (xyRot ω t₂ y) := by
  ext i; fin_cases i <;> simp [xyRot_def, mul_add, Real.cos_add, Real.sin_add]
  · ring
  · ring
@[simp, grind =] theorem xyRot_neg_cancel (ω t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    xyRot ω (-t) (xyRot ω t y) = y := by rw [← xyRot_add, neg_add_cancel, xyRot_zero]
@[simp, grind =] theorem xyRot_cancel_neg (ω t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    xyRot ω t (xyRot ω (-t) y) = y := by rw [← xyRot_add, add_neg_cancel, xyRot_zero]
@[simp, grind =] theorem norm_xyRot (ω t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    ‖xyRot ω t y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [xyRot_apply_zero, xyRot_apply_one, xyRot_apply_two]
  calc _ = (Real.sin (ω * t) ^ 2 + Real.cos (ω * t) ^ 2) * (y 0 ^ 2 + y 1 ^ 2) + y 2 ^ 2 := by ring
    _ = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_mul]
theorem xyRot_mem_sphere {ω t : ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    xyRot ω t y ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  simpa [mem_sphere_zero_iff_norm, norm_xyRot] using hy
theorem xyRot_add_vec (ω t : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    xyRot ω t (x + y) = xyRot ω t x + xyRot ω t y := by
  ext i; fin_cases i <;> simp [xyRot_def]
  · ring
  · ring
theorem xyRot_sub_vec (ω t : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    xyRot ω t (x - y) = xyRot ω t x - xyRot ω t y := by
  ext i; fin_cases i <;> simp [xyRot_def]
  · ring
  · ring
theorem xyRot_smul (ω t c : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    xyRot ω t (c • y) = c • xyRot ω t y := by
  ext i; fin_cases i <;> simp [xyRot_def]
  · ring
  · ring

/-- Continuous linear map realizing `xyRot ω t`. -/
noncomputable def xyRotCLM (ω t : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := xyRot ω t, map_add' := xyRot_add_vec ω t, map_smul' := fun c y ↦ xyRot_smul ω t c y }
@[simp, grind =] theorem xyRotCLM_apply (ω t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    xyRotCLM ω t y = xyRot ω t y := rfl

private lemma cexp_I_mul_eq_cos_add_I_sin (r t : ℝ) :
    Complex.exp (Complex.I * (r : ℂ) * (t : ℂ)) =
      (Real.cos (r * t) : ℂ) + Complex.I * (Real.sin (r * t) : ℂ) := by
  rw [show Complex.I * (r : ℂ) * (t : ℂ) = ((r * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

/-- Compatibility of `xyRot` with North Pole stereographic projection. -/
theorem northStereoOfSphere_xyRot (P : MBEParams) (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    northStereoOfSphere (xyRot P.ω t y) = rotComplex P.ω t (northStereoOfSphere y) := by
  rw [northStereoOfSphere_def, northStereoOfSphere_def, rotComplex_def,
    cexp_I_mul_eq_cos_add_I_sin, xyRot_apply_zero, xyRot_apply_one, xyRot_apply_two]
  push_cast; rw [mul_div_assoc']; congr 1
  apply Complex.ext <;> simp <;> ring

/-- Compatibility of `xyRot` with South Pole stereographic projection. -/
theorem southStereoOfSphere_xyRot (P : MBEParams) (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    southStereoOfSphere (xyRot P.ω t y) = rotComplex P.ω t (southStereoOfSphere y) := by
  rw [southStereoOfSphere_def, southStereoOfSphere_def, rotComplex_def,
    cexp_I_mul_eq_cos_add_I_sin, xyRot_apply_zero, xyRot_apply_one, xyRot_apply_two]
  push_cast; rw [mul_div_assoc']; congr 1
  apply Complex.ext <;> simp <;> ring

end Rotations

/-! ### 2. Interaction Vector Fields (`\ref{fg}`, `\ref{P1}`) and ODE Pullbacks -/

section InteractionFields

/-- Rescaled Maxwell interaction field `f_r` (`\ref{fg}`), independent of `p` at fixed `r`. -/
noncomputable def northIntF (P : MBEParams) (t : ℝ) (M Q : ℂ) : ℂ :=
  -Complex.I * Complex.exp (Complex.I * (P.Ω : ℂ) * (t : ℂ)) *
    ((P.γ₁ : ℂ) * ((rotComplex P.Ω (-t) M).im : ℂ) -
      (P.vka₁ : ℂ) * (((rotComplex P.ω (-t) Q).im / (‖Q‖ ^ 2 + 1) : ℝ) : ℂ))
lemma northIntF_def (P : MBEParams) (t : ℝ) (M Q : ℂ) : northIntF P t M Q =
    -Complex.I * Complex.exp (Complex.I * (P.Ω : ℂ) * (t : ℂ)) *
      ((P.γ₁ : ℂ) * ((rotComplex P.Ω (-t) M).im : ℂ) -
        (P.vka₁ : ℂ) * (((rotComplex P.ω (-t) Q).im / (‖Q‖ ^ 2 + 1) : ℝ) : ℂ)) := rfl

/-- Rescaled Bloch interaction vector field `g_r` (`\ref{fg}`), independent of `p` for fixed `r`. -/
noncomputable def northIntG (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (M Q : ℂ) : ℂ :=
  -(P.b₁ : ℂ) * Complex.exp (Complex.I * (P.ω : ℂ) * (t : ℂ)) *
    (((rotComplex P.Ω (-t) M).re + A_ext t : ℝ) : ℂ) *
    (Complex.exp (-2 * Complex.I * (P.ω : ℂ) * (t : ℂ)) * Q ^ 2 + 1)
lemma northIntG_def (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (M Q : ℂ) :
    northIntG P A_ext t M Q = -(P.b₁ : ℂ) * Complex.exp (Complex.I * (P.ω : ℂ) * (t : ℂ)) *
      (((rotComplex P.Ω (-t) M).re + A_ext t : ℝ) : ℂ) *
      (Complex.exp (-2 * Complex.I * (P.ω : ℂ) * (t : ℂ)) * Q ^ 2 + 1) := rfl

/-- Rescaled North Pole interaction vector field `v_r = (f_r, g_r)` (`\ref{perN}`, `\ref{fg}`). -/
noncomputable def northIntField (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (Y : ℂ × ℂ) : ℂ × ℂ :=
  (northIntF P t Y.1 Y.2, northIntG P A_ext t Y.1 Y.2)
lemma northIntField_def (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (Y : ℂ × ℂ) :
    northIntField P A_ext t Y = (northIntF P t Y.1 Y.2, northIntG P A_ext t Y.1 Y.2) := rfl
@[simp, grind =] lemma northIntField_fst (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (Y : ℂ × ℂ) :
    (northIntField P A_ext t Y).1 = northIntF P t Y.1 Y.2 := rfl
@[simp, grind =] lemma northIntField_snd (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (Y : ℂ × ℂ) :
    (northIntField P A_ext t Y).2 = northIntG P A_ext t Y.1 Y.2 := rfl

/-- Rescaled South Pole interaction vector field `(f_r, -g_r)` (Section 4.3). -/
noncomputable def southIntField (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (Y : ℂ × ℂ) : ℂ × ℂ :=
  (northIntF P t Y.1 Y.2, -northIntG P A_ext t Y.1 Y.2)
lemma southIntField_def (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (Y : ℂ × ℂ) :
    southIntField P A_ext t Y = (northIntF P t Y.1 Y.2, -northIntG P A_ext t Y.1 Y.2) := rfl
@[simp, grind =] lemma southIntField_fst (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (Y : ℂ × ℂ) :
    (southIntField P A_ext t Y).1 = northIntF P t Y.1 Y.2 := rfl
@[simp, grind =] lemma southIntField_snd (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (Y : ℂ × ℂ) :
    (southIntField P A_ext t Y).2 = -northIntG P A_ext t Y.1 Y.2 := rfl

/-- Global smooth interaction vector field on `ℂ × ℝ³`, independent of `p` for fixed `r`. -/
noncomputable def sphereIntField (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (M : ℂ)
    (z : EuclideanSpace ℝ (Fin 3)) : ℂ × EuclideanSpace ℝ (Fin 3) :=
  let φ := (rotComplex P.Ω (-t) M).re + A_ext t
  (-Complex.I * Complex.exp (Complex.I * (P.Ω : ℂ) * (t : ℂ)) *
    ((P.γ₁ : ℂ) * ((rotComplex P.Ω (-t) M).im : ℂ) - ((P.vka₁ / 2 : ℝ) : ℂ) *
      ((Real.cos (P.ω * t) * z 1 - Real.sin (P.ω * t) * z 0 : ℝ) : ℂ)),
   WithLp.toLp 2 ![2 * P.b₁ * φ * Real.cos (P.ω * t) * z 2,
     2 * P.b₁ * φ * Real.sin (P.ω * t) * z 2,
     -2 * P.b₁ * φ * (Real.cos (P.ω * t) * z 0 + Real.sin (P.ω * t) * z 1)])
lemma sphereIntField_def (P : MBEParams) (A_ext : ℝ → ℝ) (t : ℝ) (M : ℂ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    sphereIntField P A_ext t M z =
      (let φ := (rotComplex P.Ω (-t) M).re + A_ext t
       (-Complex.I * Complex.exp (Complex.I * (P.Ω : ℂ) * (t : ℂ)) *
          ((P.γ₁ : ℂ) * ((rotComplex P.Ω (-t) M).im : ℂ) - ((P.vka₁ / 2 : ℝ) : ℂ) *
            ((Real.cos (P.ω * t) * z 1 - Real.sin (P.ω * t) * z 0 : ℝ) : ℂ)),
        WithLp.toLp 2 ![2 * P.b₁ * φ * Real.cos (P.ω * t) * z 2,
          2 * P.b₁ * φ * Real.sin (P.ω * t) * z 2,
          -2 * P.b₁ * φ * (Real.cos (P.ω * t) * z 0 + Real.sin (P.ω * t) * z 1)])) := rfl

section WithRatioInvariance
variable (P : MBEParams) {p' r' : ℝ} (hp' : 0 < p') (hr' : 0 < r')
@[simp, grind =] lemma withRatio_northIntF (t : ℝ) (M Q : ℂ) :
    northIntF (P.withRatio p' r' hp' hr') t M Q =
      northIntF (P.withRatio 1 r' one_pos hr') t M Q := by simp [northIntF_def]
@[simp, grind =] lemma withRatio_northIntG (A_ext : ℝ → ℝ) (t : ℝ) (M Q : ℂ) :
    northIntG (P.withRatio p' r' hp' hr') A_ext t M Q = northIntG P A_ext t M Q := by
  simp [northIntG_def]
@[simp, grind =] lemma withRatio_northIntField (A_ext : ℝ → ℝ) (t : ℝ) (Y : ℂ × ℂ) :
    northIntField (P.withRatio p' r' hp' hr') A_ext t Y =
      northIntField (P.withRatio 1 r' one_pos hr') A_ext t Y := by simp [northIntField]
@[simp, grind =] lemma withRatio_southIntField (A_ext : ℝ → ℝ) (t : ℝ) (Y : ℂ × ℂ) :
    southIntField (P.withRatio p' r' hp' hr') A_ext t Y =
      southIntField (P.withRatio 1 r' one_pos hr') A_ext t Y := by simp [southIntField]
@[simp, grind =] lemma withRatio_sphereIntField (A_ext : ℝ → ℝ) (t : ℝ) (M : ℂ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    sphereIntField (P.withRatio p' r' hp' hr') A_ext t M z =
      sphereIntField (P.withRatio 1 r' one_pos hr') A_ext t M z := by simp [sphereIntField_def]
end WithRatioInvariance

private lemma exp_neg_two_mul_sq (r t : ℝ) (Q : ℂ) :
    Complex.exp (-2 * Complex.I * (r : ℂ) * (t : ℂ)) *
      (Complex.exp (Complex.I * (r : ℂ) * (t : ℂ)) * Q) ^ 2 = Q ^ 2 := by
  have h1 : Complex.exp (-2 * Complex.I * (r : ℂ) * (t : ℂ)) *
      Complex.exp (Complex.I * (r : ℂ) * (t : ℂ)) ^ 2 = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  calc _ = (Complex.exp (-2 * Complex.I * (r : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * (r : ℂ) * (t : ℂ)) ^ 2) * Q ^ 2 := by ring
    _ = Q ^ 2 := by rw [h1, one_mul]

private lemma hasDerivWithinAt_rotComplex_fst {P : MBEParams} (hp : P.p ≠ 0)
    {M : ℝ → ℂ} (Qval : ℂ) {s : Set ℝ} {t : ℝ}
    (hM : HasDerivWithinAt M (-Complex.I * ((P.Ω : ℂ) * M t + (P.γ : ℂ) * ((M t).im : ℂ) -
      ((P.vkaTilde : ℂ) * ((Qval.im / (‖Qval‖ ^ 2 + 1) : ℝ) : ℂ)))) s t) :
    HasDerivWithinAt (fun τ ↦ rotComplex P.Ω τ (M τ))
      (P.p • northIntF P t (rotComplex P.Ω t (M t)) (rotComplex P.ω t Qval)) s t := by
  refine (hasDerivWithinAt_rotComplex_mul hM).congr_deriv ?_
  have hγ : (P.p : ℂ) * (P.γ₁ : ℂ) = (P.γ : ℂ) := by
    rw [MBEParams.γ₁_def]; push_cast; field_simp [hp]
  have hv : (P.p : ℂ) * (P.vka₁ : ℂ) = (P.vkaTilde : ℂ) := by
    rw [MBEParams.vka₁_def, MBEParams.vkaTilde_def, MBEParams.vka_def]; push_cast; ring
  rw [northIntF_def, rotComplex_neg_cancel, rotComplex_neg_cancel, norm_rotComplex,
    Complex.real_smul]; simp only [rotComplex_def]
  linear_combination Complex.I * Complex.exp (Complex.I * (P.Ω : ℂ) * (t : ℂ)) *
    ((M t).im : ℂ) * hγ - Complex.I * Complex.exp (Complex.I * (P.Ω : ℂ) * (t : ℂ)) *
    ((Qval.im / (‖Qval‖ ^ 2 + 1) : ℝ) : ℂ) * hv

/-- North Pole interaction ODE pullback (`\ref{systim}`, `\ref{perN}`). -/
theorem hasDerivWithinAt_northInt_of_northReduced {P : MBEParams} (hp : P.p ≠ 0)
    {A_ext : ℝ → ℝ} {M Q : ℝ → ℂ} {s : Set ℝ} {t : ℝ}
    (hsol : HasDerivWithinAt (fun τ ↦ (M τ, Q τ)) (northReducedField P A_ext t (M t) (Q t)) s t) :
    let Y : ℝ → ℂ × ℂ := fun τ ↦ rotPair P τ (M τ) (Q τ)
    HasDerivWithinAt Y (P.p • northIntField P A_ext t (Y t)) s t := by
  intro Y
  have hfst := hsol.fst; rw [northReducedField_def] at hfst; dsimp only at hfst
  have h1 := hasDerivWithinAt_rotComplex_fst hp (Q t) hfst
  have h2 : HasDerivWithinAt (fun τ ↦ (Y τ).2) (P.p • northIntG P A_ext t (Y t).1 (Y t).2) s t := by
    refine (hasDerivWithinAt_rotComplex_mul hsol.snd).congr_deriv ?_
    have hb : (P.p : ℂ) * (P.b₁ : ℂ) = (P.b : ℂ) := by
      rw [MBEParams.b₁_def, MBEParams.b_def, MBEParams.vka_def]; push_cast; ring
    dsimp [Y, rotPair]; rw [northReducedField_def, northIntG_def, rotComplex_neg_cancel,
      rotComplex_def P.ω t (Q t), exp_neg_two_mul_sq]; simp only [rotComplex_def]; push_cast
    linear_combination Complex.exp (Complex.I * (P.ω : ℂ) * (t : ℂ)) *
      (((M t).re : ℂ) + (A_ext t : ℂ)) * (Q t ^ 2 + 1) * hb
  exact h1.prodMk h2

/-- South Pole interaction ODE pullback (Section 4.3). -/
theorem hasDerivWithinAt_southInt_of_southReduced {P : MBEParams} (hp : P.p ≠ 0)
    {A_ext : ℝ → ℝ} {M σ : ℝ → ℂ} {s : Set ℝ} {t : ℝ}
    (hsol : HasDerivWithinAt (fun τ ↦ (M τ, σ τ)) (southReducedField P A_ext t (M t) (σ t)) s t) :
    let Y : ℝ → ℂ × ℂ := fun τ ↦ rotPair P τ (M τ) (σ τ)
    HasDerivWithinAt Y (P.p • southIntField P A_ext t (Y t)) s t := by
  intro Y
  have hfst := hsol.fst; rw [southReducedField_def] at hfst; dsimp only at hfst
  have h1 := hasDerivWithinAt_rotComplex_fst hp (σ t) hfst
  have h2 : HasDerivWithinAt (fun τ ↦ (Y τ).2)
      (P.p • (-northIntG P A_ext t (Y t).1 (Y t).2)) s t := by
    refine (hasDerivWithinAt_rotComplex_mul hsol.snd).congr_deriv ?_
    have hb : (P.p : ℂ) * (P.b₁ : ℂ) = (P.b : ℂ) := by
      rw [MBEParams.b₁_def, MBEParams.b_def, MBEParams.vka_def]; push_cast; ring
    dsimp [Y, rotPair]; rw [southReducedField_def, northIntG_def, rotComplex_neg_cancel,
      rotComplex_def P.ω t (σ t), exp_neg_two_mul_sq]; simp only [rotComplex_def]; push_cast
    linear_combination -Complex.exp (Complex.I * (P.ω : ℂ) * (t : ℂ)) *
      (((M t).re : ℂ) + (A_ext t : ℂ)) * (σ t ^ 2 + 1) * hb
  exact h1.prodMk h2

private lemma hasDerivWithinAt_eucl3_iff {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    {y' : EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt y y' s t ↔ ∀ i : Fin 3, HasDerivWithinAt (fun τ ↦ y τ i) (y' i) s t := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)
  refine ⟨fun h i ↦ hasDerivWithinAt_pi.1 (e.hasFDerivAt.comp_hasDerivWithinAt t h) i, fun h ↦ ?_⟩
  convert e.symm.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_pi.2 h) <;> rfl

/-- Global sphere interaction ODE pullback from `sphereMBEField`. -/
theorem hasDerivWithinAt_sphereInt_of_sphereMBE {P : MBEParams} (hp : P.p ≠ 0)
    {A_ext : ℝ → ℝ} {M : ℝ → ℂ} {y : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {t : ℝ}
    (hsol : HasDerivWithinAt (fun τ ↦ (M τ, y τ)) (sphereMBEField P A_ext t (M t) (y t)) s t) :
    let 𝔐 : ℝ → ℂ := fun τ ↦ rotComplex P.Ω τ (M τ)
    let 𝔷 : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦ xyRot P.ω τ (y τ)
    HasDerivWithinAt (fun τ ↦ (𝔐 τ, 𝔷 τ)) (P.p • sphereIntField P A_ext t (𝔐 t) (𝔷 t)) s t := by
  intro 𝔐 𝔷
  have hM : HasDerivWithinAt 𝔐 (P.p • (sphereIntField P A_ext t (𝔐 t) (𝔷 t)).1) s t := by
    refine (hasDerivWithinAt_rotComplex_mul hsol.fst).congr_deriv ?_
    have hy1 : y t 1 = Real.cos (P.ω * t) * 𝔷 t 1 - Real.sin (P.ω * t) * 𝔷 t 0 := by
      dsimp [𝔷, xyRot_def]; linear_combination -(y t 1) * Real.sin_sq_add_cos_sq (P.ω * t)
    have hγ : (P.p : ℂ) * (P.γ₁ : ℂ) = (P.γ : ℂ) := by
      rw [MBEParams.γ₁_def]; push_cast; field_simp [hp]
    have hv : (P.p : ℂ) * ((P.vka₁ / 2 : ℝ) : ℂ) = ((P.c * P.vka / P.Ω : ℝ) : ℂ) := by
      rw [MBEParams.vka₁_def, MBEParams.vka_def]; push_cast; ring
    dsimp [𝔐]; rw [sphereIntField_def]; dsimp only
    rw [rotComplex_neg_cancel, hy1]; simp only [rotComplex_def]
    linear_combination Complex.I * Complex.exp (Complex.I * (P.Ω : ℂ) * (t : ℂ)) *
      ((M t).im : ℂ) * hγ - Complex.I * Complex.exp (Complex.I * (P.Ω : ℂ) * (t : ℂ)) *
      ((Real.cos (P.ω * t) * 𝔷 t 1 - Real.sin (P.ω * t) * 𝔷 t 0 : ℝ) : ℂ) * hv
  have hyi := hasDerivWithinAt_eucl3_iff.1 hsol.snd
  have hcos : HasDerivAt (fun τ : ℝ ↦ Real.cos (P.ω * τ)) (-P.ω * Real.sin (P.ω * t)) t :=
    ((Real.hasDerivAt_cos (P.ω * t)).comp t
      ((hasDerivAt_id t).const_mul P.ω)).congr_deriv (by simp; ring)
  have hsin : HasDerivAt (fun τ : ℝ ↦ Real.sin (P.ω * τ)) (P.ω * Real.cos (P.ω * t)) t :=
    ((Real.hasDerivAt_sin (P.ω * t)).comp t
      ((hasDerivAt_id t).const_mul P.ω)).congr_deriv (by simp; ring)
  have hpb' : P.b = P.p * P.b₁ := by rw [MBEParams.b₁_def, MBEParams.b_def, MBEParams.vka_def]; ring
  have hMre : (rotComplex P.Ω (-t) (𝔐 t)).re = (M t).re := by dsimp [𝔐]; rw [rotComplex_neg_cancel]
  have hy0 : y t 0 = Real.cos (P.ω * t) * 𝔷 t 0 + Real.sin (P.ω * t) * 𝔷 t 1 := by
    dsimp [𝔷, xyRot_def]; linear_combination -(y t 0) * Real.sin_sq_add_cos_sq (P.ω * t)
  have hz : HasDerivWithinAt 𝔷 (P.p • (sphereIntField P A_ext t (𝔐 t) (𝔷 t)).2) s t := by
    refine hasDerivWithinAt_eucl3_iff.2 fun i ↦ ?_; fin_cases i
    · refine ((hcos.hasDerivWithinAt.mul (hyi 0)).sub
        (hsin.hasDerivWithinAt.mul (hyi 1))).congr_deriv ?_
      change _ = P.p * (2 * P.b₁ * ((rotComplex P.Ω (-t) (𝔐 t)).re + A_ext t) *
        Real.cos (P.ω * t) * 𝔷 t 2)
      simp only [sphereMBEField_snd_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        hMre, hpb', 𝔷, xyRot_apply_two]; ring
    · refine ((hsin.hasDerivWithinAt.mul (hyi 0)).add
        (hcos.hasDerivWithinAt.mul (hyi 1))).congr_deriv ?_
      change _ = P.p * (2 * P.b₁ * ((rotComplex P.Ω (-t) (𝔐 t)).re + A_ext t) *
        Real.sin (P.ω * t) * 𝔷 t 2)
      simp only [sphereMBEField_snd_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        hMre, hpb', 𝔷, xyRot_apply_two]; ring
    · refine (hyi 2).congr_deriv ?_
      change _ = P.p * (-2 * P.b₁ * ((rotComplex P.Ω (-t) (𝔐 t)).re + A_ext t) *
        (Real.cos (P.ω * t) * 𝔷 t 0 + Real.sin (P.ω * t) * 𝔷 t 1))
      simp only [sphereMBEField_snd_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        hMre, ← hy0, hpb']; ring
  exact hM.prodMk hz

end InteractionFields

/-! ### 3. Quasiperiodic Averages, Equivariance (`\ref{runif}`), and Lipschitz Bounds -/

section AveragedFields

/-- Resonant averaged Maxwell vector field `\overline{f}_r` (`\ref{avrnr}`). -/
noncomputable def avgResF (P : MBEParams) (M Q : ℂ) : ℂ :=
  -((P.γ₁ / 2 : ℝ) : ℂ) * M + ((P.vka₁ / 2 : ℝ) : ℂ) * (Q / ((‖Q‖ ^ 2 + 1 : ℝ) : ℂ))

lemma avgResF_def (P : MBEParams) (M Q : ℂ) : avgResF P M Q =
    -((P.γ₁ / 2 : ℝ) : ℂ) * M + ((P.vka₁ / 2 : ℝ) : ℂ) * (Q / ((‖Q‖ ^ 2 + 1 : ℝ) : ℂ)) := rfl

/-- Resonant averaged Bloch vector field `\overline{g}_r` (`\ref{avr}`). -/
noncomputable def avgResG (P : MBEParams) (Ae M Q : ℂ) : ℂ :=
  ((P.b₁ / 2 : ℝ) : ℂ) * ((M + Ae) * ((‖Q‖ ^ 2 - 1 : ℝ) : ℂ) -
    2 * Q * (((M + Ae).re * Q.re + (M + Ae).im * Q.im : ℝ) : ℂ))

lemma avgResG_def (P : MBEParams) (Ae M Q : ℂ) : avgResG P Ae M Q =
    ((P.b₁ / 2 : ℝ) : ℂ) * ((M + Ae) * ((‖Q‖ ^ 2 - 1 : ℝ) : ℂ) -
      2 * Q * (((M + Ae).re * Q.re + (M + Ae).im * Q.im : ℝ) : ℂ)) := rfl

lemma avgResG_eq_neg_conj_sq (P : MBEParams) (Ae M Q : ℂ) :
    avgResG P Ae M Q = -((P.b₁ / 2 : ℝ) : ℂ) * ((M + Ae) + starRingEnd ℂ (M + Ae) * Q ^ 2) := by
  rw [avgResG_def, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  apply Complex.ext <;> simp [sq] <;> ring

/-- Resonant averaged North Pole vector field (`\ref{aveq}`). -/
noncomputable def avgResField (P : MBEParams) (Ae : ℂ) (Y : ℂ × ℂ) : ℂ × ℂ :=
  (avgResF P Y.1 Y.2, avgResG P Ae Y.1 Y.2)
lemma avgResField_def (P : MBEParams) (Ae : ℂ) (Y : ℂ × ℂ) :
    avgResField P Ae Y = (avgResF P Y.1 Y.2, avgResG P Ae Y.1 Y.2) := rfl
@[simp, grind =] lemma avgResField_fst (P : MBEParams) (Ae : ℂ) (Y : ℂ × ℂ) :
    (avgResField P Ae Y).1 = avgResF P Y.1 Y.2 := rfl
@[simp, grind =] lemma avgResField_snd (P : MBEParams) (Ae : ℂ) (Y : ℂ × ℂ) :
    (avgResField P Ae Y).2 = avgResG P Ae Y.1 Y.2 := rfl

/-- Resonant averaged South Pole vector field (Section 4.3). -/
noncomputable def avgSouthField (P : MBEParams) (Ae : ℂ) (Y : ℂ × ℂ) : ℂ × ℂ :=
  (avgResF P Y.1 Y.2, -avgResG P Ae Y.1 Y.2)
lemma avgSouthField_def (P : MBEParams) (Ae : ℂ) (Y : ℂ × ℂ) :
    avgSouthField P Ae Y = (avgResF P Y.1 Y.2, -avgResG P Ae Y.1 Y.2) := rfl
@[simp, grind =] lemma avgSouthField_fst (P : MBEParams) (Ae : ℂ) (Y : ℂ × ℂ) :
    (avgSouthField P Ae Y).1 = avgResF P Y.1 Y.2 := rfl
@[simp, grind =] lemma avgSouthField_snd (P : MBEParams) (Ae : ℂ) (Y : ℂ × ℂ) :
    (avgSouthField P Ae Y).2 = -avgResG P Ae Y.1 Y.2 := rfl

/-- Resonant averaged global sphere vector field on `ℂ × ℝ³`. -/
noncomputable def avgSphereField (P : MBEParams) (Ae : ℂ)
    (Y : ℂ × EuclideanSpace ℝ (Fin 3)) : ℂ × EuclideanSpace ℝ (Fin 3) :=
  (-((P.γ₁ / 2 : ℝ) : ℂ) * Y.1 + ((P.vka₁ / 4 : ℝ) : ℂ) * ((Y.2 0 : ℂ) + Complex.I * (Y.2 1 : ℂ)),
   WithLp.toLp 2 ![P.b₁ * (Y.1.re + Ae.re) * Y.2 2, P.b₁ * (Y.1.im + Ae.im) * Y.2 2,
     -P.b₁ * ((Y.1.re + Ae.re) * Y.2 0 + (Y.1.im + Ae.im) * Y.2 1)])

lemma avgSphereField_def (P : MBEParams) (Ae : ℂ) (Y : ℂ × EuclideanSpace ℝ (Fin 3)) :
    avgSphereField P Ae Y =
      (-((P.γ₁ / 2 : ℝ) : ℂ) * Y.1 +
        ((P.vka₁ / 4 : ℝ) : ℂ) * ((Y.2 0 : ℂ) + Complex.I * (Y.2 1 : ℂ)),
       WithLp.toLp 2 ![P.b₁ * (Y.1.re + Ae.re) * Y.2 2, P.b₁ * (Y.1.im + Ae.im) * Y.2 2,
         -P.b₁ * ((Y.1.re + Ae.re) * Y.2 0 + (Y.1.im + Ae.im) * Y.2 1)]) := rfl

/-- Non-resonant averaged Maxwell vector field (`\ref{avrnr2}`). -/
noncomputable def avgNonResF (P : MBEParams) (M : ℂ) : ℂ := -((P.γ₁ / 2 : ℝ) : ℂ) * M

lemma avgNonResF_def (P : MBEParams) (M : ℂ) : avgNonResF P M = -((P.γ₁ / 2 : ℝ) : ℂ) * M := rfl

section WithRatioAvg
variable (P : MBEParams) {p' r' : ℝ} (hp' : 0 < p') (hr' : 0 < r')
@[simp, grind =] lemma withRatio_avgResF (M Q : ℂ) :
    avgResF (P.withRatio p' r' hp' hr') M Q = avgResF (P.withRatio 1 r' one_pos hr') M Q := by
  simp [avgResF_def]
@[simp, grind =] lemma withRatio_avgResG (Ae M Q : ℂ) :
    avgResG (P.withRatio p' r' hp' hr') Ae M Q = avgResG P Ae M Q := by simp [avgResG_def]
@[simp, grind =] lemma withRatio_avgResField (Ae : ℂ) (Y : ℂ × ℂ) :
    avgResField (P.withRatio p' r' hp' hr') Ae Y =
      avgResField (P.withRatio 1 r' one_pos hr') Ae Y := by simp [avgResField]
@[simp, grind =] lemma withRatio_avgSouthField (Ae : ℂ) (Y : ℂ × ℂ) :
    avgSouthField (P.withRatio p' r' hp' hr') Ae Y =
      avgSouthField (P.withRatio 1 r' one_pos hr') Ae Y := by simp [avgSouthField]
@[simp, grind =] lemma withRatio_avgSphereField (Ae : ℂ) (Y : ℂ × EuclideanSpace ℝ (Fin 3)) :
    avgSphereField (P.withRatio p' r' hp' hr') Ae Y =
      avgSphereField (P.withRatio 1 r' one_pos hr') Ae Y := by simp [avgSphereField_def]
end WithRatioAvg

private lemma inner_re_im_rot (φ : ℝ) (W Z : ℂ) :
    let u := Complex.exp (Complex.I * (φ : ℂ))
    (u * W).re * (u * Z).re + (u * W).im * (u * Z).im = W.re * Z.re + W.im * Z.im := by
  intro u
  have hu : starRingEnd ℂ u * u = 1 := by
    rw [Complex.conj_mul', show ‖u‖ = 1 by
      dsimp [u]; rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]]; norm_num
  have hre : ((starRingEnd ℂ (u * W) * (u * Z)).re) = (starRingEnd ℂ W * Z).re := by
    rw [map_mul, show starRingEnd ℂ u * starRingEnd ℂ W * (u * Z) =
      (starRingEnd ℂ u * u) * (starRingEnd ℂ W * Z) by ring, hu, one_mul]
  dsimp [u] at hre ⊢
  simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] at hre ⊢; linarith

/-- Remark `\ref{runif}`: `U(1)` equivariance of `avgResField`. -/
theorem avgResField_rot (P : MBEParams) (Ae : ℂ) (φ : ℝ) (Y : ℂ × ℂ) :
    let u := Complex.exp (Complex.I * (φ : ℂ))
    avgResField P (u * Ae) (u * Y.1, u * Y.2) =
      (u * (avgResField P Ae Y).1, u * (avgResField P Ae Y).2) := by
  intro u
  have hnu : ‖u‖ = 1 := by
    dsimp [u]; rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  refine Prod.ext (by dsimp [avgResField, avgResF]; rw [norm_mul, hnu, one_mul]; ring) ?_
  dsimp [avgResField, avgResG]
  have hir := inner_re_im_rot φ (Y.1 + Ae) Y.2; dsimp only at hir
  rw [norm_mul, hnu, one_mul,
    show (u * Y.1).re + (u * Ae).re = (u * (Y.1 + Ae)).re by simp [mul_add],
    show (u * Y.1).im + (u * Ae).im = (u * (Y.1 + Ae)).im by simp [mul_add], hir,
    ← mul_add u Y.1 Ae, show (Y.1 + Ae).re * Y.2.re + (Y.1 + Ae).im * Y.2.im =
      (Y.1.re + Ae.re) * Y.2.re + (Y.1.im + Ae.im) * Y.2.im by
      simp [Complex.add_re, Complex.add_im]]
  ring

/-- Remark `\ref{runif}`: `U(1)` equivariance of `avgSouthField`. -/
theorem avgSouthField_rot (P : MBEParams) (Ae : ℂ) (φ : ℝ) (Y : ℂ × ℂ) :
    let u := Complex.exp (Complex.I * (φ : ℂ))
    avgSouthField P (u * Ae) (u * Y.1, u * Y.2) =
      (u * (avgSouthField P Ae Y).1, u * (avgSouthField P Ae Y).2) := by
  intro u; have h := avgResField_rot P Ae φ Y; dsimp only [avgResField] at h
  rw [Prod.mk.injEq] at h; dsimp [u, avgSouthField]; exact Prod.ext h.1 (by rw [h.2]; ring)

/-- `U(1)` equivariance of `avgSphereField`. -/
theorem avgSphereField_rot (P : MBEParams) (Ae : ℂ) (φ : ℝ) (Y : ℂ × EuclideanSpace ℝ (Fin 3)) :
    let u := Complex.exp (Complex.I * (φ : ℂ))
    avgSphereField P (u * Ae) (u * Y.1, xyRot 1 φ Y.2) =
      (u * (avgSphereField P Ae Y).1, xyRot 1 φ (avgSphereField P Ae Y).2) := by
  intro u; have hW : ((u * Y.1 + u * Ae : ℂ)) = u * (Y.1 + Ae) := by ring
  have huc : u = (Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ) := by
    dsimp [u]; rw [show Complex.I * (φ : ℂ) = ((1 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, one_mul]; ring
  have hxy : ((xyRot 1 φ Y.2 0 : ℂ) + Complex.I * (xyRot 1 φ Y.2 1 : ℂ)) =
      u * ((Y.2 0 : ℂ) + Complex.I * (Y.2 1 : ℂ)) := by
    rw [xyRot_apply_zero, xyRot_apply_one, one_mul, huc]
    apply Complex.ext <;> simp; ring
  refine Prod.ext (by
    dsimp [avgSphereField]; change -((P.γ₁ / 2 : ℝ) : ℂ) * (u * Y.1) + ((P.vka₁ / 4 : ℝ) : ℂ) *
      ((xyRot 1 φ Y.2 0 : ℂ) + Complex.I * (xyRot 1 φ Y.2 1 : ℂ)) = _
    rw [hxy]; ring) (PiLp.ext fun i ↦ ?_)
  have hu1 : (u * (Y.1 + Ae)).re = Real.cos φ * (Y.1 + Ae).re - Real.sin φ * (Y.1 + Ae).im := by
    rw [huc]; simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hu2 : (u * (Y.1 + Ae)).im = Real.sin φ * (Y.1 + Ae).re + Real.cos φ * (Y.1 + Ae).im := by
    rw [huc]; simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  fin_cases i
  · change P.b₁ * ((u * Y.1).re + (u * Ae).re) * Y.2 2 = _
    rw [← Complex.add_re, hW, hu1]; simp [avgSphereField_def, xyRot_apply_zero]; ring
  · change P.b₁ * ((u * Y.1).im + (u * Ae).im) * Y.2 2 = _
    rw [← Complex.add_im, hW, hu2]; simp [avgSphereField_def, xyRot_apply_one]; ring
  · change -P.b₁ * (((u * Y.1).re + (u * Ae).re) * xyRot 1 φ Y.2 0 +
        ((u * Y.1).im + (u * Ae).im) * xyRot 1 φ Y.2 1) = _
    rw [← Complex.add_re, ← Complex.add_im, hW, hu1, hu2]
    simp only [avgSphereField_def, xyRot_apply_zero, xyRot_apply_one, one_mul, Complex.add_re,
      Complex.add_im]
    change _ = -P.b₁ * ((Y.1.re + Ae.re) * Y.2 0 + (Y.1.im + Ae.im) * Y.2 1)
    linear_combination -P.b₁ * ((Y.1.re + Ae.re) * Y.2 0 + (Y.1.im + Ae.im) * Y.2 1) *
      (Real.sin_sq_add_cos_sq φ)

/-- Remark `\ref{runif}`: trajectory-level `U(1)` equivariance for `avgResField`. -/
theorem hasDerivWithinAt_avgResField_rot (P : MBEParams) (Ae : ℂ) (φ : ℝ) {M Q : ℝ → ℂ}
    {s : Set ℝ} {t : ℝ}
    (hsol : HasDerivWithinAt (fun τ ↦ (M τ, Q τ)) (P.p • avgResField P Ae (M t, Q t)) s t) :
    let u := Complex.exp (Complex.I * (φ : ℂ))
    HasDerivWithinAt (fun τ ↦ (u * M τ, u * Q τ))
      (P.p • avgResField P (u * Ae) (u * M t, u * Q t)) s t := by
  intro u
  have h1 := (HasDerivWithinAt.const_mul u hsol.fst).congr_deriv (by
    rw [Prod.smul_fst, Complex.real_smul, ← mul_assoc, mul_comm u (P.p : ℂ), mul_assoc,
      ← Complex.real_smul])
  have h2 := (HasDerivWithinAt.const_mul u hsol.snd).congr_deriv (by
    rw [Prod.smul_snd, Complex.real_smul, ← mul_assoc, mul_comm u (P.p : ℂ), mul_assoc,
      ← Complex.real_smul])
  refine (h1.prodMk h2).congr_deriv ?_
  have h := avgResField_rot P Ae φ (M t, Q t); dsimp only at h
  rw [h]; rfl

private lemma eq_zero_of_hasDerivWithinAt_Ici_zero {f : ℝ → ℝ} (hfc : ContinuousOn f (Ici 0))
    (hfd : ∀ τ ∈ interior (Ici (0 : ℝ)), HasDerivWithinAt f 0 (interior (Ici (0 : ℝ))) τ)
    {t : ℝ} (ht : 0 ≤ t) : f t = f 0 :=
  le_antisymm (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hfc hfd (fun _ _ ↦ le_rfl)
      (mem_Ici.2 le_rfl) ht ht)
    (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hfc hfd (fun _ _ ↦ le_rfl)
      (mem_Ici.2 le_rfl) ht ht)

/-- Non-resonant exponential decay `\ref{avrnr2}`: `Mbar' = p • avgNonResF P Mbar` implies
`Mbar t = exp (-γ / 2 * t) * Mbar 0`. -/
theorem eq_exp_mul_of_hasDerivWithinAt_avgNonResF {P : MBEParams} (hp : P.p ≠ 0) {Mbar : ℝ → ℂ}
    (hsol : ∀ t ≥ (0 : ℝ), HasDerivWithinAt Mbar (P.p • avgNonResF P (Mbar t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) : Mbar t = ((Real.exp (-(P.γ / 2) * t) : ℝ) : ℂ) * Mbar 0 := by
  let g : ℝ → ℂ := fun τ ↦ ((Real.exp (P.γ / 2 * τ) : ℝ) : ℂ) * Mbar τ
  have hg_deriv : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) τ := fun τ hτ ↦ by
    have he : HasDerivAt (fun r : ℝ ↦ Real.exp (P.γ / 2 * r))
        (P.γ / 2 * Real.exp (P.γ / 2 * τ)) τ :=
      ((Real.hasDerivAt_exp _).comp τ
        ((hasDerivAt_id τ).const_mul (P.γ / 2))).congr_deriv (by simp; ring)
    refine ((he.hasDerivWithinAt.ofReal_comp).mul (hsol τ hτ)).congr_deriv ?_
    rw [Complex.real_smul, avgNonResF_def, show (P.p : ℂ) * (-((P.γ₁ / 2 : ℝ) : ℂ) * Mbar τ) =
      -((P.γ / 2 : ℝ) : ℂ) * Mbar τ by rw [MBEParams.γ₁_def]; push_cast; field_simp [hp]]
    push_cast; ring
  have hg_cont : ContinuousOn g (Ici 0) := fun τ hτ ↦ (hg_deriv τ hτ).continuousWithinAt
  have hre : (g t).re = (g 0).re := eq_zero_of_hasDerivWithinAt_Ici_zero
    (Complex.continuous_re.comp_continuousOn hg_cont) (fun τ hτ ↦
      ((Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt τ
        (hg_deriv τ (interior_subset hτ))).mono interior_subset).congr_deriv (by simp)) ht
  have him : (g t).im = (g 0).im := eq_zero_of_hasDerivWithinAt_Ici_zero
    (Complex.continuous_im.comp_continuousOn hg_cont) (fun τ hτ ↦
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt τ
        (hg_deriv τ (interior_subset hτ))).mono interior_subset).congr_deriv (by simp)) ht
  have hneg : ((Real.exp (-(P.γ / 2) * t) : ℝ) : ℂ) * ((Real.exp (P.γ / 2 * t) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  calc Mbar t = ((Real.exp (-(P.γ / 2) * t) : ℝ) : ℂ) * g t := by
        dsimp [g]; rw [← mul_assoc, hneg, one_mul]
    _ = ((Real.exp (-(P.γ / 2) * t) : ℝ) : ℂ) * Mbar 0 := by rw [Complex.ext hre him]; simp [g]

/-- Global `3`-Lipschitz bound for `Q ↦ Q / (‖Q‖² + 1)` on `ℂ`. -/
theorem norm_div_normSq_add_one_sub_le (Q₁ Q₂ : ℂ) :
    ‖Q₁ / ((‖Q₁‖ ^ 2 + 1 : ℝ) : ℂ) - Q₂ / ((‖Q₂‖ ^ 2 + 1 : ℝ) : ℂ)‖ ≤ 3 * ‖Q₁ - Q₂‖ := by
  have h1 : 0 < ‖Q₁‖ ^ 2 + 1 := by positivity
  have h2 : 0 < ‖Q₂‖ ^ 2 + 1 := by positivity
  have h1c : ((‖Q₁‖ ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1.ne'
  have h2c : ((‖Q₂‖ ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2.ne'
  have hdiff : Q₁ / ((‖Q₁‖ ^ 2 + 1 : ℝ) : ℂ) - Q₂ / ((‖Q₂‖ ^ 2 + 1 : ℝ) : ℂ) =
      ((‖Q₁‖ ^ 2 + 1 : ℝ) : ℂ)⁻¹ * (Q₁ - Q₂) +
        (((‖Q₂‖ ^ 2 - ‖Q₁‖ ^ 2) / ((‖Q₁‖ ^ 2 + 1) * (‖Q₂‖ ^ 2 + 1)) : ℝ) : ℂ) * Q₂ := by
    push_cast at h1c h2c ⊢; field_simp [h1c, h2c]; ring
  have hle (x : ℝ) : |x| ≤ x ^ 2 + 1 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have ht1 : ‖((‖Q₁‖ ^ 2 + 1 : ℝ) : ℂ)⁻¹ * (Q₁ - Q₂)‖ ≤ ‖Q₁ - Q₂‖ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h1.le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_iff₀.2 (Or.inr (by linarith [sq_nonneg ‖Q₁‖])))
  have ht2 : ‖(((‖Q₂‖ ^ 2 - ‖Q₁‖ ^ 2) / ((‖Q₁‖ ^ 2 + 1) * (‖Q₂‖ ^ 2 + 1)) : ℝ) : ℂ) * Q₂‖ ≤
      2 * ‖Q₁ - Q₂‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos h1 h2),
      show ‖Q₂‖ ^ 2 - ‖Q₁‖ ^ 2 = (‖Q₂‖ - ‖Q₁‖) * (‖Q₂‖ + ‖Q₁‖) by ring, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)), div_mul_eq_mul_div]
    have hsub : |‖Q₂‖ - ‖Q₁‖| ≤ ‖Q₁ - Q₂‖ := by rw [abs_sub_comm]; exact abs_norm_sub_norm_le Q₁ Q₂
    have hfrac : (‖Q₂‖ + ‖Q₁‖) * ‖Q₂‖ / ((‖Q₁‖ ^ 2 + 1) * (‖Q₂‖ ^ 2 + 1)) ≤ 2 := by
      rw [div_le_iff₀ (mul_pos h1 h2)]
      have ha : ‖Q₂‖ ^ 2 ≤ (‖Q₁‖ ^ 2 + 1) * (‖Q₂‖ ^ 2 + 1) :=
        (by linarith : ‖Q₂‖ ^ 2 ≤ ‖Q₂‖ ^ 2 + 1).trans
          (le_mul_of_one_le_left h2.le (by linarith [sq_nonneg ‖Q₁‖]))
      have hb := mul_le_mul (by simpa using hle ‖Q₁‖) (by simpa using hle ‖Q₂‖)
        (norm_nonneg _) h1.le
      linarith
    calc _ = |‖Q₂‖ - ‖Q₁‖| * ((‖Q₂‖ + ‖Q₁‖) * ‖Q₂‖ / ((‖Q₁‖ ^ 2 + 1) * (‖Q₂‖ ^ 2 + 1))) := by ring
      _ ≤ ‖Q₁ - Q₂‖ * 2 := mul_le_mul hsub hfrac (by positivity) (norm_nonneg _)
      _ = 2 * ‖Q₁ - Q₂‖ := by ring
  rw [hdiff]; exact (norm_add_le _ _).trans (by linarith)

/-- Global Lipschitz bound for `avgResF P` on `ℂ × ℂ`. -/
theorem lipschitzWith_avgResF (P : MBEParams) :
    LipschitzWith ⟨|P.γ₁ / 2| + 3 * (P.vka₁ / 2), by have := P.vka₁_pos; positivity⟩
      (fun Y : ℂ × ℂ ↦ avgResF P Y.1 Y.2) := by
  refine LipschitzWith.of_dist_le_mul fun U V ↦ ?_
  have hd1 : ‖U.1 - V.1‖ ≤ dist U V := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_sup_left
  have hd2 : ‖U.2 - V.2‖ ≤ dist U V := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_sup_right
  rw [dist_eq_norm, avgResF_def, avgResF_def,
    show -((P.γ₁ / 2 : ℝ) : ℂ) * U.1 + ((P.vka₁ / 2 : ℝ) : ℂ) * (U.2 / ((‖U.2‖ ^ 2 + 1 : ℝ) : ℂ)) -
        (-((P.γ₁ / 2 : ℝ) : ℂ) * V.1 + ((P.vka₁ / 2 : ℝ) : ℂ) * (V.2 / ((‖V.2‖ ^ 2 + 1 : ℝ) : ℂ))) =
        -((P.γ₁ / 2 : ℝ) : ℂ) * (U.1 - V.1) + ((P.vka₁ / 2 : ℝ) : ℂ) *
          (U.2 / ((‖U.2‖ ^ 2 + 1 : ℝ) : ℂ) - V.2 / ((‖V.2‖ ^ 2 + 1 : ℝ) : ℂ)) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (half_pos P.vka₁_pos).le]
  have hdiv : ‖U.2 / ((‖U.2‖ ^ 2 + 1 : ℝ) : ℂ) - V.2 / ((‖V.2‖ ^ 2 + 1 : ℝ) : ℂ)‖ ≤ 3 * dist U V :=
    (norm_div_normSq_add_one_sub_le U.2 V.2).trans (by gcongr)
  have h1 : |P.γ₁ / 2| * ‖U.1 - V.1‖ ≤ |P.γ₁ / 2| * dist U V :=
    mul_le_mul_of_nonneg_left hd1 (abs_nonneg _)
  have h2 : (P.vka₁ / 2) * ‖U.2 / ((‖U.2‖ ^ 2 + 1 : ℝ) : ℂ) - V.2 / ((‖V.2‖ ^ 2 + 1 : ℝ) : ℂ)‖ ≤
      (P.vka₁ / 2) * (3 * dist U V) := mul_le_mul_of_nonneg_left hdiv (half_pos P.vka₁_pos).le
  change |P.γ₁ / 2| * ‖U.1 - V.1‖ + P.vka₁ / 2 * _ ≤ (|P.γ₁ / 2| + 3 * (P.vka₁ / 2)) * dist U V
  linarith

/-- Uniform Lipschitz bound on `closedBall 0 R` for `avgResG P Ae`. -/
theorem lipschitzOnWith_avgResG (P : MBEParams) (Ae : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun Y : ℂ × ℂ ↦ avgResG P Ae Y.1 Y.2) (closedBall 0 R) := by
  let K : ℝ≥0 :=
    ⟨(P.b₁ / 2) * ((R + ‖Ae‖) * (6 * R) + (3 * R ^ 2 + 1)), by have := P.b₁_pos; positivity⟩
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun U hU V hV ↦ ?_⟩
  have hU1 : ‖U.1‖ ≤ R := (le_max_left _ _).trans (mem_closedBall_zero_iff.1 hU)
  have hV2 : ‖V.2‖ ≤ R := (le_max_right _ _).trans (mem_closedBall_zero_iff.1 hV)
  have hU2 : ‖U.2‖ ≤ R := (le_max_right _ _).trans (mem_closedBall_zero_iff.1 hU)
  have hd1 : ‖U.1 - V.1‖ ≤ dist U V := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_sup_left
  have hd2 : ‖U.2 - V.2‖ ≤ dist U V := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_sup_right
  rw [dist_eq_norm, show avgResG P Ae U.1 U.2 - avgResG P Ae V.1 V.2 =
      -((P.b₁ / 2 : ℝ) : ℂ) * ((U.1 - V.1) + starRingEnd ℂ (U.1 - V.1) * V.2 ^ 2 +
        starRingEnd ℂ (U.1 + Ae) * ((U.2 - V.2) * (U.2 + V.2))) by
      simp only [avgResG_eq_neg_conj_sq, map_add, map_sub]; ring,
    norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (half_pos P.b₁_pos).le]
  have h2 : ‖starRingEnd ℂ (U.1 - V.1) * V.2 ^ 2‖ ≤ R ^ 2 * dist U V := by
    rw [norm_mul, Complex.norm_conj, norm_pow]
    exact (mul_le_mul hd1 (pow_le_pow_left₀ (norm_nonneg _) hV2 2) (by positivity)
      dist_nonneg).trans_eq (mul_comm _ _)
  have h3 : ‖starRingEnd ℂ (U.1 + Ae) * ((U.2 - V.2) * (U.2 + V.2))‖ ≤
      (R + ‖Ae‖) * (2 * R) * dist U V := by
    rw [norm_mul, Complex.norm_conj, norm_mul]
    have ha : ‖U.1 + Ae‖ ≤ R + ‖Ae‖ := (norm_add_le U.1 Ae).trans (by linarith)
    have hb : ‖U.2 + V.2‖ ≤ 2 * R := (norm_add_le U.2 V.2).trans (by linarith)
    exact (mul_le_mul ha (mul_le_mul hd2 hb (norm_nonneg _) dist_nonneg)
      (by positivity) (by positivity)).trans_eq (by ring)
  have htri : ‖(U.1 - V.1) + starRingEnd ℂ (U.1 - V.1) * V.2 ^ 2 +
      starRingEnd ℂ (U.1 + Ae) * ((U.2 - V.2) * (U.2 + V.2))‖ ≤
      ((R + ‖Ae‖) * (6 * R) + (3 * R ^ 2 + 1)) * dist U V := by
    have ha := (norm_add_le ((U.1 - V.1) + starRingEnd ℂ (U.1 - V.1) * V.2 ^ 2)
      (starRingEnd ℂ (U.1 + Ae) * ((U.2 - V.2) * (U.2 + V.2)))).trans
      (add_le_add (norm_add_le (U.1 - V.1) (starRingEnd ℂ (U.1 - V.1) * V.2 ^ 2)) le_rfl)
    have hr := mul_nonneg (by positivity : 0 ≤ R + ‖Ae‖) hR
    nlinarith [hd1, h2, h3, dist_nonneg (x := U) (y := V), hr]
  exact (mul_le_mul_of_nonneg_left htri (half_pos P.b₁_pos).le).trans_eq
    (by change _ = (P.b₁ / 2) * ((R + ‖Ae‖) * (6 * R) + (3 * R ^ 2 + 1)) * dist U V; ring)

/-- Uniform Lipschitz bound on `closedBall 0 R` for `avgResField P Ae`. -/
theorem lipschitzOnWith_avgResField (P : MBEParams) (Ae : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (avgResField P Ae) (closedBall 0 R) := by
  obtain ⟨K₂, hK₂⟩ := lipschitzOnWith_avgResG P Ae hR
  let K₁ : ℝ≥0 := ⟨|P.γ₁ / 2| + 3 * (P.vka₁ / 2), by have := P.vka₁_pos; positivity⟩
  refine ⟨max K₁ K₂, LipschitzOnWith.of_dist_le_mul fun U hU V hV ↦ ?_⟩; rw [Prod.dist_eq]
  exact sup_le (((lipschitzWith_avgResF P).lipschitzOnWith.dist_le_mul U hU V hV).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (le_max_left _ _)) dist_nonneg))
    ((hK₂.dist_le_mul U hU V hV).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (le_max_right _ _)) dist_nonneg))

/-- Uniform Lipschitz bound on `closedBall 0 R` for `avgSouthField P Ae`. -/
theorem lipschitzOnWith_avgSouthField (P : MBEParams) (Ae : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (avgSouthField P Ae) (closedBall 0 R) := by
  obtain ⟨K, hK⟩ := lipschitzOnWith_avgResField P Ae hR
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun U hU V hV ↦ ?_⟩
  have h := hK.dist_le_mul U hU V hV
  have heq : ‖-avgResG P Ae U.1 U.2 - -avgResG P Ae V.1 V.2‖ =
      ‖avgResG P Ae U.1 U.2 - avgResG P Ae V.1 V.2‖ := by rw [neg_sub_neg, norm_sub_rev]
  simp only [avgSouthField, avgResField, dist_eq_norm, Prod.norm_def, Prod.fst_sub,
    Prod.snd_sub] at h ⊢
  rwa [heq]

private lemma norm_eucl3_le_sum_abs (y : EuclideanSpace ℝ (Fin 3)) :
    ‖y‖ ≤ |y 0| + |y 1| + |y 2| := by
  have hsq : ‖y‖ ^ 2 ≤ (|y 0| + |y 1| + |y 2|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    nlinarith [sq_abs (y 0), sq_abs (y 1), sq_abs (y 2), abs_nonneg (y 0), abs_nonneg (y 1),
      abs_nonneg (y 2)]
  nlinarith [norm_nonneg y, abs_nonneg (y 0), abs_nonneg (y 1), abs_nonneg (y 2)]

private lemma abs_mul_sub_mul_le {k a b a' b' B₁ B₂ d : ℝ} (hk : 0 ≤ k) (ha : |a| ≤ B₁)
    (hb' : |b'| ≤ B₂) (hda : |a - a'| ≤ d) (hdb : |b - b'| ≤ d) (hB₁ : 0 ≤ B₁) (hd : 0 ≤ d) :
    |k * a * b - k * a' * b'| ≤ k * (B₁ + B₂) * d := by
  rw [show k * a * b - k * a' * b' = k * (a * (b - b') + (a - a') * b') by ring,
    abs_mul, abs_of_nonneg hk]
  have h1 : |a * (b - b') + (a - a') * b'| ≤ B₁ * d + d * B₂ := by
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul ha hdb (abs_nonneg _) hB₁) (mul_le_mul hda hb' (abs_nonneg _) hd)
  exact (mul_le_mul_of_nonneg_left h1 hk).trans_eq (by ring)

private lemma prod_dist_le_add_mul {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedAddCommGroup E₂] {x y : E₁ × E₂} {c₁ c₂ d : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hd : 0 ≤ d) (h1 : ‖x.1 - y.1‖ ≤ c₁ * d) (h2 : ‖x.2 - y.2‖ ≤ c₂ * d) :
    dist x y ≤ (c₁ + c₂) * d := by
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  exact sup_le (h1.trans (mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg le_rfl hc₂) hd))
    (h2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le hc₁ le_rfl) hd))

/-- Uniform Lipschitz bound on `closedBall 0 R` for `avgSphereField P Ae`. -/
theorem lipschitzOnWith_avgSphereField (P : MBEParams) (Ae : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (avgSphereField P Ae) (closedBall 0 R) := by
  let K : ℝ≥0 := ⟨(|P.γ₁ / 2| + P.vka₁ / 2) + 4 * P.b₁ * (2 * R + ‖Ae‖),
    by have := P.vka₁_pos; have := P.b₁_pos; positivity⟩
  refine ⟨K, LipschitzOnWith.of_dist_le_mul fun U hU V hV ↦ ?_⟩
  have hd1 : ‖U.1 - V.1‖ ≤ dist U V := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_sup_left
  have hd2 : ‖U.2 - V.2‖ ≤ dist U V := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_sup_right
  have hdy (i : Fin 3) : |U.2 i - V.2 i| ≤ dist U V := (PiLp.norm_apply_le (U.2 - V.2) i).trans hd2
  have hdre : |U.1.re - V.1.re| ≤ dist U V := (Complex.abs_re_le_norm (U.1 - V.1)).trans hd1
  have hdim : |U.1.im - V.1.im| ≤ dist U V := (Complex.abs_im_le_norm (U.1 - V.1)).trans hd1
  have hUre : |U.1.re + Ae.re| ≤ R + ‖Ae‖ := (abs_add_le _ _).trans (add_le_add
    ((Complex.abs_re_le_norm _).trans ((le_max_left _ _).trans (mem_closedBall_zero_iff.1 hU)))
    (Complex.abs_re_le_norm _))
  have hUim : |U.1.im + Ae.im| ≤ R + ‖Ae‖ := (abs_add_le _ _).trans (add_le_add
    ((Complex.abs_im_le_norm _).trans ((le_max_left _ _).trans (mem_closedBall_zero_iff.1 hU)))
    (Complex.abs_im_le_norm _))
  have hV2 (i : Fin 3) : |V.2 i| ≤ R :=
    (PiLp.norm_apply_le V.2 i).trans ((le_max_right _ _).trans (mem_closedBall_zero_iff.1 hV))
  have hfst : ‖(avgSphereField P Ae U).1 - (avgSphereField P Ae V).1‖ ≤
      (|P.γ₁ / 2| + P.vka₁ / 2) * dist U V := by
    rw [avgSphereField_def, avgSphereField_def, show -((P.γ₁ / 2 : ℝ) : ℂ) * U.1 +
        ((P.vka₁ / 4 : ℝ) : ℂ) * ((U.2 0 : ℂ) + Complex.I * (U.2 1 : ℂ)) -
        (-((P.γ₁ / 2 : ℝ) : ℂ) * V.1 +
          ((P.vka₁ / 4 : ℝ) : ℂ) * ((V.2 0 : ℂ) + Complex.I * (V.2 1 : ℂ))) =
        -((P.γ₁ / 2 : ℝ) : ℂ) * (U.1 - V.1) + ((P.vka₁ / 4 : ℝ) : ℂ) *
          (((U.2 0 - V.2 0 : ℝ) : ℂ) + Complex.I * ((U.2 1 - V.2 1 : ℝ) : ℂ)) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖((U.2 0 - V.2 0 : ℝ) : ℂ) + Complex.I * ((U.2 1 - V.2 1 : ℝ) : ℂ)‖ ≤ 2 * dist U V :=
      (norm_add_le _ _).trans (by
        rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]; linarith [hdy 0, hdy 1])
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by have := P.vka₁_pos; positivity)]
    have ha1 := mul_le_mul_of_nonneg_left hd1 (abs_nonneg (P.γ₁ / 2))
    have ha2 := mul_le_mul_of_nonneg_left h2 (by have := P.vka₁_pos; positivity : 0 ≤ P.vka₁ / 4)
    have hmul : |P.γ₁ / 2| * dist U V + (P.vka₁ / 4) * (2 * dist U V) =
        (|P.γ₁ / 2| + P.vka₁ / 2) * dist U V := by ring
    change |P.γ₁ / 2| * ‖U.1 - V.1‖ + P.vka₁ / 4 *
      ‖((U.2 0 - V.2 0 : ℝ) : ℂ) + Complex.I * ((U.2 1 - V.2 1 : ℝ) : ℂ)‖ ≤ _
    exact (add_le_add ha1 ha2).trans_eq hmul
  have hsnd : ‖(avgSphereField P Ae U).2 - (avgSphereField P Ae V).2‖ ≤
      4 * P.b₁ * (2 * R + ‖Ae‖) * dist U V := by
    refine (norm_eucl3_le_sum_abs _).trans ?_
    have hdre' : |(U.1.re + Ae.re) - (V.1.re + Ae.re)| ≤ dist U V := by
      simpa [add_sub_add_right_eq_sub] using hdre
    have hdim' : |(U.1.im + Ae.im) - (V.1.im + Ae.im)| ≤ dist U V := by
      simpa [add_sub_add_right_eq_sub] using hdim
    have p0 := abs_mul_sub_mul_le P.b₁_pos.le hUre (hV2 2) hdre' (hdy 2) (by positivity) dist_nonneg
    have p1 := abs_mul_sub_mul_le P.b₁_pos.le hUim (hV2 2) hdim' (hdy 2) (by positivity) dist_nonneg
    have p20 := abs_mul_sub_mul_le P.b₁_pos.le hUre (hV2 0) hdre' (hdy 0)
      (by positivity) dist_nonneg
    have p21 := abs_mul_sub_mul_le P.b₁_pos.le hUim (hV2 1) hdim' (hdy 1)
      (by positivity) dist_nonneg
    have h2 : |((avgSphereField P Ae U).2 - (avgSphereField P Ae V).2) 2| ≤
        2 * (P.b₁ * (R + ‖Ae‖ + R) * dist U V) := by
      have heq : ((avgSphereField P Ae U).2 - (avgSphereField P Ae V).2) 2 =
          -(P.b₁ * (U.1.re + Ae.re) * U.2 0 - P.b₁ * (V.1.re + Ae.re) * V.2 0) -
          (P.b₁ * (U.1.im + Ae.im) * U.2 1 - P.b₁ * (V.1.im + Ae.im) * V.2 1) := by
        simp [avgSphereField_def]; ring
      rw [heq]; exact (abs_sub _ _).trans (by rw [abs_neg]; linarith)
    change _ + _ + |((avgSphereField P Ae U).2 - (avgSphereField P Ae V).2) 2| ≤ _
    have p0' : |((avgSphereField P Ae U).2 - (avgSphereField P Ae V).2) 0| ≤
        P.b₁ * (R + ‖Ae‖ + R) * dist U V := by
      simpa only [PiLp.sub_apply, avgSphereField_def, Matrix.cons_val_zero, Fin.isValue] using p0
    have p1' : |((avgSphereField P Ae U).2 - (avgSphereField P Ae V).2) 1| ≤
        P.b₁ * (R + ‖Ae‖ + R) * dist U V := by
      simpa only [PiLp.sub_apply, avgSphereField_def, Matrix.cons_val_one, Matrix.cons_val_zero,
        Fin.isValue] using p1
    linarith [p0', p1', h2]
  exact prod_dist_le_add_mul (by have := P.vka₁_pos; positivity)
    (by have := P.b₁_pos; positivity) dist_nonneg hfst hsnd

/-- Uniform Lipschitz bound on `closedBall 0 R` for `northIntField P A_ext t` (uniform in `t`). -/
theorem lipschitzOnWith_northIntField (P : MBEParams) {A_ext : ℝ → ℝ} {M_A R : ℝ}
    (hA : ∀ t : ℝ, |A_ext t| ≤ M_A) (hM : 0 ≤ M_A) (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, ∀ t : ℝ, LipschitzOnWith K (northIntField P A_ext t) (closedBall 0 R) := by
  let K : ℝ≥0 := ⟨(|P.γ₁| + 3 * P.vka₁) + P.b₁ * (3 * R ^ 2 + 2 * M_A * R + 1),
    by have := P.vka₁_pos; have := P.b₁_pos; positivity⟩
  refine ⟨K, fun t ↦ LipschitzOnWith.of_dist_le_mul fun U hU V hV ↦ ?_⟩
  have hU1 : ‖U.1‖ ≤ R := (le_max_left _ _).trans (mem_closedBall_zero_iff.1 hU)
  have hV2 : ‖V.2‖ ≤ R := (le_max_right _ _).trans (mem_closedBall_zero_iff.1 hV)
  have hU2 : ‖U.2‖ ≤ R := (le_max_right _ _).trans (mem_closedBall_zero_iff.1 hU)
  have hd1 : ‖U.1 - V.1‖ ≤ dist U V := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_sup_left
  have hd2 : ‖U.2 - V.2‖ ≤ dist U V := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_sup_right
  have hfst : ‖northIntF P t U.1 U.2 - northIntF P t V.1 V.2‖ ≤
      (|P.γ₁| + 3 * P.vka₁) * dist U V := by
    rw [northIntF_def, northIntF_def, ← mul_sub, norm_mul, norm_mul, norm_neg, Complex.norm_I,
      one_mul, show ‖Complex.exp (Complex.I * (P.Ω : ℂ) * (t : ℂ))‖ = 1 by
        rw [show Complex.I * (P.Ω : ℂ) * (t : ℂ) = ((P.Ω * t : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I], one_mul]
    rw [← norm_rotComplex P.ω (-t) U.2, ← norm_rotComplex P.ω (-t) V.2,
      show ((P.γ₁ : ℂ) * ((rotComplex P.Ω (-t) U.1).im : ℂ) - (P.vka₁ : ℂ) *
          (((rotComplex P.ω (-t) U.2).im / (‖rotComplex P.ω (-t) U.2‖ ^ 2 + 1) : ℝ) : ℂ)) -
        ((P.γ₁ : ℂ) * ((rotComplex P.Ω (-t) V.1).im : ℂ) - (P.vka₁ : ℂ) *
          (((rotComplex P.ω (-t) V.2).im / (‖rotComplex P.ω (-t) V.2‖ ^ 2 + 1) : ℝ) : ℂ)) =
        (P.γ₁ : ℂ) * (((rotComplex P.Ω (-t) (U.1 - V.1)).im : ℝ) : ℂ) -
        (P.vka₁ : ℂ) * (((rotComplex P.ω (-t) U.2 / ((‖rotComplex P.ω (-t) U.2‖ ^ 2 + 1 : ℝ) : ℂ) -
          rotComplex P.ω (-t) V.2 / ((‖rotComplex P.ω (-t) V.2‖ ^ 2 + 1 : ℝ) : ℂ)).im : ℝ) : ℂ) by
      simp only [rotComplex_def, mul_sub, Complex.sub_im, Complex.div_ofReal_im]; push_cast; ring]
    refine (norm_sub_le _ _).trans ?_
    have hm1 : ‖(P.γ₁ : ℂ) * (((rotComplex P.Ω (-t) (U.1 - V.1)).im : ℝ) : ℂ)‖ ≤
        |P.γ₁| * dist U V := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((Complex.abs_im_le_norm _).trans (by rw [norm_rotComplex]; exact hd1)) (abs_nonneg _)
    have hm2 : ‖(P.vka₁ : ℂ) *
        (((rotComplex P.ω (-t) U.2 / ((‖rotComplex P.ω (-t) U.2‖ ^ 2 + 1 : ℝ) : ℂ) -
          rotComplex P.ω (-t) V.2 / ((‖rotComplex P.ω (-t) V.2‖ ^ 2 + 1 : ℝ) : ℂ)).im : ℝ) : ℂ)‖ ≤
        3 * P.vka₁ * dist U V := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg P.vka₁_pos.le, Complex.norm_real,
        Real.norm_eq_abs]
      have hlip := (Complex.abs_im_le_norm _).trans
        (norm_div_normSq_add_one_sub_le (rotComplex P.ω (-t) U.2) (rotComplex P.ω (-t) V.2))
      rw [show rotComplex P.ω (-t) U.2 - rotComplex P.ω (-t) V.2 =
          rotComplex P.ω (-t) (U.2 - V.2) by simp [rotComplex_def, mul_sub],
        norm_rotComplex P.ω (-t) (U.2 - V.2)] at hlip
      have h3 : 3 * ‖U.2 - V.2‖ ≤ 3 * dist U V := mul_le_mul_of_nonneg_left hd2 (by norm_num)
      exact (mul_le_mul_of_nonneg_left (hlip.trans h3) P.vka₁_pos.le).trans_eq (by ring)
    exact (add_le_add hm1 hm2).trans_eq (by ring)
  have hsnd : ‖northIntG P A_ext t U.1 U.2 - northIntG P A_ext t V.1 V.2‖ ≤
      P.b₁ * (3 * R ^ 2 + 2 * M_A * R + 1) * dist U V := by
    let eω := Complex.exp (Complex.I * (P.ω : ℂ) * (t : ℂ))
    let e2 := Complex.exp (-2 * Complex.I * (P.ω : ℂ) * (t : ℂ))
    have heω : ‖eω‖ = 1 := by
      dsimp [eω]; rw [show Complex.I * (P.ω : ℂ) * (t : ℂ) = ((P.ω * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have he2 : ‖e2‖ = 1 := by
      dsimp [e2]; rw [show -2 * Complex.I * (P.ω : ℂ) * (t : ℂ) =
        ((-2 * P.ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [show northIntG P A_ext t U.1 U.2 - northIntG P A_ext t V.1 V.2 = -(P.b₁ : ℂ) * eω *
        ((((rotComplex P.Ω (-t) U.1).re - (rotComplex P.Ω (-t) V.1).re : ℝ) : ℂ) *
            (e2 * V.2 ^ 2 + 1) +
          (((rotComplex P.Ω (-t) U.1).re + A_ext t : ℝ) : ℂ) *
            (e2 * ((U.2 - V.2) * (U.2 + V.2)))) by
          simp only [northIntG_def, eω, e2]; push_cast; ring,
      norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg P.b₁_pos.le, heω, mul_one]
    have hcd : |(rotComplex P.Ω (-t) U.1).re - (rotComplex P.Ω (-t) V.1).re| ≤ dist U V := by
      rw [show (rotComplex P.Ω (-t) U.1).re - (rotComplex P.Ω (-t) V.1).re =
        (rotComplex P.Ω (-t) (U.1 - V.1)).re by simp [rotComplex_def, mul_sub]]
      exact (Complex.abs_re_le_norm _).trans (by rw [norm_rotComplex]; exact hd1)
    have ht1 : ‖(((rotComplex P.Ω (-t) U.1).re - (rotComplex P.Ω (-t) V.1).re : ℝ) : ℂ) *
        (e2 * V.2 ^ 2 + 1)‖ ≤ (R ^ 2 + 1) * dist U V := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hb : ‖e2 * V.2 ^ 2 + 1‖ ≤ R ^ 2 + 1 := (norm_add_le (e2 * V.2 ^ 2) 1).trans (by
        rw [norm_mul, he2, one_mul, norm_pow, norm_one]
        nlinarith [pow_le_pow_left₀ (norm_nonneg V.2) hV2 2])
      exact (mul_le_mul hcd hb (norm_nonneg _) dist_nonneg).trans_eq (mul_comm _ _)
    have ht2 : ‖(((rotComplex P.Ω (-t) U.1).re + A_ext t : ℝ) : ℂ) *
        (e2 * ((U.2 - V.2) * (U.2 + V.2)))‖ ≤ (R + M_A) * (2 * R) * dist U V := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, he2, one_mul, norm_mul]
      have ha : |(rotComplex P.Ω (-t) U.1).re + A_ext t| ≤ R + M_A := (abs_add_le _ _).trans
        (add_le_add ((Complex.abs_re_le_norm _).trans (by rw [norm_rotComplex]; exact hU1)) (hA t))
      have hsum : ‖U.2 + V.2‖ ≤ 2 * R := (norm_add_le U.2 V.2).trans (by linarith)
      exact (mul_le_mul ha (mul_le_mul hd2 hsum (norm_nonneg _) dist_nonneg)
        (by positivity) (by positivity)).trans_eq (by ring)
    have hadd : ‖(((rotComplex P.Ω (-t) U.1).re - (rotComplex P.Ω (-t) V.1).re : ℝ) : ℂ) *
        (e2 * V.2 ^ 2 + 1) + (((rotComplex P.Ω (-t) U.1).re + A_ext t : ℝ) : ℂ) *
        (e2 * ((U.2 - V.2) * (U.2 + V.2)))‖ ≤ (3 * R ^ 2 + 2 * M_A * R + 1) * dist U V := by
      refine (norm_add_le _ _).trans ?_; nlinarith [ht1, ht2]
    exact (mul_le_mul_of_nonneg_left hadd P.b₁_pos.le).trans_eq (by ring)
  exact prod_dist_le_add_mul (by have := P.vka₁_pos; positivity)
    (by have := P.b₁_pos; positivity) dist_nonneg hfst hsnd

/-- Uniform Lipschitz bound on `closedBall 0 R` for `southIntField P A_ext t` (uniform in `t`). -/
theorem lipschitzOnWith_southIntField (P : MBEParams) {A_ext : ℝ → ℝ} {M_A R : ℝ}
    (hA : ∀ t : ℝ, |A_ext t| ≤ M_A) (hM : 0 ≤ M_A) (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, ∀ t : ℝ, LipschitzOnWith K (southIntField P A_ext t) (closedBall 0 R) := by
  obtain ⟨K, hK⟩ := lipschitzOnWith_northIntField P hA hM hR
  refine ⟨K, fun t ↦ LipschitzOnWith.of_dist_le_mul fun U hU V hV ↦ ?_⟩
  have h := (hK t).dist_le_mul U hU V hV
  have heq : ‖-northIntG P A_ext t U.1 U.2 - -northIntG P A_ext t V.1 V.2‖ =
      ‖northIntG P A_ext t U.1 U.2 - northIntG P A_ext t V.1 V.2‖ := by
    rw [neg_sub_neg, norm_sub_rev]
  simp only [southIntField, northIntField, dist_eq_norm, Prod.norm_def, Prod.fst_sub,
    Prod.snd_sub] at h ⊢
  rwa [heq]

/-- Uniform Lipschitz bound on `closedBall 0 R` for `sphereIntField P A_ext t` (uniform in `t`). -/
theorem lipschitzOnWith_sphereIntField (P : MBEParams) {A_ext : ℝ → ℝ} {M_A R : ℝ}
    (hA : ∀ t : ℝ, |A_ext t| ≤ M_A) (hM : 0 ≤ M_A) (hR : 0 ≤ R) :
    ∃ K : ℝ≥0, ∀ t : ℝ,
      LipschitzOnWith K (fun z : ℂ × EuclideanSpace ℝ (Fin 3) ↦ sphereIntField P A_ext t z.1 z.2)
        (closedBall 0 R) := by
  let K : ℝ≥0 := ⟨(|P.γ₁| + P.vka₁) + 8 * P.b₁ * (2 * R + M_A),
    by have := P.vka₁_pos; have := P.b₁_pos; positivity⟩
  refine ⟨K, fun t ↦ LipschitzOnWith.of_dist_le_mul fun U hU V hV ↦ ?_⟩
  have hU1 : ‖U.1‖ ≤ R := (le_max_left _ _).trans (mem_closedBall_zero_iff.1 hU)
  have hV2 (i : Fin 3) : |V.2 i| ≤ R :=
    (PiLp.norm_apply_le V.2 i).trans ((le_max_right _ _).trans (mem_closedBall_zero_iff.1 hV))
  have hd1 : ‖U.1 - V.1‖ ≤ dist U V := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_sup_left
  have hd2 : ‖U.2 - V.2‖ ≤ dist U V := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_sup_right
  have hdy (i : Fin 3) : |U.2 i - V.2 i| ≤ dist U V := (PiLp.norm_apply_le (U.2 - V.2) i).trans hd2
  have hcd_re : |(rotComplex P.Ω (-t) U.1).re - (rotComplex P.Ω (-t) V.1).re| ≤ dist U V := by
    rw [show (rotComplex P.Ω (-t) U.1).re - (rotComplex P.Ω (-t) V.1).re =
      (rotComplex P.Ω (-t) (U.1 - V.1)).re by simp [rotComplex_def, mul_sub]]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_rotComplex]; exact hd1)
  have hfst : ‖(sphereIntField P A_ext t U.1 U.2).1 - (sphereIntField P A_ext t V.1 V.2).1‖ ≤
      (|P.γ₁| + P.vka₁) * dist U V := by
    rw [sphereIntField_def, sphereIntField_def]; dsimp only
    rw [← mul_sub, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      show ‖Complex.exp (Complex.I * (P.Ω : ℂ) * (t : ℂ))‖ = 1 by
        rw [show Complex.I * (P.Ω : ℂ) * (t : ℂ) = ((P.Ω * t : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I], one_mul,
      show ((P.γ₁ : ℂ) * ((rotComplex P.Ω (-t) U.1).im : ℂ) - ((P.vka₁ / 2 : ℝ) : ℂ) *
            ((Real.cos (P.ω * t) * U.2 1 - Real.sin (P.ω * t) * U.2 0 : ℝ) : ℂ)) -
          ((P.γ₁ : ℂ) * ((rotComplex P.Ω (-t) V.1).im : ℂ) - ((P.vka₁ / 2 : ℝ) : ℂ) *
            ((Real.cos (P.ω * t) * V.2 1 - Real.sin (P.ω * t) * V.2 0 : ℝ) : ℂ)) =
          (P.γ₁ : ℂ) * (((rotComplex P.Ω (-t) (U.1 - V.1)).im : ℝ) : ℂ) -
            ((P.vka₁ / 2 : ℝ) : ℂ) * ((Real.cos (P.ω * t) * (U.2 1 - V.2 1) -
              Real.sin (P.ω * t) * (U.2 0 - V.2 0) : ℝ) : ℂ) by
        simp [rotComplex_def, mul_sub]; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := P.vka₁_pos; positivity),
      Complex.norm_real, Real.norm_eq_abs]
    have him : |(rotComplex P.Ω (-t) (U.1 - V.1)).im| ≤ dist U V :=
      (Complex.abs_im_le_norm _).trans (by rw [norm_rotComplex]; exact hd1)
    have htrig : |Real.cos (P.ω * t) * (U.2 1 - V.2 1) - Real.sin (P.ω * t) * (U.2 0 - V.2 0)| ≤
        2 * dist U V := by
      refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
      have c1 := mul_le_mul (Real.abs_cos_le_one (P.ω * t)) (hdy 1) (abs_nonneg _) zero_le_one
      have c2 := mul_le_mul (Real.abs_sin_le_one (P.ω * t)) (hdy 0) (abs_nonneg _) zero_le_one
      linarith
    have ha1 := mul_le_mul_of_nonneg_left him (abs_nonneg P.γ₁)
    have ha2 := mul_le_mul_of_nonneg_left htrig (by have := P.vka₁_pos; positivity : 0 ≤ P.vka₁ / 2)
    have hmul : |P.γ₁| * dist U V + (P.vka₁ / 2) * (2 * dist U V) =
        (|P.γ₁| + P.vka₁) * dist U V := by ring
    exact (add_le_add ha1 ha2).trans_eq hmul
  have hφU : |(rotComplex P.Ω (-t) U.1).re + A_ext t| ≤ R + M_A := (abs_add_le _ _).trans
    (add_le_add ((Complex.abs_re_le_norm _).trans (by rw [norm_rotComplex]; exact hU1)) (hA t))
  have hprod_t {i : Fin 3} (cs : ℝ) (hcs : |cs| ≤ 1) :
      |2 * P.b₁ * cs * ((rotComplex P.Ω (-t) U.1).re + A_ext t) * U.2 i -
        2 * P.b₁ * cs * ((rotComplex P.Ω (-t) V.1).re + A_ext t) * V.2 i| ≤
      2 * P.b₁ * (2 * R + M_A) * dist U V := by
    rw [show 2 * P.b₁ * cs * ((rotComplex P.Ω (-t) U.1).re + A_ext t) * U.2 i -
          2 * P.b₁ * cs * ((rotComplex P.Ω (-t) V.1).re + A_ext t) * V.2 i =
        cs * (2 * P.b₁ * (((rotComplex P.Ω (-t) U.1).re + A_ext t) * U.2 i -
          ((rotComplex P.Ω (-t) V.1).re + A_ext t) * V.2 i)) by ring,
      abs_mul, abs_mul, abs_of_pos (mul_pos two_pos P.b₁_pos)]
    have hcd' : |((rotComplex P.Ω (-t) U.1).re + A_ext t) -
        ((rotComplex P.Ω (-t) V.1).re + A_ext t)| ≤ dist U V := by
      simpa [add_sub_add_right_eq_sub] using hcd_re
    have h0 := abs_mul_sub_mul_le (k := 2 * P.b₁) (by have := P.b₁_pos; positivity)
      hφU (hV2 i) hcd' (hdy i) (by positivity) dist_nonneg
    have h0' : 2 * P.b₁ * |((rotComplex P.Ω (-t) U.1).re + A_ext t) * U.2 i -
        ((rotComplex P.Ω (-t) V.1).re + A_ext t) * V.2 i| ≤
        2 * P.b₁ * (2 * R + M_A) * dist U V := by
      have h0'' : |2 * P.b₁ * (((rotComplex P.Ω (-t) U.1).re + A_ext t) * U.2 i -
          ((rotComplex P.Ω (-t) V.1).re + A_ext t) * V.2 i)| ≤
          2 * P.b₁ * (2 * R + M_A) * dist U V := by
        simpa only [mul_sub, mul_assoc, show R + M_A + R = 2 * R + M_A by ring] using h0
      rwa [abs_mul, abs_of_pos (mul_pos two_pos P.b₁_pos)] at h0''
    exact (mul_le_of_le_one_left
      (mul_nonneg (mul_pos two_pos P.b₁_pos).le (abs_nonneg _)) hcs).trans h0'
  have hsnd : ‖(sphereIntField P A_ext t U.1 U.2).2 - (sphereIntField P A_ext t V.1 V.2).2‖ ≤
      8 * P.b₁ * (2 * R + M_A) * dist U V := by
    refine (norm_eucl3_le_sum_abs _).trans ?_
    have p0 := hprod_t (i := 2) (Real.cos (P.ω * t)) (Real.abs_cos_le_one _)
    have p1 := hprod_t (i := 2) (Real.sin (P.ω * t)) (Real.abs_sin_le_one _)
    have p20 := hprod_t (i := 0) (Real.cos (P.ω * t)) (Real.abs_cos_le_one _)
    have p21 := hprod_t (i := 1) (Real.sin (P.ω * t)) (Real.abs_sin_le_one _)
    have h2 : |((sphereIntField P A_ext t U.1 U.2).2 - (sphereIntField P A_ext t V.1 V.2).2) 2| ≤
        4 * P.b₁ * (2 * R + M_A) * dist U V := by
      rw [show ((sphereIntField P A_ext t U.1 U.2).2 - (sphereIntField P A_ext t V.1 V.2).2) 2 =
          -(2 * P.b₁ * Real.cos (P.ω * t) * ((rotComplex P.Ω (-t) U.1).re + A_ext t) * U.2 0 -
            2 * P.b₁ * Real.cos (P.ω * t) * ((rotComplex P.Ω (-t) V.1).re + A_ext t) * V.2 0) -
          (2 * P.b₁ * Real.sin (P.ω * t) * ((rotComplex P.Ω (-t) U.1).re + A_ext t) * U.2 1 -
            2 * P.b₁ * Real.sin (P.ω * t) * ((rotComplex P.Ω (-t) V.1).re + A_ext t) * V.2 1) by
        simp [sphereIntField_def]; ring]
      exact (abs_sub _ _).trans (by rw [abs_neg]; linarith)
    have p0' : |((sphereIntField P A_ext t U.1 U.2).2 - (sphereIntField P A_ext t V.1 V.2).2) 0| ≤
        2 * P.b₁ * (2 * R + M_A) * dist U V := by
      simp only [PiLp.sub_apply, sphereIntField_def, Matrix.cons_val_zero, Fin.isValue]
      rw [show 2 * P.b₁ * ((rotComplex P.Ω (-t) U.1).re + A_ext t) * Real.cos (P.ω * t) * U.2 2 -
          2 * P.b₁ * ((rotComplex P.Ω (-t) V.1).re + A_ext t) * Real.cos (P.ω * t) * V.2 2 =
          2 * P.b₁ * Real.cos (P.ω * t) * ((rotComplex P.Ω (-t) U.1).re + A_ext t) * U.2 2 -
          2 * P.b₁ * Real.cos (P.ω * t) * ((rotComplex P.Ω (-t) V.1).re + A_ext t) * V.2 2 by ring]
      exact p0
    have p1' : |((sphereIntField P A_ext t U.1 U.2).2 - (sphereIntField P A_ext t V.1 V.2).2) 1| ≤
        2 * P.b₁ * (2 * R + M_A) * dist U V := by
      simp only [PiLp.sub_apply, sphereIntField_def, Matrix.cons_val_one, Matrix.cons_val_zero,
        Fin.isValue]
      rw [show 2 * P.b₁ * ((rotComplex P.Ω (-t) U.1).re + A_ext t) * Real.sin (P.ω * t) * U.2 2 -
          2 * P.b₁ * ((rotComplex P.Ω (-t) V.1).re + A_ext t) * Real.sin (P.ω * t) * V.2 2 =
          2 * P.b₁ * Real.sin (P.ω * t) * ((rotComplex P.Ω (-t) U.1).re + A_ext t) * U.2 2 -
          2 * P.b₁ * Real.sin (P.ω * t) * ((rotComplex P.Ω (-t) V.1).re + A_ext t) * V.2 2 by ring]
      exact p1
    change _ + _ + |((sphereIntField P A_ext t U.1 U.2).2 -
      (sphereIntField P A_ext t V.1 V.2).2) 2| ≤ _
    linarith [p0', p1', h2]
  exact prod_dist_le_add_mul (by have := P.vka₁_pos; positivity)
    (by have := P.b₁_pos; positivity) dist_nonneg hfst hsnd

end AveragedFields

/-! ### 4. Harmonic Index Frequencies and Pumping Cesàro Average (`\ref{Apav}`) -/

section PumpingCesaro

/-- Finite harmonic index type for quasiperiodic interaction decompositions:
`inl ()` gives `2 * Ω`, `inr (inl k)` gives `freqs k + Ω`, and `inr (inr k)` gives `freqs k - Ω`. -/
abbrev IntTrigIdx (N : ℕ) : Type := Unit ⊕ Fin N ⊕ Fin N

/-- Nonzero frequencies associated to `IntTrigIdx N`. -/
def intTrigFreq (Ω : ℝ) {N : ℕ} (freqs : Fin N → ℝ) : IntTrigIdx N → ℝ
  | Sum.inl () => 2 * Ω
  | Sum.inr (Sum.inl k) => freqs k + Ω
  | Sum.inr (Sum.inr k) => freqs k - Ω
@[simp, grind =] lemma intTrigFreq_inl (Ω : ℝ) {N : ℕ} (freqs : Fin N → ℝ) :
    intTrigFreq Ω freqs (Sum.inl ()) = 2 * Ω := rfl
@[simp, grind =] lemma intTrigFreq_inr_inl (Ω : ℝ) {N : ℕ} (freqs : Fin N → ℝ) (k : Fin N) :
    intTrigFreq Ω freqs (Sum.inr (Sum.inl k)) = freqs k + Ω := rfl
@[simp, grind =] lemma intTrigFreq_inr_inr (Ω : ℝ) {N : ℕ} (freqs : Fin N → ℝ) (k : Fin N) :
    intTrigFreq Ω freqs (Sum.inr (Sum.inr k)) = freqs k - Ω := rfl

theorem intTrigFreq_ne_zero {Ω : ℝ} (hΩ : 0 < Ω) {N : ℕ} {freqs : Fin N → ℝ}
    (hf : ∀ k, freqs k ≠ Ω ∧ freqs k ≠ -Ω) (i : IntTrigIdx N) : intTrigFreq Ω freqs i ≠ 0 := by
  rcases i with ⟨⟩ | (k | k)
  · exact (mul_pos two_pos hΩ).ne'
  · exact add_eq_zero_iff_eq_neg.not.2 (hf k).2
  · exact sub_ne_zero.2 (hf k).1

private lemma tendsto_cesaro_of_isKBMVectorFieldOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {v : ℝ → F → F} {vbar : F → F} {y : F}
    (hkbm : ODE.IsKBMVectorFieldOn v vbar {y}) (hcont : Continuous (fun s ↦ v s y)) :
    Tendsto (fun T : ℝ ↦ (1 / T) • ∫ s in (0 : ℝ)..T, v s y) atTop (𝓝 (vbar y)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T₀, hT₀, hbd⟩ := hkbm (ε / 2) (half_pos hε)
  refine ⟨T₀, fun T hT ↦ ?_⟩
  have hT_pos : 0 < T := hT₀.trans_le hT
  have hsub : ((1 / T) • ∫ s in (0 : ℝ)..T, v s y) - vbar y =
      (1 / T) • ∫ s in (0 : ℝ)..T, (v s y - vbar y) := by
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 T) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul, one_div,
      inv_mul_cancel₀ hT_pos.ne', one_smul]
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hT_pos.le)]
  exact (hbd T hT y (mem_singleton y)).trans_lt (half_lt_self hε)

private lemma cexp_neg_I_mul_eq (r t : ℝ) :
    Complex.exp (-Complex.I * (r : ℂ) * (t : ℂ)) =
      (Real.cos (r * t) : ℂ) - Complex.I * (Real.sin (r * t) : ℂ) := by
  rw [show -Complex.I * (r : ℂ) * (t : ℂ) = (((-(r * t) : ℝ) : ℂ)) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma cexp_I_eq (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

private lemma cexp_neg_I_eq (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
  have h := cexp_neg_I_mul_eq θ 1; rw [mul_one, Complex.ofReal_one, mul_one] at h; exact h

private lemma exp_cesaro_trig (r : ℝ) (A : ℂ) (t : ℝ) :
    A * Complex.exp (Complex.I * (r : ℂ) * (t : ℂ)) =
      Real.cos (r * t) • A + Real.sin (r * t) • (Complex.I * A) := by
  rw [cexp_I_mul_eq_cos_add_I_sin, Complex.real_smul, Complex.real_smul]; ring

private lemma re_cexp_neg_eq (θ : ℝ) (W : ℂ) :
    (((Complex.exp (-Complex.I * (θ : ℂ)) * W).re : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (Complex.exp (-Complex.I * (θ : ℂ)) * W +
        Complex.exp (Complex.I * (θ : ℂ)) * starRingEnd ℂ W) := by
  rw [cexp_neg_I_eq θ, cexp_I_eq θ]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.one_re, Complex.one_im] <;> ring

private lemma two_re_mul_cexp_eq (Ω ψ : ℝ) (A : ℂ) (t : ℝ) :
    (2 : ℂ) * (((A * Complex.exp (-Complex.I * (ψ : ℂ) * (t : ℂ))).re : ℝ) : ℂ) *
      Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ)) =
      A * Complex.exp (Complex.I * ((Ω - ψ : ℝ) : ℂ) * (t : ℂ)) +
        starRingEnd ℂ A * Complex.exp (Complex.I * ((Ω + ψ : ℝ) : ℂ) * (t : ℂ)) := by
  have hre : (2 : ℂ) * (((A * Complex.exp (-Complex.I * (ψ : ℂ) * (t : ℂ))).re : ℝ) : ℂ) =
      A * Complex.exp (-Complex.I * (ψ : ℂ) * (t : ℂ)) +
        starRingEnd ℂ A * Complex.exp (Complex.I * (ψ : ℂ) * (t : ℂ)) := by
    rw [mul_comm A _, show Complex.I * (ψ : ℂ) * (t : ℂ) = Complex.I * ((ψ * t : ℝ) : ℂ) by
        push_cast; ring, show -Complex.I * (ψ : ℂ) * (t : ℂ) = -Complex.I * ((ψ * t : ℝ) : ℂ)
        by push_cast; ring, re_cexp_neg_eq (ψ * t) A]
    ring
  rw [hre, add_mul, show A * Complex.exp (-Complex.I * (ψ : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ)) =
      A * Complex.exp (Complex.I * ((Ω - ψ : ℝ) : ℂ) * (t : ℂ)) by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring,
    show starRingEnd ℂ A * Complex.exp (Complex.I * (ψ : ℂ) * (t : ℂ)) *
        Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ)) =
      starRingEnd ℂ A * Complex.exp (Complex.I * ((Ω + ψ : ℝ) : ℂ) * (t : ℂ)) by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring]

/-- Formula `\ref{Apav}`: Cesàro average `2 * ⟨A^e(t) e^{i Ω t}⟩ = A^e` (`pumping.resAmp`). -/
theorem pumping_cesaro_tendsto {Ω : ℝ} (hΩ : 0 < Ω) (pumping : QuasiperiodicPumping Ω) :
    Tendsto (fun T : ℝ ↦ (2 / T) • ∫ s in (0 : ℝ)..T,
      (pumping.eval s : ℂ) * Complex.exp (Complex.I * (Ω : ℂ) * (s : ℂ)))
      atTop (𝓝 pumping.resAmp) := by
  let a : IntTrigIdx pumping.numFreqs → ℂ → ℂ := fun i _ ↦ match i with
    | Sum.inl () => starRingEnd ℂ pumping.resAmp
    | Sum.inr (Sum.inl k) => starRingEnd ℂ (pumping.amps k)
    | Sum.inr (Sum.inr k) => pumping.amps k
  let b : IntTrigIdx pumping.numFreqs → ℂ → ℂ := fun i _ ↦ match i with
    | Sum.inl () => Complex.I * starRingEnd ℂ pumping.resAmp
    | Sum.inr (Sum.inl k) => Complex.I * starRingEnd ℂ (pumping.amps k)
    | Sum.inr (Sum.inr k) => -Complex.I * pumping.amps k
  let ν := intTrigFreq Ω pumping.freqs
  have hν : ∀ i, ν i ≠ 0 := intTrigFreq_ne_zero hΩ pumping.hfreqs
  have hid : ∀ s : ℝ, (2 : ℂ) * (pumping.eval s : ℂ) *
      Complex.exp (Complex.I * (Ω : ℂ) * (s : ℂ)) =
      pumping.resAmp + ∑ i, (Real.cos (ν i * s) • a i 0 + Real.sin (ν i * s) • b i 0) := by
    intro s
    have hev : (pumping.eval s : ℂ) =
        (((pumping.resAmp * Complex.exp (-Complex.I * (Ω : ℂ) * (s : ℂ))).re : ℝ) : ℂ) +
        ∑ k, (((pumping.amps k * Complex.exp (-Complex.I * (pumping.freqs k : ℂ) * (s : ℂ))).re :
          ℝ) : ℂ) := by
      rw [QuasiperiodicPumping.eval_def, Complex.add_re, Complex.re_sum]; push_cast; rfl
    rw [hev, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
      two_re_mul_cexp_eq Ω Ω pumping.resAmp s, sub_self, Complex.ofReal_zero, mul_zero, zero_mul,
      Complex.exp_zero, mul_one, show Ω + Ω = 2 * Ω by ring,
      exp_cesaro_trig (2 * Ω) (starRingEnd ℂ pumping.resAmp) s]
    simp only [Fintype.sum_sum_type, Fintype.univ_punit, Finset.sum_singleton,
      Finset.sum_add_distrib, ν, intTrigFreq, a, b]
    have hsum : ∑ k : Fin pumping.numFreqs, (2 : ℂ) * (((pumping.amps k * Complex.exp (-Complex.I *
        (pumping.freqs k : ℂ) * (s : ℂ))).re : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Ω : ℂ) * (s : ℂ)) =
        ∑ k, (Real.cos ((pumping.freqs k + Ω) * s) • starRingEnd ℂ (pumping.amps k) +
          Real.sin ((pumping.freqs k + Ω) * s) • (Complex.I * starRingEnd ℂ (pumping.amps k))) +
        ∑ k, (Real.cos ((pumping.freqs k - Ω) * s) • pumping.amps k +
          Real.sin ((pumping.freqs k - Ω) * s) • (-Complex.I * pumping.amps k)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [two_re_mul_cexp_eq Ω (pumping.freqs k) (pumping.amps k) s,
        exp_cesaro_trig (Ω - pumping.freqs k) (pumping.amps k) s,
        exp_cesaro_trig (Ω + pumping.freqs k) (starRingEnd ℂ (pumping.amps k)) s,
        show (Ω - pumping.freqs k) * s = -((pumping.freqs k - Ω) * s) by ring,
        show (Ω + pumping.freqs k) * s = (pumping.freqs k + Ω) * s by ring,
        Real.cos_neg, Real.sin_neg, neg_smul, ← smul_neg]
      simp only [Complex.real_smul]; ring
    rw [hsum]; simp only [Complex.real_smul, Finset.sum_add_distrib]; ring
  have hkbm := ODE.isKBMVectorFieldOn_trigSum (fun _ : ℂ ↦ pumping.resAmp) a b hν
    (K := {(0 : ℂ)}) (fun i ↦ ⟨‖a i 0‖, fun _ h ↦ by rw [mem_singleton_iff.1 h]⟩)
    (fun i ↦ ⟨‖b i 0‖, fun _ h ↦ by rw [mem_singleton_iff.1 h]⟩)
  have hcont : Continuous (fun s : ℝ ↦ (2 : ℂ) * (pumping.eval s : ℂ) *
      Complex.exp (Complex.I * (Ω : ℂ) * (s : ℂ))) := by
    have := pumping.continuous_eval; fun_prop
  have hlim := tendsto_cesaro_of_isKBMVectorFieldOn
    (v := fun t _ ↦ (2 : ℂ) * (pumping.eval t : ℂ) * Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ)))
    (vbar := fun _ ↦ pumping.resAmp) (y := 0)
    (by dsimp [ν, a, b] at hid; rw [show (fun s (_ : ℂ) ↦ (2 : ℂ) * (pumping.eval s : ℂ) *
      Complex.exp (Complex.I * (Ω : ℂ) * (s : ℂ))) = fun s y ↦ pumping.resAmp +
      ∑ i, (Real.cos (ν i * s) • a i y + Real.sin (ν i * s) • b i y) from
      funext fun s ↦ funext fun _ ↦ hid s]; exact hkbm) hcont
  refine hlim.congr fun T ↦ ?_
  simp_rw [mul_assoc]; rw [intervalIntegral.integral_const_mul (2 : ℂ)]
  simp only [Complex.real_smul]; push_cast; ring


end PumpingCesaro

end Papers.arxiv_2603_17888
