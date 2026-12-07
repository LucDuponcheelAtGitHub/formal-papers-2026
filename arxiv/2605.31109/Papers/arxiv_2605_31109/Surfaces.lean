module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabin-Viorel Anton, Bernardo Sousa Alves,
   Christian Siemes, Jose van den IJssel, Pieter N. A. M. Visser, "An extended scattering kernel
   formalism for multi-scale gas-surface dynamics", arXiv:2605.31109 (v2),
   https://arxiv.org/abs/2605.31109. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import Papers.arxiv_2605_31109.Frames

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# Single-Scale Rough Surfaces, Height Representation, Shadowing, and Visible Flux

Phase-space kinematics, `C²` level-set surfaces and local normals (`def:surface_general`),
global height-representation equivalence via Darboux's theorem and the implicit function theorem
(`def:surface_height`), Taylor characteristic length scale (`def:length_scale`), single-scale
two-point shadowing, one-point shadowing/masking, and hazard rates (`def:shadowing_single_scale`),
and the visible particle flux (`def:visible_flux`).

## Main declarations

- Phase-space kinematics: `PhaseState`, `ballisticState`, `timeReverseState`,
  `transformPhaseState`, `measurePreserving_transformPhaseState`,
  `localFrameIsoOfNormal_inner_stdE2`.
- General surfaces (`def:surface_general`): `spatialFDeriv`, `LevelSetSurface`,
  `LevelSetSurface.slice`, `LevelSetSurface.spacetime`, `LevelSetSurface.spatialGrad`,
  `LevelSetSurface.localNormal`, `NormalDensity`, `GeneralSurface`.
- Height representation (`def:surface_height`): `vec3OfXY`, `projXY`,
  `HeightLevelSetCondition`, `HeightSurface`, `HeightSurface.toLevelSetSurface`,
  `existsUnique_height_of_levelSet`, `HeightSurface.rawNormal`, `localNormal_heightSurface_eq`.
- Characteristic length scale (`def:length_scale`): `RandomHeightField`,
  `RandomHeightField.autocovarianceAt`, `RandomHeightField.autocovariance`,
  `powerSpectralDensity`, `characteristicLengthScale`.
- Shadowing and masking (`def:shadowing_single_scale`): `ShadowingSystem`,
  `HasShadowingLimits`, `HasTimeReversalSymmetry`, `HasShadowingReciprocity`,
  `HasCorrectedHazardRate`, `HasLiteralHazardRate`.
- Visible flux (`def:visible_flux`): `visibleFluxSmooth`, `visibleFlux`.

## Source correspondence

- `sn-article.tex` (`arXiv:2605.31109v2`, lines 195–448):
  `\label{def:surface_general}`, `\label{def:visible_flux}`.

## Formalization Notes

- In `\label{def:shadowing_single_scale}`, the literal hazard-rate identity writes
  `d/dt S(r_i, v_i, t_i | r_r, v_r, t_r) = S(...) f_φ(...)` without a minus sign while
  requiring `f_φ ≥ 0` and later integrating `∫_0^∞ S f_φ dτ = 1 - S(φ_r)`; we record both the
  corrected form (`HasCorrectedHazardRate`, with minus sign) and the literal signed form
  (`HasLiteralHazardRate`).
-/

public section

namespace Papers.arxiv_2605_31109

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ContDiff

noncomputable section

/-! ### 1. Phase-space kinematics -/

/-- Particle phase-space state `(r, v, t)` in `ℝ³ × ℝ³ × ℝ`. -/
abbrev PhaseState := EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ

/-- Free ballistic advection `(r + τ • v, v, t + τ)` from `φ = (r, v, t)` over duration `τ`. -/
def ballisticState (φ : PhaseState) (τ : ℝ) : PhaseState :=
  (φ.1 + τ • φ.2.1, φ.2.1, φ.2.2 + τ)

theorem ballisticState_def (φ : PhaseState) (τ : ℝ) :
    ballisticState φ τ = (φ.1 + τ • φ.2.1, φ.2.1, φ.2.2 + τ) := by rw [ballisticState]

@[simp] theorem ballisticState_zero (φ : PhaseState) : ballisticState φ 0 = φ := by
  simp [ballisticState_def]

@[simp] theorem ballisticState_fst (φ : PhaseState) (τ : ℝ) :
    (ballisticState φ τ).1 = φ.1 + τ • φ.2.1 := by rw [ballisticState_def]

@[simp] theorem ballisticState_snd (φ : PhaseState) (τ : ℝ) :
    (ballisticState φ τ).2 = (φ.2.1, φ.2.2 + τ) := by rw [ballisticState_def]

/-- Phase-space time-reversal map `(r, v, t) ↦ (r, -v, -t)`. -/
def timeReverseState (φ : PhaseState) : PhaseState := (φ.1, -φ.2.1, -φ.2.2)

theorem timeReverseState_def (φ : PhaseState) :
    timeReverseState φ = (φ.1, -φ.2.1, -φ.2.2) := by rw [timeReverseState]

@[simp] theorem timeReverseState_involutive (φ : PhaseState) :
    timeReverseState (timeReverseState φ) = φ := by simp [timeReverseState_def]

@[simp] theorem timeReverseState_fst (φ : PhaseState) : (timeReverseState φ).1 = φ.1 := by
  rw [timeReverseState_def]

@[simp] theorem timeReverseState_snd (φ : PhaseState) :
    (timeReverseState φ).2 = (-φ.2.1, -φ.2.2) := by rw [timeReverseState_def]

/-- Apply a spatial linear isometry equivalence `e` to `(r, v, t)`. -/
def transformPhaseState
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (φ : PhaseState) :
    PhaseState :=
  (e φ.1, e φ.2.1, φ.2.2)

theorem transformPhaseState_def
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (φ : PhaseState) :
    transformPhaseState e φ = (e φ.1, e φ.2.1, φ.2.2) := by rw [transformPhaseState]

@[simp] theorem transformPhaseState_refl (φ : PhaseState) :
    transformPhaseState (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) φ = φ := by
  simp [transformPhaseState_def]

@[simp] theorem transformPhaseState_fst
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (φ : PhaseState) :
    (transformPhaseState e φ).1 = e φ.1 := by rw [transformPhaseState_def]

@[simp] theorem transformPhaseState_snd
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (φ : PhaseState) :
    (transformPhaseState e φ).2 = (e φ.2.1, φ.2.2) := by rw [transformPhaseState_def]

theorem transformPhaseState_timeReverseState
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (φ : PhaseState) :
    transformPhaseState e (timeReverseState φ) =
      timeReverseState (transformPhaseState e φ) := by
  simp [transformPhaseState_def, timeReverseState_def, map_neg]

theorem measurePreserving_transformPhaseState
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    MeasurePreserving (transformPhaseState e) volume volume := by
  have heq : transformPhaseState e = Prod.map e (Prod.map e id) := by ext1 φ; rfl
  rw [heq, Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3) × ℝ),
    Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 3)) ℝ]
  exact e.measurePreserving.prod (e.measurePreserving.prod (MeasurePreserving.id volume))

/-- Inner product with `stdE2` in the local frame of `nL` equals inner product with `nL.1`. -/
theorem localFrameIsoOfNormal_inner_stdE2 (nL : KineticTransport.UnitSphere 3)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪localFrameIsoOfNormal nL v, stdE2⟫_ℝ = ⟪v, nL.1⟫_ℝ := by
  rw [← localFrameIsoOfNormal_apply_self nL, LinearIsometryEquiv.inner_map_map]

/-! ### 2. General level-set surfaces and local normals (`def:surface_general`) -/

/-- Spatial Fréchet derivative `D_r Γ(r, t)` with respect to `r ∈ ℝ³` at fixed time `t`. -/
def spatialFDeriv (Γ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) :=
  fderiv ℝ (fun r' ↦ Γ (r', t)) r

theorem spatialFDeriv_def (Γ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    spatialFDeriv Γ r t = fderiv ℝ (fun r' ↦ Γ (r', t)) r := by rw [spatialFDeriv]

@[simp] theorem spatialFDeriv_apply (Γ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    spatialFDeriv Γ r t v = fderiv ℝ (fun r' ↦ Γ (r', t)) r v := by rw [spatialFDeriv_def]

/-- Admissible `C²` level-set surface `Ψ = {(r, t) | Γ(r, t) = 0}` (`def:surface_general`). -/
@[ext]
structure LevelSetSurface where
  /-- Defining level-set function `Γ(r, t)`. -/
  gamma : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ
  /-- `Γ` is of class `C²` on `ℝ³ × ℝ`. -/
  contDiff_gamma : ContDiff ℝ 2 gamma
  /-- Non-vanishing spatial gradient on the zero level set. -/
  grad_ne_zero : ∀ r t, gamma (r, t) = 0 → spatialFDeriv gamma r t ≠ 0

/-- Time slice `Ψ(t) = {r ∈ ℝ³ | Γ(r, t) = 0}` of a level-set surface. -/
def LevelSetSurface.slice (Ψ : LevelSetSurface) (t : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {r | Ψ.gamma (r, t) = 0}

theorem LevelSetSurface.slice_def (Ψ : LevelSetSurface) (t : ℝ) :
    Ψ.slice t = {r | Ψ.gamma (r, t) = 0} := by rw [LevelSetSurface.slice]

@[simp] theorem LevelSetSurface.mem_slice_iff (Ψ : LevelSetSurface) (t : ℝ)
    (r : EuclideanSpace ℝ (Fin 3)) : r ∈ Ψ.slice t ↔ Ψ.gamma (r, t) = 0 := by
  rw [LevelSetSurface.slice_def]; rfl

/-- Space-time zero level set `Ψ = {(r, t) ∈ ℝ³ × ℝ | Γ(r, t) = 0}`. -/
def LevelSetSurface.spacetime (Ψ : LevelSetSurface) : Set (EuclideanSpace ℝ (Fin 3) × ℝ) :=
  {p | Ψ.gamma p = 0}

theorem LevelSetSurface.spacetime_def (Ψ : LevelSetSurface) :
    Ψ.spacetime = {p | Ψ.gamma p = 0} := by rw [LevelSetSurface.spacetime]

@[simp] theorem LevelSetSurface.mem_spacetime_iff (Ψ : LevelSetSurface)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) : p ∈ Ψ.spacetime ↔ Ψ.gamma p = 0 := by
  rw [LevelSetSurface.spacetime_def]; rfl

/-- Spatial gradient `∇_r Γ(r, t) ∈ ℝ³` via Riesz representation. -/
def LevelSetSurface.spatialGrad (Ψ : LevelSetSurface)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm (spatialFDeriv Ψ.gamma r t)

theorem LevelSetSurface.spatialGrad_def (Ψ : LevelSetSurface)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Ψ.spatialGrad r t =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
        (spatialFDeriv Ψ.gamma r t) := by rw [LevelSetSurface.spatialGrad]

theorem LevelSetSurface.inner_spatialGrad (Ψ : LevelSetSurface)
    (r v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ⟪Ψ.spatialGrad r t, v⟫_ℝ = spatialFDeriv Ψ.gamma r t v := by
  rw [LevelSetSurface.spatialGrad_def, InnerProductSpace.toDual_symm_apply]

theorem LevelSetSurface.spatialGrad_ne_zero (Ψ : LevelSetSurface)
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (h : (r, t) ∈ Ψ.spacetime) :
    Ψ.spatialGrad r t ≠ 0 := by
  rw [LevelSetSurface.spatialGrad_def, ne_eq, LinearIsometryEquiv.map_eq_zero_iff]
  exact Ψ.grad_ne_zero r t ((Ψ.mem_spacetime_iff (r, t)).mp h)

/-- Unit local normal field `n_L(r, t) = ∇_r Γ(r, t) / ‖∇_r Γ(r, t)‖`. -/
def LevelSetSurface.localNormal (Ψ : LevelSetSurface)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ‖Ψ.spatialGrad r t‖⁻¹ • Ψ.spatialGrad r t

theorem LevelSetSurface.localNormal_def (Ψ : LevelSetSurface)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Ψ.localNormal r t = ‖Ψ.spatialGrad r t‖⁻¹ • Ψ.spatialGrad r t := by
  rw [LevelSetSurface.localNormal]

theorem LevelSetSurface.norm_localNormal_eq_one (Ψ : LevelSetSurface)
    {r : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (h : (r, t) ∈ Ψ.spacetime) :
    ‖Ψ.localNormal r t‖ = 1 := by
  rw [LevelSetSurface.localNormal_def, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Ψ.spatialGrad_ne_zero h))

/-- Probability density `p_n : S² → [0, ∞)` of local surface normals (`def:surface_general`). -/
@[ext]
structure NormalDensity where
  /-- Underlying density function on `S²`. -/
  toFun : KineticTransport.UnitSphere 3 → ℝ
  /-- Non-negativity of the density. -/
  nonneg : ∀ nL, 0 ≤ toFun nL
  /-- Integrability with respect to surface measure on `S²`. -/
  integrable : Integrable toFun (KineticTransport.sphereMeasure 3)
  /-- Normalization `∫_{S²} p_n(n_L) dn_L = 1`. -/
  integral_eq_one : ∫ nL, toFun nL ∂(KineticTransport.sphereMeasure 3) = 1

instance : CoeFun NormalDensity (fun _ ↦ KineticTransport.UnitSphere 3 → ℝ) where
  coe := NormalDensity.toFun

@[simp] theorem NormalDensity.coe_mk (f : KineticTransport.UnitSphere 3 → ℝ) (h1 h2 h3) :
    ((NormalDensity.mk f h1 h2 h3 : NormalDensity) : KineticTransport.UnitSphere 3 → ℝ) = f := rfl

theorem NormalDensity.apply_nonneg (p : NormalDensity) (nL : KineticTransport.UnitSphere 3) :
    0 ≤ p nL := p.nonneg nL

/-- General ensemble rough surface pairing a `LevelSetSurface` with a normal PDF. -/
@[ext]
structure GeneralSurface where
  /-- Level-set geometry `Ψ`. -/
  surface : LevelSetSurface
  /-- Stationary homogeneous local-normal PDF `p_n`. -/
  normalPdf : NormalDensity

/-! ### 3. Height representation and implicit function theorem (`def:surface_height`) -/

/-- Embed `(xy, z) ∈ ℝ² × ℝ` into `ℝ³`. -/
def vec3OfXY (xy : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![xy 0, xy 1, z]

theorem vec3OfXY_def (xy : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    vec3OfXY xy z = WithLp.toLp 2 ![xy 0, xy 1, z] := by rw [vec3OfXY]

@[simp] theorem vec3OfXY_zero (xy : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    vec3OfXY xy z 0 = xy 0 := by simp [vec3OfXY_def]

@[simp] theorem vec3OfXY_one (xy : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    vec3OfXY xy z 1 = xy 1 := by simp [vec3OfXY_def]

@[simp] theorem vec3OfXY_two (xy : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    vec3OfXY xy z 2 = z := by simp [vec3OfXY_def]

/-- Project `r ∈ ℝ³` onto in-plane coordinates `(r₀, r₁) ∈ ℝ²`. -/
def projXY (r : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![r 0, r 1]

theorem projXY_def (r : EuclideanSpace ℝ (Fin 3)) :
    projXY r = WithLp.toLp 2 ![r 0, r 1] := by rw [projXY]

@[simp] theorem projXY_zero (r : EuclideanSpace ℝ (Fin 3)) : projXY r 0 = r 0 := by
  simp [projXY_def]

@[simp] theorem projXY_one (r : EuclideanSpace ℝ (Fin 3)) : projXY r 1 = r 1 := by
  simp [projXY_def]

@[simp] theorem projXY_vec3OfXY (xy : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    projXY (vec3OfXY xy z) = xy := by ext i; fin_cases i <;> simp

@[simp] theorem vec3OfXY_projXY (r : EuclideanSpace ℝ (Fin 3)) :
    vec3OfXY (projXY r) (r 2) = r := by ext i; fin_cases i <;> simp

private def vec3OfXYCLM :
    EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _),
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ _ _),
      ContinuousLinearMap.snd ℝ _ _])

private theorem vec3OfXYCLM_apply (p : EuclideanSpace ℝ (Fin 2) × ℝ) :
    vec3OfXYCLM p = vec3OfXY p.1 p.2 := by ext i; fin_cases i <;> simp [vec3OfXYCLM]

private def projXYCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3),
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)])

private theorem projXYCLM_apply (r : EuclideanSpace ℝ (Fin 3)) : projXYCLM r = projXY r := by
  ext i; fin_cases i <;> simp [projXYCLM]

theorem contDiff_vec3OfXY (n : ℕ∞ω) :
    ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ vec3OfXY p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ vec3OfXY p.1 p.2) = vec3OfXYCLM :=
    funext fun p ↦ (vec3OfXYCLM_apply p).symm
  rw [heq]
  exact vec3OfXYCLM.contDiff (n := n)

theorem contDiff_projXY (n : ℕ∞ω) : ContDiff ℝ n projXY := by
  have heq : projXY = projXYCLM := funext fun r ↦ (projXYCLM_apply r).symm
  rw [heq]
  exact projXYCLM.contDiff (n := n)

/-- Conditions ensuring `Γ(x, y, z, t) = 0` admits a unique global `C²` height function
`z = ξ(x, y, t)` (`def:surface_height`). -/
def HeightLevelSetCondition (Γ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 Γ ∧
    (∀ xy z t, deriv (fun z' ↦ Γ (vec3OfXY xy z', t)) z ≠ 0) ∧
    (∀ xy t,
      (∃ c > 0, ∀ᶠ z in atTop, c ≤ Γ (vec3OfXY xy z, t)) ∧
      (∃ c < 0, ∀ᶠ z in atBot, Γ (vec3OfXY xy z, t) ≤ c))

theorem HeightLevelSetCondition_def (Γ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) :
    HeightLevelSetCondition Γ =
      (ContDiff ℝ 2 Γ ∧ (∀ xy z t, deriv (fun z' ↦ Γ (vec3OfXY xy z', t)) z ≠ 0) ∧
        (∀ xy t, (∃ c > 0, ∀ᶠ z in atTop, c ≤ Γ (vec3OfXY xy z, t)) ∧
          (∃ c < 0, ∀ᶠ z in atBot, Γ (vec3OfXY xy z, t) ≤ c))) := by
  rw [HeightLevelSetCondition]

/-- Rough surface given explicitly by a `C²` height profile `z = ξ(xy, t)`. -/
@[ext]
structure HeightSurface where
  /-- Height function `ξ : ℝ² × ℝ → ℝ`. -/
  ξ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ
  /-- `ξ` is of class `C²`. -/
  contDiff_ξ : ContDiff ℝ 2 ξ

private def heightLevelGamma (H : HeightSurface) (p : EuclideanSpace ℝ (Fin 3) × ℝ) : ℝ :=
  p.1 2 - H.ξ (projXY p.1, p.2)

private theorem contDiff_heightLevelGamma (H : HeightSurface) :
    ContDiff ℝ 2 (heightLevelGamma H) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).contDiff.sub
    (H.contDiff_ξ.comp (((contDiff_projXY 2).comp contDiff_fst).prodMk contDiff_snd))

private theorem hasDerivAt_shift_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v w : E) (c : ℝ) : HasDerivAt (fun s : ℝ ↦ v + (s - c) • w) w c := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s - c) 1 c := (hasDerivAt_id c).sub_const c
  simpa only [one_smul] using (h1.smul_const w).const_add v

private theorem hasDerivAt_heightSlice (H : HeightSurface)
    (r : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ heightLevelGamma H (r + s • stdE2, t)) 1 0 := by
  have hproj : ∀ s : ℝ, projXY (r + s • stdE2) = projXY r := fun s ↦ by
    ext i; fin_cases i <;> simp [stdE2_apply]
  have hfun : (fun s : ℝ ↦ heightLevelGamma H (r + s • stdE2, t)) =
      fun s ↦ (r 2 - H.ξ (projXY r, t)) + s := by
    ext s; simp [heightLevelGamma, hproj s, stdE2_apply]; ring
  rw [hfun]
  exact (hasDerivAt_id (0 : ℝ)).const_add (r 2 - H.ξ (projXY r, t))

/-- Canonical level-set surface `Γ(r, t) = r₂ - ξ(r₀, r₁, t)` of a `HeightSurface`. -/
def HeightSurface.toLevelSetSurface (H : HeightSurface) : LevelSetSurface where
  gamma := heightLevelGamma H
  contDiff_gamma := contDiff_heightLevelGamma H
  grad_ne_zero r t _ := by
    have hd : DifferentiableAt ℝ (fun r' ↦ heightLevelGamma H (r', t)) r :=
      ((contDiff_heightLevelGamma H).differentiable (by norm_num)).comp
        (differentiable_id.prodMk (differentiable_const t)) r
    have hline : HasDerivAt (fun s : ℝ ↦ r + s • stdE2) stdE2 0 := by
      simpa only [sub_zero] using hasDerivAt_shift_line r stdE2 0
    have hcomp : HasDerivAt (fun s : ℝ ↦ heightLevelGamma H (r + s • stdE2, t))
        (spatialFDeriv (heightLevelGamma H) r t stdE2) 0 := by
      rw [spatialFDeriv_def]
      exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have h1 := hcomp.unique (hasDerivAt_heightSlice H r t)
    intro hzero
    rw [hzero] at h1
    simp at h1

@[simp] theorem HeightSurface.toLevelSetSurface_gamma (H : HeightSurface)
    (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    H.toLevelSetSurface.gamma p = p.1 2 - H.ξ (projXY p.1, p.2) := by
  rw [HeightSurface.toLevelSetSurface]; rfl

theorem HeightSurface.toLevelSetSurface_gamma_def (H : HeightSurface) :
    H.toLevelSetSurface.gamma = fun p ↦ p.1 2 - H.ξ (projXY p.1, p.2) := by
  ext p; exact H.toLevelSetSurface_gamma p

theorem HeightSurface.heightLevelSetCondition (H : HeightSurface) :
    HeightLevelSetCondition H.toLevelSetSurface.gamma := by
  refine ⟨H.toLevelSetSurface.contDiff_gamma, ?_, ?_⟩
  · intro xy z t
    have hfun : (fun z' ↦ H.toLevelSetSurface.gamma (vec3OfXY xy z', t)) =
        fun z' ↦ z' - H.ξ (xy, t) := by ext z'; simp
    have hd : HasDerivAt (fun z' : ℝ ↦ z' - H.ξ (xy, t)) 1 z :=
      (hasDerivAt_id z).sub_const (H.ξ (xy, t))
    rw [hfun, hd.deriv]
    exact one_ne_zero
  · intro xy t
    refine ⟨⟨1, one_pos, ?_⟩, ⟨-1, neg_one_lt_zero, ?_⟩⟩
    · refine eventually_atTop.mpr ⟨H.ξ (xy, t) + 1, fun z hz ↦ ?_⟩
      simp only [HeightSurface.toLevelSetSurface_gamma, vec3OfXY_two, projXY_vec3OfXY]; linarith
    · refine eventually_atBot.mpr ⟨H.ξ (xy, t) - 1, fun z hz ↦ ?_⟩
      simp only [HeightSurface.toLevelSetSurface_gamma, vec3OfXY_two, projXY_vec3OfXY]; linarith

private theorem heightSlice_strictMono {Γ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hΓ : HeightLevelSetCondition Γ) (xy : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    StrictMono (fun z ↦ Γ (vec3OfXY xy z, t)) := by
  let g : ℝ → ℝ := fun z ↦ Γ (vec3OfXY xy z, t)
  have hdiff : Differentiable ℝ g :=
    (hΓ.1.differentiable (by norm_num)).comp
      (((contDiff_vec3OfXY 2).differentiable (by norm_num)).comp
        ((differentiable_const xy).prodMk differentiable_id) |>.prodMk (differentiable_const t))
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne convex_univ
      (fun z _ ↦ (hdiff z).hasDerivAt.hasDerivWithinAt) (m := 0) (fun z _ ↦ hΓ.2.1 xy z t) with
    hneg | hpos
  · exfalso
    have hanti : StrictAnti g := strictAnti_of_deriv_neg (fun z ↦ hneg z (mem_univ z))
    obtain ⟨c, hc, htop⟩ := (hΓ.2.2 xy t).1
    obtain ⟨d, hd, hbot⟩ := (hΓ.2.2 xy t).2
    obtain ⟨b0, hb0⟩ := eventually_atTop.mp htop
    obtain ⟨a0, ha0⟩ := eventually_atBot.mp hbot
    let a := min a0 0
    let b := max b0 1
    have hab : a < b :=
      lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
    have hga : g a < g b := lt_trans (lt_of_le_of_lt (ha0 a (min_le_left _ _)) hd)
      (lt_of_lt_of_le hc (hb0 b (le_max_left _ _)))
    exact (hanti hab).not_gt hga
  · exact strictMono_of_deriv_pos (fun z ↦ hpos z (mem_univ z))

private theorem existsUnique_height_pointwise {Γ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hΓ : HeightLevelSetCondition Γ) (xy : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ∃! z : ℝ, Γ (vec3OfXY xy z, t) = 0 := by
  let g : ℝ → ℝ := fun z ↦ Γ (vec3OfXY xy z, t)
  have hmono : StrictMono g := heightSlice_strictMono hΓ xy t
  have hcont : Continuous g := hΓ.1.continuous.comp
    (((contDiff_vec3OfXY 2).continuous.comp (continuous_const.prodMk continuous_id)).prodMk
      continuous_const)
  obtain ⟨c, hc, htop⟩ := (hΓ.2.2 xy t).1
  obtain ⟨d, hd, hbot⟩ := (hΓ.2.2 xy t).2
  obtain ⟨b0, hb0⟩ := eventually_atTop.mp htop
  obtain ⟨a0, ha0⟩ := eventually_atBot.mp hbot
  let a := min a0 0
  let b := max b0 0
  have hab : a ≤ b := le_trans (min_le_right _ _) (le_max_right _ _)
  have h0mem : (0 : ℝ) ∈ Icc (g a) (g b) :=
    ⟨le_trans (ha0 a (min_le_left _ _)) hd.le, le_trans hc.le (hb0 b (le_max_left _ _))⟩
  obtain ⟨z₀, _, hz₀⟩ := intermediate_value_Icc hab hcont.continuousOn h0mem
  exact ⟨z₀, hz₀, fun z hz ↦ hmono.injective (hz.trans hz₀.symm)⟩

/-- Implicit function theorem for global height representation (`def:surface_height`):
every `HeightLevelSetCondition Γ` admits a unique global `C²` height function `ξ`. -/
theorem existsUnique_height_of_levelSet {Γ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ}
    (hΓ : HeightLevelSetCondition Γ) :
    ∃! ξ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ,
      ContDiff ℝ 2 ξ ∧ ∀ xy t, Γ (vec3OfXY xy (ξ (xy, t)), t) = 0 := by
  have hex : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, ∃! z : ℝ, Γ (vec3OfXY p.1 z, p.2) = 0 :=
    fun p ↦ existsUnique_height_pointwise hΓ p.1 p.2
  let ξ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ Classical.choose (hex p)
  have hξ_eq : ∀ p : EuclideanSpace ℝ (Fin 2) × ℝ, Γ (vec3OfXY p.1 (ξ p), p.2) = 0 :=
    fun p ↦ (Classical.choose_spec (hex p)).1
  have hξ_uniq : ∀ (p : EuclideanSpace ℝ (Fin 2) × ℝ) (z : ℝ),
      Γ (vec3OfXY p.1 z, p.2) = 0 → z = ξ p :=
    fun p z hz ↦ (Classical.choose_spec (hex p)).2 z hz
  let F : (EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ → ℝ := fun q ↦ Γ (vec3OfXY q.1.1 q.2, q.1.2)
  have hF_smooth : ContDiff ℝ 2 F := hΓ.1.comp
    (((contDiff_vec3OfXY 2).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_fst))
  have hξ_smooth : ContDiff ℝ 2 ξ := by
    rw [contDiff_iff_contDiffAt]
    intro p₀
    let u : (EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ := (p₀, ξ p₀)
    have cdF : ContDiffAt ℝ 2 F u := hF_smooth.contDiffAt
    let L : ℝ →L[ℝ] ℝ :=
      fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) ℝ
    have hL_one : L 1 = deriv (fun z ↦ Γ (vec3OfXY p₀.1 z, p₀.2)) (ξ p₀) := by
      have hprod := (hasFDerivAt_const p₀ (ξ p₀)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (ξ p₀))
      have hcomp := (cdF.differentiableAt (by norm_num)).hasFDerivAt.comp (ξ p₀) hprod
      have hd : HasDerivAt (fun z : ℝ ↦ Γ (vec3OfXY p₀.1 z, p₀.2)) (L 1) (ξ p₀) :=
        hcomp.hasDerivAt
      exact hd.deriv.symm
    have hL1_ne : L 1 ≠ 0 := by rw [hL_one]; exact hΓ.2.1 p₀.1 (ξ p₀) p₀.2
    have hx_eq : ∀ x : ℝ, L x = x * L 1 := fun x ↦ by
      calc L x = L (x • (1 : ℝ)) := by simp
        _ = x * L 1 := by rw [map_smul, smul_eq_mul]
    have hL_inv : L.IsInvertible := by
      refine ContinuousLinearMap.IsInvertible.of_inverse
          (g := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_ <;>
        refine ContinuousLinearMap.ext fun x ↦ ?_
      · change L ((L 1)⁻¹ • x) = x
        rw [map_smul, smul_eq_mul, hx_eq x]; field_simp [hL1_ne]
      · change (L 1)⁻¹ * L x = x
        rw [hx_eq x]; field_simp [hL1_ne]
    let ψ := cdF.implicitFunction (by norm_num) hL_inv
    have hξ_ev : ξ =ᶠ[𝓝 p₀] ψ := by
      filter_upwards [cdF.eventually_apply_implicitFunction (by norm_num) hL_inv] with p hp
      have hFu : F u = 0 := hξ_eq p₀
      rw [hFu] at hp
      exact (hξ_uniq p (ψ p) hp).symm
    exact (cdF.contDiffAt_implicitFunction (by norm_num) hL_inv).congr_of_eventuallyEq hξ_ev
  refine ⟨ξ, ⟨hξ_smooth, fun xy t ↦ hξ_eq (xy, t)⟩, ?_⟩
  rintro ξ' ⟨_, hξ'⟩
  ext ⟨xy, t⟩
  exact hξ_uniq (xy, t) (ξ' (xy, t)) (hξ' xy t)

/-- Unnormalized normal vector `[-∂_x ξ, -∂_y ξ, 1]^T` of a `HeightSurface` at `(xy, t)`. -/
def HeightSurface.rawNormal (H : HeightSurface) (xy : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let dx := deriv (fun x ↦ H.ξ (WithLp.toLp 2 ![x, xy 1], t)) (xy 0)
  let dy := deriv (fun y ↦ H.ξ (WithLp.toLp 2 ![xy 0, y], t)) (xy 1)
  WithLp.toLp 2 ![-dx, -dy, 1]

theorem HeightSurface.rawNormal_def (H : HeightSurface) (xy : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    H.rawNormal xy t =
      WithLp.toLp 2 ![
        -deriv (fun x ↦ H.ξ (WithLp.toLp 2 ![x, xy 1], t)) (xy 0),
        -deriv (fun y ↦ H.ξ (WithLp.toLp 2 ![xy 0, y], t)) (xy 1),
        1] := by rw [HeightSurface.rawNormal]

@[simp] theorem HeightSurface.rawNormal_zero (H : HeightSurface)
    (xy : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    H.rawNormal xy t 0 = -deriv (fun x ↦ H.ξ (WithLp.toLp 2 ![x, xy 1], t)) (xy 0) := by
  simp [HeightSurface.rawNormal_def]

@[simp] theorem HeightSurface.rawNormal_one (H : HeightSurface)
    (xy : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    H.rawNormal xy t 1 = -deriv (fun y ↦ H.ξ (WithLp.toLp 2 ![xy 0, y], t)) (xy 1) := by
  simp [HeightSurface.rawNormal_def]

@[simp] theorem HeightSurface.rawNormal_two (H : HeightSurface)
    (xy : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : H.rawNormal xy t 2 = 1 := by
  simp [HeightSurface.rawNormal_def]

theorem HeightSurface.norm_rawNormal (H : HeightSurface) (xy : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ‖H.rawNormal xy t‖ =
      Real.sqrt (1 + (deriv (fun x ↦ H.ξ (WithLp.toLp 2 ![x, xy 1], t)) (xy 0)) ^ 2 +
        (deriv (fun y ↦ H.ξ (WithLp.toLp 2 ![xy 0, y], t)) (xy 1)) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [HeightSurface.rawNormal_zero, HeightSurface.rawNormal_one,
    HeightSurface.rawNormal_two, Real.norm_eq_abs, sq_abs]
  ring_nf

private theorem heightSlice_inPlane_deriv (H : HeightSurface)
    (xy : EuclideanSpace ℝ (Fin 2)) (z t : ℝ) (e₃ : EuclideanSpace ℝ (Fin 3))
    (e₂ : EuclideanSpace ℝ (Fin 2)) (c : ℝ)
    (hslice : (fun s : ℝ ↦ H.toLevelSetSurface.gamma (vec3OfXY xy z + (s - c) • e₃, t)) =
      fun s : ℝ ↦ z - H.ξ (xy + (s - c) • e₂, t)) :
    spatialFDeriv H.toLevelSetSurface.gamma (vec3OfXY xy z) t e₃ =
      -deriv (fun s : ℝ ↦ H.ξ (xy + (s - c) • e₂, t)) c := by
  have hdiff : DifferentiableAt ℝ (fun r' ↦ H.toLevelSetSurface.gamma (r', t))
      (vec3OfXY xy z) :=
    ((H.toLevelSetSurface.contDiff_gamma.differentiable (by norm_num)).comp
      (differentiable_id.prodMk (differentiable_const t))) (vec3OfXY xy z)
  have hξ_diff : DifferentiableAt ℝ (fun xy' ↦ H.ξ (xy', t)) xy :=
    ((H.contDiff_ξ.differentiable (by norm_num)).comp
      (differentiable_id.prodMk (differentiable_const t))) xy
  have hcomp : HasDerivAt
      (fun s : ℝ ↦ H.toLevelSetSurface.gamma (vec3OfXY xy z + (s - c) • e₃, t))
      (spatialFDeriv H.toLevelSetSurface.gamma (vec3OfXY xy z) t e₃) c := by
    rw [spatialFDeriv_def]
    exact hdiff.hasFDerivAt.comp_hasDerivAt_of_eq c
      (hasDerivAt_shift_line (vec3OfXY xy z) e₃ c) (by simp)
  have hξ : HasDerivAt (fun s : ℝ ↦ H.ξ (xy + (s - c) • e₂, t))
      (fderiv ℝ (fun xy' ↦ H.ξ (xy', t)) xy e₂) c :=
    hξ_diff.hasFDerivAt.comp_hasDerivAt_of_eq c (hasDerivAt_shift_line xy e₂ c) (by simp)
  have hsub : HasDerivAt (fun s : ℝ ↦ z - H.ξ (xy + (s - c) • e₂, t))
      (-deriv (fun s : ℝ ↦ H.ξ (xy + (s - c) • e₂, t)) c) c := by
    rw [hξ.deriv]; exact hξ.const_sub z
  rw [hslice] at hcomp
  exact hcomp.unique hsub

theorem HeightSurface.spatialGrad_toLevelSetSurface (H : HeightSurface)
    (xy : EuclideanSpace ℝ (Fin 2)) (z t : ℝ) :
    H.toLevelSetSurface.spatialGrad (vec3OfXY xy z) t = H.rawNormal xy t := by
  let r := vec3OfXY xy z
  ext i
  have hi : H.toLevelSetSurface.spatialGrad r t i =
      spatialFDeriv H.toLevelSetSurface.gamma r t (EuclideanSpace.single i 1) := by
    have h0 : H.toLevelSetSurface.spatialGrad r t i =
        ⟪EuclideanSpace.single i (1 : ℝ), H.toLevelSetSurface.spatialGrad r t⟫_ℝ := by
      simp [EuclideanSpace.inner_single_left]
    rw [h0, real_inner_comm, H.toLevelSetSurface.inner_spatialGrad]
  rw [hi]
  fin_cases i
  · have hxy : (fun x : ℝ ↦ xy + (x - xy 0) • EuclideanSpace.single 0 (1 : ℝ)) =
        fun x ↦ WithLp.toLp 2 ![x, xy 1] := by
      ext x j; fin_cases j <;> simp
    have hsl : (fun x : ℝ ↦ H.toLevelSetSurface.gamma (r + (x - xy 0) • stdE0, t)) =
        fun x ↦ z - H.ξ (xy + (x - xy 0) • EuclideanSpace.single 0 (1 : ℝ), t) := by
      ext x
      have hp : projXY (r + (x - xy 0) • stdE0) = WithLp.toLp 2 ![x, xy 1] := by
        ext j; fin_cases j <;> simp [r, stdE0_apply]
      have harg : xy + (x - xy 0) • EuclideanSpace.single 0 (1 : ℝ) =
          WithLp.toLp 2 ![x, xy 1] := congrFun hxy x
      rw [harg]
      simp [HeightSurface.toLevelSetSurface_gamma, hp, r, stdE0_apply]
    have hres := heightSlice_inPlane_deriv H xy z t stdE0 (EuclideanSpace.single 0 1) (xy 0) hsl
    have hfun : (fun s : ℝ ↦ H.ξ (xy + (s - xy 0) • EuclideanSpace.single 0 (1 : ℝ), t)) =
        fun x : ℝ ↦ H.ξ (WithLp.toLp 2 ![x, xy 1], t) :=
      funext fun s ↦ congrArg (fun p ↦ H.ξ (p, t)) (congrFun hxy s)
    change spatialFDeriv H.toLevelSetSurface.gamma (vec3OfXY xy z) t (EuclideanSpace.single 0 1) = _
    rw [stdE0_def, hfun] at hres
    simpa [HeightSurface.rawNormal_zero] using hres
  · have hxy : (fun y : ℝ ↦ xy + (y - xy 1) • EuclideanSpace.single 1 (1 : ℝ)) =
        fun y ↦ WithLp.toLp 2 ![xy 0, y] := by
      ext y j; fin_cases j <;> simp
    have hsl : (fun y : ℝ ↦ H.toLevelSetSurface.gamma (r + (y - xy 1) • stdE1, t)) =
        fun y ↦ z - H.ξ (xy + (y - xy 1) • EuclideanSpace.single 1 (1 : ℝ), t) := by
      ext y
      have hp : projXY (r + (y - xy 1) • stdE1) = WithLp.toLp 2 ![xy 0, y] := by
        ext j; fin_cases j <;> simp [r, stdE1_apply]
      have harg : xy + (y - xy 1) • EuclideanSpace.single 1 (1 : ℝ) =
          WithLp.toLp 2 ![xy 0, y] := congrFun hxy y
      rw [harg]
      simp [HeightSurface.toLevelSetSurface_gamma, hp, r, stdE1_apply]
    have hres := heightSlice_inPlane_deriv H xy z t stdE1 (EuclideanSpace.single 1 1) (xy 1) hsl
    have hfun : (fun s : ℝ ↦ H.ξ (xy + (s - xy 1) • EuclideanSpace.single 1 (1 : ℝ), t)) =
        fun y : ℝ ↦ H.ξ (WithLp.toLp 2 ![xy 0, y], t) :=
      funext fun s ↦ congrArg (fun p ↦ H.ξ (p, t)) (congrFun hxy s)
    change spatialFDeriv H.toLevelSetSurface.gamma (vec3OfXY xy z) t (EuclideanSpace.single 1 1) = _
    rw [stdE1_def, hfun] at hres
    simpa [HeightSurface.rawNormal_one] using hres
  · have hdiff : DifferentiableAt ℝ (fun r' ↦ H.toLevelSetSurface.gamma (r', t)) r :=
      ((H.toLevelSetSurface.contDiff_gamma.differentiable (by norm_num)).comp
        (differentiable_id.prodMk (differentiable_const t))) r
    have hline : HasDerivAt (fun s : ℝ ↦ r + s • stdE2) stdE2 0 := by
      simpa only [sub_zero] using hasDerivAt_shift_line r stdE2 0
    have hcomp : HasDerivAt (fun s : ℝ ↦ H.toLevelSetSurface.gamma (r + s • stdE2, t))
        (spatialFDeriv H.toLevelSetSurface.gamma r t stdE2) 0 := by
      rw [spatialFDeriv_def]
      exact hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hslice : HasDerivAt (fun s : ℝ ↦ H.toLevelSetSurface.gamma (r + s • stdE2, t)) 1 0 :=
      by simpa [HeightSurface.toLevelSetSurface] using hasDerivAt_heightSlice H r t
    have heq := hcomp.unique hslice
    change spatialFDeriv H.toLevelSetSurface.gamma r t (EuclideanSpace.single 2 1) = 1
    rw [← stdE2_def]
    exact heq

/-- Local surface normal formula for a height-represented surface (`def:surface_height`). -/
theorem localNormal_heightSurface_eq (H : HeightSurface)
    (xy : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (H.toLevelSetSurface).localNormal (vec3OfXY xy (H.ξ (xy, t))) t =
      ‖H.rawNormal xy t‖⁻¹ • H.rawNormal xy t := by
  rw [LevelSetSurface.localNormal_def, H.spatialGrad_toLevelSetSurface xy (H.ξ (xy, t)) t]

theorem localNormal_heightSurface_eq_sqrt (H : HeightSurface)
    (xy : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    (H.toLevelSetSurface).localNormal (vec3OfXY xy (H.ξ (xy, t))) t =
      (Real.sqrt (1 + (deriv (fun x ↦ H.ξ (WithLp.toLp 2 ![x, xy 1], t)) (xy 0)) ^ 2 +
        (deriv (fun y ↦ H.ξ (WithLp.toLp 2 ![xy 0, y], t)) (xy 1)) ^ 2))⁻¹ •
        H.rawNormal xy t := by
  rw [localNormal_heightSurface_eq, H.norm_rawNormal]

/-! ### 4. Characteristic length scale (`def:length_scale`) -/

/-- Stationary second-order random height field `ξ(ω₀, (x, t))` (`def:length_scale`). -/
structure RandomHeightField (Ω : Type*) [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] where
  /-- Sample-path height function `ξ(ω₀, (x, y), t)`. -/
  field : Ω → EuclideanSpace ℝ (Fin 2) × ℝ → ℝ
  /-- Finite second moment `ξ(·, (x, t)) ∈ L²(Ω)` at each space-time point. -/
  memLp : ∀ x t, MemLp (fun ω₀ ↦ field ω₀ (x, t)) 2 (volume : Measure Ω)
  /-- Spatial stationarity of the mean `𝔼[ξ(x, t)]`. -/
  mean_stationary : ∀ x y t, (∫ ω₀, field ω₀ (x, t)) = (∫ ω₀, field ω₀ (y, t))
  /-- Spatial stationarity of the two-point autocovariance function. -/
  cov_stationary : ∀ x y r t,
    (∫ ω₀, (field ω₀ (x, t) - ∫ ω₁, field ω₁ (x, t)) *
        (field ω₀ (x + r, t) - ∫ ω₁, field ω₁ (x + r, t))) =
      (∫ ω₀, (field ω₀ (y, t) - ∫ ω₁, field ω₁ (y, t)) *
        (field ω₀ (y + r, t) - ∫ ω₁, field ω₁ (y + r, t)))

/-- Two-point covariance anchored at spatial point `x`. -/
def RandomHeightField.autocovarianceAt {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (F : RandomHeightField Ω) (x r : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  ∫ ω₀, (F.field ω₀ (x, t) - ∫ ω₁, F.field ω₁ (x, t)) *
    (F.field ω₀ (x + r, t) - ∫ ω₁, F.field ω₁ (x + r, t))

theorem RandomHeightField.autocovarianceAt_def {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (F : RandomHeightField Ω) (x r : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    F.autocovarianceAt x r t =
      ∫ ω₀, (F.field ω₀ (x, t) - ∫ ω₁, F.field ω₁ (x, t)) *
        (F.field ω₀ (x + r, t) - ∫ ω₁, F.field ω₁ (x + r, t)) := by
  rw [RandomHeightField.autocovarianceAt]

/-- Autocovariance function `C(r, t)` of a stationary `RandomHeightField` (`def:length_scale`). -/
def RandomHeightField.autocovariance {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (F : RandomHeightField Ω) (r : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  F.autocovarianceAt 0 r t

theorem RandomHeightField.autocovariance_def {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (F : RandomHeightField Ω) (r : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    F.autocovariance r t = F.autocovarianceAt 0 r t := by
  rw [RandomHeightField.autocovariance]

theorem RandomHeightField.autocovariance_eq_autocovarianceAt {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (F : RandomHeightField Ω) (x r : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    F.autocovariance r t = F.autocovarianceAt x r t := F.cov_stationary 0 x r t

theorem RandomHeightField.autocovariance_zero_nonneg {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (F : RandomHeightField Ω) (t : ℝ) : 0 ≤ F.autocovariance 0 t := by
  rw [F.autocovariance_def, F.autocovarianceAt_def, add_zero]
  exact integral_nonneg fun ω₀ ↦ mul_self_nonneg _

theorem RandomHeightField.autocovariance_symm {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (F : RandomHeightField Ω) (r : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    F.autocovariance (-r) t = F.autocovariance r t := by
  rw [F.autocovariance_eq_autocovarianceAt r (-r) t, F.autocovariance_def]
  simp only [RandomHeightField.autocovarianceAt_def, add_neg_cancel, zero_add]
  congr 1 with ω₀; ring

/-- Power spectral density `Φ(κ, t)` as the 2D Fourier transform of `C` (`def:length_scale`). -/
def powerSpectralDensity (C : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-2 : ℝ) *
    (∫ r : EuclideanSpace ℝ (Fin 2),
      Complex.exp (-(Complex.I * (⟪κ, r⟫_ℝ : ℂ))) * (C r t : ℂ)).re

theorem powerSpectralDensity_def (C : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (κ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    powerSpectralDensity C κ t =
      (2 * Real.pi) ^ (-2 : ℝ) *
        (∫ r : EuclideanSpace ℝ (Fin 2),
          Complex.exp (-(Complex.I * (⟪κ, r⟫_ℝ : ℂ))) * (C r t : ℂ)).re := by
  rw [powerSpectralDensity]

/-- Characteristic Taylor length scale `R(t)` of a rough surface (`def:length_scale`). -/
def characteristicLengthScale (Φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt
    (2 * (∫ κ : EuclideanSpace ℝ (Fin 2), Φ κ t) /
      (∫ κ : EuclideanSpace ℝ (Fin 2), ‖κ‖ ^ 2 * Φ κ t))

theorem characteristicLengthScale_def (Φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (t : ℝ) :
    characteristicLengthScale Φ t =
      Real.sqrt
        (2 * (∫ κ : EuclideanSpace ℝ (Fin 2), Φ κ t) /
          (∫ κ : EuclideanSpace ℝ (Fin 2), ‖κ‖ ^ 2 * Φ κ t)) := by
  rw [characteristicLengthScale]

theorem characteristicLengthScale_nonneg (Φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (t : ℝ) :
    0 ≤ characteristicLengthScale Φ t := by
  rw [characteristicLengthScale_def]; exact Real.sqrt_nonneg _

/-! ### 5. Single-scale shadowing, masking, and hazard (`def:shadowing_single_scale`) -/

/-- Two-point shadowing, one-point shadowing, one-point masking, and hazard on `PhaseState`. -/
@[ext]
structure ShadowingSystem where
  /-- Two-point shadowing function `S(φ_i | φ_r)`. -/
  twoPoint : PhaseState → PhaseState → ℝ
  /-- One-point shadowing (escape) function `S(φ_r)`. -/
  onePoint : PhaseState → ℝ
  /-- One-point masking (arrival) function `M(φ_i)`. -/
  masking : PhaseState → ℝ
  /-- Hazard rate `f_φ(φ)`. -/
  hazard : PhaseState → ℝ
  /-- Non-negativity of `twoPoint`. -/
  twoPoint_nonneg : ∀ φ_i φ_r, 0 ≤ twoPoint φ_i φ_r
  /-- Upper bound `twoPoint ≤ 1`. -/
  twoPoint_le_one : ∀ φ_i φ_r, twoPoint φ_i φ_r ≤ 1
  /-- Non-negativity of `onePoint`. -/
  onePoint_nonneg : ∀ φ, 0 ≤ onePoint φ
  /-- Upper bound `onePoint ≤ 1`. -/
  onePoint_le_one : ∀ φ, onePoint φ ≤ 1
  /-- Non-negativity of `masking`. -/
  masking_nonneg : ∀ φ, 0 ≤ masking φ
  /-- Upper bound `masking ≤ 1`. -/
  masking_le_one : ∀ φ, masking φ ≤ 1
  /-- Non-negativity of `hazard`. -/
  hazard_nonneg : ∀ φ, 0 ≤ hazard φ

/-- Limit definitions relating `onePoint` and `masking` to `twoPoint`. -/
def HasShadowingLimits (S : ShadowingSystem) : Prop :=
  (∀ φ_r : PhaseState,
    Tendsto (fun φ_i : PhaseState ↦ S.twoPoint φ_i φ_r)
      (comap (fun φ_i : PhaseState ↦ (‖φ_i.1 - φ_r.1‖, φ_i.2.2 - φ_r.2.2)) (atTop ×ˢ atTop))
      (nhds (S.onePoint φ_r))) ∧
  (∀ φ_i : PhaseState,
    Tendsto (fun φ_r : PhaseState ↦
        S.twoPoint (φ_r.1, -φ_r.2.1, φ_r.2.2) (φ_i.1, -φ_i.2.1, φ_i.2.2))
      (comap (fun φ_r : PhaseState ↦ (‖φ_i.1 - φ_r.1‖, φ_i.2.2 - φ_r.2.2)) (atTop ×ˢ atTop))
      (nhds (S.masking φ_i)))

theorem HasShadowingLimits_def (S : ShadowingSystem) :
    HasShadowingLimits S =
      ((∀ φ_r : PhaseState,
        Tendsto (fun φ_i : PhaseState ↦ S.twoPoint φ_i φ_r)
          (comap (fun φ_i : PhaseState ↦ (‖φ_i.1 - φ_r.1‖, φ_i.2.2 - φ_r.2.2)) (atTop ×ˢ atTop))
          (nhds (S.onePoint φ_r))) ∧
      (∀ φ_i : PhaseState,
        Tendsto (fun φ_r : PhaseState ↦
            S.twoPoint (φ_r.1, -φ_r.2.1, φ_r.2.2) (φ_i.1, -φ_i.2.1, φ_i.2.2))
          (comap (fun φ_r : PhaseState ↦ (‖φ_i.1 - φ_r.1‖, φ_i.2.2 - φ_r.2.2)) (atTop ×ˢ atTop))
          (nhds (S.masking φ_i)))) := by rw [HasShadowingLimits]

/-- Time-reversal symmetry `S(r, -v, -t) = M(r, v, t)` (`def:shadowing_single_scale`). -/
def HasTimeReversalSymmetry (S : ShadowingSystem) : Prop :=
  ∀ φ : PhaseState, S.onePoint (timeReverseState φ) = S.masking φ

theorem HasTimeReversalSymmetry_def (S : ShadowingSystem) :
    HasTimeReversalSymmetry S =
      (∀ φ : PhaseState, S.onePoint (timeReverseState φ) = S.masking φ) := by
  rw [HasTimeReversalSymmetry]

/-- Two-point shadowing reciprocity `S(φ_i | φ_r) = S(T(φ_r) | T(φ_i))`. -/
def HasShadowingReciprocity (S : ShadowingSystem) : Prop :=
  ∀ φ_i φ_r : PhaseState, S.twoPoint φ_i φ_r =
    S.twoPoint (timeReverseState φ_r) (timeReverseState φ_i)

theorem HasShadowingReciprocity_def (S : ShadowingSystem) :
    HasShadowingReciprocity S =
      (∀ φ_i φ_r : PhaseState, S.twoPoint φ_i φ_r =
        S.twoPoint (timeReverseState φ_r) (timeReverseState φ_i)) := by
  rw [HasShadowingReciprocity]

/-- Corrected hazard-rate ODE `d/dτ S(φ_r + τ v, φ_r) = - S(...) f_φ(...)` for forward times
`τ > 0` (`def:shadowing_single_scale`). -/
def HasCorrectedHazardRate (S : ShadowingSystem) : Prop :=
  ∀ φ_r : PhaseState, ∀ τ : ℝ, 0 < τ →
    deriv (fun s ↦ S.twoPoint (ballisticState φ_r s) φ_r) τ =
      -S.twoPoint (ballisticState φ_r τ) φ_r * S.hazard (ballisticState φ_r τ)

theorem HasCorrectedHazardRate_def (S : ShadowingSystem) :
    HasCorrectedHazardRate S =
      (∀ φ_r : PhaseState, ∀ τ : ℝ, 0 < τ →
        deriv (fun s ↦ S.twoPoint (ballisticState φ_r s) φ_r) τ =
          -S.twoPoint (ballisticState φ_r τ) φ_r * S.hazard (ballisticState φ_r τ)) := by
  rw [HasCorrectedHazardRate]

/-- Literal hazard-rate equation from `def:shadowing_single_scale` (missing minus sign), on
forward times `τ > 0`. -/
def HasLiteralHazardRate (S : ShadowingSystem) : Prop :=
  ∀ φ_r : PhaseState, ∀ τ : ℝ, 0 < τ →
    deriv (fun s ↦ S.twoPoint (ballisticState φ_r s) φ_r) τ =
      S.twoPoint (ballisticState φ_r τ) φ_r * S.hazard (ballisticState φ_r τ)

theorem HasLiteralHazardRate_def (S : ShadowingSystem) :
    HasLiteralHazardRate S =
      (∀ φ_r : PhaseState, ∀ τ : ℝ, 0 < τ →
        deriv (fun s ↦ S.twoPoint (ballisticState φ_r s) φ_r) τ =
          S.twoPoint (ballisticState φ_r τ) φ_r * S.hazard (ballisticState φ_r τ)) := by
  rw [HasLiteralHazardRate]

/-! ### 6. Visible particle flux (`def:visible_flux`) -/

/-- Pointwise visible-flux integrand `max(-⟨v, n⟩, 0) = 1_{⟨v, n⟩ < 0} |⟨v, n⟩|`. -/
def visibleFluxSmooth (v n : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if ⟪v, n⟫_ℝ < 0 then |⟪v, n⟫_ℝ| else 0

theorem visibleFluxSmooth_def (v n : EuclideanSpace ℝ (Fin 3)) :
    visibleFluxSmooth v n = if ⟪v, n⟫_ℝ < 0 then |⟪v, n⟫_ℝ| else 0 := by rw [visibleFluxSmooth]

theorem visibleFluxSmooth_nonneg (v n : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ visibleFluxSmooth v n := by
  rw [visibleFluxSmooth_def]; split_ifs <;> [exact abs_nonneg _; exact le_rfl]

theorem visibleFluxSmooth_eq_zero_of_nonneg {v n : EuclideanSpace ℝ (Fin 3)}
    (h : 0 ≤ ⟪v, n⟫_ℝ) : visibleFluxSmooth v n = 0 := by
  rw [visibleFluxSmooth_def, ite_eq_right_iff]; intro hlt; exact absurd h (not_le_of_gt hlt)

theorem visibleFluxSmooth_eq_neg_of_neg {v n : EuclideanSpace ℝ (Fin 3)}
    (h : ⟪v, n⟫_ℝ < 0) : visibleFluxSmooth v n = -⟪v, n⟫_ℝ := by
  rw [visibleFluxSmooth_def, ite_eq_left_iff.mpr (fun hnot ↦ absurd h hnot), abs_of_neg h]

theorem visibleFluxSmooth_eq_max (v n : EuclideanSpace ℝ (Fin 3)) :
    visibleFluxSmooth v n = max (-⟪v, n⟫_ℝ) 0 := by
  rw [visibleFluxSmooth_def]; split_ifs with h
  · rw [abs_of_neg h, max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith)]

@[simp] theorem visibleFluxSmooth_map_isometry
    (e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (v n : EuclideanSpace ℝ (Fin 3)) :
    visibleFluxSmooth (e v) (e n) = visibleFluxSmooth v n := by
  simp [visibleFluxSmooth_def, e.inner_map_map]

/-- Visible particle flux `Q(v | n_G) = ∫_{v · n_L < 0} |v · n_L| p_n(n_L) dn_L`. -/
def visibleFlux (pn : KineticTransport.UnitSphere 3 → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ nL, visibleFluxSmooth v nL.1 * pn nL ∂(KineticTransport.sphereMeasure 3)

theorem visibleFlux_def (pn : KineticTransport.UnitSphere 3 → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    visibleFlux pn v =
      ∫ nL, visibleFluxSmooth v nL.1 * pn nL ∂(KineticTransport.sphereMeasure 3) := by
  rw [visibleFlux]

theorem visibleFlux_nonneg {pn : KineticTransport.UnitSphere 3 → ℝ}
    (hpn : ∀ nL, 0 ≤ pn nL) (v : EuclideanSpace ℝ (Fin 3)) : 0 ≤ visibleFlux pn v := by
  rw [visibleFlux_def]
  exact integral_nonneg fun nL ↦ mul_nonneg (visibleFluxSmooth_nonneg v nL.1) (hpn nL)

end

end Papers.arxiv_2605_31109

end
