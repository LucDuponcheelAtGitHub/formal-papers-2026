module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anıl Zenginoğlu, Sebastiano Bernuzzi,
   Andrea Nützi, "Semilinear wave equations in homothetic hyperboloidal coordinates and tail
   decay", arXiv:2608.08863 (v1), https://arxiv.org/abs/2608.08863. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Basic
public import TauCeti.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.Topology.VectorBundle.Hom

/-!
# Definitions for Semilinear Wave Equations in Homothetic Hyperboloidal Coordinates

## Main declarations
- `Space3`, `UnitSphere2`, `minkowskiBilinCLM`, `minkowskiMetric`, `minkowskiWaveOp`,
  `focusingWaveResidual`, `IsFocusingWaveSolution`, `IsFocusingWaveSolutionOn`,
  `minkowskiEnergyDensity`, `minkowskiEnergyFlux`, `minkowskiEnergy`, `conformalFieldN`,
  `conformalField4`, `StationaryScriCompactification`, `stationaryL`, `stationaryG`,
  `stationaryRadius`, `stationarySpeedPlus`, `stationarySpeedMinus`, `stationaryMetricBlock`,
  `stationaryInvMetricBlock`, `stationaryRicciTerm`, `stationaryBoxSpherical`,
  `stationaryConformalWaveLHS`, `stationaryEnergyDensity`, `stationaryRadialFlux`,
  `stationaryAngularFlux`, `stationaryEnergy`.
- `poincareOmega`, `poincareRadius`, `poincareG`, `poincareL`, `poincareHeight`,
  `poincareHeightRho`, `poincareH`, `poincareScriCompactification`, `poincareToMinkowski`,
  `poincareRetardedU`, `poincareAdvancedV`, `poincareSpeedPlus`, `poincareSpeedMinus`,
  `poincareWaveLHS`, `poincareConformalBilinCLM`, `poincareConformalMetric`, `homotheticSpatialChi`,
  `homotheticRho`, `homotheticTau`, `milneCoords`, `homotheticToMinkowski`, `homotheticOmega`,
  `homotheticRetardedU`, `homotheticAdvancedV`, `homotheticSpeedPlus`, `homotheticSpeedMinus`,
  `homotheticConformalBilinCLM`, `homotheticConformalMetric`, `homotheticWaveLHS`,
  `homotheticEnergyDensity`, `homotheticRadialFlux`, `homotheticAngularFlux`,
  `homotheticEnergySource`, `homotheticEnergy`.

## Source correspondence
`arXiv:2608.08863v1` (`paper.tex`): `sec:wave`, `sec:stationary`, and `sec:homothetic`.
Proved under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2608_08863
open Bundle FiberBundle InnerProductSpace Laplacian Manifold MeasureTheory Real TauCeti
open TauCeti.Manifold
open scoped ContDiff Gradient InnerProductSpace Manifold Topology

/-- Three-dimensional Euclidean physical space $\mathbb{R}^3$. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)
/-- The round unit 2-sphere $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
abbrev UnitSphere2 : Type := Metric.sphere (0 : Space3) 1
local instance instFactFinrankSpace3 : Fact (Module.finrank ℝ Space3 = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2
local notation "SphField" => ℝ → ℝ → UnitSphere2 → ℝ
local notation "Sp4" => ℝ × Space3

private def mkModelNondegenerateMetric {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : F → F →L[ℝ] F →L[ℝ] ℝ) (hB : ContDiff ℝ ∞ B)
    (hsymm : ∀ x, (B x).toBilinForm.IsSymm) (hnd : ∀ x, (B x).toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, F)) (M := F) where
  toContMDiffSection :=
    { toFun := fun x ↦ (B x : TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ)
      contMDiff_toFun := fun x₀ ↦ (contMDiffAt_section_iff x₀).2 <|
        (hB.contMDiff.contMDiffAt (x := x₀)).congr_of_eventuallyEq <|
          Filter.Eventually.of_forall fun x ↦ ContinuousLinearMap.ext fun v ↦
            ContinuousLinearMap.ext fun w ↦ by
              let b : TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ := B x
              change ((trivializationAt (F →L[ℝ] F →L[ℝ] ℝ)
                (fun y ↦ TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ) x₀)
                ⟨x, b⟩).2 v w = B x v w
              simp only [hom_trivializationAt_apply]
              rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
              simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
                LinearMap.id_apply]
              have hT (u : F) : (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x₀).symm x u = u := by
                have h := (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x₀).symm_apply_apply_mk
                  (by simp : x ∈ (trivializationAt F (TangentSpace 𝓘(ℝ, F)) x₀).baseSet)
                  (u : TangentSpace 𝓘(ℝ, F) x)
                rwa [trivializationAt_model_space_apply] at h
              rw [hT v, hT w]; rfl }
  symm := hsymm
  nondegenerate := hnd

private def radialLorentzBilinCLM (a c : ℝ → ℝ) (p : Sp4) : Sp4 →L[ℝ] Sp4 →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun u v : Sp4 ↦
      a ‖p.2‖ * (u.1 * v.1) - c ‖p.2‖ * (⟪p.2, u.2⟫_ℝ * v.1 + u.1 * ⟪p.2, v.2⟫_ℝ) + ⟪u.2, v.2⟫_ℝ)
    (fun u₁ u₂ v ↦ by simp [inner_add_left, inner_add_right]; ring)
    (fun c' u v ↦ by simp [inner_smul_left, inner_smul_right]; ring)
    (fun u v₁ v₂ ↦ by simp [inner_add_right]; ring)
    (fun c' u v ↦ by simp [inner_smul_right]; ring)).toContinuousBilinearMap
private theorem contDiff_radialLorentzBilinCLM {a c : ℝ → ℝ}
    (ha : ContDiff ℝ ∞ fun p : Sp4 ↦ a ‖p.2‖) (hc : ContDiff ℝ ∞ fun p : Sp4 ↦ c ‖p.2‖) :
    ContDiff ℝ ∞ (radialLorentzBilinCLM a c) :=
  contDiff_clm_apply_iff.mpr fun _u ↦ contDiff_clm_apply_iff.mpr fun _v ↦
    (((ha.mul contDiff_const).sub (hc.mul (((contDiff_snd.inner ℝ contDiff_const).mul
      contDiff_const).add (contDiff_const.mul (contDiff_snd.inner ℝ contDiff_const))))).add
      contDiff_const)
private theorem radialLorentzBilinCLM_isSymm (a c : ℝ → ℝ) (p : Sp4) :
    (radialLorentzBilinCLM a c p).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, radialLorentzBilinCLM,
    LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply, real_inner_comm u.2 v.2]; ring⟩
private theorem radialLorentzBilinCLM_nondegenerate {a c : ℝ → ℝ} {p : Sp4}
    (hneg : a ‖p.2‖ - (c ‖p.2‖) ^ 2 * ‖p.2‖ ^ 2 < 0) :
    (radialLorentzBilinCLM a c p).toBilinForm.Nondegenerate :=
  have hsep : ∀ u : Sp4, (∀ v, radialLorentzBilinCLM a c p u v = 0) → u = 0 := fun u hu ↦ by
    have hsp : u.2 = (c ‖p.2‖ * u.1) • p.2 := by
      refine sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ).mp ?_)
      have hv := hu (0, u.2 - (c ‖p.2‖ * u.1) • p.2)
      simp only [radialLorentzBilinCLM, LinearMap.toContinuousBilinearMap_apply,
        LinearMap.mk₂_apply, mul_zero, zero_add] at hv
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]; linarith
    have h0 := hu (1, 0)
    simp only [radialLorentzBilinCLM, LinearMap.toContinuousBilinearMap_apply, LinearMap.mk₂_apply,
      mul_one, inner_zero_right, mul_zero, add_zero] at h0
    rw [hsp, inner_smul_right, real_inner_self_eq_norm_sq] at h0
    have hfac : (a ‖p.2‖ - (c ‖p.2‖) ^ 2 * ‖p.2‖ ^ 2) * u.1 = 0 := by linarith
    have hut : u.1 = 0 := (mul_eq_zero.mp hfac).resolve_left (ne_of_lt hneg)
    exact Prod.ext hut (by simp [hsp, hut])
  ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
    rw [← ContinuousLinearMap.toBilinForm_apply, (radialLorentzBilinCLM_isSymm a c p).eq]
    exact hv u⟩

section MinkowskiMetric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Continuous bilinear Minkowski form `-(u_t v_t) + ⟪u_x, v_x⟫_ℝ` on `ℝ × E`. -/
def minkowskiBilinCLM : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun u v : ℝ × E ↦ -(u.1 * v.1) + ⟪u.2, v.2⟫_ℝ)
      (fun u₁ u₂ v ↦ by simp [inner_add_left]; ring) (fun c u v ↦ by simp [inner_smul_left]; ring)
      (fun u v₁ v₂ ↦ by simp [inner_add_right]; ring)
      (fun c u v ↦ by simp [inner_smul_right]; ring)) 2 fun u v ↦ by
    have h1 : |-(u.1 * v.1)| ≤ ‖u‖ * ‖v‖ := by
      rw [abs_neg, abs_mul]
      exact mul_le_mul (norm_fst_le u) (norm_fst_le v) (abs_nonneg _) (norm_nonneg _)
    have h2 := (abs_real_inner_le_norm u.2 v.2).trans
      (mul_le_mul (norm_snd_le u) (norm_snd_le v) (norm_nonneg _) (norm_nonneg _))
    have hs := (abs_add_le (-(u.1 * v.1)) ⟪u.2, v.2⟫_ℝ).trans (add_le_add h1 h2)
    change |-(u.1 * v.1) + ⟪u.2, v.2⟫_ℝ| ≤ 2 * ‖u‖ * ‖v‖; linarith
@[simp, grind =] theorem minkowskiBilinCLM_apply (u v : ℝ × E) :
    minkowskiBilinCLM u v = -(u.1 * v.1) + ⟪u.2, v.2⟫_ℝ := by rfl
/-- Symmetry of the Minkowski bilinear form on `ℝ × E`. -/
theorem minkowskiBilinCLM_isSymm : (minkowskiBilinCLM (E := E)).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp [ContinuousLinearMap.toBilinForm_apply, real_inner_comm u.2 v.2, mul_comm]⟩
/-- Nondegeneracy of the Minkowski bilinear form on `ℝ × E`. -/
theorem minkowskiBilinCLM_nondegenerate : (minkowskiBilinCLM (E := E)).toBilinForm.Nondegenerate :=
  have hsep : ∀ u : ℝ × E, (∀ v, minkowskiBilinCLM u v = 0) → u = 0 := fun u hu ↦ Prod.ext
    (by simpa [minkowskiBilinCLM_apply] using hu (1, 0))
    (by simpa [minkowskiBilinCLM_apply] using hu (0, u.2))
  ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
    rw [← ContinuousLinearMap.toBilinForm_apply, minkowskiBilinCLM_isSymm.eq]; exact hv u⟩
/-- Smooth Minkowski metric `η = -dt² + dx²` on `ℝ × E` as a `ContMDiffNondegenerateMetric`. -/
def minkowskiMetric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × E)) (M := ℝ × E) :=
  mkModelNondegenerateMetric (fun _ ↦ minkowskiBilinCLM) contDiff_const
    (fun _ ↦ minkowskiBilinCLM_isSymm) (fun _ ↦ minkowskiBilinCLM_nondegenerate)
@[simp, grind =] theorem minkowskiMetric_apply (p : ℝ × E) (u v : TangentSpace 𝓘(ℝ, ℝ × E) p) :
    minkowskiMetric p u v = -((u : ℝ × E).1 * (v : ℝ × E).1) + ⟪(u : ℝ × E).2, (v : ℝ × E).2⟫_ℝ :=
  minkowskiBilinCLM_apply u v
end MinkowskiMetric

section MinkowskiPDE
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- Classical Minkowski wave operator `□_η ϕ(t, x) = (-∂_t² + Δ) ϕ(t, x)` on `ℝ × E`. -/
def minkowskiWaveOp (ϕ : ℝ × E → ℝ) (p : ℝ × E) : ℝ :=
  -deriv (deriv (fun t ↦ ϕ (t, p.2))) p.1 + laplacian (fun x ↦ ϕ (p.1, x)) p.2
@[simp, grind =] theorem minkowskiWaveOp_apply (ϕ : ℝ × E → ℝ) (p : ℝ × E) : minkowskiWaveOp ϕ p =
    -deriv (deriv (fun t ↦ ϕ (t, p.2))) p.1 + laplacian (fun x ↦ ϕ (p.1, x)) p.2 := by rfl
/-- Explicit function-level definition of `minkowskiWaveOp`. -/
theorem minkowskiWaveOp_def (ϕ : ℝ × E → ℝ) : minkowskiWaveOp ϕ =
    fun p ↦ -deriv (deriv (fun t ↦ ϕ (t, p.2))) p.1 + laplacian (fun x ↦ ϕ (p.1, x)) p.2 := by rfl
/-- Focusing semilinear wave residual `□_η ϕ + |ϕ|^{p-1} ϕ`. -/
def focusingWaveResidual (p : ℕ) (ϕ : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  minkowskiWaveOp ϕ z + |ϕ z| ^ (p - 1) * ϕ z
@[simp, grind =] theorem focusingWaveResidual_apply (p : ℕ) (ϕ : ℝ × E → ℝ) (z : ℝ × E) :
    focusingWaveResidual p ϕ z = minkowskiWaveOp ϕ z + |ϕ z| ^ (p - 1) * ϕ z := by rfl
/-- Explicit function-level definition of `focusingWaveResidual`. -/
theorem focusingWaveResidual_def (p : ℕ) (ϕ : ℝ × E → ℝ) :
    focusingWaveResidual p ϕ = fun z ↦ minkowskiWaveOp ϕ z + |ϕ z| ^ (p - 1) * ϕ z := by rfl
/-- Classical solution predicate for `□_η ϕ + ϕ^p = 0` with odd `p ≥ 3`. -/
def IsFocusingWaveSolution (p : ℕ) (ϕ : ℝ × E → ℝ) : Prop :=
  Odd p ∧ 3 ≤ p ∧ ContDiff ℝ 2 ϕ ∧ ∀ z, minkowskiWaveOp ϕ z + ϕ z ^ p = 0
theorem isFocusingWaveSolution_iff (p : ℕ) (ϕ : ℝ × E → ℝ) :
    IsFocusingWaveSolution p ϕ ↔
      Odd p ∧ 3 ≤ p ∧ ContDiff ℝ 2 ϕ ∧ ∀ z, minkowskiWaveOp ϕ z + ϕ z ^ p = 0 := by rfl
/-- Propositional equality characterization of `IsFocusingWaveSolution`. -/
theorem isFocusingWaveSolution_def (p : ℕ) (ϕ : ℝ × E → ℝ) : IsFocusingWaveSolution p ϕ =
    (Odd p ∧ 3 ≤ p ∧ ContDiff ℝ 2 ϕ ∧ ∀ z, minkowskiWaveOp ϕ z + ϕ z ^ p = 0) := by rfl
/-- Classical solution predicate for `□_η ϕ + ϕ^p = 0` with odd `p ≥ 3` on a spacetime set `s`. -/
def IsFocusingWaveSolutionOn (p : ℕ) (s : Set (ℝ × E)) (ϕ : ℝ × E → ℝ) : Prop :=
  Odd p ∧ 3 ≤ p ∧ ContDiffOn ℝ 2 ϕ s ∧ ∀ z ∈ s, minkowskiWaveOp ϕ z + ϕ z ^ p = 0
theorem isFocusingWaveSolutionOn_iff (p : ℕ) (s : Set (ℝ × E)) (ϕ : ℝ × E → ℝ) :
    IsFocusingWaveSolutionOn p s ϕ ↔
      Odd p ∧ 3 ≤ p ∧ ContDiffOn ℝ 2 ϕ s ∧ ∀ z ∈ s, minkowskiWaveOp ϕ z + ϕ z ^ p = 0 := by rfl
/-- Propositional equality characterization of `IsFocusingWaveSolutionOn`. -/
theorem isFocusingWaveSolutionOn_def (p : ℕ) (s : Set (ℝ × E)) (ϕ : ℝ × E → ℝ) :
    IsFocusingWaveSolutionOn p s ϕ =
      (Odd p ∧ 3 ≤ p ∧ ContDiffOn ℝ 2 ϕ s ∧ ∀ z ∈ s, minkowskiWaveOp ϕ z + ϕ z ^ p = 0) := by rfl
end MinkowskiPDE

/-- For odd `p` and real `y`, `|y| ^ (p - 1) * y = y ^ p`. -/
theorem abs_pow_pred_mul_self_of_odd {p : ℕ} (hp : Odd p) (y : ℝ) :
    |y| ^ (p - 1) * y = y ^ p := by
  obtain ⟨k, rfl⟩ := hp; have he : Even (2 * k) := ⟨k, by ring⟩
  rw [Nat.add_sub_cancel, he.pow_abs, pow_succ]
/-- For odd `p`, `focusingWaveResidual p ϕ z = minkowskiWaveOp ϕ z + ϕ z ^ p`. -/
theorem focusingWaveResidual_eq_add_pow_of_odd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p : ℕ} (hp : Odd p) (ϕ : ℝ × E → ℝ)
    (z : ℝ × E) : focusingWaveResidual p ϕ z = minkowskiWaveOp ϕ z + ϕ z ^ p := by
  rw [focusingWaveResidual_apply, abs_pow_pred_mul_self_of_odd hp]
/-- Focusing semilinear energy density in Minkowski spacetime. -/
def minkowskiEnergyDensity (p : ℕ) (ϕ : Sp4 → ℝ) (t : ℝ) (x : Space3) : ℝ :=
  (1 / 2) * (deriv (fun s ↦ ϕ (s, x)) t) ^ 2 + (1 / 2) * ‖∇ (fun y ↦ ϕ (t, y)) x‖ ^ 2 -
    (1 / ((p : ℝ) + 1)) * |ϕ (t, x)| ^ (p + 1)
@[simp, grind =] theorem minkowskiEnergyDensity_apply (p : ℕ) (ϕ : Sp4 → ℝ) (t : ℝ) (x : Space3) :
    minkowskiEnergyDensity p ϕ t x = (1 / 2) * (deriv (fun s ↦ ϕ (s, x)) t) ^ 2 +
      (1 / 2) * ‖∇ (fun y ↦ ϕ (t, y)) x‖ ^ 2 - (1 / ((p : ℝ) + 1)) * |ϕ (t, x)| ^ (p + 1) := by rfl
/-- Explicit function-level definition of `minkowskiEnergyDensity`. -/
theorem minkowskiEnergyDensity_def (p : ℕ) (ϕ : Sp4 → ℝ) (t : ℝ) : minkowskiEnergyDensity p ϕ t =
    fun x ↦ (1 / 2) * (deriv (fun s ↦ ϕ (s, x)) t) ^ 2 + (1 / 2) * ‖∇ (fun y ↦ ϕ (t, y)) x‖ ^ 2 -
      (1 / ((p : ℝ) + 1)) * |ϕ (t, x)| ^ (p + 1) := by rfl
/-- Spatial energy flux vector `- (∂_t ϕ) ∇ϕ` associated with `J^i = T^i{}_0`. -/
def minkowskiEnergyFlux (ϕ : Sp4 → ℝ) (t : ℝ) (x : Space3) : Space3 :=
  -(deriv (fun s ↦ ϕ (s, x)) t) • ∇ (fun y ↦ ϕ (t, y)) x
@[simp, grind =] theorem minkowskiEnergyFlux_apply (ϕ : Sp4 → ℝ) (t : ℝ) (x : Space3) :
    minkowskiEnergyFlux ϕ t x = -(deriv (fun s ↦ ϕ (s, x)) t) • ∇ (fun y ↦ ϕ (t, y)) x := by rfl
/-- Explicit function-level definition of `minkowskiEnergyFlux`. -/
theorem minkowskiEnergyFlux_def (ϕ : Sp4 → ℝ) (t : ℝ) :
    minkowskiEnergyFlux ϕ t = fun x ↦ -(deriv (fun s ↦ ϕ (s, x)) t) • ∇ (fun y ↦ ϕ (t, y)) x := by
  rfl
/-- Global Minkowski focusing energy functional `E_p(t) = ∫_{ℝ³} e_p(t, x) d³x`. -/
def minkowskiEnergy (p : ℕ) (ϕ : Sp4 → ℝ) (t : ℝ) : ℝ :=
  ∫ x : Space3, minkowskiEnergyDensity p ϕ t x
@[simp, grind =] theorem minkowskiEnergy_apply (p : ℕ) (ϕ : Sp4 → ℝ) (t : ℝ) :
    minkowskiEnergy p ϕ t = ∫ x : Space3, minkowskiEnergyDensity p ϕ t x := by rfl
/-- Explicit function-level definition of `minkowskiEnergy`. -/
theorem minkowskiEnergy_def (p : ℕ) (ϕ : Sp4 → ℝ) :
    minkowskiEnergy p ϕ = fun t ↦ ∫ x : Space3, minkowskiEnergyDensity p ϕ t x := by rfl
/-- Conformal field rescaling `ψ = Ω^{-(n-2)/2} ϕ` in `n` spacetime dimensions. -/
def conformalFieldN {α : Type*} (n : ℕ) (Ω ϕ : α → ℝ) (x : α) : ℝ :=
  Ω x ^ (-(((n : ℝ) - 2) / 2)) * ϕ x
@[simp, grind =] theorem conformalFieldN_apply {α : Type*} (n : ℕ) (Ω ϕ : α → ℝ) (x : α) :
    conformalFieldN n Ω ϕ x = Ω x ^ (-(((n : ℝ) - 2) / 2)) * ϕ x := by rfl
/-- Explicit function-level definition of `conformalFieldN`. -/
theorem conformalFieldN_def {α : Type*} (n : ℕ) (Ω ϕ : α → ℝ) :
    conformalFieldN n Ω ϕ = fun x ↦ Ω x ^ (-(((n : ℝ) - 2) / 2)) * ϕ x := by rfl
/-- Four-dimensional conformal field rescaling `ψ = Ω⁻¹ ϕ`. -/
def conformalField4 {α : Type*} (Ω ϕ : α → ℝ) (x : α) : ℝ := (Ω x)⁻¹ * ϕ x
@[simp, grind =] theorem conformalField4_apply {α : Type*} (Ω ϕ : α → ℝ) (x : α) :
    conformalField4 Ω ϕ x = (Ω x)⁻¹ * ϕ x := by rfl
/-- Explicit function-level definition of `conformalField4`. -/
theorem conformalField4_def {α : Type*} (Ω ϕ : α → ℝ) :
    conformalField4 Ω ϕ = fun x ↦ (Ω x)⁻¹ * ϕ x := by rfl
/-- In `n = 4` spacetime dimensions, `conformalFieldN 4` coincides with `conformalField4`. -/
theorem conformalFieldN_four_eq {α : Type*} (Ω ϕ : α → ℝ) (x : α) :
    conformalFieldN 4 Ω ϕ x = conformalField4 Ω ϕ x := by
  rw [conformalFieldN_apply, conformalField4_apply,
    (by norm_num : -((((4 : ℕ) : ℝ) - 2) / 2) = (-1 : ℝ)), rpow_neg_one]

/-- Stationary scri-fixing hyperboloidal compactification on `[0, ρScri]`. -/
@[ext] structure StationaryScriCompactification where
  /-- Coordinate location `ρ_{ℐ^+}` of future null infinity. -/
  ρScri : ℝ
  /-- Positivity of `ρ_{ℐ^+}`. -/
  hρScri_pos : 0 < ρScri
  /-- Conformal factor `Ω(ρ)`. -/
  Ω : ℝ → ℝ
  /-- Boost function `H(ρ) = dh/dr`. -/
  H : ℝ → ℝ
/-- Radial metric factor `L(ρ) = Ω(ρ) - ρ Ω'(ρ)`. -/
def stationaryL (Ω : ℝ → ℝ) (ρ : ℝ) : ℝ := Ω ρ - ρ * deriv Ω ρ
@[simp, grind =] theorem stationaryL_apply (Ω : ℝ → ℝ) (ρ : ℝ) :
    stationaryL Ω ρ = Ω ρ - ρ * deriv Ω ρ := by rfl
/-- Explicit function-level definition of `stationaryL`. -/
theorem stationaryL_def (Ω : ℝ → ℝ) : stationaryL Ω = fun ρ ↦ Ω ρ - ρ * deriv Ω ρ := by rfl
/-- Compactification derivative `G(ρ) = Ω(ρ)^2 / L(ρ)`. -/
def stationaryG (Ω : ℝ → ℝ) (ρ : ℝ) : ℝ := (Ω ρ) ^ 2 / stationaryL Ω ρ
@[simp, grind =] theorem stationaryG_apply (Ω : ℝ → ℝ) (ρ : ℝ) :
    stationaryG Ω ρ = (Ω ρ) ^ 2 / stationaryL Ω ρ := by rfl
/-- Explicit function-level definition of `stationaryG`. -/
theorem stationaryG_def (Ω : ℝ → ℝ) : stationaryG Ω = fun ρ ↦ (Ω ρ) ^ 2 / stationaryL Ω ρ := by rfl
/-- Physical areal radius `r(ρ) = ρ / Ω(ρ)`. -/
def stationaryRadius (Ω : ℝ → ℝ) (ρ : ℝ) : ℝ := ρ / Ω ρ
@[simp, grind =] theorem stationaryRadius_apply (Ω : ℝ → ℝ) (ρ : ℝ) :
    stationaryRadius Ω ρ = ρ / Ω ρ := by rfl
/-- Explicit function-level definition of `stationaryRadius`. -/
theorem stationaryRadius_def (Ω : ℝ → ℝ) : stationaryRadius Ω = fun ρ ↦ ρ / Ω ρ := by rfl
/-- Outgoing radial characteristic speed `c_+(ρ) = G(ρ) / (1 - H(ρ))`. -/
def stationarySpeedPlus (G H : ℝ → ℝ) (ρ : ℝ) : ℝ := G ρ / (1 - H ρ)
@[simp, grind =] theorem stationarySpeedPlus_apply (G H : ℝ → ℝ) (ρ : ℝ) :
    stationarySpeedPlus G H ρ = G ρ / (1 - H ρ) := by rfl
/-- Explicit function-level definition of `stationarySpeedPlus`. -/
theorem stationarySpeedPlus_def (G H : ℝ → ℝ) :
    stationarySpeedPlus G H = fun ρ ↦ G ρ / (1 - H ρ) := by rfl
/-- Ingoing radial characteristic speed `c_-(ρ) = -G(ρ) / (1 + H(ρ))`. -/
def stationarySpeedMinus (G H : ℝ → ℝ) (ρ : ℝ) : ℝ := -G ρ / (1 + H ρ)
@[simp, grind =] theorem stationarySpeedMinus_apply (G H : ℝ → ℝ) (ρ : ℝ) :
    stationarySpeedMinus G H ρ = -G ρ / (1 + H ρ) := by rfl
/-- Explicit function-level definition of `stationarySpeedMinus`. -/
theorem stationarySpeedMinus_def (G H : ℝ → ℝ) :
    stationarySpeedMinus G H = fun ρ ↦ -G ρ / (1 + H ρ) := by rfl
/-- The `(τ, ρ)`-block `2 × 2` metric matrix of `g = Ω² η`. -/
def stationaryMetricBlock (G H L : ℝ → ℝ) (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(G ρ * L ρ) | 0, 1 => -(H ρ * L ρ)
    | 1, 0 => -(H ρ * L ρ) | 1, 1 => ((1 - (H ρ) ^ 2) / G ρ) * L ρ
/-- Explicit matrix-level definition of `stationaryMetricBlock`. -/
theorem stationaryMetricBlock_def (G H L : ℝ → ℝ) (ρ : ℝ) : stationaryMetricBlock G H L ρ =
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -(G ρ * L ρ) | 0, 1 => -(H ρ * L ρ)
      | 1, 0 => -(H ρ * L ρ) | 1, 1 => ((1 - (H ρ) ^ 2) / G ρ) * L ρ := by rfl
@[simp, grind =] theorem stationaryMetricBlock_apply_zero_zero (G H L : ℝ → ℝ) (ρ : ℝ) :
    stationaryMetricBlock G H L ρ 0 0 = -(G ρ * L ρ) := by rfl
@[simp, grind =] theorem stationaryMetricBlock_apply_zero_one (G H L : ℝ → ℝ) (ρ : ℝ) :
    stationaryMetricBlock G H L ρ 0 1 = -(H ρ * L ρ) := by rfl
@[simp, grind =] theorem stationaryMetricBlock_apply_one_zero (G H L : ℝ → ℝ) (ρ : ℝ) :
    stationaryMetricBlock G H L ρ 1 0 = -(H ρ * L ρ) := by rfl
@[simp, grind =] theorem stationaryMetricBlock_apply_one_one (G H L : ℝ → ℝ) (ρ : ℝ) :
    stationaryMetricBlock G H L ρ 1 1 = ((1 - (H ρ) ^ 2) / G ρ) * L ρ := by rfl
/-- The inverse `(τ, ρ)`-block `2 × 2` metric matrix of `g = Ω² η`. -/
def stationaryInvMetricBlock (G H L : ℝ → ℝ) (ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -((1 - (H ρ) ^ 2) / (G ρ * L ρ)) | 0, 1 => -(H ρ / L ρ)
    | 1, 0 => -(H ρ / L ρ) | 1, 1 => G ρ / L ρ
/-- Explicit matrix-level definition of `stationaryInvMetricBlock`. -/
theorem stationaryInvMetricBlock_def (G H L : ℝ → ℝ) (ρ : ℝ) : stationaryInvMetricBlock G H L ρ =
    Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -((1 - (H ρ) ^ 2) / (G ρ * L ρ)) | 0, 1 => -(H ρ / L ρ)
      | 1, 0 => -(H ρ / L ρ) | 1, 1 => G ρ / L ρ := by rfl
@[simp, grind =] theorem stationaryInvMetricBlock_apply_zero_zero (G H L : ℝ → ℝ) (ρ : ℝ) :
    stationaryInvMetricBlock G H L ρ 0 0 = -((1 - (H ρ) ^ 2) / (G ρ * L ρ)) := by rfl
@[simp, grind =] theorem stationaryInvMetricBlock_apply_zero_one (G H L : ℝ → ℝ) (ρ : ℝ) :
    stationaryInvMetricBlock G H L ρ 0 1 = -(H ρ / L ρ) := by rfl
@[simp, grind =] theorem stationaryInvMetricBlock_apply_one_zero (G H L : ℝ → ℝ) (ρ : ℝ) :
    stationaryInvMetricBlock G H L ρ 1 0 = -(H ρ / L ρ) := by rfl
@[simp, grind =] theorem stationaryInvMetricBlock_apply_one_one (G H L : ℝ → ℝ) (ρ : ℝ) :
    stationaryInvMetricBlock G H L ρ 1 1 = G ρ / L ρ := by rfl
/-- Stationary conformal Ricci potential `Ω^{-3} □_η Ω`. -/
def stationaryRicciTerm (Ω : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (Ω ρ / (ρ ^ 2 * stationaryL Ω ρ)) * deriv (fun s ↦ (s ^ 2 / stationaryL Ω s) * deriv Ω s) ρ
@[simp, grind =] theorem stationaryRicciTerm_apply (Ω : ℝ → ℝ) (ρ : ℝ) : stationaryRicciTerm Ω ρ =
    (Ω ρ / (ρ ^ 2 * stationaryL Ω ρ)) * deriv (fun s ↦ (s ^ 2 / stationaryL Ω s) * deriv Ω s) ρ :=
  by rfl
/-- Explicit function-level definition of `stationaryRicciTerm`. -/
theorem stationaryRicciTerm_def (Ω : ℝ → ℝ) : stationaryRicciTerm Ω = fun ρ ↦
    (Ω ρ / (ρ ^ 2 * stationaryL Ω ρ)) * deriv (fun s ↦ (s ^ 2 / stationaryL Ω s) * deriv Ω s) ρ :=
  by rfl
/-- Spherical-coordinate stationary conformal wave operator `□_g ψ`. -/
def stationaryBoxSpherical (Ω H : ℝ → ℝ) (ψ : SphField) (τ ρ : ℝ) (σ : UnitSphere2) : ℝ :=
  -((1 - (H ρ) ^ 2) / (stationaryG Ω ρ * stationaryL Ω ρ)) * deriv (deriv (fun s ↦ ψ s ρ σ)) τ -
    (2 * H ρ / stationaryL Ω ρ) * deriv (fun r ↦ deriv (fun s ↦ ψ s r σ) τ) ρ +
    (stationaryG Ω ρ / stationaryL Ω ρ) * deriv (deriv (fun r ↦ ψ τ r σ)) ρ -
    (1 / (stationaryL Ω ρ * ρ ^ 2)) * deriv (fun r ↦ r ^ 2 * H r) ρ * deriv (fun s ↦ ψ s ρ σ) τ +
    (1 / (stationaryL Ω ρ * ρ ^ 2)) * deriv (fun r ↦ r ^ 2 * stationaryG Ω r) ρ *
      deriv (fun r ↦ ψ τ r σ) ρ + (1 / ρ ^ 2) * laplaceBeltrami (𝓡 2) (ψ τ ρ) σ
@[simp, grind =] theorem stationaryBoxSpherical_apply (Ω H : ℝ → ℝ) (ψ : SphField) (τ ρ : ℝ)
    (σ : UnitSphere2) : stationaryBoxSpherical Ω H ψ τ ρ σ =
      -((1 - (H ρ) ^ 2) / (stationaryG Ω ρ * stationaryL Ω ρ)) * deriv (deriv (fun s ↦ ψ s ρ σ)) τ -
        (2 * H ρ / stationaryL Ω ρ) * deriv (fun r ↦ deriv (fun s ↦ ψ s r σ) τ) ρ +
        (stationaryG Ω ρ / stationaryL Ω ρ) * deriv (deriv (fun r ↦ ψ τ r σ)) ρ -
        (1 / (stationaryL Ω ρ * ρ ^ 2)) * deriv (fun r ↦ r ^ 2 * H r) ρ *
          deriv (fun s ↦ ψ s ρ σ) τ + (1 / (stationaryL Ω ρ * ρ ^ 2)) *
          deriv (fun r ↦ r ^ 2 * stationaryG Ω r) ρ * deriv (fun r ↦ ψ τ r σ) ρ +
        (1 / ρ ^ 2) * laplaceBeltrami (𝓡 2) (ψ τ ρ) σ := by rfl
/-- Explicit function-level definition of `stationaryBoxSpherical`. -/
theorem stationaryBoxSpherical_def (Ω H : ℝ → ℝ) (ψ : SphField) : stationaryBoxSpherical Ω H ψ =
    fun τ ρ σ ↦
      -((1 - (H ρ) ^ 2) / (stationaryG Ω ρ * stationaryL Ω ρ)) * deriv (deriv (fun s ↦ ψ s ρ σ)) τ -
        (2 * H ρ / stationaryL Ω ρ) * deriv (fun r ↦ deriv (fun s ↦ ψ s r σ) τ) ρ +
        (stationaryG Ω ρ / stationaryL Ω ρ) * deriv (deriv (fun r ↦ ψ τ r σ)) ρ -
        (1 / (stationaryL Ω ρ * ρ ^ 2)) * deriv (fun r ↦ r ^ 2 * H r) ρ *
          deriv (fun s ↦ ψ s ρ σ) τ + (1 / (stationaryL Ω ρ * ρ ^ 2)) *
          deriv (fun r ↦ r ^ 2 * stationaryG Ω r) ρ * deriv (fun r ↦ ψ τ r σ) ρ +
        (1 / ρ ^ 2) * laplaceBeltrami (𝓡 2) (ψ τ ρ) σ := by rfl
/-- Stationary conformal semilinear wave left-hand side `□_g ψ + (Ω^{-3} □_η Ω) ψ + Ω^{p-3} ψ^p`. -/
def stationaryConformalWaveLHS (p : ℕ) (Ω H : ℝ → ℝ) (ψ : SphField) (τ ρ : ℝ)
    (σ : UnitSphere2) : ℝ := stationaryBoxSpherical Ω H ψ τ ρ σ +
  stationaryRicciTerm Ω ρ * ψ τ ρ σ + Ω ρ ^ (p - 3) * ψ τ ρ σ ^ p
@[simp, grind =] theorem stationaryConformalWaveLHS_apply (p : ℕ) (Ω H : ℝ → ℝ) (ψ : SphField)
    (τ ρ : ℝ) (σ : UnitSphere2) : stationaryConformalWaveLHS p Ω H ψ τ ρ σ =
      stationaryBoxSpherical Ω H ψ τ ρ σ + stationaryRicciTerm Ω ρ * ψ τ ρ σ +
        Ω ρ ^ (p - 3) * ψ τ ρ σ ^ p := by rfl
/-- Explicit function-level definition of `stationaryConformalWaveLHS`. -/
theorem stationaryConformalWaveLHS_def (p : ℕ) (Ω H : ℝ → ℝ) (ψ : SphField) :
    stationaryConformalWaveLHS p Ω H ψ = fun τ ρ σ ↦ stationaryBoxSpherical Ω H ψ τ ρ σ +
      stationaryRicciTerm Ω ρ * ψ τ ρ σ + Ω ρ ^ (p - 3) * ψ τ ρ σ ^ p := by rfl
/-- Stationary conformal Noether energy density `e(τ, ρ, σ)`. -/
def stationaryEnergyDensity (p : ℕ) (Ω H : ℝ → ℝ) (ψ : SphField) (τ ρ : ℝ) (σ : UnitSphere2) : ℝ :=
  (ρ ^ 2 / 2) * (((1 - (H ρ) ^ 2) / stationaryG Ω ρ) * (deriv (fun s ↦ ψ s ρ σ) τ) ^ 2 +
      stationaryG Ω ρ * (deriv (fun r ↦ ψ τ r σ) ρ) ^ 2) +
    (stationaryL Ω ρ / 2) * ‖mgradient (𝓡 2) (ψ τ ρ) σ‖ ^ 2 - stationaryL Ω ρ * ρ ^ 2 *
      ((1 / 2) * stationaryRicciTerm Ω ρ * (ψ τ ρ σ) ^ 2 +
        (Ω ρ ^ (p - 3) / ((p : ℝ) + 1)) * (ψ τ ρ σ) ^ (p + 1))
@[simp, grind =] theorem stationaryEnergyDensity_apply (p : ℕ) (Ω H : ℝ → ℝ) (ψ : SphField)
    (τ ρ : ℝ) (σ : UnitSphere2) : stationaryEnergyDensity p Ω H ψ τ ρ σ = (ρ ^ 2 / 2) *
      (((1 - (H ρ) ^ 2) / stationaryG Ω ρ) * (deriv (fun s ↦ ψ s ρ σ) τ) ^ 2 +
        stationaryG Ω ρ * (deriv (fun r ↦ ψ τ r σ) ρ) ^ 2) +
      (stationaryL Ω ρ / 2) * ‖mgradient (𝓡 2) (ψ τ ρ) σ‖ ^ 2 - stationaryL Ω ρ * ρ ^ 2 *
        ((1 / 2) * stationaryRicciTerm Ω ρ * (ψ τ ρ σ) ^ 2 +
          (Ω ρ ^ (p - 3) / ((p : ℝ) + 1)) * (ψ τ ρ σ) ^ (p + 1)) := by rfl
/-- Explicit function-level definition of `stationaryEnergyDensity`. -/
theorem stationaryEnergyDensity_def (p : ℕ) (Ω H : ℝ → ℝ) (ψ : SphField) :
    stationaryEnergyDensity p Ω H ψ = fun τ ρ σ ↦ (ρ ^ 2 / 2) *
      (((1 - (H ρ) ^ 2) / stationaryG Ω ρ) * (deriv (fun s ↦ ψ s ρ σ) τ) ^ 2 +
        stationaryG Ω ρ * (deriv (fun r ↦ ψ τ r σ) ρ) ^ 2) +
      (stationaryL Ω ρ / 2) * ‖mgradient (𝓡 2) (ψ τ ρ) σ‖ ^ 2 - stationaryL Ω ρ * ρ ^ 2 *
        ((1 / 2) * stationaryRicciTerm Ω ρ * (ψ τ ρ σ) ^ 2 +
          (Ω ρ ^ (p - 3) / ((p : ℝ) + 1)) * (ψ τ ρ σ) ^ (p + 1)) := by rfl
/-- Stationary radial Noether energy flux `j_ρ(τ, ρ, σ)`. -/
def stationaryRadialFlux (Ω H : ℝ → ℝ) (ψ : SphField) (τ ρ : ℝ) (σ : UnitSphere2) : ℝ :=
  ρ ^ 2 * (H ρ * (deriv (fun s ↦ ψ s ρ σ) τ) ^ 2 -
    stationaryG Ω ρ * deriv (fun s ↦ ψ s ρ σ) τ * deriv (fun r ↦ ψ τ r σ) ρ)
@[simp, grind =] theorem stationaryRadialFlux_apply (Ω H : ℝ → ℝ) (ψ : SphField) (τ ρ : ℝ)
    (σ : UnitSphere2) : stationaryRadialFlux Ω H ψ τ ρ σ = ρ ^ 2 *
      (H ρ * (deriv (fun s ↦ ψ s ρ σ) τ) ^ 2 -
        stationaryG Ω ρ * deriv (fun s ↦ ψ s ρ σ) τ * deriv (fun r ↦ ψ τ r σ) ρ) := by rfl
/-- Explicit function-level definition of `stationaryRadialFlux`. -/
theorem stationaryRadialFlux_def (Ω H : ℝ → ℝ) (ψ : SphField) : stationaryRadialFlux Ω H ψ =
    fun τ ρ σ ↦ ρ ^ 2 * (H ρ * (deriv (fun s ↦ ψ s ρ σ) τ) ^ 2 -
      stationaryG Ω ρ * deriv (fun s ↦ ψ s ρ σ) τ * deriv (fun r ↦ ψ τ r σ) ρ) := by rfl
/-- Stationary angular energy flux `j_{S²} = -L ψ_τ ∇_{S²} ψ`. -/
def stationaryAngularFlux (Ω : ℝ → ℝ) (ψ : SphField) (τ ρ : ℝ) (σ : UnitSphere2) :
    TangentSpace (𝓡 2) σ :=
  -(stationaryL Ω ρ * deriv (fun s ↦ ψ s ρ σ) τ) • mgradient (𝓡 2) (ψ τ ρ) σ
@[simp, grind =] theorem stationaryAngularFlux_apply (Ω : ℝ → ℝ) (ψ : SphField) (τ ρ : ℝ)
    (σ : UnitSphere2) : stationaryAngularFlux Ω ψ τ ρ σ =
      -(stationaryL Ω ρ * deriv (fun s ↦ ψ s ρ σ) τ) • mgradient (𝓡 2) (ψ τ ρ) σ := by rfl
/-- Explicit function-level definition of `stationaryAngularFlux`. -/
theorem stationaryAngularFlux_def (Ω : ℝ → ℝ) (ψ : SphField) (τ ρ : ℝ) :
    stationaryAngularFlux Ω ψ τ ρ = fun σ ↦
      -(stationaryL Ω ρ * deriv (fun s ↦ ψ s ρ σ) τ) • mgradient (𝓡 2) (ψ τ ρ) σ := by rfl
/-- Global stationary conformal energy `E(τ) = ∫_0^{ρScri} ∫_{S²} e(τ, ρ, σ) dσ dρ`. -/
def stationaryEnergy (p : ℕ) (S : StationaryScriCompactification) (ψ : SphField) (τ : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..S.ρScri, ∫ σ : UnitSphere2,
    stationaryEnergyDensity p S.Ω S.H ψ τ ρ σ ∂riemannianVolume (𝓡 2) UnitSphere2
@[simp, grind =] theorem stationaryEnergy_apply (p : ℕ) (S : StationaryScriCompactification)
    (ψ : SphField) (τ : ℝ) : stationaryEnergy p S ψ τ = ∫ ρ in (0 : ℝ)..S.ρScri,
      ∫ σ : UnitSphere2, stationaryEnergyDensity p S.Ω S.H ψ τ ρ σ
        ∂riemannianVolume (𝓡 2) UnitSphere2 := by rfl
/-- Explicit function-level definition of `stationaryEnergy`. -/
theorem stationaryEnergy_def (p : ℕ) (S : StationaryScriCompactification) (ψ : SphField) :
    stationaryEnergy p S ψ = fun τ ↦ ∫ ρ in (0 : ℝ)..S.ρScri, ∫ σ : UnitSphere2,
      stationaryEnergyDensity p S.Ω S.H ψ τ ρ σ ∂riemannianVolume (𝓡 2) UnitSphere2 := by rfl

/-- Poincaré-ball conformal factor `Ω(ρ) = (1 - ρ²) / (2 R)`. -/
def poincareOmega (R ρ : ℝ) : ℝ := (1 - ρ ^ 2) / (2 * R)
@[simp, grind =] theorem poincareOmega_apply (R ρ : ℝ) :
    poincareOmega R ρ = (1 - ρ ^ 2) / (2 * R) := by rfl
/-- Explicit function-level definition of `poincareOmega`. -/
theorem poincareOmega_def (R : ℝ) : poincareOmega R = fun ρ ↦ (1 - ρ ^ 2) / (2 * R) := by rfl
/-- Poincaré-ball areal radius `r(ρ) = 2 R ρ / (1 - ρ²)`. -/
def poincareRadius (R ρ : ℝ) : ℝ := 2 * R * ρ / (1 - ρ ^ 2)
@[simp, grind =] theorem poincareRadius_apply (R ρ : ℝ) :
    poincareRadius R ρ = 2 * R * ρ / (1 - ρ ^ 2) := by rfl
/-- Explicit function-level definition of `poincareRadius`. -/
theorem poincareRadius_def (R : ℝ) : poincareRadius R = fun ρ ↦ 2 * R * ρ / (1 - ρ ^ 2) := by rfl
/-- Poincaré-ball radial derivative `G(ρ) = (1 - ρ²)² / (2 R (1 + ρ²))`. -/
def poincareG (R ρ : ℝ) : ℝ := (1 - ρ ^ 2) ^ 2 / (2 * R * (1 + ρ ^ 2))
@[simp, grind =] theorem poincareG_apply (R ρ : ℝ) :
    poincareG R ρ = (1 - ρ ^ 2) ^ 2 / (2 * R * (1 + ρ ^ 2)) := by rfl
/-- Explicit function-level definition of `poincareG`. -/
theorem poincareG_def (R : ℝ) :
    poincareG R = fun ρ ↦ (1 - ρ ^ 2) ^ 2 / (2 * R * (1 + ρ ^ 2)) := by rfl
/-- Poincaré-ball radial factor `L(ρ) = (1 + ρ²) / (2 R)`. -/
def poincareL (R ρ : ℝ) : ℝ := (1 + ρ ^ 2) / (2 * R)
@[simp, grind =] theorem poincareL_apply (R ρ : ℝ) : poincareL R ρ = (1 + ρ ^ 2) / (2 * R) := by rfl
/-- Explicit function-level definition of `poincareL`. -/
theorem poincareL_def (R : ℝ) : poincareL R = fun ρ ↦ (1 + ρ ^ 2) / (2 * R) := by rfl
/-- Hyperboloidal height function `h(r) = √(R² + r²)`. -/
def poincareHeight (R r : ℝ) : ℝ := sqrt (R ^ 2 + r ^ 2)
@[simp, grind =] theorem poincareHeight_apply (R r : ℝ) :
    poincareHeight R r = sqrt (R ^ 2 + r ^ 2) := by rfl
/-- Explicit function-level definition of `poincareHeight`. -/
theorem poincareHeight_def (R : ℝ) : poincareHeight R = fun r ↦ sqrt (R ^ 2 + r ^ 2) := by rfl
/-- Hyperboloidal height `h(r(ρ)) = R (1 + ρ²) / (1 - ρ²)`. -/
def poincareHeightRho (R ρ : ℝ) : ℝ := R * (1 + ρ ^ 2) / (1 - ρ ^ 2)
@[simp, grind =] theorem poincareHeightRho_apply (R ρ : ℝ) :
    poincareHeightRho R ρ = R * (1 + ρ ^ 2) / (1 - ρ ^ 2) := by rfl
/-- Explicit function-level definition of `poincareHeightRho`. -/
theorem poincareHeightRho_def (R : ℝ) :
    poincareHeightRho R = fun ρ ↦ R * (1 + ρ ^ 2) / (1 - ρ ^ 2) := by rfl
/-- Poincaré-ball boost function `H(ρ) = 2 ρ / (1 + ρ²)`. -/
def poincareH (ρ : ℝ) : ℝ := 2 * ρ / (1 + ρ ^ 2)
@[simp, grind =] theorem poincareH_apply (ρ : ℝ) : poincareH ρ = 2 * ρ / (1 + ρ ^ 2) := by rfl
/-- Explicit function-level definition of `poincareH`. -/
theorem poincareH_def : poincareH = fun ρ ↦ 2 * ρ / (1 + ρ ^ 2) := by rfl
/-- Concrete `StationaryScriCompactification` for Poincaré-ball time-translated hyperboloids. -/
def poincareScriCompactification (R : ℝ) : StationaryScriCompactification :=
  ⟨1, zero_lt_one, poincareOmega R, poincareH⟩
@[simp, grind =] theorem poincareScriCompactification_ρScri (R : ℝ) :
    (poincareScriCompactification R).ρScri = 1 := by rfl
@[simp, grind =] theorem poincareScriCompactification_Ω (R : ℝ) :
    (poincareScriCompactification R).Ω = poincareOmega R := by rfl
@[simp, grind =] theorem poincareScriCompactification_H (R : ℝ) :
    (poincareScriCompactification R).H = poincareH := by rfl
/-- Coordinate map `(τ, χ) ↦ (τ + R(1 + ‖χ‖²)/(1 - ‖χ‖²), (2 R/(1 - ‖χ‖²)) • χ)`. -/
def poincareToMinkowski (R : ℝ) (p : Sp4) : Sp4 :=
  (p.1 + poincareHeightRho R ‖p.2‖, (2 * R / (1 - ‖p.2‖ ^ 2)) • p.2)
@[simp, grind =] theorem poincareToMinkowski_apply (R : ℝ) (p : Sp4) :
    poincareToMinkowski R p =
      (p.1 + poincareHeightRho R ‖p.2‖, (2 * R / (1 - ‖p.2‖ ^ 2)) • p.2) := by rfl
/-- Explicit function-level definition of `poincareToMinkowski`. -/
theorem poincareToMinkowski_def (R : ℝ) : poincareToMinkowski R =
    fun p : Sp4 ↦ (p.1 + poincareHeightRho R ‖p.2‖, (2 * R / (1 - ‖p.2‖ ^ 2)) • p.2) := by rfl
/-- Retarded null coordinate `u = τ + R (1 - ρ) / (1 + ρ)`. -/
def poincareRetardedU (R τ ρ : ℝ) : ℝ := τ + R * (1 - ρ) / (1 + ρ)
@[simp, grind =] theorem poincareRetardedU_apply (R τ ρ : ℝ) :
    poincareRetardedU R τ ρ = τ + R * (1 - ρ) / (1 + ρ) := by rfl
/-- Explicit function-level definition of `poincareRetardedU`. -/
theorem poincareRetardedU_def (R : ℝ) :
    poincareRetardedU R = fun τ ρ ↦ τ + R * (1 - ρ) / (1 + ρ) := by rfl
/-- Advanced null coordinate `v = τ + R (1 + ρ) / (1 - ρ)`. -/
def poincareAdvancedV (R τ ρ : ℝ) : ℝ := τ + R * (1 + ρ) / (1 - ρ)
@[simp, grind =] theorem poincareAdvancedV_apply (R τ ρ : ℝ) :
    poincareAdvancedV R τ ρ = τ + R * (1 + ρ) / (1 - ρ) := by rfl
/-- Explicit function-level definition of `poincareAdvancedV`. -/
theorem poincareAdvancedV_def (R : ℝ) :
    poincareAdvancedV R = fun τ ρ ↦ τ + R * (1 + ρ) / (1 - ρ) := by rfl
/-- Poincaré-ball outgoing radial characteristic speed `c_+ = (1 + ρ)² / (2 R)`. -/
def poincareSpeedPlus (R ρ : ℝ) : ℝ := (1 + ρ) ^ 2 / (2 * R)
@[simp, grind =] theorem poincareSpeedPlus_apply (R ρ : ℝ) :
    poincareSpeedPlus R ρ = (1 + ρ) ^ 2 / (2 * R) := by rfl
/-- Explicit function-level definition of `poincareSpeedPlus`. -/
theorem poincareSpeedPlus_def (R : ℝ) :
    poincareSpeedPlus R = fun ρ ↦ (1 + ρ) ^ 2 / (2 * R) := by rfl
/-- Poincaré-ball ingoing radial characteristic speed `c_- = -(1 - ρ)² / (2 R)`. -/
def poincareSpeedMinus (R ρ : ℝ) : ℝ := -((1 - ρ) ^ 2 / (2 * R))
@[simp, grind =] theorem poincareSpeedMinus_apply (R ρ : ℝ) :
    poincareSpeedMinus R ρ = -((1 - ρ) ^ 2 / (2 * R)) := by rfl
/-- Explicit function-level definition of `poincareSpeedMinus`. -/
theorem poincareSpeedMinus_def (R : ℝ) :
    poincareSpeedMinus R = fun ρ ↦ -((1 - ρ) ^ 2 / (2 * R)) := by rfl
/-- Poincaré-ball conformal semilinear wave left-hand side rescaled by `L²`. -/
def poincareWaveLHS (p : ℕ) (R : ℝ) (ψ : SphField) (τ ρ : ℝ) (σ : UnitSphere2) : ℝ :=
  -deriv (deriv (fun s ↦ ψ s ρ σ)) τ - (2 * ρ / R) * deriv (fun r ↦ deriv (fun s ↦ ψ s r σ) τ) ρ +
    poincareOmega R ρ ^ 2 * deriv (deriv (fun r ↦ ψ τ r σ)) ρ +
    ((1 + ρ ^ 2) ^ 2 / (4 * R ^ 2 * ρ ^ 2)) * laplaceBeltrami (𝓡 2) (ψ τ ρ) σ -
    ((3 + ρ ^ 2) / (R * (1 + ρ ^ 2))) * deriv (fun s ↦ ψ s ρ σ) τ -
    (poincareOmega R ρ * (2 * ρ ^ 4 + 3 * ρ ^ 2 - 1) / (R * ρ * (1 + ρ ^ 2))) *
      deriv (fun r ↦ ψ τ r σ) ρ - (poincareOmega R ρ * (3 + ρ ^ 2) / (R * (1 + ρ ^ 2))) * ψ τ ρ σ +
    ((1 + ρ ^ 2) ^ 2 / (4 * R ^ 2)) * poincareOmega R ρ ^ (p - 3) * (ψ τ ρ σ) ^ p
@[simp, grind =] theorem poincareWaveLHS_apply (p : ℕ) (R : ℝ) (ψ : SphField) (τ ρ : ℝ)
    (σ : UnitSphere2) : poincareWaveLHS p R ψ τ ρ σ = -deriv (deriv (fun s ↦ ψ s ρ σ)) τ -
      (2 * ρ / R) * deriv (fun r ↦ deriv (fun s ↦ ψ s r σ) τ) ρ +
      poincareOmega R ρ ^ 2 * deriv (deriv (fun r ↦ ψ τ r σ)) ρ +
      ((1 + ρ ^ 2) ^ 2 / (4 * R ^ 2 * ρ ^ 2)) * laplaceBeltrami (𝓡 2) (ψ τ ρ) σ -
      ((3 + ρ ^ 2) / (R * (1 + ρ ^ 2))) * deriv (fun s ↦ ψ s ρ σ) τ -
      (poincareOmega R ρ * (2 * ρ ^ 4 + 3 * ρ ^ 2 - 1) / (R * ρ * (1 + ρ ^ 2))) *
        deriv (fun r ↦ ψ τ r σ) ρ -
      (poincareOmega R ρ * (3 + ρ ^ 2) / (R * (1 + ρ ^ 2))) * ψ τ ρ σ +
      ((1 + ρ ^ 2) ^ 2 / (4 * R ^ 2)) * poincareOmega R ρ ^ (p - 3) * (ψ τ ρ σ) ^ p := by rfl
/-- Explicit function-level definition of `poincareWaveLHS`. -/
theorem poincareWaveLHS_def (p : ℕ) (R : ℝ) (ψ : SphField) : poincareWaveLHS p R ψ = fun τ ρ σ ↦
    -deriv (deriv (fun s ↦ ψ s ρ σ)) τ - (2 * ρ / R) * deriv (fun r ↦ deriv (fun s ↦ ψ s r σ) τ) ρ +
      poincareOmega R ρ ^ 2 * deriv (deriv (fun r ↦ ψ τ r σ)) ρ +
      ((1 + ρ ^ 2) ^ 2 / (4 * R ^ 2 * ρ ^ 2)) * laplaceBeltrami (𝓡 2) (ψ τ ρ) σ -
      ((3 + ρ ^ 2) / (R * (1 + ρ ^ 2))) * deriv (fun s ↦ ψ s ρ σ) τ -
      (poincareOmega R ρ * (2 * ρ ^ 4 + 3 * ρ ^ 2 - 1) / (R * ρ * (1 + ρ ^ 2))) *
        deriv (fun r ↦ ψ τ r σ) ρ -
      (poincareOmega R ρ * (3 + ρ ^ 2) / (R * (1 + ρ ^ 2))) * ψ τ ρ σ +
      ((1 + ρ ^ 2) ^ 2 / (4 * R ^ 2)) * poincareOmega R ρ ^ (p - 3) * (ψ τ ρ σ) ^ p := by rfl
/-- Continuous bilinear form of the Poincaré-ball conformal metric. -/
def poincareConformalBilinCLM (R : ℝ) : Sp4 → Sp4 →L[ℝ] Sp4 →L[ℝ] ℝ :=
  radialLorentzBilinCLM (fun r ↦ -(poincareOmega R r) ^ 2) (fun _ ↦ 1 / R)
@[simp, grind =] theorem poincareConformalBilinCLM_apply (R : ℝ) (p u v : Sp4) :
    poincareConformalBilinCLM R p u v = -(poincareOmega R ‖p.2‖) ^ 2 * (u.1 * v.1) -
      (1 / R) * (⟪p.2, u.2⟫_ℝ * v.1 + u.1 * ⟪p.2, v.2⟫_ℝ) + ⟪u.2, v.2⟫_ℝ := by rfl
/-- Smooth nondegenerate Poincaré-ball conformal metric on `ℝ × Space3` for `R > 0`. -/
def poincareConformalMetric (R : ℝ) (hR : 0 < R) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Sp4)) (M := Sp4) :=
  mkModelNondegenerateMetric (poincareConformalBilinCLM R)
    (contDiff_radialLorentzBilinCLM
      (by simpa [poincareOmega_apply] using (((contDiff_const.sub
        ((contDiff_norm_sq ℝ).comp contDiff_snd)).div_const (2 * R)).pow 2).neg) contDiff_const)
    (radialLorentzBilinCLM_isSymm _ _) fun p ↦ radialLorentzBilinCLM_nondegenerate <| by
      have hR0 : R ≠ 0 := ne_of_gt hR
      have hId : -(poincareOmega R ‖p.2‖) ^ 2 - (1 / R) ^ 2 * ‖p.2‖ ^ 2 =
          -((1 + ‖p.2‖ ^ 2) ^ 2 / (4 * R ^ 2)) := by
        rw [poincareOmega_apply]; field_simp [hR0]; ring
      rw [hId]; exact neg_lt_zero.mpr (by positivity)
@[simp, grind =] theorem poincareConformalMetric_apply (R : ℝ) (hR : 0 < R) (p : Sp4)
    (u v : TangentSpace 𝓘(ℝ, Sp4) p) : poincareConformalMetric R hR p u v =
      -(poincareOmega R ‖p.2‖) ^ 2 * ((u : Sp4).1 * (v : Sp4).1) -
        (1 / R) * (⟪p.2, (u : Sp4).2⟫_ℝ * (v : Sp4).1 + (u : Sp4).1 * ⟪p.2, (v : Sp4).2⟫_ℝ) +
        ⟪(u : Sp4).2, (v : Sp4).2⟫_ℝ := poincareConformalBilinCLM_apply R p u v

/-- Homothetic spatial coordinate `χ = x / t` on `ℝ × Space3`. -/
def homotheticSpatialChi (p : Sp4) : Space3 := p.1⁻¹ • p.2
@[simp, grind =] theorem homotheticSpatialChi_apply (p : Sp4) :
    homotheticSpatialChi p = p.1⁻¹ • p.2 := by rfl
/-- Explicit function-level definition of `homotheticSpatialChi`. -/
theorem homotheticSpatialChi_def : homotheticSpatialChi = fun p : Sp4 ↦ p.1⁻¹ • p.2 := by rfl
/-- Homothetic compactified radius `ρ = ‖x‖ / t` on `ℝ × Space3`. -/
def homotheticRho (p : Sp4) : ℝ := ‖p.2‖ / p.1
@[simp, grind =] theorem homotheticRho_apply (p : Sp4) : homotheticRho p = ‖p.2‖ / p.1 := by rfl
/-- Explicit function-level definition of `homotheticRho`. -/
theorem homotheticRho_def : homotheticRho = fun p : Sp4 ↦ ‖p.2‖ / p.1 := by rfl
/-- Homothetic time coordinate `τ = ln((t² - ‖x‖²) / (2 R t))`. -/
def homotheticTau (R : ℝ) (p : Sp4) : ℝ := log ((p.1 ^ 2 - ‖p.2‖ ^ 2) / (2 * R * p.1))
@[simp, grind =] theorem homotheticTau_apply (R : ℝ) (p : Sp4) :
    homotheticTau R p = log ((p.1 ^ 2 - ‖p.2‖ ^ 2) / (2 * R * p.1)) := by rfl
/-- Explicit function-level definition of `homotheticTau`. -/
theorem homotheticTau_def (R : ℝ) :
    homotheticTau R = fun p : Sp4 ↦ log ((p.1 ^ 2 - ‖p.2‖ ^ 2) / (2 * R * p.1)) := by rfl
/-- Milne coordinates `(τ_M, ξ, σ) ↦ (τ_M cosh ξ, (τ_M sinh ξ) • σ)` on `ℝ × Space3`. -/
def milneCoords (τM ξ : ℝ) (σ : UnitSphere2) : Sp4 :=
  (τM * cosh ξ, (τM * sinh ξ) • (σ : Space3))
@[simp, grind =] theorem milneCoords_apply (τM ξ : ℝ) (σ : UnitSphere2) :
    milneCoords τM ξ σ = (τM * cosh ξ, (τM * sinh ξ) • (σ : Space3)) := by rfl
/-- Explicit function-level definition of `milneCoords`. -/
theorem milneCoords_def :
    milneCoords = fun τM ξ (σ : UnitSphere2) ↦ (τM * cosh ξ, (τM * sinh ξ) • (σ : Space3)) := by rfl
/-- Inverse homothetic coordinate map `(τ, χ) ↦ (t(τ, χ), x(τ, χ))` on `ℝ × Space3`. -/
def homotheticToMinkowski (R : ℝ) (p : Sp4) : Sp4 :=
  (2 * R * exp p.1 / (1 - ‖p.2‖ ^ 2), (2 * R * exp p.1 / (1 - ‖p.2‖ ^ 2)) • p.2)
@[simp, grind =] theorem homotheticToMinkowski_apply (R : ℝ) (p : Sp4) :
    homotheticToMinkowski R p =
      (2 * R * exp p.1 / (1 - ‖p.2‖ ^ 2), (2 * R * exp p.1 / (1 - ‖p.2‖ ^ 2)) • p.2) := by rfl
/-- Explicit function-level definition of `homotheticToMinkowski`. -/
theorem homotheticToMinkowski_def (R : ℝ) : homotheticToMinkowski R = fun p : Sp4 ↦
    (2 * R * exp p.1 / (1 - ‖p.2‖ ^ 2), (2 * R * exp p.1 / (1 - ‖p.2‖ ^ 2)) • p.2) := by rfl
/-- Homothetic conformal factor `Ω(τ, ρ) = ((1 - ρ²) / (2 R)) e^{-τ}`. -/
def homotheticOmega (R τ ρ : ℝ) : ℝ := ((1 - ρ ^ 2) / (2 * R)) * exp (-τ)
@[simp, grind =] theorem homotheticOmega_apply (R τ ρ : ℝ) :
    homotheticOmega R τ ρ = ((1 - ρ ^ 2) / (2 * R)) * exp (-τ) := by rfl
/-- Explicit function-level definition of `homotheticOmega`. -/
theorem homotheticOmega_def (R : ℝ) :
    homotheticOmega R = fun τ ρ ↦ ((1 - ρ ^ 2) / (2 * R)) * exp (-τ) := by rfl
/-- Homothetic retarded null coordinate `u = 2 R e^τ / (1 + ρ)`. -/
def homotheticRetardedU (R τ ρ : ℝ) : ℝ := 2 * R * exp τ / (1 + ρ)
@[simp, grind =] theorem homotheticRetardedU_apply (R τ ρ : ℝ) :
    homotheticRetardedU R τ ρ = 2 * R * exp τ / (1 + ρ) := by rfl
/-- Explicit function-level definition of `homotheticRetardedU`. -/
theorem homotheticRetardedU_def (R : ℝ) :
    homotheticRetardedU R = fun τ ρ ↦ 2 * R * exp τ / (1 + ρ) := by rfl
/-- Homothetic advanced null coordinate `v = 2 R e^τ / (1 - ρ)`. -/
def homotheticAdvancedV (R τ ρ : ℝ) : ℝ := 2 * R * exp τ / (1 - ρ)
@[simp, grind =] theorem homotheticAdvancedV_apply (R τ ρ : ℝ) :
    homotheticAdvancedV R τ ρ = 2 * R * exp τ / (1 - ρ) := by rfl
/-- Explicit function-level definition of `homotheticAdvancedV`. -/
theorem homotheticAdvancedV_def (R : ℝ) :
    homotheticAdvancedV R = fun τ ρ ↦ 2 * R * exp τ / (1 - ρ) := by rfl
/-- Homothetic outgoing characteristic speed `c_+ = 1 + ρ`. -/
def homotheticSpeedPlus (ρ : ℝ) : ℝ := 1 + ρ
@[simp, grind =] theorem homotheticSpeedPlus_apply (ρ : ℝ) : homotheticSpeedPlus ρ = 1 + ρ := by rfl
/-- Explicit function-level definition of `homotheticSpeedPlus`. -/
theorem homotheticSpeedPlus_def : homotheticSpeedPlus = fun ρ ↦ 1 + ρ := by rfl
/-- Homothetic ingoing characteristic speed `c_- = -(1 - ρ)`. -/
def homotheticSpeedMinus (ρ : ℝ) : ℝ := -(1 - ρ)
@[simp, grind =] theorem homotheticSpeedMinus_apply (ρ : ℝ) :
    homotheticSpeedMinus ρ = -(1 - ρ) := by rfl
/-- Explicit function-level definition of `homotheticSpeedMinus`. -/
theorem homotheticSpeedMinus_def : homotheticSpeedMinus = fun ρ ↦ -(1 - ρ) := by rfl
/-- Continuous bilinear form of the homothetic conformal metric on `ℝ × Space3`. -/
def homotheticConformalBilinCLM : Sp4 → Sp4 →L[ℝ] Sp4 →L[ℝ] ℝ :=
  radialLorentzBilinCLM (fun r ↦ -(1 - r ^ 2)) (fun _ ↦ 1)
@[simp, grind =] theorem homotheticConformalBilinCLM_apply (p u v : Sp4) :
    homotheticConformalBilinCLM p u v = -(1 - ‖p.2‖ ^ 2) * (u.1 * v.1) - ⟪p.2, u.2⟫_ℝ * v.1 -
      u.1 * ⟪p.2, v.2⟫_ℝ + ⟪u.2, v.2⟫_ℝ := by
  simp [homotheticConformalBilinCLM, radialLorentzBilinCLM]; ring
/-- Smooth nondegenerate homothetic conformal (static de Sitter) metric on `ℝ × Space3`. -/
def homotheticConformalMetric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Sp4)) (M := Sp4) :=
  mkModelNondegenerateMetric homotheticConformalBilinCLM
    (contDiff_radialLorentzBilinCLM
      ((contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_snd)).neg) contDiff_const)
    (radialLorentzBilinCLM_isSymm _ _)
    fun _ ↦ radialLorentzBilinCLM_nondegenerate (by linarith)
@[simp, grind =] theorem homotheticConformalMetric_apply (p : Sp4)
    (u v : TangentSpace 𝓘(ℝ, Sp4) p) : homotheticConformalMetric p u v =
      -(1 - ‖p.2‖ ^ 2) * ((u : Sp4).1 * (v : Sp4).1) - ⟪p.2, (u : Sp4).2⟫_ℝ * (v : Sp4).1 -
        (u : Sp4).1 * ⟪p.2, (v : Sp4).2⟫_ℝ + ⟪(u : Sp4).2, (v : Sp4).2⟫_ℝ :=
  homotheticConformalBilinCLM_apply p u v
/-- Homothetic spherical conformal semilinear wave left-hand side. -/
def homotheticWaveLHS (p : ℕ) (R : ℝ) (ψ : SphField) (τ ρ : ℝ) (σ : UnitSphere2) : ℝ :=
  -deriv (deriv (fun s ↦ ψ s ρ σ)) τ - 2 * ρ * deriv (fun r ↦ deriv (fun s ↦ ψ s r σ) τ) ρ +
    (1 - ρ ^ 2) * deriv (deriv (fun r ↦ ψ τ r σ)) ρ - 3 * deriv (fun s ↦ ψ s ρ σ) τ +
    (2 / ρ - 4 * ρ) * deriv (fun r ↦ ψ τ r σ) ρ + (1 / ρ ^ 2) * laplaceBeltrami (𝓡 2) (ψ τ ρ) σ -
    2 * ψ τ ρ σ + homotheticOmega R τ ρ ^ (p - 3) * (ψ τ ρ σ) ^ p
@[simp, grind =] theorem homotheticWaveLHS_apply (p : ℕ) (R : ℝ) (ψ : SphField) (τ ρ : ℝ)
    (σ : UnitSphere2) : homotheticWaveLHS p R ψ τ ρ σ =
      -deriv (deriv (fun s ↦ ψ s ρ σ)) τ - 2 * ρ * deriv (fun r ↦ deriv (fun s ↦ ψ s r σ) τ) ρ +
        (1 - ρ ^ 2) * deriv (deriv (fun r ↦ ψ τ r σ)) ρ - 3 * deriv (fun s ↦ ψ s ρ σ) τ +
        (2 / ρ - 4 * ρ) * deriv (fun r ↦ ψ τ r σ) ρ +
        (1 / ρ ^ 2) * laplaceBeltrami (𝓡 2) (ψ τ ρ) σ - 2 * ψ τ ρ σ +
        homotheticOmega R τ ρ ^ (p - 3) * (ψ τ ρ σ) ^ p := by rfl
/-- Explicit function-level definition of `homotheticWaveLHS`. -/
theorem homotheticWaveLHS_def (p : ℕ) (R : ℝ) (ψ : SphField) : homotheticWaveLHS p R ψ =
    fun τ ρ σ ↦ -deriv (deriv (fun s ↦ ψ s ρ σ)) τ -
      2 * ρ * deriv (fun r ↦ deriv (fun s ↦ ψ s r σ) τ) ρ +
      (1 - ρ ^ 2) * deriv (deriv (fun r ↦ ψ τ r σ)) ρ - 3 * deriv (fun s ↦ ψ s ρ σ) τ +
      (2 / ρ - 4 * ρ) * deriv (fun r ↦ ψ τ r σ) ρ +
      (1 / ρ ^ 2) * laplaceBeltrami (𝓡 2) (ψ τ ρ) σ - 2 * ψ τ ρ σ +
      homotheticOmega R τ ρ ^ (p - 3) * (ψ τ ρ σ) ^ p := by rfl
/-- Homothetic conformal Noether energy density `e(τ, ρ, σ)`. -/
def homotheticEnergyDensity (p : ℕ) (R : ℝ) (ψ : SphField) (τ ρ : ℝ) (σ : UnitSphere2) : ℝ :=
  (ρ ^ 2 / 2) * ((deriv (fun s ↦ ψ s ρ σ) τ) ^ 2 + (1 - ρ ^ 2) * (deriv (fun r ↦ ψ τ r σ) ρ) ^ 2) +
    (1 / 2) * ‖mgradient (𝓡 2) (ψ τ ρ) σ‖ ^ 2 + ρ ^ 2 * (ψ τ ρ σ) ^ 2 -
    (ρ ^ 2 / ((p : ℝ) + 1)) * homotheticOmega R τ ρ ^ (p - 3) * (ψ τ ρ σ) ^ (p + 1)
@[simp, grind =] theorem homotheticEnergyDensity_apply (p : ℕ) (R : ℝ) (ψ : SphField) (τ ρ : ℝ)
    (σ : UnitSphere2) : homotheticEnergyDensity p R ψ τ ρ σ = (ρ ^ 2 / 2) *
      ((deriv (fun s ↦ ψ s ρ σ) τ) ^ 2 + (1 - ρ ^ 2) * (deriv (fun r ↦ ψ τ r σ) ρ) ^ 2) +
      (1 / 2) * ‖mgradient (𝓡 2) (ψ τ ρ) σ‖ ^ 2 + ρ ^ 2 * (ψ τ ρ σ) ^ 2 -
      (ρ ^ 2 / ((p : ℝ) + 1)) * homotheticOmega R τ ρ ^ (p - 3) * (ψ τ ρ σ) ^ (p + 1) := by rfl
/-- Explicit function-level definition of `homotheticEnergyDensity`. -/
theorem homotheticEnergyDensity_def (p : ℕ) (R : ℝ) (ψ : SphField) :
    homotheticEnergyDensity p R ψ = fun τ ρ σ ↦ (ρ ^ 2 / 2) *
      ((deriv (fun s ↦ ψ s ρ σ) τ) ^ 2 + (1 - ρ ^ 2) * (deriv (fun r ↦ ψ τ r σ) ρ) ^ 2) +
      (1 / 2) * ‖mgradient (𝓡 2) (ψ τ ρ) σ‖ ^ 2 + ρ ^ 2 * (ψ τ ρ σ) ^ 2 -
      (ρ ^ 2 / ((p : ℝ) + 1)) * homotheticOmega R τ ρ ^ (p - 3) * (ψ τ ρ σ) ^ (p + 1) := by rfl
/-- Homothetic radial Noether energy flux `j_ρ(τ, ρ, σ)`. -/
def homotheticRadialFlux (ψ : SphField) (τ ρ : ℝ) (σ : UnitSphere2) : ℝ :=
  ρ ^ 3 * (deriv (fun s ↦ ψ s ρ σ) τ) ^ 2 -
    ρ ^ 2 * (1 - ρ ^ 2) * deriv (fun s ↦ ψ s ρ σ) τ * deriv (fun r ↦ ψ τ r σ) ρ
@[simp, grind =] theorem homotheticRadialFlux_apply (ψ : SphField) (τ ρ : ℝ) (σ : UnitSphere2) :
    homotheticRadialFlux ψ τ ρ σ = ρ ^ 3 * (deriv (fun s ↦ ψ s ρ σ) τ) ^ 2 -
      ρ ^ 2 * (1 - ρ ^ 2) * deriv (fun s ↦ ψ s ρ σ) τ * deriv (fun r ↦ ψ τ r σ) ρ := by rfl
/-- Explicit function-level definition of `homotheticRadialFlux`. -/
theorem homotheticRadialFlux_def (ψ : SphField) : homotheticRadialFlux ψ = fun τ ρ σ ↦
    ρ ^ 3 * (deriv (fun s ↦ ψ s ρ σ) τ) ^ 2 -
      ρ ^ 2 * (1 - ρ ^ 2) * deriv (fun s ↦ ψ s ρ σ) τ * deriv (fun r ↦ ψ τ r σ) ρ := by rfl
/-- Homothetic angular energy flux `j_{S²} = -ψ_τ ∇_{S²} ψ`. -/
def homotheticAngularFlux (ψ : SphField) (τ ρ : ℝ) (σ : UnitSphere2) : TangentSpace (𝓡 2) σ :=
  -(deriv (fun s ↦ ψ s ρ σ) τ) • mgradient (𝓡 2) (ψ τ ρ) σ
@[simp, grind =] theorem homotheticAngularFlux_apply (ψ : SphField) (τ ρ : ℝ) (σ : UnitSphere2) :
    homotheticAngularFlux ψ τ ρ σ = -(deriv (fun s ↦ ψ s ρ σ) τ) • mgradient (𝓡 2) (ψ τ ρ) σ := by
  rfl
/-- Explicit function-level definition of `homotheticAngularFlux`. -/
theorem homotheticAngularFlux_def (ψ : SphField) (τ ρ : ℝ) : homotheticAngularFlux ψ τ ρ =
    fun σ ↦ -(deriv (fun s ↦ ψ s ρ σ) τ) • mgradient (𝓡 2) (ψ τ ρ) σ := by rfl
/-- Homothetic energy-balance bulk source density `s(τ, ρ, σ)`. -/
def homotheticEnergySource (p : ℕ) (R : ℝ) (ψ : SphField) (τ ρ : ℝ) (σ : UnitSphere2) : ℝ :=
  (((p : ℝ) - 3) / ((p : ℝ) + 1)) * ρ ^ 2 * homotheticOmega R τ ρ ^ (p - 3) * (ψ τ ρ σ) ^ (p + 1)
@[simp, grind =] theorem homotheticEnergySource_apply (p : ℕ) (R : ℝ) (ψ : SphField) (τ ρ : ℝ)
    (σ : UnitSphere2) : homotheticEnergySource p R ψ τ ρ σ = (((p : ℝ) - 3) / ((p : ℝ) + 1)) *
      ρ ^ 2 * homotheticOmega R τ ρ ^ (p - 3) * (ψ τ ρ σ) ^ (p + 1) := by rfl
/-- Explicit function-level definition of `homotheticEnergySource`. -/
theorem homotheticEnergySource_def (p : ℕ) (R : ℝ) (ψ : SphField) : homotheticEnergySource p R ψ =
    fun τ ρ σ ↦ (((p : ℝ) - 3) / ((p : ℝ) + 1)) * ρ ^ 2 * homotheticOmega R τ ρ ^ (p - 3) *
      (ψ τ ρ σ) ^ (p + 1) := by rfl
/-- Global homothetic conformal energy `E(τ) = ∫_0^1 ∫_{S²} e(τ, ρ, σ) dσ dρ`. -/
def homotheticEnergy (p : ℕ) (R : ℝ) (ψ : SphField) (τ : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..1, ∫ σ : UnitSphere2,
    homotheticEnergyDensity p R ψ τ ρ σ ∂riemannianVolume (𝓡 2) UnitSphere2
@[simp, grind =] theorem homotheticEnergy_apply (p : ℕ) (R : ℝ) (ψ : SphField) (τ : ℝ) :
    homotheticEnergy p R ψ τ = ∫ ρ in (0 : ℝ)..1, ∫ σ : UnitSphere2,
      homotheticEnergyDensity p R ψ τ ρ σ ∂riemannianVolume (𝓡 2) UnitSphere2 := by rfl
/-- Explicit function-level definition of `homotheticEnergy`. -/
theorem homotheticEnergy_def (p : ℕ) (R : ℝ) (ψ : SphField) : homotheticEnergy p R ψ = fun τ ↦
    ∫ ρ in (0 : ℝ)..1, ∫ σ : UnitSphere2,
      homotheticEnergyDensity p R ψ τ ρ σ ∂riemannianVolume (𝓡 2) UnitSphere2 := by rfl

/-- Radiative mode `χ(t, r) = r ϕ(t, r)`. -/
def radiativeMode (ϕ : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ := r * ϕ t r
@[simp, grind =] theorem radiativeMode_apply (ϕ : ℝ → ℝ → ℝ) (t r : ℝ) :
    radiativeMode ϕ t r = r * ϕ t r := by rfl
/-- Explicit function-level definition of `radiativeMode`. -/
theorem radiativeMode_def (ϕ : ℝ → ℝ → ℝ) : radiativeMode ϕ = fun t r ↦ r * ϕ t r := by rfl
/-- Homothetic conformal mode `ψ(t, r) = t ϕ(t, r)`. -/
def homotheticConformalMode (ϕ : ℝ → ℝ → ℝ) (t r : ℝ) : ℝ := t * ϕ t r
@[simp, grind =] theorem homotheticConformalMode_apply (ϕ : ℝ → ℝ → ℝ) (t r : ℝ) :
    homotheticConformalMode ϕ t r = t * ϕ t r := by rfl
/-- Explicit function-level definition of `homotheticConformalMode`. -/
theorem homotheticConformalMode_def (ϕ : ℝ → ℝ → ℝ) :
    homotheticConformalMode ϕ = fun t r ↦ t * ϕ t r := by rfl
/-- Spherical homothetic profile `G_0(ρ) = (2 R)^{-(p-2)} ρ (1 + ρ)^{p-3}`. -/
def sphericalHomotheticProfile (R : ℝ) (p : ℕ) (ρ : ℝ) : ℝ :=
  (2 * R) ^ (-((p : ℝ) - 2)) * ρ * (1 + ρ) ^ ((p : ℝ) - 3)
@[simp, grind =] theorem sphericalHomotheticProfile_apply (R : ℝ) (p : ℕ) (ρ : ℝ) :
    sphericalHomotheticProfile R p ρ =
      (2 * R) ^ (-((p : ℝ) - 2)) * ρ * (1 + ρ) ^ ((p : ℝ) - 3) := by rfl
/-- Explicit function-level definition of `sphericalHomotheticProfile`. -/
theorem sphericalHomotheticProfile_def (R : ℝ) (p : ℕ) : sphericalHomotheticProfile R p =
    fun ρ ↦ (2 * R) ^ (-((p : ℝ) - 2)) * ρ * (1 + ρ) ^ ((p : ℝ) - 3) := by rfl
/-- Rinne's null-infinity decay exponent `q̃_ℓ = max(p - 2, ℓ + 1)`. -/
def rinneScriExponent (p ℓ : ℕ) : ℕ := max (p - 2) (ℓ + 1)
@[simp, grind =] theorem rinneScriExponent_apply (p ℓ : ℕ) :
    rinneScriExponent p ℓ = max (p - 2) (ℓ + 1) := by rfl
/-- Explicit value of `rinneScriExponent`. -/
theorem rinneScriExponent_def (p : ℕ) : rinneScriExponent p = fun ℓ ↦ max (p - 2) (ℓ + 1) := by rfl
/-- Rinne's finite-radius decay exponent `q_ℓ = max(ℓ + p - 1, 2 ℓ + 2)`. -/
def rinneFiniteRadiusExponent (p ℓ : ℕ) : ℕ := max (ℓ + p - 1) (2 * ℓ + 2)
@[simp, grind =] theorem rinneFiniteRadiusExponent_apply (p ℓ : ℕ) :
    rinneFiniteRadiusExponent p ℓ = max (ℓ + p - 1) (2 * ℓ + 2) := by rfl
/-- Explicit function-level definition of `rinneFiniteRadiusExponent`. -/
theorem rinneFiniteRadiusExponent_def (p : ℕ) :
    rinneFiniteRadiusExponent p = fun ℓ ↦ max (ℓ + p - 1) (2 * ℓ + 2) := by rfl
/-- Non-compact boundary-data decay exponent `q_{ℐ^+}^{nc}(ℓ) = ℓ + 1`. -/
def noncompactScriExponent (ℓ : ℕ) : ℕ := ℓ + 1
@[simp, grind =] theorem noncompactScriExponent_apply (ℓ : ℕ) :
    noncompactScriExponent ℓ = ℓ + 1 := by rfl
/-- Explicit function-level definition of `noncompactScriExponent`. -/
theorem noncompactScriExponent_def : noncompactScriExponent = fun ℓ ↦ ℓ + 1 := by rfl
/-- Origin-regular radiative profile `F_ℓ(ρ) = ρ^{ℓ+1} K_ℓ(ρ)`. -/
def originRegularProfile (ℓ : ℕ) (K : ℝ → ℝ) (ρ : ℝ) : ℝ := ρ ^ (ℓ + 1) * K ρ
@[simp, grind =] theorem originRegularProfile_apply (ℓ : ℕ) (K : ℝ → ℝ) (ρ : ℝ) :
    originRegularProfile ℓ K ρ = ρ ^ (ℓ + 1) * K ρ := by rfl
/-- Explicit function-level definition of `originRegularProfile`. -/
theorem originRegularProfile_def (ℓ : ℕ) (K : ℝ → ℝ) :
    originRegularProfile ℓ K = fun ρ ↦ ρ ^ (ℓ + 1) * K ρ := by rfl
/-- Homothetic radiative tail profile `P_ℓ(ρ) = (2 R)^{-q} (1 + ρ)^q F_ℓ(ρ)`. -/
def homotheticRadiativeProfile (R q : ℝ) (F : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (2 * R) ^ (-q) * (1 + ρ) ^ q * F ρ
@[simp, grind =] theorem homotheticRadiativeProfile_apply (R q : ℝ) (F : ℝ → ℝ) (ρ : ℝ) :
    homotheticRadiativeProfile R q F ρ = (2 * R) ^ (-q) * (1 + ρ) ^ q * F ρ := by rfl
/-- Explicit function-level definition of `homotheticRadiativeProfile`. -/
theorem homotheticRadiativeProfile_def (R q : ℝ) (F : ℝ → ℝ) :
    homotheticRadiativeProfile R q F = fun ρ ↦ (2 * R) ^ (-q) * (1 + ρ) ^ q * F ρ := by rfl
/-- Homothetic conformal tail profile `Q_ℓ(ρ) = (2 R)^{-q} (1 + ρ)^q ρ^ℓ K_ℓ(ρ)`. -/
def homotheticConformalProfile (R q : ℝ) (ℓ : ℕ) (K : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  (2 * R) ^ (-q) * (1 + ρ) ^ q * ρ ^ ℓ * K ρ
@[simp, grind =] theorem homotheticConformalProfile_apply (R q : ℝ) (ℓ : ℕ) (K : ℝ → ℝ)
    (ρ : ℝ) : homotheticConformalProfile R q ℓ K ρ = (2 * R) ^ (-q) * (1 + ρ) ^ q * ρ ^ ℓ * K ρ :=
  by rfl
/-- Explicit function-level definition of `homotheticConformalProfile`. -/
theorem homotheticConformalProfile_def (R q : ℝ) (ℓ : ℕ) (K : ℝ → ℝ) :
    homotheticConformalProfile R q ℓ K = fun ρ ↦ (2 * R) ^ (-q) * (1 + ρ) ^ q * ρ ^ ℓ * K ρ := by
  rfl
/-- Local logarithmic decay rate `-∂_τ ln |f(τ)|`. -/
def localLogDecayRate (f : ℝ → ℝ) (τ : ℝ) : ℝ := -deriv (fun s ↦ log |f s|) τ
@[simp, grind =] theorem localLogDecayRate_apply (f : ℝ → ℝ) (τ : ℝ) :
    localLogDecayRate f τ = -deriv (fun s ↦ log |f s|) τ := by rfl
/-- Explicit function-level definition of `localLogDecayRate`. -/
theorem localLogDecayRate_def (f : ℝ → ℝ) :
    localLogDecayRate f = fun τ ↦ -deriv (fun s ↦ log |f s|) τ := by rfl
/-- Axisymmetric monopole-tuning initial velocity family on `[0, 1] × S²`. -/
def monopoleTuningVelocity (A ρ₀ δρ lam : ℝ) (Y20 Y00 : UnitSphere2 → ℝ) (ρ : ℝ)
    (σ : UnitSphere2) : ℝ := A * ρ ^ 4 * exp (-((ρ - ρ₀) / δρ) ^ 2) * (Y20 σ + lam * Y00 σ)
@[simp, grind =] theorem monopoleTuningVelocity_apply (A ρ₀ δρ lam : ℝ) (Y20 Y00 : UnitSphere2 → ℝ)
    (ρ : ℝ) (σ : UnitSphere2) : monopoleTuningVelocity A ρ₀ δρ lam Y20 Y00 ρ σ =
      A * ρ ^ 4 * exp (-((ρ - ρ₀) / δρ) ^ 2) * (Y20 σ + lam * Y00 σ) := by rfl
/-- Explicit function-level definition of `monopoleTuningVelocity`. -/
theorem monopoleTuningVelocity_def (A ρ₀ δρ lam : ℝ) (Y20 Y00 : UnitSphere2 → ℝ) :
    monopoleTuningVelocity A ρ₀ δρ lam Y20 Y00 =
      fun ρ σ ↦ A * ρ ^ 4 * exp (-((ρ - ρ₀) / δρ) ^ 2) * (Y20 σ + lam * Y00 σ) := by rfl
/-- Cartesian radial Euler operator `(𝒟_ρ U)(χ) = (D U)(χ)(χ)` on `Space3`. -/
def radialEulerOp (U : Space3 → ℝ) (χ : Space3) : ℝ := fderiv ℝ U χ χ
@[simp, grind =] theorem radialEulerOp_apply (U : Space3 → ℝ) (χ : Space3) :
    radialEulerOp U χ = fderiv ℝ U χ χ := by rfl
/-- Explicit function-level definition of `radialEulerOp`. -/
theorem radialEulerOp_def (U : Space3 → ℝ) : radialEulerOp U = fun χ ↦ fderiv ℝ U χ χ := by rfl
/-- One-dimensional radial Euler operator `(𝒟_ρ u)(ρ) = ρ u'(ρ)`. -/
def radialEuler1D (u : ℝ → ℝ) (ρ : ℝ) : ℝ := ρ * deriv u ρ
@[simp, grind =] theorem radialEuler1D_apply (u : ℝ → ℝ) (ρ : ℝ) :
    radialEuler1D u ρ = ρ * deriv u ρ := by rfl
/-- Explicit function-level definition of `radialEuler1D`. -/
theorem radialEuler1D_def (u : ℝ → ℝ) : radialEuler1D u = fun ρ ↦ ρ * deriv u ρ := by rfl
/-- Homothetic regular-ball first-order evolution right-hand side for `∂_τ Π`. -/
def homotheticRegularBallRHS (p : ℕ) (R τ : ℝ) (U P W : Space3 → ℝ) (χ : Space3) : ℝ :=
  laplacian U χ - radialEulerOp W χ - 3 * W χ - 2 * radialEulerOp P χ - 3 * P χ - 2 * U χ +
    homotheticOmega R τ ‖χ‖ ^ (p - 3) * (U χ) ^ p
@[simp, grind =] theorem homotheticRegularBallRHS_apply (p : ℕ) (R τ : ℝ) (U P W : Space3 → ℝ)
    (χ : Space3) : homotheticRegularBallRHS p R τ U P W χ = laplacian U χ - radialEulerOp W χ -
      3 * W χ - 2 * radialEulerOp P χ - 3 * P χ - 2 * U χ +
      homotheticOmega R τ ‖χ‖ ^ (p - 3) * (U χ) ^ p := by rfl
/-- Explicit function-level definition of `homotheticRegularBallRHS`. -/
theorem homotheticRegularBallRHS_def (p : ℕ) (R τ : ℝ) (U P W : Space3 → ℝ) :
    homotheticRegularBallRHS p R τ U P W = fun χ ↦ laplacian U χ - radialEulerOp W χ - 3 * W χ -
      2 * radialEulerOp P χ - 3 * P χ - 2 * U χ + homotheticOmega R τ ‖χ‖ ^ (p - 3) * (U χ) ^ p :=
  by rfl
/-- Smooth Laplacian coefficient `D(R, ρ) = (1 + ρ²)² / (4 R²)` for the Poincaré ball. -/
def poincareBallD (R ρ : ℝ) : ℝ := (1 + ρ ^ 2) ^ 2 / (4 * R ^ 2)
@[simp, grind =] theorem poincareBallD_apply (R ρ : ℝ) :
    poincareBallD R ρ = (1 + ρ ^ 2) ^ 2 / (4 * R ^ 2) := by rfl
/-- Explicit function-level definition of `poincareBallD`. -/
theorem poincareBallD_def (R : ℝ) :
    poincareBallD R = fun ρ ↦ (1 + ρ ^ 2) ^ 2 / (4 * R ^ 2) := by rfl
/-- Smooth `Π`-damping coefficient `C_Π(R, ρ) = -(3 + ρ²) / (R (1 + ρ²))`. -/
def poincareBallCPi (R ρ : ℝ) : ℝ := -((3 + ρ ^ 2) / (R * (1 + ρ ^ 2)))
@[simp, grind =] theorem poincareBallCPi_apply (R ρ : ℝ) :
    poincareBallCPi R ρ = -((3 + ρ ^ 2) / (R * (1 + ρ ^ 2))) := by rfl
/-- Explicit function-level definition of `poincareBallCPi`. -/
theorem poincareBallCPi_def (R : ℝ) :
    poincareBallCPi R = fun ρ ↦ -((3 + ρ ^ 2) / (R * (1 + ρ ^ 2))) := by rfl
/-- Smooth `W`-coefficient `C_W(R, ρ) = (ρ⁴ - 5) / (2 R² (1 + ρ²))`. -/
def poincareBallCW (R ρ : ℝ) : ℝ := (ρ ^ 4 - 5) / (2 * R ^ 2 * (1 + ρ ^ 2))
@[simp, grind =] theorem poincareBallCW_apply (R ρ : ℝ) :
    poincareBallCW R ρ = (ρ ^ 4 - 5) / (2 * R ^ 2 * (1 + ρ ^ 2)) := by rfl
/-- Explicit function-level definition of `poincareBallCW`. -/
theorem poincareBallCW_def (R : ℝ) :
    poincareBallCW R = fun ρ ↦ (ρ ^ 4 - 5) / (2 * R ^ 2 * (1 + ρ ^ 2)) := by rfl
/-- Smooth `U`-potential coefficient `C_U(R, ρ) = -(1 - ρ²)(3 + ρ²) / (2 R² (1 + ρ²))`. -/
def poincareBallCU (R ρ : ℝ) : ℝ := -((1 - ρ ^ 2) * (3 + ρ ^ 2) / (2 * R ^ 2 * (1 + ρ ^ 2)))
@[simp, grind =] theorem poincareBallCU_apply (R ρ : ℝ) :
    poincareBallCU R ρ = -((1 - ρ ^ 2) * (3 + ρ ^ 2) / (2 * R ^ 2 * (1 + ρ ^ 2))) := by rfl
/-- Explicit function-level definition of `poincareBallCU`. -/
theorem poincareBallCU_def (R : ℝ) :
    poincareBallCU R = fun ρ ↦ -((1 - ρ ^ 2) * (3 + ρ ^ 2) / (2 * R ^ 2 * (1 + ρ ^ 2))) := by rfl
/-- Displayed stationary regular-ball evolution right-hand side without `-(2/R) 𝒟_ρ Π`. -/
def stationaryDisplayedBallRHS (p : ℕ) (R : ℝ) (U P W : Space3 → ℝ) (χ : Space3) : ℝ :=
  poincareBallD R ‖χ‖ * laplacian U χ - (1 / R ^ 2) * radialEulerOp W χ +
    poincareBallCPi R ‖χ‖ * P χ + poincareBallCW R ‖χ‖ * W χ + poincareBallCU R ‖χ‖ * U χ +
    poincareBallD R ‖χ‖ * poincareOmega R ‖χ‖ ^ (p - 3) * (U χ) ^ p
@[simp, grind =] theorem stationaryDisplayedBallRHS_apply (p : ℕ) (R : ℝ) (U P W : Space3 → ℝ)
    (χ : Space3) : stationaryDisplayedBallRHS p R U P W χ =
      poincareBallD R ‖χ‖ * laplacian U χ - (1 / R ^ 2) * radialEulerOp W χ +
        poincareBallCPi R ‖χ‖ * P χ + poincareBallCW R ‖χ‖ * W χ + poincareBallCU R ‖χ‖ * U χ +
        poincareBallD R ‖χ‖ * poincareOmega R ‖χ‖ ^ (p - 3) * (U χ) ^ p := by rfl
/-- Explicit function-level definition of `stationaryDisplayedBallRHS`. -/
theorem stationaryDisplayedBallRHS_def (p : ℕ) (R : ℝ) (U P W : Space3 → ℝ) :
    stationaryDisplayedBallRHS p R U P W = fun χ ↦ poincareBallD R ‖χ‖ * laplacian U χ -
      (1 / R ^ 2) * radialEulerOp W χ + poincareBallCPi R ‖χ‖ * P χ + poincareBallCW R ‖χ‖ * W χ +
      poincareBallCU R ‖χ‖ * U χ +
      poincareBallD R ‖χ‖ * poincareOmega R ‖χ‖ ^ (p - 3) * (U χ) ^ p :=
  by rfl
/-- Repaired stationary regular-ball evolution right-hand side including `-(2/R) 𝒟_ρ Π`. -/
def stationaryRepairedBallRHS (p : ℕ) (R : ℝ) (U P W : Space3 → ℝ) (χ : Space3) : ℝ :=
  poincareBallD R ‖χ‖ * laplacian U χ - (1 / R ^ 2) * radialEulerOp W χ -
    (2 / R) * radialEulerOp P χ + poincareBallCPi R ‖χ‖ * P χ + poincareBallCW R ‖χ‖ * W χ +
    poincareBallCU R ‖χ‖ * U χ + poincareBallD R ‖χ‖ * poincareOmega R ‖χ‖ ^ (p - 3) * (U χ) ^ p
@[simp, grind =] theorem stationaryRepairedBallRHS_apply (p : ℕ) (R : ℝ) (U P W : Space3 → ℝ)
    (χ : Space3) : stationaryRepairedBallRHS p R U P W χ =
      poincareBallD R ‖χ‖ * laplacian U χ - (1 / R ^ 2) * radialEulerOp W χ -
        (2 / R) * radialEulerOp P χ + poincareBallCPi R ‖χ‖ * P χ + poincareBallCW R ‖χ‖ * W χ +
        poincareBallCU R ‖χ‖ * U χ +
        poincareBallD R ‖χ‖ * poincareOmega R ‖χ‖ ^ (p - 3) * (U χ) ^ p := by rfl
/-- Explicit function-level definition of `stationaryRepairedBallRHS`. -/
theorem stationaryRepairedBallRHS_def (p : ℕ) (R : ℝ) (U P W : Space3 → ℝ) :
    stationaryRepairedBallRHS p R U P W = fun χ ↦ poincareBallD R ‖χ‖ * laplacian U χ -
      (1 / R ^ 2) * radialEulerOp W χ - (2 / R) * radialEulerOp P χ + poincareBallCPi R ‖χ‖ * P χ +
      poincareBallCW R ‖χ‖ * W χ + poincareBallCU R ‖χ‖ * U χ +
      poincareBallD R ‖χ‖ * poincareOmega R ‖χ‖ ^ (p - 3) * (U χ) ^ p := by rfl

end Papers.arxiv_2608_08863
