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

public import PaperLib.Geometry.Lorentzian.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2608_08863.Defs
import PaperLib.Geometry.Riemannian.SphereLaplacian
import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Stationary Hyperboloidal Coordinates and Energy Balance

Formalization of Section III ("Stationary hyperboloidal coordinates") of `arXiv:2608.08863v1` under
standard Lean axioms:
- General stationary scri-fixing compactification (`dr/dρ = L/Ω²`, metric determinant `-L²`,
  inverse metric block, radial null characteristic speeds, and outflow boundary limits).
- Spherical conformal wave operator in divergence form and the conformal Ricci potential
  `Ω⁻³ □_η Ω`.
- Sphere energy identity on `UnitSphere2`, local conformal energy conservation law, boundary
  fluxes at the origin and `ℐ⁺`, global differential energy decay, and integrated energy balance.
- Poincaré-ball time-translated hyperboloids: hyperboloid equation, explicit `r, L, G, h, H`,
  smooth Lorentzian conformal metric across `ℐ⁺`, Ricci potential, rescaled wave operator, null
  coordinates, and radial characteristic speeds.
-/

public section
noncomputable section
namespace Papers.arxiv_2608_08863
open Bundle InnerProductSpace Laplacian Manifold MeasureTheory Metric Real Set TauCeti
open TauCeti.Manifold
open scoped ContDiff Gradient InnerProductSpace Manifold Topology

local instance instFactFinrankSpace3Stationary : Fact (Module.finrank ℝ Space3 = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2
local notation "SphField" => ℝ → ℝ → UnitSphere2 → ℝ
local notation "Sp4" => ℝ × Space3

/-! ### 1. General Stationary Scri-Fixing (Sec. III.A) -/

section StationaryScriFixing

/-- Derivative of the areal radius `r(ρ) = ρ / Ω(ρ)` with respect to `ρ`:
`dr/dρ = L(ρ) / Ω(ρ)²` (`eq:compactification_choice`). -/
theorem hasDerivAt_stationaryRadius {Ω : ℝ → ℝ} {Ω' ρ : ℝ}
    (hΩ : HasDerivAt Ω Ω' ρ) (hΩ₀ : Ω ρ ≠ 0) :
    HasDerivAt (stationaryRadius Ω) (stationaryL Ω ρ / (Ω ρ) ^ 2) ρ := by
  have hL : stationaryL Ω ρ = Ω ρ - ρ * Ω' := by rw [stationaryL_apply, hΩ.deriv]
  rw [hL, stationaryRadius_def]
  simpa using (hasDerivAt_id ρ).fun_div hΩ hΩ₀

/-- Value of `deriv (stationaryRadius Ω) ρ` when `Ω` is differentiable and nonzero at `ρ`. -/
theorem deriv_stationaryRadius {Ω : ℝ → ℝ} {ρ : ℝ}
    (hΩ : DifferentiableAt ℝ Ω ρ) (hΩ₀ : Ω ρ ≠ 0) :
    deriv (stationaryRadius Ω) ρ = stationaryL Ω ρ / (Ω ρ) ^ 2 :=
  (hasDerivAt_stationaryRadius hΩ.hasDerivAt hΩ₀).deriv

/-- Inverse-derivative relation `r'(ρ) · G(ρ) = 1` (`eq:compactification_choice`). -/
theorem deriv_stationaryRadius_mul_stationaryG {Ω : ℝ → ℝ} {ρ : ℝ}
    (hΩ : DifferentiableAt ℝ Ω ρ) (hΩ₀ : Ω ρ ≠ 0) (hL : stationaryL Ω ρ ≠ 0) :
    deriv (stationaryRadius Ω) ρ * stationaryG Ω ρ = 1 := by
  rw [deriv_stationaryRadius hΩ hΩ₀, stationaryG_apply]
  field_simp [hΩ₀, hL]

/-- Determinant of the `(τ, ρ)`-metric block is `-L(ρ)²` when `G(ρ) ≠ 0`. -/
theorem stationaryMetricBlock_det (G H L : ℝ → ℝ) {ρ : ℝ} (hG : G ρ ≠ 0) :
    (stationaryMetricBlock G H L ρ).det = -(L ρ) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [stationaryMetricBlock_apply_zero_zero, stationaryMetricBlock_apply_zero_one,
    stationaryMetricBlock_apply_one_zero, stationaryMetricBlock_apply_one_one]
  field_simp [hG]
  ring

/-- Right inverse identity for the `(τ, ρ)`-metric block (`eq:inverse_spherical`). -/
theorem stationaryMetricBlock_mul_inv (G H L : ℝ → ℝ) {ρ : ℝ} (hG : G ρ ≠ 0) (hL : L ρ ≠ 0) :
    stationaryMetricBlock G H L ρ * stationaryInvMetricBlock G H L ρ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hG, hL] <;> ring

/-- Left inverse identity for the `(τ, ρ)`-metric block (`eq:inverse_spherical`). -/
theorem stationaryInvMetricBlock_mul (G H L : ℝ → ℝ) {ρ : ℝ} (hG : G ρ ≠ 0) (hL : L ρ ≠ 0) :
    stationaryInvMetricBlock G H L ρ * stationaryMetricBlock G H L ρ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hG, hL] <;> ring

/-- The outgoing radial speed `c_+ = G / (1 - H)` is a root of the radial null quadratic
(`eq:stationary_radial_speeds`). -/
theorem stationarySpeedPlus_null (G H L : ℝ → ℝ) {ρ : ℝ} (hH : H ρ ≠ 1) :
    stationaryMetricBlock G H L ρ 0 0 +
      2 * stationaryMetricBlock G H L ρ 0 1 * stationarySpeedPlus G H ρ +
      stationaryMetricBlock G H L ρ 1 1 * (stationarySpeedPlus G H ρ) ^ 2 = 0 := by
  have h1H : 1 - H ρ ≠ 0 := sub_ne_zero.mpr hH.symm
  by_cases hG : G ρ = 0
  · simp [hG]
  · simp only [stationaryMetricBlock_apply_zero_zero, stationaryMetricBlock_apply_zero_one,
      stationaryMetricBlock_apply_one_one, stationarySpeedPlus_apply]
    field_simp [hG, h1H]; ring

/-- The ingoing radial speed `c_- = -G / (1 + H)` is a root of the radial null quadratic
(`eq:stationary_radial_speeds`). -/
theorem stationarySpeedMinus_null (G H L : ℝ → ℝ) {ρ : ℝ} (hH : H ρ ≠ -1) :
    stationaryMetricBlock G H L ρ 0 0 +
      2 * stationaryMetricBlock G H L ρ 0 1 * stationarySpeedMinus G H ρ +
      stationaryMetricBlock G H L ρ 1 1 * (stationarySpeedMinus G H ρ) ^ 2 = 0 := by
  have h1H : 1 + H ρ ≠ 0 := fun h ↦ hH (by linarith)
  by_cases hG : G ρ = 0
  · simp [hG]
  · simp only [stationaryMetricBlock_apply_zero_zero, stationaryMetricBlock_apply_zero_one,
      stationaryMetricBlock_apply_one_one, stationarySpeedMinus_apply]
    field_simp [hG, h1H]; ring

/-- Complete characterization of radial null speeds when `G, L ≠ 0` and `H ≠ ±1`. -/
theorem stationarySpeed_null_iff (G H L : ℝ → ℝ) {ρ c : ℝ}
    (hG : G ρ ≠ 0) (hL : L ρ ≠ 0) (hH1 : H ρ ≠ 1) (hHm1 : H ρ ≠ -1) :
    stationaryMetricBlock G H L ρ 0 0 +
        2 * stationaryMetricBlock G H L ρ 0 1 * c +
        stationaryMetricBlock G H L ρ 1 1 * c ^ 2 = 0 ↔
      c = stationarySpeedPlus G H ρ ∨ c = stationarySpeedMinus G H ρ := by
  have h1H : 1 - H ρ ≠ 0 := sub_ne_zero.mpr hH1.symm
  have h1pH : 1 + H ρ ≠ 0 := fun h ↦ hHm1 (by linarith)
  have hfac : stationaryMetricBlock G H L ρ 0 0 +
      2 * stationaryMetricBlock G H L ρ 0 1 * c +
      stationaryMetricBlock G H L ρ 1 1 * c ^ 2 =
      (L ρ / G ρ) * ((1 - H ρ) * c - G ρ) * ((1 + H ρ) * c + G ρ) := by
    simp only [stationaryMetricBlock_apply_zero_zero, stationaryMetricBlock_apply_zero_one,
      stationaryMetricBlock_apply_one_one]; field_simp [hG]; ring
  rw [hfac, mul_assoc, mul_eq_zero, or_iff_not_imp_left, mul_eq_zero]
  refine ⟨fun h ↦ (h (div_ne_zero hL hG)).imp (fun hp ↦ ?_) (fun hm ↦ ?_), fun hc _ ↦ ?_⟩
  · rw [stationarySpeedPlus_apply]; exact eq_div_of_mul_eq h1H (by linarith)
  · rw [stationarySpeedMinus_apply]; exact eq_div_of_mul_eq h1pH (by linarith)
  · rcases hc with rfl | rfl
    · left; rw [stationarySpeedPlus_apply]; field_simp [h1H]; ring
    · right; rw [stationarySpeedMinus_apply]; field_simp [h1pH]; ring

/-- Outflow boundary condition: as `G → 0` and `H → 1`, the ingoing speed `c_- → 0`. -/
theorem stationarySpeedMinus_tendsto_zero {G H : ℝ → ℝ} {l : Filter ℝ}
    (hG : Filter.Tendsto G l (𝓝 0)) (hH : Filter.Tendsto H l (𝓝 1)) :
    Filter.Tendsto (stationarySpeedMinus G H) l (𝓝 0) := by
  have hdiv : Filter.Tendsto (fun ρ ↦ -G ρ / (1 + H ρ)) l (𝓝 (0 / (1 + 1))) :=
    (by simpa using hG.neg : Filter.Tendsto (fun ρ ↦ -G ρ) l (𝓝 0)).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hH) (by norm_num)
  simpa [stationarySpeedMinus_def] using hdiv

/-- Outflow boundary condition: as `H → 1` and `(1 - H²)/G → K > 0`, `c_+ → 2 / K`. -/
theorem stationarySpeedPlus_tendsto_of_asymptotic {G H : ℝ → ℝ} {l : Filter ℝ} {K : ℝ}
    (hH : Filter.Tendsto H l (𝓝 1))
    (hK_lim : Filter.Tendsto (fun ρ ↦ (1 - (H ρ) ^ 2) / G ρ) l (𝓝 K))
    (hK : 0 < K) :
    Filter.Tendsto (stationarySpeedPlus G H) l (𝓝 (2 / K)) := by
  have hdiv : Filter.Tendsto (fun ρ ↦ (1 + H ρ) / ((1 - (H ρ) ^ 2) / G ρ)) l (𝓝 (2 / K)) := by
    have hd := ((tendsto_const_nhds (x := (1 : ℝ))).add hH).div hK_lim hK.ne'
    rw [one_add_one_eq_two] at hd; exact hd
  refine hdiv.congr' ?_
  filter_upwards [hK_lim.eventually_ne hK.ne'] with ρ hρ
  have hnum0 : 1 - (H ρ) ^ 2 ≠ 0 := fun h ↦ hρ (by rw [h, zero_div])
  have hG0 : G ρ ≠ 0 := fun h ↦ hρ (by rw [h, div_zero])
  have h1H : 1 - H ρ ≠ 0 := fun h ↦ hnum0 (by nlinarith)
  rw [stationarySpeedPlus_apply]; field_simp [hG0, h1H]; ring

end StationaryScriFixing

/-! ### 2. Conformal Wave Equation in Stationary Coordinates (Sec. III.B) -/

section StationaryWaveOp

private theorem differentiableAt_deriv_of_contDiffAt {Ω : ℝ → ℝ} {ρ : ℝ}
    (hΩ : ContDiffAt ℝ 2 Ω ρ) : DifferentiableAt ℝ (deriv Ω) ρ := by
  have hdf := (hΩ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [show deriv Ω = fun y ↦ fderiv ℝ Ω y 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
  exact hdf.clm_apply (differentiableAt_const (1 : ℝ))

private theorem contDiffOn_deriv_of_isOpen {Ω : ℝ → ℝ} {V : Set ℝ} {m : ℕ∞}
    (hV : IsOpen V) (hΩ : ContDiffOn ℝ (m + 1) Ω V) : ContDiffOn ℝ m (deriv Ω) V := by
  rw [show deriv Ω = fun y ↦ fderiv ℝ Ω y 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
  exact (hΩ.fderiv_of_isOpen hV le_rfl).clm_apply contDiffOn_const

private theorem differentiableAt_stationaryL {Ω : ℝ → ℝ} {ρ : ℝ}
    (hΩ : ContDiffAt ℝ 2 Ω ρ) : DifferentiableAt ℝ (stationaryL Ω) ρ := by
  simpa [stationaryL_def] using (hΩ.differentiableAt (by norm_num)).fun_sub
    (differentiableAt_id.fun_mul (differentiableAt_deriv_of_contDiffAt hΩ))

private theorem differentiableAt_stationaryG {Ω : ℝ → ℝ} {ρ : ℝ}
    (hΩ : ContDiffAt ℝ 2 Ω ρ) (hL : stationaryL Ω ρ ≠ 0) :
    DifferentiableAt ℝ (stationaryG Ω) ρ := by
  simpa [stationaryG_def] using
    ((hΩ.differentiableAt (by norm_num)).fun_pow 2).fun_div (differentiableAt_stationaryL hΩ) hL

private theorem hasDerivAt_fderiv_slice_fst {g : ℝ × ℝ → ℝ} {τ ρ : ℝ}
    (hg : DifferentiableAt ℝ g (τ, ρ)) :
    HasDerivAt (fun s ↦ g (s, ρ)) (fderiv ℝ g (τ, ρ) (1, 0)) τ :=
  hg.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ ρ))

private theorem hasDerivAt_fderiv_slice_snd {g : ℝ × ℝ → ℝ} {τ ρ : ℝ}
    (hg : DifferentiableAt ℝ g (τ, ρ)) :
    HasDerivAt (fun r ↦ g (τ, r)) (fderiv ℝ g (τ, ρ) (0, 1)) ρ :=
  hg.hasFDerivAt.comp_hasDerivAt ρ ((hasDerivAt_const ρ τ).prodMk (hasDerivAt_id ρ))

private theorem differentiableAt_fderiv_apply {u : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hu : ContDiffAt ℝ 2 u z) (v : ℝ × ℝ) :
    DifferentiableAt ℝ (fun w ↦ fderiv ℝ u w v) z :=
  ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
    one_ne_zero

private theorem hasDerivAt_deriv_slice_fst_fst {u : ℝ × ℝ → ℝ} {τ ρ : ℝ}
    (hu : ContDiffAt ℝ 2 u (τ, ρ)) :
    HasDerivAt (fun s ↦ deriv (fun t ↦ u (t, ρ)) s)
      (fderiv ℝ (fun z ↦ fderiv ℝ u z (1, 0)) (τ, ρ) (1, 0)) τ :=
  (hasDerivAt_fderiv_slice_fst (differentiableAt_fderiv_apply hu _)).congr_of_eventuallyEq <|
    ((continuous_id.prodMk continuous_const).continuousAt.eventually
      ((hu.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))).mono
      fun _ hs ↦ (hasDerivAt_fderiv_slice_fst hs).deriv

private theorem hasDerivAt_deriv_slice_fst_snd {u : ℝ × ℝ → ℝ} {τ ρ : ℝ}
    (hu : ContDiffAt ℝ 2 u (τ, ρ)) :
    HasDerivAt (fun r ↦ deriv (fun s ↦ u (s, r)) τ)
      (fderiv ℝ (fun z ↦ fderiv ℝ u z (1, 0)) (τ, ρ) (0, 1)) ρ :=
  (hasDerivAt_fderiv_slice_snd (differentiableAt_fderiv_apply hu _)).congr_of_eventuallyEq <|
    ((continuous_const.prodMk continuous_id).continuousAt.eventually
      ((hu.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))).mono
      fun _ hr ↦ (hasDerivAt_fderiv_slice_fst hr).deriv

private theorem hasDerivAt_deriv_slice_snd_fst {u : ℝ × ℝ → ℝ} {τ ρ : ℝ}
    (hu : ContDiffAt ℝ 2 u (τ, ρ)) :
    HasDerivAt (fun s ↦ deriv (fun r ↦ u (s, r)) ρ)
      (fderiv ℝ (fun z ↦ fderiv ℝ u z (0, 1)) (τ, ρ) (1, 0)) τ :=
  (hasDerivAt_fderiv_slice_fst (differentiableAt_fderiv_apply hu _)).congr_of_eventuallyEq <|
    ((continuous_id.prodMk continuous_const).continuousAt.eventually
      ((hu.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))).mono
      fun _ hs ↦ (hasDerivAt_fderiv_slice_snd hs).deriv

private theorem hasDerivAt_deriv_slice_snd_snd {u : ℝ × ℝ → ℝ} {τ ρ : ℝ}
    (hu : ContDiffAt ℝ 2 u (τ, ρ)) :
    HasDerivAt (fun r ↦ deriv (fun y ↦ u (τ, y)) r)
      (fderiv ℝ (fun z ↦ fderiv ℝ u z (0, 1)) (τ, ρ) (0, 1)) ρ :=
  (hasDerivAt_fderiv_slice_snd (differentiableAt_fderiv_apply hu _)).congr_of_eventuallyEq <|
    ((continuous_const.prodMk continuous_id).continuousAt.eventually
      ((hu.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))).mono
      fun _ hr ↦ (hasDerivAt_fderiv_slice_snd hr).deriv

private theorem mixed_deriv_comm {u : ℝ × ℝ → ℝ} {τ ρ : ℝ} (hu : ContDiffAt ℝ 2 u (τ, ρ)) :
    deriv (fun r ↦ deriv (fun s ↦ u (s, r)) τ) ρ =
      deriv (fun s ↦ deriv (fun r ↦ u (s, r)) ρ) τ := by
  rw [(hasDerivAt_deriv_slice_fst_snd hu).deriv, (hasDerivAt_deriv_slice_snd_fst hu).deriv]
  exact TauCeti.fderiv_fderiv_apply_comm hu (by simp) (1, 0) (0, 1)

/-- Divergence form of the spherical stationary conformal wave operator (`eq:box_spherical`). -/
theorem stationaryBoxSpherical_divergence_form {Ω H : ℝ → ℝ} {ψ : SphField}
    {τ ρ : ℝ} {σ : UnitSphere2}
    (hρ : ρ ≠ 0) (hL : stationaryL Ω ρ ≠ 0) (hG0 : stationaryG Ω ρ ≠ 0)
    (hH : DifferentiableAt ℝ H ρ) (hG : DifferentiableAt ℝ (stationaryG Ω) ρ)
    (hψ : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ ψ q.1 q.2 σ) (τ, ρ)) :
    stationaryL Ω ρ * ρ ^ 2 * stationaryBoxSpherical Ω H ψ τ ρ σ =
      deriv (fun s ↦ -ρ ^ 2 * (((1 - (H ρ) ^ 2) / stationaryG Ω ρ) *
        deriv (fun u ↦ ψ u ρ σ) s + H ρ * deriv (fun r ↦ ψ s r σ) ρ)) τ +
      deriv (fun r ↦ r ^ 2 * (stationaryG Ω r * deriv (fun y ↦ ψ τ y σ) r -
        H r * deriv (fun s ↦ ψ s r σ) τ)) ρ +
      stationaryL Ω ρ * laplaceBeltrami (𝓡 2) (ψ τ ρ) σ := by
  have hd_ττ' := (hasDerivAt_deriv_slice_fst_fst hψ).differentiableAt.hasDerivAt
  have hd_τρ' := (hasDerivAt_deriv_slice_fst_snd hψ).differentiableAt.hasDerivAt
  have hd_ρτ' := (hasDerivAt_deriv_slice_snd_fst hψ).differentiableAt.hasDerivAt
  have hd_ρρ' := (hasDerivAt_deriv_slice_snd_snd hψ).differentiableAt.hasDerivAt
  dsimp only at hd_ττ' hd_τρ' hd_ρτ' hd_ρρ'
  have h1 : HasDerivAt (fun s ↦ -ρ ^ 2 * (((1 - (H ρ) ^ 2) / stationaryG Ω ρ) *
      deriv (fun u ↦ ψ u ρ σ) s + H ρ * deriv (fun r ↦ ψ s r σ) ρ))
      (-ρ ^ 2 * (((1 - (H ρ) ^ 2) / stationaryG Ω ρ) *
        deriv (deriv (fun u ↦ ψ u ρ σ)) τ +
        H ρ * deriv (fun s ↦ deriv (fun r ↦ ψ s r σ) ρ) τ)) τ :=
    ((hd_ττ'.const_mul ((1 - (H ρ) ^ 2) / stationaryG Ω ρ)).fun_add
      (hd_ρτ'.const_mul (H ρ))).const_mul (-ρ ^ 2)
  have hGprod := ((differentiableAt_fun_id.fun_pow 2).fun_mul hG).hasDerivAt.fun_mul hd_ρρ'
  have hHprod := ((differentiableAt_fun_id.fun_pow 2).fun_mul hH).hasDerivAt.fun_mul hd_τρ'
  have h2 : HasDerivAt (fun r ↦ r ^ 2 * (stationaryG Ω r * deriv (fun y ↦ ψ τ y σ) r -
      H r * deriv (fun s ↦ ψ s r σ) τ))
      ((deriv (fun r ↦ r ^ 2 * stationaryG Ω r) ρ * deriv (fun y ↦ ψ τ y σ) ρ +
        (ρ ^ 2 * stationaryG Ω ρ) * deriv (deriv (fun y ↦ ψ τ y σ)) ρ) -
        (deriv (fun r ↦ r ^ 2 * H r) ρ * deriv (fun s ↦ ψ s ρ σ) τ +
          (ρ ^ 2 * H ρ) * deriv (fun r ↦ deriv (fun s ↦ ψ s r σ) τ) ρ)) ρ :=
    (hGprod.fun_sub hHprod).congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by ring)
  rw [h1.deriv, h2.deriv, stationaryBoxSpherical_apply, ← mixed_deriv_comm hψ]
  field_simp [hρ, hL, hG0]; ring

/-- Local chain-rule identity for the conformal Ricci potential `Ω⁻³ □_η Ω` (`eq:ricci-term`). -/
theorem stationaryRicciTerm_eq_radial_of_eventuallyEq {Ω Ωr : ℝ → ℝ} {ρ : ℝ}
    (hcomp : ∀ᶠ y in 𝓝 ρ, Ωr (stationaryRadius Ω y) = Ω y)
    (hΩ : ContDiffAt ℝ 2 Ω ρ) (hΩr : ContDiffAt ℝ 2 Ωr (stationaryRadius Ω ρ))
    (hΩ₀ : Ω ρ ≠ 0) (hL : stationaryL Ω ρ ≠ 0) (hρ : ρ ≠ 0) :
    (Ω ρ)⁻¹ ^ 3 *
      ((1 / (stationaryRadius Ω ρ) ^ 2) *
        deriv (fun s ↦ s ^ 2 * deriv Ωr s) (stationaryRadius Ω ρ)) =
      stationaryRicciTerm Ω ρ := by
  have hΩ_near := hΩ.continuousAt.eventually_ne hΩ₀
  have hΩ_diff := (hΩ.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hL_near := (differentiableAt_stationaryL hΩ).continuousAt.eventually_ne hL
  have hr_cont : ContinuousAt (stationaryRadius Ω) ρ := by
    rw [stationaryRadius_def]; exact continuousAt_id.div hΩ.continuousAt hΩ₀
  have hΩr_diff := hr_cont.eventually
    ((hΩr.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num))
  have hev_eq : (fun y ↦ (stationaryRadius Ω y) ^ 2 * deriv Ωr (stationaryRadius Ω y)) =ᶠ[𝓝 ρ]
      fun y ↦ (y ^ 2 / stationaryL Ω y) * deriv Ω y := by
    filter_upwards [hcomp.eventually_nhds, hΩ_near, hΩ_diff, hL_near, hΩr_diff] with
      y hycomp hy0 hyd hyL hyr
    have hdΩ : deriv Ω y = deriv Ωr (stationaryRadius Ω y) * (stationaryL Ω y / (Ω y) ^ 2) :=
      ((hyr.hasDerivAt.comp y
        (hasDerivAt_stationaryRadius hyd.hasDerivAt hy0)).congr_of_eventuallyEq
        (hycomp.mono fun _ h ↦ h.symm)).deriv
    rw [hdΩ, stationaryRadius_apply]; field_simp [hy0, hyL]
  have hG_at :=
    (((differentiableAt_fun_id.fun_pow 2).fun_mul (differentiableAt_deriv_of_contDiffAt hΩr)
      ).hasDerivAt.comp ρ (hasDerivAt_stationaryRadius
        (hΩ.differentiableAt (by norm_num)).hasDerivAt hΩ₀)).congr_of_eventuallyEq hev_eq.symm
  rw [stationaryRicciTerm_apply, hG_at.deriv, stationaryRadius_apply]; field_simp [hΩ₀, hL, hρ]

/-- Chain-rule identity for the conformal Ricci potential `Ω⁻³ □_η Ω` (`eq:ricci-term`). -/
theorem stationaryRicciTerm_eq_radial {Ω Ωr : ℝ → ℝ} {ρ : ℝ}
    (hcomp : Ωr ∘ stationaryRadius Ω = Ω)
    (hΩ : ContDiffAt ℝ 2 Ω ρ) (hΩr : ContDiffAt ℝ 2 Ωr (stationaryRadius Ω ρ))
    (hΩ₀ : Ω ρ ≠ 0) (hL : stationaryL Ω ρ ≠ 0) (hρ : ρ ≠ 0) :
    (Ω ρ)⁻¹ ^ 3 *
      ((1 / (stationaryRadius Ω ρ) ^ 2) *
        deriv (fun s ↦ s ^ 2 * deriv Ωr s) (stationaryRadius Ω ρ)) =
      stationaryRicciTerm Ω ρ :=
  stationaryRicciTerm_eq_radial_of_eventuallyEq (Filter.Eventually.of_forall (congrFun hcomp))
    hΩ hΩr hΩ₀ hL hρ

end StationaryWaveOp

/-! ### 3. Stationary Conformal Energy Balance (Sec. III.C) -/

section StationaryEnergyBalance

private theorem hasDerivAt_half_norm_sq_mgradient {f : ℝ → UnitSphere2 → ℝ} {τ : ℝ}
    {σ : UnitSphere2} (hf : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) 2 (Function.uncurry f) (τ, σ)) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖mgradient (𝓡 2) (f s) σ‖ ^ 2)
      (inner ℝ (mgradient (𝓡 2) (f τ) σ)
        (mgradient (𝓡 2) (fun y ↦ deriv (fun s ↦ f s y) τ) σ)) τ := by
  let _ : FiniteDimensional ℝ (TangentSpace (𝓡 2) σ) :=
    VectorBundle.finiteDimensional ℝ (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) σ
  let _ := FiniteDimensional.completeSpace ℝ (TangentSpace (𝓡 2) σ)
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) σ)
  have hnorm_eq : ∀ s : ℝ, (1 / 2 : ℝ) * ‖mgradient (𝓡 2) (f s) σ‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i, (mvfderiv (𝓡 2) (f s) σ (b i)) ^ 2 := fun s ↦ by
    congr 1; rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_mgradient, inner_mgradient_right, sq]
  have hd_i (i) : HasDerivAt (fun s ↦ (mvfderiv (𝓡 2) (f s) σ (b i)) ^ 2)
      (((2 : ℕ) : ℝ) * mvfderiv (𝓡 2) (f τ) σ (b i) ^ (2 - 1) *
        mvfderiv (𝓡 2) (fun y ↦ deriv (fun s ↦ f s y) τ) σ (b i)) τ :=
    (TauCeti.Manifold.hasDerivAt_mvfderiv_apply (hf.of_le (by simp)) (b i)).fun_pow 2
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hd_i i).const_mul (1 / 2 : ℝ)
  have hrhs : (1 / 2 : ℝ) * ∑ i, ((2 : ℕ) : ℝ) * mvfderiv (𝓡 2) (f τ) σ (b i) ^ (2 - 1) *
      mvfderiv (𝓡 2) (fun y ↦ deriv (fun s ↦ f s y) τ) σ (b i) =
      inner ℝ (mgradient (𝓡 2) (f τ) σ)
        (mgradient (𝓡 2) (fun y ↦ deriv (fun s ↦ f s y) τ) σ) := by
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [← b.sum_inner_mul_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_mgradient, inner_mgradient_right]; ring
  rw [hrhs] at hsum; exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall hnorm_eq)

/-- Sphere energy identity on `UnitSphere2`:
`-ψ_τ Δ_{S²} ψ = ∂_τ (1/2 |∇_{S²} ψ|²) + div_{S²} (-ψ_τ ∇_{S²} ψ)`. -/
theorem sphere_energy_identity {f : ℝ → UnitSphere2 → ℝ} {τ : ℝ} {σ : UnitSphere2}
    (hf : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) 2 (Function.uncurry f) (τ, σ)) :
    -(deriv (fun s ↦ f s σ) τ * laplaceBeltrami (𝓡 2) (f τ) σ) =
      deriv (fun s ↦ (1 / 2 : ℝ) * ‖mgradient (𝓡 2) (f s) σ‖ ^ 2) τ +
        divergence (𝓡 2)
          (fun y ↦ (-(deriv (fun s ↦ f s y) τ)) • mgradient (𝓡 2) (f τ) y) σ := by
  let _ : IsManifold (𝓡 2) (1 + 1) UnitSphere2 := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡 2) 2 UnitSphere2)
  have hgrad := (contMDiffAt_mgradient (n := 1) (by simpa only [one_add_one_eq_two] using
    (hf.comp σ (contMDiffAt_const.prodMk contMDiffAt_id)))).mdifferentiableAt one_ne_zero
  have hdt : MDifferentiableAt (𝓡 2) 𝓘(ℝ) (fun y ↦ -deriv (fun s ↦ f s y) τ) σ := by
    simpa only [Pi.neg_def] using (TauCeti.Manifold.contMDiffAt_deriv_of_contMDiffAt_uncurry hf
      (m := 1) (by norm_num)).neg.mdifferentiableAt one_ne_zero
  have hdiv := TauCeti.Manifold.divergence_smul_function (𝓡 2)
    (fun y ↦ -deriv (fun s ↦ f s y) τ) (mgradient (𝓡 2) (f τ)) σ hdt hgrad
  have hmvf : mvfderiv (𝓡 2) (fun y ↦ -deriv (fun s ↦ f s y) τ) σ (mgradient (𝓡 2) (f τ) σ) =
      -(inner ℝ (mgradient (𝓡 2) (fun y ↦ deriv (fun s ↦ f s y) τ) σ)
        (mgradient (𝓡 2) (f τ) σ)) := by
    rw [show (fun y ↦ -deriv (fun s ↦ f s y) τ) = -(fun y ↦ deriv (fun s ↦ f s y) τ) from rfl,
      mvfderiv_neg, neg_apply, inner_mgradient]
  have hsmul : (fun y ↦ (-(deriv (fun s ↦ f s y) τ)) • mgradient (𝓡 2) (f τ) y) =
      (fun y ↦ -deriv (fun s ↦ f s y) τ) • mgradient (𝓡 2) (f τ) := rfl
  rw [(hasDerivAt_half_norm_sq_mgradient hf).deriv, hsmul, hdiv, hmvf, ← laplaceBeltrami_def,
    real_inner_comm (mgradient (𝓡 2) (fun y ↦ deriv (fun s ↦ f s y) τ) σ)]
  ring

private theorem contDiffAt_slice_tr {ψ : SphField} {τ ρ : ℝ} {σ : UnitSphere2}
    (hψ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) ((τ, ρ), σ)) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ ψ q.1 q.2 σ) (τ, ρ) :=
  contMDiffAt_iff_contDiffAt.mp (hψ.comp (τ, ρ) (contMDiffAt_id.prodMk contMDiffAt_const))

private theorem contMDiffAt_slice_ts {ψ : SphField} {τ ρ : ℝ} {σ : UnitSphere2}
    (hψ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) ((τ, ρ), σ)) :
    ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) 2 (Function.uncurry (fun s σ' ↦ ψ s ρ σ')) (τ, σ) :=
  hψ.comp (τ, σ) ((((contDiff_id.prodMk contDiff_const).contMDiff.comp contMDiff_fst).prodMk
    contMDiff_snd) (τ, σ))

private theorem hasDerivAt_energyDensity_aux {p : ℕ} {Ω : ℝ → ℝ} {ψ : SphField}
    {τ ρ : ℝ} {σ : UnitSphere2} (A Rterm : ℝ)
    (htr : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ ψ q.1 q.2 σ) (τ, ρ))
    (hts : ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (Function.uncurry (fun s σ' ↦ ψ s ρ σ')) (τ, σ)) :
    HasDerivAt
      (fun s ↦ (ρ ^ 2 / 2) * (A * (deriv (fun u ↦ ψ u ρ σ) s) ^ 2 +
          stationaryG Ω ρ * (deriv (fun r ↦ ψ s r σ) ρ) ^ 2) +
        (stationaryL Ω ρ / 2) * ‖mgradient (𝓡 2) (ψ s ρ) σ‖ ^ 2 -
        (1 / 2 : ℝ) * Rterm * (ψ s ρ σ) ^ 2 -
        stationaryL Ω ρ * ρ ^ 2 * (Ω ρ ^ (p - 3) / ((p : ℝ) + 1)) * (ψ s ρ σ) ^ (p + 1))
      (ρ ^ 2 * (A * deriv (fun u ↦ ψ u ρ σ) τ *
          deriv (fun s ↦ deriv (fun u ↦ ψ u ρ σ) s) τ +
        stationaryG Ω ρ * deriv (fun r ↦ ψ τ r σ) ρ *
          deriv (fun s ↦ deriv (fun r ↦ ψ s r σ) ρ) τ) +
        stationaryL Ω ρ * inner ℝ (mgradient (𝓡 2) (ψ τ ρ) σ)
          (mgradient (𝓡 2) (fun y ↦ deriv (fun s ↦ ψ s ρ y) τ) σ) -
        Rterm * ψ τ ρ σ * deriv (fun u ↦ ψ u ρ σ) τ -
        stationaryL Ω ρ * ρ ^ 2 * Ω ρ ^ (p - 3) * (ψ τ ρ σ) ^ p *
          deriv (fun u ↦ ψ u ρ σ) τ) τ := by
  have hd_τ :=
    (hasDerivAt_fderiv_slice_fst (htr.differentiableAt (by norm_num))).differentiableAt.hasDerivAt
  have hd_ττ := (hasDerivAt_deriv_slice_fst_fst htr).differentiableAt.hasDerivAt
  have hd_ρτ := (hasDerivAt_deriv_slice_snd_fst htr).differentiableAt.hasDerivAt
  dsimp only at hd_τ hd_ττ hd_ρτ
  have hpot2 : HasDerivAt (fun s ↦ (ψ s ρ σ) ^ (p + 1))
      (((p : ℝ) + 1) * (ψ τ ρ σ) ^ p * deriv (fun u ↦ ψ u ρ σ) τ) τ := by
    simpa [Nat.cast_add, Nat.cast_one, mul_assoc] using hd_τ.fun_pow (p + 1)
  have hcomb := (((((hd_ττ.fun_pow 2).const_mul A).fun_add
      ((hd_ρτ.fun_pow 2).const_mul (stationaryG Ω ρ))).const_mul (ρ ^ 2 / 2)).fun_add
    (((hasDerivAt_half_norm_sq_mgradient hts).const_mul (stationaryL Ω ρ)).fun_sub
      ((((hd_τ.fun_pow 2).const_mul ((1 / 2 : ℝ) * Rterm)).fun_add
        (hpot2.const_mul (stationaryL Ω ρ * ρ ^ 2 * (Ω ρ ^ (p - 3) / ((p : ℝ) + 1))))))))
  have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
  refine (hcomb.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by ring)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hp1]; ring

/-- Local conformal Noether energy conservation law (`eq:local-conservation`):
`∂_τ e + ∂_ρ j_ρ + div_{S²} j_{S²} = -(L ρ² ψ_τ) · stationaryConformalWaveLHS`. -/
theorem stationary_local_conservation_identity {p : ℕ} (hp : 3 ≤ p) {Ω H : ℝ → ℝ}
    {ψ : SphField} {τ ρ : ℝ} {σ : UnitSphere2}
    (hρ : ρ ≠ 0) (hL : stationaryL Ω ρ ≠ 0) (hG0 : stationaryG Ω ρ ≠ 0)
    (hH : DifferentiableAt ℝ H ρ) (hG : DifferentiableAt ℝ (stationaryG Ω) ρ)
    (hψ : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) ((τ, ρ), σ)) :
    deriv (fun s ↦ stationaryEnergyDensity p Ω H ψ s ρ σ) τ +
      deriv (fun r ↦ stationaryRadialFlux Ω H ψ τ r σ) ρ +
      divergence (𝓡 2) (stationaryAngularFlux Ω ψ τ ρ) σ =
      -(stationaryL Ω ρ * ρ ^ 2 * deriv (fun s ↦ ψ s ρ σ) τ) *
        stationaryConformalWaveLHS p Ω H ψ τ ρ σ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have htr := contDiffAt_slice_tr hψ; have hts := contMDiffAt_slice_ts hψ
  have hd_τρ := (hasDerivAt_deriv_slice_fst_snd htr).differentiableAt.hasDerivAt
  have hd_ρρ := (hasDerivAt_deriv_slice_snd_snd htr).differentiableAt.hasDerivAt
  dsimp only at hd_τρ hd_ρρ
  have hdens : HasDerivAt (fun s ↦ stationaryEnergyDensity (k + 3) Ω H ψ s ρ σ) _ τ :=
    (hasDerivAt_energyDensity_aux ((1 - (H ρ) ^ 2) / stationaryG Ω ρ)
      (stationaryL Ω ρ * ρ ^ 2 * stationaryRicciTerm Ω ρ) htr hts).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp only [stationaryEnergyDensity_apply]; ring)
  have hflux1 := ((differentiableAt_fun_id.fun_pow 2).fun_mul hH).hasDerivAt.fun_mul
    (hd_τρ.fun_pow 2)
  have hflux2 := ((differentiableAt_fun_id.fun_pow 2).fun_mul hG).hasDerivAt.fun_mul
    (hd_τρ.fun_mul hd_ρρ)
  have hflux : HasDerivAt (fun r ↦ stationaryRadialFlux Ω H ψ τ r σ) _ ρ :=
    (hflux1.fun_sub hflux2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ by simp only [stationaryRadialFlux_apply]; ring)
  have hdiv_ang : divergence (𝓡 2) (stationaryAngularFlux Ω ψ τ ρ) σ =
      stationaryL Ω ρ * divergence (𝓡 2) (fun y ↦ (-(deriv (fun s ↦ ψ s ρ y) τ)) •
        mgradient (𝓡 2) (ψ τ ρ) y) σ := by
    let _ : IsManifold (𝓡 2) (1 + 1) UnitSphere2 := by
      simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡 2) 2 UnitSphere2)
    have hgr := (contMDiffAt_mgradient (n := 1) (by
      simpa only [one_add_one_eq_two, Function.uncurry, Function.comp_def] using
        hts.comp σ (contMDiffAt_const.prodMk contMDiffAt_id))).mdifferentiableAt one_ne_zero
    have hdt : MDifferentiableAt (𝓡 2) 𝓘(ℝ) (fun y ↦ -deriv (fun s ↦ ψ s ρ y) τ) σ := by
      simpa only [Pi.neg_def] using (TauCeti.Manifold.contMDiffAt_deriv_of_contMDiffAt_uncurry hts
        (m := 1) (by norm_num)).neg.mdifferentiableAt one_ne_zero
    have hsmul : stationaryAngularFlux Ω ψ τ ρ =
        stationaryL Ω ρ • fun y ↦ (-(deriv (fun s ↦ ψ s ρ y) τ)) • mgradient (𝓡 2) (ψ τ ρ) y :=
      funext fun y ↦ by simp only [stationaryAngularFlux_apply, Pi.smul_apply, neg_smul, smul_neg,
        smul_smul]
    rw [hsmul]
    exact TauCeti.Manifold.divergence_smul (𝓡 2) (stationaryL Ω ρ) _ σ (hdt.smul_section hgr)
  rw [hdens.deriv, hflux.deriv, hdiv_ang,
    show divergence (𝓡 2) (fun y ↦ (-(deriv (fun s ↦ ψ s ρ y) τ)) •
        mgradient (𝓡 2) (ψ τ ρ) y) σ =
        -(deriv (fun s ↦ ψ s ρ σ) τ * laplaceBeltrami (𝓡 2) (ψ τ ρ) σ) -
          deriv (fun s ↦ (1 / 2 : ℝ) * ‖mgradient (𝓡 2) (ψ s ρ) σ‖ ^ 2) τ by
      linarith [sphere_energy_identity hts],
    (hasDerivAt_half_norm_sq_mgradient hts).deriv, stationaryConformalWaveLHS_apply,
    stationaryBoxSpherical_apply, ← mixed_deriv_comm htr]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hρ, hL, hG0]; ring

/-- The stationary radial energy flux vanishes at the origin `ρ = 0`. -/
theorem stationaryRadialFlux_zero (Ω H : ℝ → ℝ) (ψ : SphField) (τ : ℝ) (σ : UnitSphere2) :
    stationaryRadialFlux Ω H ψ τ 0 σ = 0 := by simp [stationaryRadialFlux_apply]

/-- At future null infinity (`H = 1`, `G = 0`), the radial flux equals
`ρ_ℐ⁺² (∂_τ ψ)²` (`eq:flux-at-scri`). -/
theorem stationaryRadialFlux_at_scri {Ω H : ℝ → ℝ} {ψ : SphField} {τ ρScri : ℝ}
    {σ : UnitSphere2} (hH : H ρScri = 1) (hG : stationaryG Ω ρScri = 0) :
    stationaryRadialFlux Ω H ψ τ ρScri σ =
      ρScri ^ 2 * (deriv (fun s ↦ ψ s ρScri σ) τ) ^ 2 := by
  simp only [stationaryRadialFlux_apply, hH, hG, one_mul, zero_mul, sub_zero]

private theorem contMDiffOn_slice_deriv {n m : ℕ∞ω} (hmn : m + 1 ≤ n)
    {G : (ℝ × ℝ) × UnitSphere2 → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) n G (W ×ˢ Set.univ)) (v : ℝ × ℝ) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) m
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ fderiv ℝ (fun z : ℝ × ℝ ↦ G (z, q.2)) q.1 v)
      (W ×ˢ Set.univ) := by
  have hsw₁ : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) n
      (Prod.swap : UnitSphere2 × (ℝ × ℝ) → (ℝ × ℝ) × UnitSphere2) :=
    contMDiff_snd.prodMk contMDiff_fst
  have hsw₂ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ × ℝ)) m
      (Prod.swap : (ℝ × ℝ) × UnitSphere2 → UnitSphere2 × (ℝ × ℝ)) :=
    contMDiff_snd.prodMk contMDiff_fst
  have hA : ContMDiffOn ((𝓡 2).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ).tangent m
      (fun p : UnitSphere2 × (ℝ × ℝ) ↦ (TotalSpace.mk' (ℝ × ℝ) p.2
        (v : TangentSpace 𝓘(ℝ, ℝ × ℝ) p.2) : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)))
      (Set.univ ×ˢ W) :=
    (((contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ × ℝ ↦ v)).2 contDiff_const).comp
      contMDiff_snd).contMDiffOn
  have hG_sw := hG.comp (hsw₁.contMDiffOn (s := Set.univ ×ˢ W)) fun _ hp ↦ ⟨hp.2, Set.mem_univ _⟩
  exact ((hG_sw.contMDiffOn_mvfderiv_snd_apply (isOpen_univ.prod hW) hA hmn).comp
    (hsw₂.contMDiffOn (s := W ×ˢ Set.univ)) fun q hq ↦ ⟨Set.mem_univ _, hq.1⟩).congr
    fun _ _ ↦ (TauCeti.mvfderiv_eq_fderiv_apply _ _ _).symm

private theorem contMDiffOn_slice_deriv_fst {n m : ℕ∞ω} (hmn : m + 1 ≤ n)
    {G : (ℝ × ℝ) × UnitSphere2 → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) n G (W ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) m
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ deriv (fun s ↦ G ((s, q.1.2), q.2)) q.1.1)
      (W ×ˢ Set.univ) :=
  (contMDiffOn_slice_deriv hmn hW hG (1, 0)).congr fun q hq ↦
    (hasDerivAt_fderiv_slice_fst ((contMDiffAt_iff_contDiffAt.mp
      (((hG.contMDiffAt ((hW.prod isOpen_univ).mem_nhds hq)).comp q.1
        (contMDiffAt_id.prodMk contMDiffAt_const)).of_le
        (le_trans (by simp) hmn))).differentiableAt one_ne_zero)).deriv

private theorem contMDiffOn_slice_deriv_snd {n m : ℕ∞ω} (hmn : m + 1 ≤ n)
    {G : (ℝ × ℝ) × UnitSphere2 → ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hG : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) n G (W ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) m
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ deriv (fun r ↦ G ((q.1.1, r), q.2)) q.1.2)
      (W ×ˢ Set.univ) :=
  (contMDiffOn_slice_deriv hmn hW hG (0, 1)).congr fun q hq ↦
    (hasDerivAt_fderiv_slice_snd ((contMDiffAt_iff_contDiffAt.mp
      (((hG.contMDiffAt ((hW.prod isOpen_univ).mem_nhds hq)).comp q.1
        (contMDiffAt_id.prodMk contMDiffAt_const)).of_le
        (le_trans (by simp) hmn))).differentiableAt one_ne_zero)).deriv

private theorem continuousOn_prod_inner_mgradient {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    {G₁ G₂ : (ℝ × ℝ) × UnitSphere2 → ℝ}
    (hG₁ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 1 G₁ (W ×ˢ Set.univ))
    (hG₂ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 1 G₂ (W ×ˢ Set.univ)) :
    ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦
      inner ℝ (mgradient (𝓡 2) (fun σ ↦ G₁ (q.1, σ)) q.2)
        (mgradient (𝓡 2) (fun σ ↦ G₂ (q.1, σ)) q.2)) (W ×ˢ Set.univ) := by
  let _ : IsManifold (𝓡 2) ((0 : ℕ∞ω) + 1) UnitSphere2 := IsManifold.of_le le_top
  let _ : IsContMDiffRiemannianBundle (𝓡 2) (0 : ℕ∞ω) (EuclideanSpace ℝ (Fin 2))
      (fun x : UnitSphere2 ↦ TangentSpace (𝓡 2) x) := IsContMDiffRiemannianBundle.of_le le_top
  intro ⟨p₀, a⟩ hp₀
  let Ua := (chartAt (EuclideanSpace ℝ (Fin 2)) a).source
  have hW_prod : IsOpen (W ×ˢ Ua) := hW.prod (chartAt (EuclideanSpace ℝ (Fin 2)) a).open_source
  have hsnd : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (𝓡 2) 0 Prod.snd (W ×ˢ Ua) :=
    contMDiff_snd.contMDiffOn
  have hcomp_eval : ∀ (G : (ℝ × ℝ) × UnitSphere2 → ℝ),
      ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 1 G (W ×ˢ Set.univ) →
      ∀ j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))),
        ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦
          mvfderiv (𝓡 2) (fun σ ↦ G (q.1, σ)) q.2
            (Riemannian.Tensor.chartLocalFrame (I := 𝓡 2) a j q.2)) (W ×ˢ Ua) := fun G hG j ↦ by
    have hf := Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := 𝓡 2) (n := (0 : ℕ∞ω)) a j
    rw [TangentBundle.trivializationAt_baseSet] at hf
    have hG' : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) ((0 : ℕ∞ω) + 1) G (W ×ˢ Ua) := by
      simpa only [zero_add] using hG.mono (Set.prod_mono_right (Set.subset_univ _))
    exact (hG'.contMDiffOn_mvfderiv_snd_apply hW_prod
      (hf.comp hsnd fun _ h ↦ h.2) le_rfl).continuousOn
  have hGinv (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :
      ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦
        Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 2) a q.2 i j) (W ×ˢ Ua) := by
    have hg :=
      Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := 𝓡 2) (n := (0 : ℕ∞ω)) a i j
    rw [TangentBundle.trivializationAt_baseSet] at hg
    exact (hg.comp hsnd fun _ h ↦ h.2).continuousOn
  have hcont : ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦
      ∑ i, (∑ j, Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 2) a q.2 i j *
        mvfderiv (𝓡 2) (fun σ ↦ G₂ (q.1, σ)) q.2
          (Riemannian.Tensor.chartLocalFrame (I := 𝓡 2) a j q.2)) *
        mvfderiv (𝓡 2) (fun σ ↦ G₁ (q.1, σ)) q.2
          (Riemannian.Tensor.chartLocalFrame (I := 𝓡 2) a i q.2)) (W ×ˢ Ua) :=
    continuousOn_finsetSum _ fun i _ ↦
      (continuousOn_finsetSum _ fun j _ ↦ (hGinv i j).mul (hcomp_eval G₂ hG₂ j)).mul
        (hcomp_eval G₁ hG₁ i)
  have hcongr : ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦
      inner ℝ (mgradient (𝓡 2) (fun σ ↦ G₁ (q.1, σ)) q.2)
        (mgradient (𝓡 2) (fun σ ↦ G₂ (q.1, σ)) q.2)) (W ×ˢ Ua) := hcont.congr fun q hq ↦ by
    rw [inner_mgradient, mgradient_def,
      Riemannian.Tensor.rieszDual_eq_sum_chartLocalFrame (I := 𝓡 2) a hq.2, map_sum]
    simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct]
  exact (hcongr.continuousAt (hW_prod.mem_nhds ⟨hp₀.1, mem_chart_source _ a⟩)).continuousWithinAt

private theorem countable_zeros_of_stationaryL_ne_zero {Ω : ℝ → ℝ} {V s : Set ℝ}
    (hV : IsOpen V) (hsV : s ⊆ V) (hΩ : ContDiffOn ℝ 2 Ω V)
    (hL0 : ∀ ρ ∈ V, stationaryL Ω ρ ≠ 0) :
    ({ρ ∈ s | Ω ρ = 0} : Set ℝ).Countable := by
  let Z : Set ℝ := {ρ ∈ s | Ω ρ = 0}
  have hisol : ∀ ρ : Z, ∃ q : ℚ × ℚ, (q.1 : ℝ) < ρ.1 ∧ ρ.1 < (q.2 : ℝ) ∧
      ∀ x ∈ Ioo (q.1 : ℝ) q.2, x ≠ ρ.1 → Ω x ≠ 0 := by
    rintro ⟨ρ, hρs, hρ0⟩
    have hρV : ρ ∈ V := hsV hρs
    have hdΩ :=
      ((hΩ.differentiableOn (by norm_num) ρ hρV).differentiableAt (hV.mem_nhds hρV)).hasDerivAt
    have hd0 : deriv Ω ρ ≠ 0 := fun h ↦ hL0 ρ hρV (by rw [stationaryL_apply, hρ0, h]; ring)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hdΩ.tendsto_slope.eventually_ne hd0)
    obtain ⟨q₁, _, hq₁b⟩ := exists_rat_btwn (sub_lt_self ρ hr)
    obtain ⟨q₂, hq₂a, _⟩ := exists_rat_btwn (lt_add_of_pos_right ρ hr)
    refine ⟨(q₁, q₂), hq₁b, hq₂a, fun x hx hne hΩx ↦ ?_⟩
    apply hball ⟨mem_ball.mpr (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩), hne⟩
    simp [slope, hΩx, hρ0]
  choose f hf₁ hf₂ hf_ne using hisol
  refine Set.countable_coe_iff.mp
    (Function.Injective.countable (f := f) fun ⟨ρ₁, h₁⟩ ⟨ρ₂, h₂⟩ heq ↦ ?_)
  by_contra hne
  exact hf_ne ⟨ρ₁, h₁⟩ ρ₂ (by rw [heq]; exact ⟨hf₁ ⟨ρ₂, h₂⟩, hf₂ ⟨ρ₂, h₂⟩⟩)
    (fun h ↦ hne (Subtype.ext h.symm)) h₂.2

private theorem continuousOn_integral_sphere {F : ℝ × UnitSphere2 → ℝ} {s : Set ℝ}
    (hs : IsCompact s) (hF : ContinuousOn F (s ×ˢ Set.univ)) :
    ContinuousOn (fun r ↦ ∫ σ : UnitSphere2, F (r, σ) ∂riemannianVolume (𝓡 2) UnitSphere2) s := by
  have : IsFiniteMeasure (riemannianVolume (𝓡 2) UnitSphere2) :=
    TauCeti.isFiniteMeasure_riemannianVolume_sphere
  obtain ⟨C, hC⟩ := (hs.prod isCompact_univ).exists_bound_of_continuousOn hF
  exact MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ C)
    (fun _ hr ↦ (hF.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨hr, Set.mem_univ _⟩).aestronglyMeasurable)
    (fun r hr ↦ Filter.Eventually.of_forall fun σ ↦ hC (r, σ) ⟨hr, Set.mem_univ _⟩)
    (integrable_const C) (Filter.Eventually.of_forall fun _ ↦
      hF.comp (continuous_id.prodMk continuous_const).continuousOn
        fun _ hr ↦ ⟨hr, Set.mem_univ _⟩)

private theorem hasDerivAt_integral_sphere {U K : Set ℝ} (hU : IsOpen U) (hK : IsCompact K)
    (hUK : U ⊆ K) {F F' : ℝ × UnitSphere2 → ℝ}
    (hF : ContinuousOn F (K ×ˢ Set.univ)) (hF' : ContinuousOn F' (K ×ˢ Set.univ))
    (hdiff : ∀ r ∈ U, ∀ σ : UnitSphere2, HasDerivAt (fun y ↦ F (y, σ)) (F' (r, σ)) r) :
    ∀ r ∈ U, HasDerivAt (fun y ↦ ∫ σ : UnitSphere2, F (y, σ) ∂riemannianVolume (𝓡 2) UnitSphere2)
      (∫ σ : UnitSphere2, F' (r, σ) ∂riemannianVolume (𝓡 2) UnitSphere2) r := fun r hr ↦ by
  have : CompactSpace UnitSphere2 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  have : IsFiniteMeasure (riemannianVolume (𝓡 2) UnitSphere2) :=
    TauCeti.isFiniteMeasure_riemannianVolume_sphere
  obtain ⟨C, hC⟩ := (hK.prod isCompact_univ).exists_bound_of_continuousOn hF'
  have hF_c : ∀ y ∈ U, Continuous (fun σ : UnitSphere2 ↦ F (y, σ)) := fun y hy ↦
    hF.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hUK hy, Set.mem_univ _⟩
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hU.mem_nhds hr)
    (Filter.eventually_of_mem (hU.mem_nhds hr) fun y hy ↦ (hF_c y hy).aestronglyMeasurable)
    ((hF_c r hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hF'.comp_continuous (continuous_const.prodMk continuous_id)
      fun _ ↦ ⟨hUK hr, Set.mem_univ _⟩).aestronglyMeasurable
    (Filter.Eventually.of_forall fun σ y hy ↦ hC (y, σ) ⟨hUK hy, Set.mem_univ _⟩)
    (integrable_const C) (Filter.Eventually.of_forall fun σ y hy ↦ hdiff y hy σ)).2

private theorem contMDiff_stationaryAngularFlux {Ω : ℝ → ℝ} {ψ : SphField}
    {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) (W ×ˢ Set.univ))
    {τ ρ : ℝ} (hmem : (τ, ρ) ∈ W) :
    ContMDiff (𝓡 2) (𝓡 2).tangent 1 (T% (stationaryAngularFlux Ω ψ τ ρ)) := by
  let _ : IsManifold (𝓡 2) (1 + 1) UnitSphere2 := by
    simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡 2) 2 UnitSphere2)
  have hts : ∀ σ : UnitSphere2, ContMDiffAt (𝓘(ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (Function.uncurry (fun s σ' ↦ ψ s ρ σ')) (τ, σ) := fun σ ↦
    contMDiffAt_slice_ts (hψ.contMDiffAt ((hW.prod isOpen_univ).mem_nhds ⟨hmem, Set.mem_univ _⟩))
  have hgrad : ContMDiff (𝓡 2) (𝓡 2).tangent 1
      (fun y ↦ (⟨y, mgradient (𝓡 2) (ψ τ ρ) y⟩ : TangentBundle (𝓡 2) UnitSphere2)) := fun σ ↦
    contMDiffAt_mgradient (n := 1) (by
      simpa only [one_add_one_eq_two, Function.uncurry, Function.comp_def] using
        (hts σ).comp σ (contMDiffAt_const.prodMk contMDiffAt_id))
  have hdt : ContMDiff (𝓡 2) 𝓘(ℝ) 1
      (fun y ↦ -(stationaryL Ω ρ * deriv (fun s ↦ ψ s ρ y) τ)) := fun σ ↦
    (contMDiffAt_const.mul (TauCeti.Manifold.contMDiffAt_deriv_of_contMDiffAt_uncurry (hts σ)
      (m := 1) (by norm_num))).neg
  rw [stationaryAngularFlux_def]; exact hdt.smul_section hgrad

/-- Global differential stationary energy decay law (`eq:stationary-energy-decay-updated`). -/
theorem hasDerivAt_stationaryEnergy {p : ℕ} (hp : 3 ≤ p) {S : StationaryScriCompactification}
    {ψ : SphField} {τ₀ : ℝ} {V : Set ℝ} {W : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hIccV : Icc 0 S.ρScri ⊆ V)
    (hΩ : ContDiffOn ℝ 2 S.Ω V) (hL0 : ∀ ρ ∈ V, stationaryL S.Ω ρ ≠ 0)
    (hH : ContDiffOn ℝ 1 S.H V)
    (hReg : ∃ A : ℝ → ℝ, ContinuousOn A (Icc 0 S.ρScri) ∧
      ∀ ρ ∈ Ioo 0 S.ρScri, A ρ = (1 - (S.H ρ) ^ 2) / stationaryG S.Ω ρ)
    (hW : IsOpen W) (hW_mem : {τ₀} ×ˢ Icc 0 S.ρScri ⊆ W)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) (W ×ˢ Set.univ))
    (hpde : ∀ ρ ∈ Ioo 0 S.ρScri, ∀ σ : UnitSphere2,
      stationaryConformalWaveLHS p S.Ω S.H ψ τ₀ ρ σ = 0)
    (hHScri : S.H S.ρScri = 1) (hGScri : stationaryG S.Ω S.ρScri = 0) :
    HasDerivAt (stationaryEnergy p S ψ)
      (-(S.ρScri ^ 2) * ∫ σ : UnitSphere2,
        (deriv (fun s ↦ ψ s S.ρScri σ) τ₀) ^ 2 ∂riemannianVolume (𝓡 2) UnitSphere2) τ₀ := by
  obtain ⟨A, hAc, hAeq⟩ := hReg
  have : CompactSpace UnitSphere2 :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
  have : IsFiniteMeasure (riemannianVolume (𝓡 2) UnitSphere2) :=
    TauCeti.isFiniteMeasure_riemannianVolume_sphere
  let μ := riemannianVolume (𝓡 2) UnitSphere2
  let Rterm : ℝ → ℝ := fun ρ ↦ S.Ω ρ * deriv (fun s ↦ (s ^ 2 / stationaryL S.Ω s) * deriv S.Ω s) ρ
  have hdΩ_c1 : ContDiffOn ℝ 1 (deriv S.Ω) V := contDiffOn_deriv_of_isOpen hV hΩ
  have hL_c1 : ContDiffOn ℝ 1 (stationaryL S.Ω) V := by
    simpa [stationaryL_def] using (hΩ.of_le (by norm_num)).sub (contDiffOn_id.mul hdΩ_c1)
  have hG_c1 : ContDiffOn ℝ 1 (stationaryG S.Ω) V := by
    rw [stationaryG_def]; exact ((hΩ.of_le (by norm_num)).pow 2).div hL_c1 hL0
  have hR_c1 : ContDiffOn ℝ 1 (fun s ↦ (s ^ 2 / stationaryL S.Ω s) * deriv S.Ω s) V :=
    ((contDiffOn_id.pow 2).div hL_c1 hL0).mul hdΩ_c1
  have hRterm_cont : ContinuousOn Rterm V := hΩ.continuousOn.mul
    (contDiffOn_deriv_of_isOpen (m := (0 : ℕ∞)) hV (hR_c1.of_le (by norm_num))).continuousOn
  obtain ⟨u, v, huo, _, hu, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hW hW_mem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (huo.mem_nhds (hu (Set.mem_singleton τ₀)))
  set δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hK : closedBall τ₀ δ ×ˢ Icc 0 S.ρScri ⊆ W := fun z hz ↦
    huv ⟨hball (closedBall_subset_ball (half_lt_self hε) hz.1), hv hz.2⟩
  let KU : Set ((ℝ × ℝ) × UnitSphere2) := (closedBall τ₀ δ ×ˢ Icc 0 S.ρScri) ×ˢ Set.univ
  have hKU_sub : KU ⊆ W ×ˢ Set.univ := fun q hq ↦ ⟨hK hq.1, Set.mem_univ _⟩
  have hKU_cpt : IsCompact KU :=
    ((isCompact_closedBall τ₀ δ).prod isCompact_Icc).prod isCompact_univ
  let ψτ : (ℝ × ℝ) × UnitSphere2 → ℝ := fun q ↦ deriv (fun s ↦ ψ s q.1.2 q.2) q.1.1
  let ψρ : (ℝ × ℝ) × UnitSphere2 → ℝ := fun q ↦ deriv (fun r ↦ ψ q.1.1 r q.2) q.1.2
  let ψττ : (ℝ × ℝ) × UnitSphere2 → ℝ := fun q ↦ deriv (fun s ↦ ψτ ((s, q.1.2), q.2)) q.1.1
  let ψρτ : (ℝ × ℝ) × UnitSphere2 → ℝ := fun q ↦ deriv (fun s ↦ ψρ ((s, q.1.2), q.2)) q.1.1
  let ψτρ : (ℝ × ℝ) × UnitSphere2 → ℝ := fun q ↦ deriv (fun r ↦ ψτ ((q.1.1, r), q.2)) q.1.2
  let ψρρ : (ℝ × ℝ) × UnitSphere2 → ℝ := fun q ↦ deriv (fun r ↦ ψρ ((q.1.1, r), q.2)) q.1.2
  have hψτ_c1 := contMDiffOn_slice_deriv_fst (n := 2) (m := 1) (by norm_num) hW hψ
  have hψρ_c1 := contMDiffOn_slice_deriv_snd (n := 2) (m := 1) (by norm_num) hW hψ
  have hψττ_c0 :=
    (contMDiffOn_slice_deriv_fst (n := 1) (m := 0) (by norm_num) hW hψτ_c1).continuousOn
  have hψρτ_c0 :=
    (contMDiffOn_slice_deriv_fst (n := 1) (m := 0) (by norm_num) hW hψρ_c1).continuousOn
  have hψτρ_c0 :=
    (contMDiffOn_slice_deriv_snd (n := 1) (m := 0) (by norm_num) hW hψτ_c1).continuousOn
  have hψρρ_c0 :=
    (contMDiffOn_slice_deriv_snd (n := 1) (m := 0) (by norm_num) hW hψρ_c1).continuousOn
  have hgrad_sq_c0 : ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦
      ‖mgradient (𝓡 2) (ψ q.1.1 q.1.2) q.2‖ ^ 2) (W ×ˢ Set.univ) :=
    (continuousOn_prod_inner_mgradient hW (hψ.of_le (by norm_num))
      (hψ.of_le (by norm_num))).congr fun _ _ ↦ (real_inner_self_eq_norm_sq _).symm
  have hgrad_dt_c0 := continuousOn_prod_inner_mgradient hW (hψ.of_le (by norm_num)) hψτ_c1
  let eExt : ℝ → ℝ → UnitSphere2 → ℝ := fun τ ρ σ ↦
    (ρ ^ 2 / 2) * (A ρ * (ψτ ((τ, ρ), σ)) ^ 2 + stationaryG S.Ω ρ * (ψρ ((τ, ρ), σ)) ^ 2) +
      (stationaryL S.Ω ρ / 2) * ‖mgradient (𝓡 2) (ψ τ ρ) σ‖ ^ 2 -
      (1 / 2 : ℝ) * Rterm ρ * (ψ τ ρ σ) ^ 2 -
      stationaryL S.Ω ρ * ρ ^ 2 * (S.Ω ρ ^ (p - 3) / ((p : ℝ) + 1)) * (ψ τ ρ σ) ^ (p + 1)
  let deExt : ℝ → ℝ → UnitSphere2 → ℝ := fun τ ρ σ ↦
    ρ ^ 2 * (A ρ * ψτ ((τ, ρ), σ) * ψττ ((τ, ρ), σ) +
        stationaryG S.Ω ρ * ψρ ((τ, ρ), σ) * ψρτ ((τ, ρ), σ)) +
      stationaryL S.Ω ρ * inner ℝ (mgradient (𝓡 2) (ψ τ ρ) σ)
        (mgradient (𝓡 2) (fun σ' ↦ ψτ ((τ, ρ), σ')) σ) -
      Rterm ρ * ψ τ ρ σ * ψτ ((τ, ρ), σ) -
      stationaryL S.Ω ρ * ρ ^ 2 * S.Ω ρ ^ (p - 3) * (ψ τ ρ σ) ^ p * ψτ ((τ, ρ), σ)
  have hc_ρ : ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦ q.1.2) KU :=
    (continuous_snd.comp continuous_fst).continuousOn
  have hc1 : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 S.ρScri) →
      ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦ f q.1.2) KU := fun hf ↦
    hf.comp hc_ρ fun _ hq ↦ hq.1.2
  have hc_A := hc1 hAc; have hc_Ω := hc1 (hΩ.continuousOn.mono hIccV)
  have hc_L := hc1 (hL_c1.continuousOn.mono hIccV)
  have hc_G := hc1 (hG_c1.continuousOn.mono hIccV); have hc_R := hc1 (hRterm_cont.mono hIccV)
  have hψ_k := hψ.continuousOn.mono hKU_sub
  have hψτ_k := hψτ_c1.continuousOn.mono hKU_sub; have hψρ_k := hψρ_c1.continuousOn.mono hKU_sub
  have he_cont : ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦ eExt q.1.1 q.1.2 q.2) KU :=
    (((((hc_ρ.pow 2).div_const 2).mul ((hc_A.mul (hψτ_k.pow 2)).add
      (hc_G.mul (hψρ_k.pow 2)))).add ((hc_L.div_const 2).mul (hgrad_sq_c0.mono hKU_sub))).sub
      ((continuousOn_const.mul hc_R).mul (hψ_k.pow 2))).sub
      (((hc_L.mul (hc_ρ.pow 2)).mul ((hc_Ω.pow (p - 3)).div_const _)).mul (hψ_k.pow (p + 1)))
  have hde_cont : ContinuousOn (fun q : (ℝ × ℝ) × UnitSphere2 ↦ deExt q.1.1 q.1.2 q.2) KU :=
    (((((hc_ρ.pow 2).mul (((hc_A.mul hψτ_k).mul (hψττ_c0.mono hKU_sub)).add
      ((hc_G.mul hψρ_k).mul (hψρτ_c0.mono hKU_sub)))).add
      (hc_L.mul (hgrad_dt_c0.mono hKU_sub))).sub ((hc_R.mul hψ_k).mul hψτ_k)).sub
      ((((hc_L.mul (hc_ρ.pow 2)).mul (hc_Ω.pow (p - 3))).mul (hψ_k.pow p)).mul hψτ_k))
  obtain ⟨Cde, hCde⟩ := hKU_cpt.exists_bound_of_continuousOn hde_cont
  have he_diff : ∀ ρ ∈ Icc 0 S.ρScri, ∀ τ ∈ ball τ₀ δ, ∀ σ : UnitSphere2,
      HasDerivAt (fun s ↦ eExt s ρ σ) (deExt τ ρ σ) τ := fun ρ hρ τ hτ σ ↦ by
    have hψ_at := hψ.contMDiffAt (x := ((τ, ρ), σ))
      ((hW.prod isOpen_univ).mem_nhds ⟨hK ⟨ball_subset_closedBall hτ, hρ⟩, Set.mem_univ _⟩)
    exact hasDerivAt_energyDensity_aux (A ρ) (Rterm ρ)
      (contDiffAt_slice_tr hψ_at) (contMDiffAt_slice_ts hψ_at)
  have hinner_diff : ∀ ρ ∈ Icc 0 S.ρScri, ∀ τ ∈ ball τ₀ δ,
      HasDerivAt (fun s ↦ ∫ σ : UnitSphere2, eExt s ρ σ ∂μ)
        (∫ σ : UnitSphere2, deExt τ ρ σ ∂μ) τ := fun ρ hρ ↦ by
    dsimp only [μ]
    exact hasDerivAt_integral_sphere isOpen_ball (isCompact_closedBall τ₀ δ)
      ball_subset_closedBall
      (he_cont.comp (by fun_prop : Continuous fun q : ℝ × UnitSphere2 ↦
        ((q.1, ρ), q.2)).continuousOn fun q hq ↦ ⟨⟨hq.1, hρ⟩, Set.mem_univ _⟩)
      (hde_cont.comp (by fun_prop : Continuous fun q : ℝ × UnitSphere2 ↦
        ((q.1, ρ), q.2)).continuousOn fun q hq ↦ ⟨⟨hq.1, hρ⟩, Set.mem_univ _⟩)
      (fun τ hτ σ ↦ he_diff ρ hρ τ hτ σ)
  have he_ρ_cont : ∀ τ ∈ ball τ₀ δ,
      ContinuousOn (fun ρ ↦ ∫ σ : UnitSphere2, eExt τ ρ σ ∂μ) (Icc 0 S.ρScri) := fun τ hτ ↦
    continuousOn_integral_sphere isCompact_Icc <| he_cont.comp
      (by fun_prop : Continuous fun q : ℝ × UnitSphere2 ↦ ((τ, q.1), q.2)).continuousOn
      fun q hq ↦ ⟨⟨ball_subset_closedBall hτ, hq.1⟩, Set.mem_univ _⟩
  have hde_ρ_cont : ContinuousOn (fun ρ ↦ ∫ σ : UnitSphere2, deExt τ₀ ρ σ ∂μ) (Icc 0 S.ρScri) :=
    continuousOn_integral_sphere isCompact_Icc <| hde_cont.comp
      (by fun_prop : Continuous fun q : ℝ × UnitSphere2 ↦ ((τ₀, q.1), q.2)).continuousOn
      fun q hq ↦ ⟨⟨mem_closedBall_self hδ.le, hq.1⟩, Set.mem_univ _⟩
  have houter : HasDerivAt
      (fun τ ↦ ∫ ρ in (0 : ℝ)..S.ρScri, ∫ σ : UnitSphere2, eExt τ ρ σ ∂μ)
      (∫ ρ in (0 : ℝ)..S.ρScri, ∫ σ : UnitSphere2, deExt τ₀ ρ σ ∂μ) τ₀ := by
    have hle : (0 : ℝ) ≤ S.ρScri := S.hρScri_pos.le
    have hρIcc : ∀ {ρ}, ρ ∈ Set.uIoc (0 : ℝ) S.ρScri → ρ ∈ Icc 0 S.ρScri := fun hρ ↦ by
      rw [← uIcc_of_le hle]; exact uIoc_subset_uIcc hρ
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ball_mem_nhds τ₀ hδ)
      (Filter.eventually_of_mem (ball_mem_nhds τ₀ hδ) fun τ hτ ↦
        ((he_ρ_cont τ hτ).mono
          (by rw [uIoc_of_le hle]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
          measurableSet_uIoc)
      ((he_ρ_cont τ₀ (mem_ball_self hδ)).intervalIntegrable_of_Icc hle)
      ((hde_ρ_cont.mono (by rw [uIoc_of_le hle]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
      (Filter.Eventually.of_forall fun ρ hρ τ hτ ↦ ?_)
      (intervalIntegrable_const (c := Cde * μ.real Set.univ))
      (Filter.Eventually.of_forall fun ρ hρ τ hτ ↦ hinner_diff ρ (hρIcc hρ) τ hτ)).2
    have hc : Continuous (fun σ : UnitSphere2 ↦ deExt τ ρ σ) :=
      hde_cont.comp_continuous (by fun_prop : Continuous fun σ : UnitSphere2 ↦ ((τ, ρ), σ))
        fun _ ↦ ⟨⟨ball_subset_closedBall hτ, hρIcc hρ⟩, Set.mem_univ _⟩
    refine (norm_integral_le_integral_norm _).trans <| (integral_mono
      (hc.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const Cde) fun σ ↦ hCde ((τ, ρ), σ)
        ⟨⟨ball_subset_closedBall hτ, hρIcc hρ⟩, Set.mem_univ _⟩).trans_eq ?_
    simp [mul_comm]
  let Z : Set ℝ := {ρ ∈ Ioo 0 S.ρScri | S.Ω ρ = 0}
  have hnull : volume ({S.ρScri} ∪ Z) = 0 := measure_union_null (measure_singleton _)
    ((countable_zeros_of_stationaryL_ne_zero hV (Ioo_subset_Icc_self.trans hIccV) hΩ
      hL0).measure_zero volume)
  have hae_good : ∀ᵐ ρ ∂volume, ρ ∈ Set.uIoc (0 : ℝ) S.ρScri → ρ ∈ Ioo 0 S.ρScri \ Z := by
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ρ hρn hρI
    rw [uIoc_of_le S.hρScri_pos.le] at hρI
    exact ⟨⟨hρI.1, lt_of_le_of_ne hρI.2 fun h ↦ hρn (Or.inl h)⟩, fun h ↦ hρn (Or.inr h)⟩
  have he_eq_good : ∀ ρ ∈ Ioo 0 S.ρScri \ Z, ∀ τ σ,
      eExt τ ρ σ = stationaryEnergyDensity p S.Ω S.H ψ τ ρ σ := by
    rintro ρ ⟨hρIoo, _⟩ τ σ
    have hLρ : stationaryL S.Ω ρ ≠ 0 := hL0 ρ (hIccV (Ioo_subset_Icc_self hρIoo))
    have hR_eq : Rterm ρ = stationaryL S.Ω ρ * ρ ^ 2 * stationaryRicciTerm S.Ω ρ := by
      dsimp only [Rterm]; rw [stationaryRicciTerm_apply]; field_simp [hρIoo.1.ne', hLρ]
    simp only [eExt, stationaryEnergyDensity_apply, hAeq ρ hρIoo, hR_eq]; ring
  have hE_eq : stationaryEnergy p S ψ =
      fun τ ↦ ∫ ρ in (0 : ℝ)..S.ρScri, ∫ σ : UnitSphere2, eExt τ ρ σ ∂μ := funext fun τ ↦ by
    rw [stationaryEnergy_apply]
    exact intervalIntegral.integral_congr_ae (hae_good.mono fun ρ hρ hI ↦
      integral_congr_ae (Filter.Eventually.of_forall fun σ ↦ (he_eq_good ρ (hρ hI) τ σ).symm))
  let jρ : ℝ × UnitSphere2 → ℝ := fun q ↦ stationaryRadialFlux S.Ω S.H ψ τ₀ q.1 q.2
  let djρCont : ℝ × UnitSphere2 → ℝ := fun q ↦
    ((2 * q.1 * S.H q.1 + q.1 ^ 2 * deriv S.H q.1) * (ψτ ((τ₀, q.1), q.2)) ^ 2 +
      (q.1 ^ 2 * S.H q.1) * (2 * ψτ ((τ₀, q.1), q.2) * ψτρ ((τ₀, q.1), q.2))) -
    ((2 * q.1 * stationaryG S.Ω q.1 + q.1 ^ 2 * deriv (stationaryG S.Ω) q.1) *
        (ψτ ((τ₀, q.1), q.2) * ψρ ((τ₀, q.1), q.2)) +
      (q.1 ^ 2 * stationaryG S.Ω q.1) * (ψτρ ((τ₀, q.1), q.2) * ψρ ((τ₀, q.1), q.2) +
        ψτ ((τ₀, q.1), q.2) * ψρρ ((τ₀, q.1), q.2)))
  have hj_at : ∀ r ∈ Icc 0 S.ρScri, ∀ σ : UnitSphere2,
      HasDerivAt (fun y ↦ jρ (y, σ)) (djρCont (r, σ)) r := fun r hr σ ↦ by
    have htr := contDiffAt_slice_tr (hψ.contMDiffAt (x := ((τ₀, r), σ))
      ((hW.prod isOpen_univ).mem_nhds ⟨hW_mem ⟨rfl, hr⟩, Set.mem_univ _⟩))
    have hHr := (hH.differentiableOn one_ne_zero r (hIccV hr)).differentiableAt
      (hV.mem_nhds (hIccV hr))
    have hGr := (hG_c1.differentiableOn one_ne_zero r (hIccV hr)).differentiableAt
      (hV.mem_nhds (hIccV hr))
    have h1 := ((hasDerivAt_pow 2 r).fun_mul hHr.hasDerivAt).fun_mul
      ((hasDerivAt_deriv_slice_fst_snd htr).differentiableAt.hasDerivAt.fun_pow 2)
    have h2 := ((hasDerivAt_pow 2 r).fun_mul hGr.hasDerivAt).fun_mul
      ((hasDerivAt_deriv_slice_fst_snd htr).differentiableAt.hasDerivAt.fun_mul
        (hasDerivAt_deriv_slice_snd_snd htr).differentiableAt.hasDerivAt)
    refine ((h1.fun_sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp only [jρ, stationaryRadialFlux_apply]; ring)).congr_deriv
      (by simp only [djρCont, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  have hp1 : ∀ {f : ℝ → ℝ}, ContinuousOn f V →
      ContinuousOn (fun q : ℝ × UnitSphere2 ↦ f q.1) (Icc 0 S.ρScri ×ˢ Set.univ) := fun hf ↦
    (hf.mono hIccV).comp continuous_fst.continuousOn fun _ h ↦ h.1
  have hp2 : ∀ {f : (ℝ × ℝ) × UnitSphere2 → ℝ}, ContinuousOn f (W ×ˢ Set.univ) →
      ContinuousOn (fun q : ℝ × UnitSphere2 ↦ f ((τ₀, q.1), q.2)) (Icc 0 S.ρScri ×ˢ Set.univ) :=
    fun hf ↦ hf.comp (by fun_prop : Continuous fun q : ℝ × UnitSphere2 ↦
      ((τ₀, q.1), q.2)).continuousOn fun _ hq ↦ ⟨hW_mem ⟨rfl, hq.1⟩, Set.mem_univ _⟩
  have hf_p : ContinuousOn (fun q : ℝ × UnitSphere2 ↦ q.1) (Icc 0 S.ρScri ×ˢ Set.univ) :=
    continuous_fst.continuousOn
  have hH_p := hp1 hH.continuousOn; have hG_p := hp1 hG_c1.continuousOn
  have hdH_p := hp1
    (contDiffOn_deriv_of_isOpen (m := (0 : ℕ∞)) hV (hH.of_le (by norm_num))).continuousOn
  have hdG_p := hp1
    (contDiffOn_deriv_of_isOpen (m := (0 : ℕ∞)) hV (hG_c1.of_le (by norm_num))).continuousOn
  let hψτ_p := hp2 hψτ_c1.continuousOn; let hψρ_p := hp2 hψρ_c1.continuousOn
  let hψτρ_p := hp2 hψτρ_c0; let hψρρ_p := hp2 hψρρ_c0
  have hj_cont : ContinuousOn jρ (Icc 0 S.ρScri ×ˢ Set.univ) :=
    ((hf_p.pow 2).mul ((hH_p.mul (hψτ_p.pow 2)).sub ((hG_p.mul hψτ_p).mul hψρ_p))).congr
      fun _ _ ↦ by simp only [jρ, stationaryRadialFlux_apply]; rfl
  have hdj_cont : ContinuousOn djρCont (Icc 0 S.ρScri ×ˢ Set.univ) :=
    ((((((continuousOn_const.mul hf_p).mul hH_p).add ((hf_p.pow 2).mul hdH_p)).mul
        (hψτ_p.pow 2)).add
      (((hf_p.pow 2).mul hH_p).mul ((continuousOn_const.mul hψτ_p).mul hψτρ_p))).sub
      (((((continuousOn_const.mul hf_p).mul hG_p).add ((hf_p.pow 2).mul hdG_p)).mul
        (hψτ_p.mul hψρ_p)).add
        (((hf_p.pow 2).mul hG_p).mul ((hψτρ_p.mul hψρ_p).add (hψτ_p.mul hψρρ_p)))))
  have hftc : (∫ ρ in (0 : ℝ)..S.ρScri, ∫ σ : UnitSphere2, djρCont (ρ, σ) ∂μ) =
      (∫ σ : UnitSphere2, jρ (S.ρScri, σ) ∂μ) - (∫ σ : UnitSphere2, jρ (0, σ) ∂μ) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le S.hρScri_pos.le
      (continuousOn_integral_sphere isCompact_Icc hj_cont)
      (hasDerivAt_integral_sphere isOpen_Ioo isCompact_Icc Ioo_subset_Icc_self hj_cont hdj_cont
        fun r hr σ ↦ hj_at r (Ioo_subset_Icc_self hr) σ)
      ((continuousOn_integral_sphere isCompact_Icc hdj_cont).intervalIntegrable_of_Icc
        S.hρScri_pos.le)
  have hde_int_eq : ∀ ρ ∈ Ioo 0 S.ρScri \ Z,
      (∫ σ : UnitSphere2, deExt τ₀ ρ σ ∂μ) = -(∫ σ : UnitSphere2, djρCont (ρ, σ) ∂μ) := by
    rintro ρ ⟨hρIoo, hΩ0⟩
    have hρV : ρ ∈ V := hIccV (Ioo_subset_Icc_self hρIoo)
    have hLρ := hL0 ρ hρV
    have hGρ : stationaryG S.Ω ρ ≠ 0 := by
      rw [stationaryG_apply]; exact div_ne_zero (pow_ne_zero 2 fun h ↦ hΩ0 ⟨hρIoo, h⟩) hLρ
    have hHr := (hH.differentiableOn one_ne_zero ρ hρV).differentiableAt (hV.mem_nhds hρV)
    have hGr := (hG_c1.differentiableOn one_ne_zero ρ hρV).differentiableAt (hV.mem_nhds hρV)
    have hpt : ∀ σ : UnitSphere2, deExt τ₀ ρ σ =
        -(djρCont (ρ, σ) + divergence (𝓡 2) (stationaryAngularFlux S.Ω ψ τ₀ ρ) σ) := fun σ ↦ by
      have hloc := stationary_local_conservation_identity hp (σ := σ) hρIoo.1.ne' hLρ hGρ
        hHr hGr (hψ.contMDiffAt (x := ((τ₀, ρ), σ)) ((hW.prod isOpen_univ).mem_nhds
          ⟨hW_mem ⟨rfl, Ioo_subset_Icc_self hρIoo⟩, Set.mem_univ σ⟩))
      rw [hpde ρ hρIoo σ, mul_zero] at hloc
      have he_pt : (fun s ↦ eExt s ρ σ) = fun s ↦ stationaryEnergyDensity p S.Ω S.H ψ s ρ σ :=
        funext fun s ↦ he_eq_good ρ ⟨hρIoo, hΩ0⟩ s σ
      have hde_val : deExt τ₀ ρ σ =
          deriv (fun s ↦ stationaryEnergyDensity p S.Ω S.H ψ s ρ σ) τ₀ := by
        rw [← (he_diff ρ (Ioo_subset_Icc_self hρIoo) τ₀ (mem_ball_self hδ) σ).deriv, he_pt]
      have hj_val : deriv (fun r ↦ stationaryRadialFlux S.Ω S.H ψ τ₀ r σ) ρ = djρCont (ρ, σ) :=
        (hj_at ρ (Ioo_subset_Icc_self hρIoo) σ).deriv
      linarith [hloc, hde_val, hj_val]
    have hsmul := contMDiff_stationaryAngularFlux (Ω := S.Ω) hW hψ
      (hW_mem ⟨rfl, Ioo_subset_Icc_self hρIoo⟩)
    have hj_int : Integrable (fun σ ↦ djρCont (ρ, σ)) μ :=
      (hdj_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun _ ↦ ⟨Ioo_subset_Icc_self hρIoo, Set.mem_univ _⟩).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_neg,
      integral_add hj_int
        (TauCeti.Manifold.integrable_divergence hsmul (HasCompactSupport.of_compactSpace _)),
      TauCeti.Manifold.integral_divergence_eq_zero hsmul (HasCompactSupport.of_compactSpace _),
      add_zero]
  have hRHS_eq : (∫ ρ in (0 : ℝ)..S.ρScri, ∫ σ : UnitSphere2, deExt τ₀ ρ σ ∂μ) =
      -(S.ρScri ^ 2) * ∫ σ : UnitSphere2, (deriv (fun s ↦ ψ s S.ρScri σ) τ₀) ^ 2 ∂μ := by
    rw [intervalIntegral.integral_congr_ae (hae_good.mono fun ρ hρ hI ↦ hde_int_eq ρ (hρ hI)),
      intervalIntegral.integral_neg, hftc,
      show (∫ σ : UnitSphere2, jρ (0, σ) ∂μ) = 0 by simp [jρ],
      show (∫ σ : UnitSphere2, jρ (S.ρScri, σ) ∂μ) = S.ρScri ^ 2 * ∫ σ : UnitSphere2,
        (deriv (fun s ↦ ψ s S.ρScri σ) τ₀) ^ 2 ∂μ by
        simp only [jρ, stationaryRadialFlux_at_scri hHScri hGScri, integral_const_mul],
      sub_zero]; ring
  rw [hE_eq, ← hRHS_eq]; exact houter

/-- Monotonicity of stationary conformal energy (`deriv ≤ 0`)
(`eq:stationary-energy-decay-updated`). -/
theorem deriv_stationaryEnergy_nonpos {p : ℕ} (hp : 3 ≤ p) {S : StationaryScriCompactification}
    {ψ : SphField} {τ₀ : ℝ} {V : Set ℝ} {W : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hIccV : Icc 0 S.ρScri ⊆ V) (hΩ : ContDiffOn ℝ 2 S.Ω V)
    (hL0 : ∀ ρ ∈ V, stationaryL S.Ω ρ ≠ 0) (hH : ContDiffOn ℝ 1 S.H V)
    (hReg : ∃ A : ℝ → ℝ, ContinuousOn A (Icc 0 S.ρScri) ∧
      ∀ ρ ∈ Ioo 0 S.ρScri, A ρ = (1 - (S.H ρ) ^ 2) / stationaryG S.Ω ρ)
    (hW : IsOpen W) (hW_mem : {τ₀} ×ˢ Icc 0 S.ρScri ⊆ W)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) (W ×ˢ Set.univ))
    (hpde : ∀ ρ ∈ Ioo 0 S.ρScri, ∀ σ : UnitSphere2,
      stationaryConformalWaveLHS p S.Ω S.H ψ τ₀ ρ σ = 0)
    (hHScri : S.H S.ρScri = 1) (hGScri : stationaryG S.Ω S.ρScri = 0) :
    deriv (stationaryEnergy p S ψ) τ₀ ≤ 0 := by
  rw [(hasDerivAt_stationaryEnergy hp hV hIccV hΩ hL0 hH hReg hW hW_mem hψ hpde hHScri
    hGScri).deriv]
  have hint : 0 ≤ ∫ σ : UnitSphere2,
      (deriv (fun s ↦ ψ s S.ρScri σ) τ₀) ^ 2 ∂riemannianVolume (𝓡 2) UnitSphere2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  nlinarith [sq_nonneg S.ρScri, hint]

/-- Integrated stationary conformal energy balance (`eq:integrated-energy-decay-updated`). -/
theorem stationaryEnergy_sub_eq_neg_flux {p : ℕ} (hp : 3 ≤ p) {S : StationaryScriCompactification}
    {ψ : SphField} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) {V : Set ℝ} {W : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hIccV : Icc 0 S.ρScri ⊆ V) (hΩ : ContDiffOn ℝ 2 S.Ω V)
    (hL0 : ∀ ρ ∈ V, stationaryL S.Ω ρ ≠ 0) (hH : ContDiffOn ℝ 1 S.H V)
    (hReg : ∃ A : ℝ → ℝ, ContinuousOn A (Icc 0 S.ρScri) ∧
      ∀ ρ ∈ Ioo 0 S.ρScri, A ρ = (1 - (S.H ρ) ^ 2) / stationaryG S.Ω ρ)
    (hW : IsOpen W) (hW_mem : Icc τ₁ τ₂ ×ˢ Icc 0 S.ρScri ⊆ W)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) (W ×ˢ Set.univ))
    (hpde : ∀ s ∈ Icc τ₁ τ₂, ∀ ρ ∈ Ioo 0 S.ρScri, ∀ σ : UnitSphere2,
      stationaryConformalWaveLHS p S.Ω S.H ψ s ρ σ = 0)
    (hHScri : S.H S.ρScri = 1) (hGScri : stationaryG S.Ω S.ρScri = 0) :
    stationaryEnergy p S ψ τ₂ = stationaryEnergy p S ψ τ₁ -
      S.ρScri ^ 2 * ∫ s in τ₁..τ₂, ∫ σ : UnitSphere2,
        (deriv (fun u ↦ ψ u S.ρScri σ) s) ^ 2 ∂riemannianVolume (𝓡 2) UnitSphere2 := by
  let μ := riemannianVolume (𝓡 2) UnitSphere2
  have hderiv : ∀ s ∈ uIcc τ₁ τ₂, HasDerivAt (stationaryEnergy p S ψ)
      (-(S.ρScri ^ 2) * ∫ σ : UnitSphere2, (deriv (fun u ↦ ψ u S.ρScri σ) s) ^ 2 ∂μ) s :=
    fun s hs ↦ hasDerivAt_stationaryEnergy hp hV hIccV hΩ hL0 hH hReg hW
      (fun q hq ↦ hW_mem ⟨Set.mem_singleton_iff.mp hq.1 ▸ uIcc_of_le hτ ▸ hs, hq.2⟩)
      hψ (hpde s (uIcc_of_le hτ ▸ hs)) hHScri hGScri
  have hψτ_c0 := (contMDiffOn_slice_deriv_fst (n := 2) (m := 1) (by norm_num) hW hψ).continuousOn
  have hf_cont : ContinuousOn
      (fun q : ℝ × UnitSphere2 ↦ (deriv (fun u ↦ ψ u S.ρScri q.2) q.1) ^ 2)
      (Icc τ₁ τ₂ ×ˢ Set.univ) :=
    (hψτ_c0.comp (((continuous_fst.prodMk continuous_const).prodMk continuous_snd).continuousOn
      (s := Icc τ₁ τ₂ ×ˢ Set.univ))
      fun q hq ↦ ⟨hW_mem ⟨hq.1, right_mem_Icc.mpr S.hρScri_pos.le⟩, Set.mem_univ _⟩).pow 2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuousOn_integral_sphere isCompact_Icc hf_cont).const_mul
      (-(S.ρScri ^ 2))).intervalIntegrable_of_Icc hτ)
  rw [intervalIntegral.integral_const_mul] at hftc; linarith

/-- Stationary conformal energy is monotone non-increasing
(`eq:integrated-energy-decay-updated`). -/
theorem stationaryEnergy_antitone {p : ℕ} (hp : 3 ≤ p) {S : StationaryScriCompactification}
    {ψ : SphField} {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) {V : Set ℝ} {W : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hIccV : Icc 0 S.ρScri ⊆ V) (hΩ : ContDiffOn ℝ 2 S.Ω V)
    (hL0 : ∀ ρ ∈ V, stationaryL S.Ω ρ ≠ 0) (hH : ContDiffOn ℝ 1 S.H V)
    (hReg : ∃ A : ℝ → ℝ, ContinuousOn A (Icc 0 S.ρScri) ∧
      ∀ ρ ∈ Ioo 0 S.ρScri, A ρ = (1 - (S.H ρ) ^ 2) / stationaryG S.Ω ρ)
    (hW : IsOpen W) (hW_mem : Icc τ₁ τ₂ ×ˢ Icc 0 S.ρScri ⊆ W)
    (hψ : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) 𝓘(ℝ) 2
      (fun q : (ℝ × ℝ) × UnitSphere2 ↦ ψ q.1.1 q.1.2 q.2) (W ×ˢ Set.univ))
    (hpde : ∀ s ∈ Icc τ₁ τ₂, ∀ ρ ∈ Ioo 0 S.ρScri, ∀ σ : UnitSphere2,
      stationaryConformalWaveLHS p S.Ω S.H ψ s ρ σ = 0)
    (hHScri : S.H S.ρScri = 1) (hGScri : stationaryG S.Ω S.ρScri = 0) :
    stationaryEnergy p S ψ τ₂ ≤ stationaryEnergy p S ψ τ₁ := by
  rw [stationaryEnergy_sub_eq_neg_flux hp hτ hV hIccV hΩ hL0 hH hReg hW hW_mem hψ hpde hHScri
    hGScri]
  have hint : 0 ≤ ∫ s in τ₁..τ₂, ∫ σ : UnitSphere2,
      (deriv (fun u ↦ ψ u S.ρScri σ) s) ^ 2 ∂riemannianVolume (𝓡 2) UnitSphere2 :=
    intervalIntegral.integral_nonneg hτ fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  nlinarith [sq_nonneg S.ρScri, hint]

end StationaryEnergyBalance

/-! ### 4. Time-Translated Hyperboloids / Poincaré Ball (Sec. III.D) -/

section PoincareBall

/-- Defining hyperboloid relation `(τ - t)² - r² = R²` for `t = τ + h(r)`. -/
theorem poincare_hyperboloid_eq (R τ r : ℝ) :
    (τ - (τ + poincareHeight R r)) ^ 2 - r ^ 2 = R ^ 2 := by
  rw [poincareHeight_apply, sub_add_cancel_left, neg_sq, sq_sqrt (by positivity)]; ring

/-- Areal radius `stationaryRadius (poincareOmega R) = poincareRadius R`. -/
theorem stationaryRadius_poincareOmega (R ρ : ℝ) :
    stationaryRadius (poincareOmega R) ρ = poincareRadius R ρ := by
  rw [stationaryRadius_apply, poincareOmega_apply, poincareRadius_apply]
  by_cases hR : R = 0
  · simp [hR]
  · by_cases hρ : 1 - ρ ^ 2 = 0 <;> [simp [hρ]; field_simp [hR, hρ]]

private theorem one_sub_sq_ne_zero_of_abs_ne_one {ρ : ℝ} (hρ : |ρ| ≠ 1) : 1 - ρ ^ 2 ≠ 0 :=
  fun h ↦ hρ (by simpa [abs_eq zero_le_one] using sq_eq_one_iff.mp (by linarith))

private theorem one_sub_sq_pos_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  obtain ⟨_, _⟩ := abs_lt.mp hρ; nlinarith

/-- Derivative of `poincareRadius R` (`eq:r_of_rho`). -/
theorem hasDerivAt_poincareRadius (R : ℝ) {ρ : ℝ} (hρ : |ρ| ≠ 1) :
    HasDerivAt (poincareRadius R) (2 * R * (1 + ρ ^ 2) / (1 - ρ ^ 2) ^ 2) ρ := by
  have hden := one_sub_sq_ne_zero_of_abs_ne_one hρ
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * R * x) (2 * R) ρ := by
    simpa using (hasDerivAt_id ρ).const_mul (2 * R)
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * ρ)) ρ := by
    simpa using (hasDerivAt_const ρ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 ρ)
  rw [poincareRadius_def]; refine (h1.fun_div h2 hden).congr_deriv ?_; field_simp [hden]; ring

/-- Derivative of `poincareOmega R`. -/
theorem hasDerivAt_poincareOmega (R ρ : ℝ) : HasDerivAt (poincareOmega R) (-ρ / R) ρ := by
  have h : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) / (2 * R)) ((0 - 2 * ρ) / (2 * R)) ρ := by
    simpa using ((hasDerivAt_const ρ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 ρ)).div_const (2 * R)
  refine (h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ poincareOmega_apply R x)).congr_deriv ?_
  by_cases hR : R = 0 <;> [simp [hR]; (field_simp [hR]; ring)]

/-- Radial metric factor `stationaryL (poincareOmega R) = poincareL R` (`eq:r_of_rho`). -/
theorem stationaryL_poincareOmega (R ρ : ℝ) :
    stationaryL (poincareOmega R) ρ = poincareL R ρ := by
  rw [stationaryL_apply, (hasDerivAt_poincareOmega R ρ).deriv,
    poincareOmega_apply, poincareL_apply]
  by_cases hR : R = 0 <;> [simp [hR]; (field_simp [hR]; ring)]

/-- Radial derivative `stationaryG (poincareOmega R) = poincareG R` (`eq:r_of_rho`). -/
theorem stationaryG_poincareOmega (R ρ : ℝ) :
    stationaryG (poincareOmega R) ρ = poincareG R ρ := by
  rw [stationaryG_apply, poincareOmega_apply, stationaryL_poincareOmega, poincareL_apply,
    poincareG_apply]
  by_cases hR : R = 0 <;> [simp [hR]; field_simp [hR]]

/-- Hyperboloidal height in compactified coordinate `h(r(ρ)) = R (1 + ρ²) / (1 - ρ²)`
(`eq:h_of_r`). -/
theorem poincareHeight_poincareRadius {R ρ : ℝ} (hR : 0 < R) (hρ : |ρ| < 1) :
    poincareHeight R (poincareRadius R ρ) = poincareHeightRho R ρ := by
  have h1ρ := one_sub_sq_pos_of_abs_lt_one hρ
  rw [poincareHeight_apply, poincareRadius_apply, poincareHeightRho_apply,
    show R ^ 2 + (2 * R * ρ / (1 - ρ ^ 2)) ^ 2 = (R * (1 + ρ ^ 2) / (1 - ρ ^ 2)) ^ 2 by
      field_simp [h1ρ.ne']; ring,
    sqrt_sq (by positivity)]

/-- Derivative of the height function `h(r) = √(R² + r²)`. -/
theorem hasDerivAt_poincareHeight {R : ℝ} (hR : R ≠ 0) (r : ℝ) :
    HasDerivAt (poincareHeight R) (r / poincareHeight R r) r := by
  have hd : HasDerivAt (fun x : ℝ ↦ R ^ 2 + x ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_const r (R ^ 2)).fun_add (hasDerivAt_pow 2 r)
  refine ((hd.sqrt (by positivity)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ poincareHeight_apply R x)).congr_deriv ?_
  rw [poincareHeight_apply]; field_simp [sqrt_ne_zero'.mpr (by positivity : 0 < R ^ 2 + r ^ 2)]

/-- Boost function `H(ρ) = dh/dr (r(ρ)) = 2ρ / (1 + ρ²)` (`eq:h_of_r`). -/
theorem deriv_poincareHeight_poincareRadius_eq_poincareH {R ρ : ℝ} (hR : 0 < R) (hρ : |ρ| < 1) :
    deriv (poincareHeight R) (poincareRadius R ρ) = poincareH ρ := by
  have h1ρ := one_sub_sq_pos_of_abs_lt_one hρ
  rw [(hasDerivAt_poincareHeight hR.ne' _).deriv, poincareHeight_poincareRadius hR hρ,
    poincareRadius_apply, poincareHeightRho_apply, poincareH_apply]
  field_simp [hR.ne', h1ρ.ne']

/-- Poincaré-ball `(τ, ρ)`-metric block (`eq:conformal_metric_final`). -/
theorem stationaryMetricBlock_poincare {R ρ : ℝ} (hR : R ≠ 0) (hρ : |ρ| ≠ 1) :
    stationaryMetricBlock (poincareG R) poincareH (poincareL R) ρ =
      !![-(poincareOmega R ρ) ^ 2, -(ρ / R); -(ρ / R), 1] := by
  have hden := one_sub_sq_ne_zero_of_abs_ne_one hρ
  ext i j; fin_cases i <;> fin_cases j
  · change stationaryMetricBlock (poincareG R) poincareH (poincareL R) ρ 0 0 =
        -(poincareOmega R ρ) ^ 2
    rw [stationaryMetricBlock_apply_zero_zero, poincareG_apply, poincareL_apply,
      poincareOmega_apply]; field_simp [hR, hden]
  · change stationaryMetricBlock (poincareG R) poincareH (poincareL R) ρ 0 1 = -(ρ / R)
    rw [stationaryMetricBlock_apply_zero_one, poincareH_apply, poincareL_apply]
    field_simp [hR, hden]
  · change stationaryMetricBlock (poincareG R) poincareH (poincareL R) ρ 1 0 = -(ρ / R)
    rw [stationaryMetricBlock_apply_one_zero, poincareH_apply, poincareL_apply]
    field_simp [hR, hden]
  · change stationaryMetricBlock (poincareG R) poincareH (poincareL R) ρ 1 1 = 1
    rw [stationaryMetricBlock_apply_one_one, poincareG_apply, poincareH_apply, poincareL_apply]
    field_simp [hR, hden]; ring

/-- Pullback of the Minkowski metric by `poincareToMinkowski R` equals
`Ω⁻² g_{\mathrm{Poincaré}}` on the unit ball `‖χ‖ < 1`. -/
theorem poincareToMinkowski_pullback_metric {R : ℝ} (hR : 0 < R) {p : Sp4} (hp : ‖p.2‖ < 1)
    (u v : Sp4) :
    (poincareOmega R ‖p.2‖) ^ 2 *
        minkowskiMetric (poincareToMinkowski R p)
          (fderiv ℝ (poincareToMinkowski R) p u) (fderiv ℝ (poincareToMinkowski R) p v) =
      poincareConformalMetric R hR p u v := by
  let d : ℝ := 1 - ‖p.2‖ ^ 2
  have hd : 0 < d := by nlinarith [norm_nonneg p.2]
  have hd0 : d ≠ 0 := hd.ne'; have hR0 : R ≠ 0 := hR.ne'
  let L : Sp4 →L[ℝ] ℝ := (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3)
  have hden : HasFDerivAt (fun q : Sp4 ↦ 1 - ‖q.2‖ ^ 2) (-((2 : ℝ) • L)) p := by
    simpa [two_smul, L] using (hasFDerivAt_const (1 : ℝ) p).fun_sub hasFDerivAt_snd.norm_sq
  have hα : HasFDerivAt (fun q : Sp4 ↦ 2 * R / (1 - ‖q.2‖ ^ 2)) ((4 * R / d ^ 2) • L) p := by
    refine ((((hasFDerivAt_inv hd0).comp p hden).const_mul (2 * R)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by
        dsimp only [Function.comp_def]; rw [div_eq_mul_inv])).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ ?_)
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      neg_apply, smul_apply, ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul]
    field_simp [hd0]; ring
  have hH : HasFDerivAt (fun q : Sp4 ↦ poincareHeightRho R ‖q.2‖) ((4 * R / d ^ 2) • L) p := by
    refine (((hasFDerivAt_const (-R) p).fun_add hα).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp)
        fun q (hq : ‖q.2‖ < 1) ↦ ?_)).congr_fderiv (by simp)
    have hq0 : 1 - ‖q.2‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg q.2]
    rw [poincareHeightRho_apply]; field_simp [hq0]; ring
  let DF : Sp4 →L[ℝ] Sp4 :=
    (ContinuousLinearMap.fst ℝ ℝ Space3 + (4 * R / d ^ 2) • L).prod
      (((4 * R / d ^ 2) • L).smulRight p.2 + (2 * R / d) • ContinuousLinearMap.snd ℝ ℝ Space3)
  have hf : HasFDerivAt (poincareToMinkowski R) DF p := by
    rw [poincareToMinkowski_def]
    exact (hasFDerivAt_fst.fun_add hH).prodMk
      ((hα.fun_smul hasFDerivAt_snd).congr_fderiv (add_comm _ _))
  have hdf (w : Sp4) : fderiv ℝ (poincareToMinkowski R) p w =
      (w.1 + (4 * R / d ^ 2) * ⟪p.2, w.2⟫_ℝ,
        ((4 * R / d ^ 2) * ⟪p.2, w.2⟫_ℝ) • p.2 + (2 * R / d) • w.2) := by
    rw [hf.fderiv]; simp [DF, L, innerSL_apply_apply, smul_eq_mul]
  let q := poincareToMinkowski R p
  let u' : TangentSpace 𝓘(ℝ, Sp4) q := fderiv ℝ (poincareToMinkowski R) p u
  let v' : TangentSpace 𝓘(ℝ, Sp4) q := fderiv ℝ (poincareToMinkowski R) p v
  let ut : TangentSpace 𝓘(ℝ, Sp4) p := u
  let vt : TangentSpace 𝓘(ℝ, Sp4) p := v
  change (poincareOmega R ‖p.2‖) ^ 2 * minkowskiMetric q u' v' =
    poincareConformalMetric R hR p ut vt
  rw [minkowskiMetric_apply, poincareConformalMetric_apply]
  simp only [u', v', ut, vt, hdf u, hdf v, poincareOmega_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm v.2 p.2, real_inner_comm u.2 p.2]
  rw [show ‖p.2‖ ^ 2 = 1 - d by dsimp [d]; ring]; field_simp [hR0, hd0]; ring

/-- The Poincaré-ball conformal metric is globally Lorentzian of signature `(3, 1)` on `Sp4`
(smooth and nondegenerate across `ℐ⁺` at `‖χ‖ = 1` where `Ω = 0`). -/
theorem isLorentzianMetric_poincareConformalMetric (R : ℝ) (hR : 0 < R) :
    IsLorentzianMetric 3 (poincareConformalMetric R hR) := by
  refine isLorentzianMetric_of_signature_eq (x₀ := (0 : Sp4)) ?_
  let Q : QuadraticForm ℝ Sp4 :=
    (poincareConformalMetric R hR (0 : Sp4)).toBilinForm.toQuadraticMap
  let A : Submodule ℝ Sp4 := Submodule.snd ℝ ℝ Space3
  let B : Submodule ℝ Sp4 := Submodule.fst ℝ ℝ Space3
  have hQ_eq (v : Sp4) : Q v = -(1 / (2 * R)) ^ 2 * v.1 ^ 2 + ‖v.2‖ ^ 2 := by
    let vt : TangentSpace 𝓘(ℝ, Sp4) (0 : Sp4) := v
    change poincareConformalMetric R hR (0 : Sp4) vt vt = _
    rw [poincareConformalMetric_apply, poincareOmega_apply, real_inner_self_eq_norm_sq]
    simp only [Prod.snd_zero, norm_zero, zero_pow two_ne_zero, sub_zero, inner_zero_left,
      mul_zero, vt]; ring
  have hAB : IsCompl B A := Submodule.isCompl_fst_snd ℝ ℝ Space3
  have hA_pos : (Q.restrict A).PosDef := fun ⟨v, hv⟩ hvne ↦ by
    have hv1 : v.1 = 0 := (Submodule.mem_snd_iff).1 hv
    change 0 < Q v; rw [hQ_eq, hv1]
    simp [sq_pos_iff.mpr (norm_ne_zero_iff.mpr fun h0 ↦ hvne (Subtype.ext (Prod.ext hv1 h0)))]
  have hB_le : ∀ v ∈ B, Q v ≤ 0 := fun v hv ↦ by
    rw [hQ_eq, (Submodule.mem_fst_iff).1 hv, norm_zero, zero_pow (by norm_num), add_zero, neg_mul]
    exact neg_nonpos.mpr (by positivity)
  have hB_pos : ((-Q).restrict B).PosDef := fun ⟨v, hv⟩ hvne ↦ by
    have hv2 : v.2 = 0 := (Submodule.mem_fst_iff).1 hv
    have hv1 : v.1 ≠ 0 := fun h0 ↦ hvne (Subtype.ext (Prod.ext h0 hv2))
    change 0 < -Q v
    rw [hQ_eq, hv2, norm_zero, zero_pow (by norm_num), add_zero, neg_mul, neg_neg]; positivity
  have hA_le : ∀ v ∈ A, 0 ≤ Q v := fun v hv ↦ by rw [hQ_eq, (Submodule.mem_snd_iff).1 hv]; simp
  let eA : Space3 ≃ₗ[ℝ] A :=
    { toFun := fun x ↦ ⟨(0, x), (Submodule.mem_snd_iff).2 rfl⟩, invFun := fun y ↦ y.1.2,
      left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨_, hy⟩ ↦ Subtype.ext (Prod.ext ((Submodule.mem_snd_iff).1 hy).symm rfl),
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (add_zero _).symm rfl),
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (smul_zero _).symm rfl) }
  let eB : ℝ ≃ₗ[ℝ] B :=
    { toFun := fun r ↦ ⟨(r, 0), (Submodule.mem_fst_iff).2 rfl⟩, invFun := fun x ↦ x.1.1,
      left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨_, hx⟩ ↦ Subtype.ext (Prod.ext rfl ((Submodule.mem_fst_iff).1 hx).symm),
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero _).symm),
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (smul_zero _).symm) }
  exact Prod.ext
    ((ContMDiffNondegenerateMetric.signature_fst (poincareConformalMetric R hR) 0).trans
      ((QuadraticForm.sigPos_eq_finrank_of_isCompl_of_posDef Q hAB.symm hA_pos hB_le).trans
        (by rw [← eA.finrank_eq, finrank_euclideanSpace_fin])))
    ((ContMDiffNondegenerateMetric.signature_snd (poincareConformalMetric R hR) 0).trans
      ((QuadraticForm.sigNeg_eq_finrank_of_isCompl_of_negDef Q hAB hB_pos hA_le).trans
        (by rw [← eB.finrank_eq, Module.finrank_self])))

/-- Explicit Ricci potential `Ω⁻³ □_η Ω = -2(1 - ρ²)(3 + ρ²) / (1 + ρ²)³` (`eq:Ricci_scalar`). -/
theorem stationaryRicciTerm_poincareOmega {R ρ : ℝ} (hR : R ≠ 0) (hρ : ρ ≠ 0) :
    stationaryRicciTerm (poincareOmega R) ρ =
      -(2 * (1 - ρ ^ 2) * (3 + ρ ^ 2) / (1 + ρ ^ 2) ^ 3) := by
  have hpos : 1 + ρ ^ 2 ≠ 0 := by positivity
  have hev : (fun s ↦ (s ^ 2 / stationaryL (poincareOmega R) s) * deriv (poincareOmega R) s) =
      fun s ↦ -2 * s ^ 3 / (1 + s ^ 2) := funext fun s ↦ by
    rw [stationaryL_poincareOmega, poincareL_apply, (hasDerivAt_poincareOmega R s).deriv]
    field_simp [hR, (by positivity : 1 + s ^ 2 ≠ 0)]
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * ρ) ρ := by
    simpa using (hasDerivAt_const ρ (1 : ℝ)).fun_add (hasDerivAt_pow 2 ρ)
  have hd : HasDerivAt (fun s : ℝ ↦ -2 * s ^ 3 / (1 + s ^ 2))
      (-(2 * ρ ^ 2 * (3 + ρ ^ 2) / (1 + ρ ^ 2) ^ 2)) ρ := by
    refine (((hasDerivAt_pow 3 ρ).const_mul (-2 : ℝ)).fun_div hden hpos).congr_deriv ?_
    field_simp [hpos]; ring
  rw [stationaryRicciTerm_apply, hev, hd.deriv, poincareOmega_apply, stationaryL_poincareOmega,
    poincareL_apply]; field_simp [hR, hρ, hpos]

/-- Equivalence between `poincareWaveLHS` and `L² · stationaryConformalWaveLHS`
(`eq:poincare_equation`). -/
theorem poincareWaveLHS_eq_mul_stationaryConformalWaveLHS {p : ℕ} (hp : 3 ≤ p) {R : ℝ}
    (ψ : SphField) {τ ρ : ℝ} {σ : UnitSphere2} (hR : R ≠ 0) (hρ : ρ ≠ 0) (hρ1 : |ρ| ≠ 1) :
    poincareWaveLHS p R ψ τ ρ σ =
      (poincareL R ρ) ^ 2 * stationaryConformalWaveLHS p (poincareOmega R) poincareH ψ τ ρ σ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have h1ρ := one_sub_sq_ne_zero_of_abs_ne_one hρ1
  have h1pρ : 1 + ρ ^ 2 ≠ 0 := by positivity
  have hden2 : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * ρ) ρ := by
    simpa using (hasDerivAt_const ρ (1 : ℝ)).fun_add (hasDerivAt_pow 2 ρ)
  have hH_deriv : deriv (fun r ↦ r ^ 2 * poincareH r) ρ =
      2 * ρ ^ 2 * (3 + ρ ^ 2) / (1 + ρ ^ 2) ^ 2 := by
    have hd : HasDerivAt (fun r : ℝ ↦ 2 * r ^ 3 / (1 + r ^ 2))
        (2 * ρ ^ 2 * (3 + ρ ^ 2) / (1 + ρ ^ 2) ^ 2) ρ := by
      refine (((hasDerivAt_pow 3 ρ).const_mul (2 : ℝ)).fun_div hden2 h1pρ).congr_deriv ?_
      field_simp [h1pρ]; ring
    rw [show (fun r : ℝ ↦ r ^ 2 * poincareH r) = fun r ↦ 2 * r ^ 3 / (1 + r ^ 2) from
      funext fun r ↦ by rw [poincareH_apply]; ring, hd.deriv]
  have hG_deriv : deriv (fun r ↦ r ^ 2 * stationaryG (poincareOmega R) r) ρ =
      -(ρ * (1 - ρ ^ 2) * (2 * ρ ^ 4 + 3 * ρ ^ 2 - 1) / (R * (1 + ρ ^ 2) ^ 2)) := by
    have hnum : HasDerivAt (fun r : ℝ ↦ r ^ 2 * (1 - r ^ 2) ^ 2)
        (2 * ρ * (1 - ρ ^ 2) ^ 2 + ρ ^ 2 * (2 * (1 - ρ ^ 2) * (-(2 * ρ)))) ρ := by
      simpa using (hasDerivAt_pow 2 ρ).fun_mul
        (((hasDerivAt_const ρ (1 : ℝ)).fun_sub (hasDerivAt_pow 2 ρ)).fun_pow 2)
    have hd : HasDerivAt (fun r : ℝ ↦ r ^ 2 * (1 - r ^ 2) ^ 2 / (2 * R * (1 + r ^ 2)))
        (-(ρ * (1 - ρ ^ 2) * (2 * ρ ^ 4 + 3 * ρ ^ 2 - 1) / (R * (1 + ρ ^ 2) ^ 2))) ρ := by
      refine (hnum.fun_div (hden2.const_mul (2 * R))
        (mul_ne_zero (mul_ne_zero two_ne_zero hR) h1pρ)).congr_deriv ?_
      field_simp [hR, h1pρ]; ring
    rw [show (fun r : ℝ ↦ r ^ 2 * stationaryG (poincareOmega R) r) =
        fun r ↦ r ^ 2 * (1 - r ^ 2) ^ 2 / (2 * R * (1 + r ^ 2)) from
      funext fun r ↦ by rw [stationaryG_poincareOmega, poincareG_apply]; ring, hd.deriv]
  rw [stationaryConformalWaveLHS_apply, stationaryBoxSpherical_apply, stationaryG_poincareOmega,
    stationaryL_poincareOmega, stationaryRicciTerm_poincareOmega hR hρ, hH_deriv, hG_deriv,
    poincareWaveLHS_apply, poincareG_apply, poincareH_apply, poincareL_apply, poincareOmega_apply]
  field_simp [hR, hρ, h1ρ, h1pρ]; ring

/-- Retarded null coordinate `u = t - r` in Poincaré-ball coordinates (`eqn:hyp_full_chars`). -/
theorem poincareRetardedU_eq (R τ : ℝ) {ρ : ℝ} (hρ : |ρ| ≠ 1) :
    (τ + poincareHeightRho R ρ) - poincareRadius R ρ = poincareRetardedU R τ ρ := by
  have h1p : 1 + ρ ≠ 0 := fun h ↦ hρ (by rw [show ρ = -1 by linarith]; simp)
  have h1m : 1 - ρ ≠ 0 := fun h ↦ hρ (by rw [show ρ = 1 by linarith]; simp)
  rw [poincareHeightRho_apply, poincareRadius_apply, poincareRetardedU_apply]
  field_simp [h1p, h1m, one_sub_sq_ne_zero_of_abs_ne_one hρ]; ring

/-- Advanced null coordinate `v = t + r` in Poincaré-ball coordinates (`eqn:hyp_full_chars`). -/
theorem poincareAdvancedV_eq (R τ : ℝ) {ρ : ℝ} (hρ : |ρ| ≠ 1) :
    (τ + poincareHeightRho R ρ) + poincareRadius R ρ = poincareAdvancedV R τ ρ := by
  have h1p : 1 + ρ ≠ 0 := fun h ↦ hρ (by rw [show ρ = -1 by linarith]; simp)
  have h1m : 1 - ρ ≠ 0 := fun h ↦ hρ (by rw [show ρ = 1 by linarith]; simp)
  rw [poincareHeightRho_apply, poincareRadius_apply, poincareAdvancedV_apply]
  field_simp [h1p, h1m, one_sub_sq_ne_zero_of_abs_ne_one hρ]; ring

/-- Outgoing Poincaré-ball radial characteristic speed (`eq:stationary_chars`). -/
theorem stationarySpeedPlus_poincare {R ρ : ℝ} (hR : R ≠ 0) (hρ : ρ ≠ 1) :
    stationarySpeedPlus (poincareG R) poincareH ρ = poincareSpeedPlus R ρ := by
  have h1m : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  have h1p : 1 + ρ ^ 2 ≠ 0 := by positivity
  rw [stationarySpeedPlus_apply, show 1 - poincareH ρ = (1 - ρ) ^ 2 / (1 + ρ ^ 2) by
    rw [poincareH_apply]; field_simp [h1p]; ring, poincareG_apply, poincareSpeedPlus_apply]
  field_simp [hR, h1p, h1m]; ring

/-- Ingoing Poincaré-ball radial characteristic speed (`eq:stationary_chars`). -/
theorem stationarySpeedMinus_poincare {R ρ : ℝ} (hR : R ≠ 0) (hρ : ρ ≠ -1) :
    stationarySpeedMinus (poincareG R) poincareH ρ = poincareSpeedMinus R ρ := by
  have h1p : 1 + ρ ≠ 0 := fun h ↦ hρ (by linarith)
  have h1sq : 1 + ρ ^ 2 ≠ 0 := by positivity
  rw [stationarySpeedMinus_apply, show 1 + poincareH ρ = (1 + ρ) ^ 2 / (1 + ρ ^ 2) by
    rw [poincareH_apply]; field_simp [h1sq]; ring, poincareG_apply, poincareSpeedMinus_apply]
  field_simp [hR, h1sq, h1p]; ring

/-- Outgoing characteristic speed at future null infinity `ρ = 1` (`eq:stationary_chars`). -/
theorem poincareSpeedPlus_at_scri (R : ℝ) : poincareSpeedPlus R 1 = 2 / R := by
  rw [poincareSpeedPlus_apply]; by_cases hR : R = 0 <;> [simp [hR]; (field_simp [hR]; ring)]

/-- Ingoing characteristic speed at future null infinity `ρ = 1` vanishes
(`eq:stationary_chars`). -/
theorem poincareSpeedMinus_at_scri (R : ℝ) : poincareSpeedMinus R 1 = 0 := by
  simp [poincareSpeedMinus_apply]

end PoincareBall

end Papers.arxiv_2608_08863
