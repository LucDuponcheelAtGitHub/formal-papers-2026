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
public import PaperLib.Geometry.PseudoRiemannian.ConformalRescale
public import Papers.arxiv_2608_08863.Defs
import PaperLib.Geometry.Riemannian.SphereLaplacian
import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Riesz
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Homothetic Hyperboloidal Coordinates and Energy Balance

Formalization of Section IV ("Homothetic hyperboloidal coordinates") of `arXiv:2608.08863v1` under
standard Lean axioms:
- Dilatation flow invariants, homothetic time reparametrization, Milne comparison, inverse map,
  conformal pullback, static de Sitter Lorentzian signature, Killing vector field `∂_τ`, null
  coordinates, Bondi cut, and radial characteristic speeds.
- Exact Levi-Civita geometry of the homothetic conformal metric (`R[g] = 12`), conformal wave
  operator in spherical coordinates, and equivalence with the Minkowski focusing semilinear wave
  equation on the future light cone.
- Divergence form of the homothetic wave equation, time-dependent source term `s` (vanishing for
  `p = 3` and nonnegative for odd `p ≥ 3`), local conservation law with source, boundary fluxes,
  global differential and integrated energy balance, cubic energy monotonicity, and non-monotonicity
  for odd `p ≥ 5`.
-/

public section
noncomputable section
namespace Papers.arxiv_2608_08863
open Bundle CovariantDerivative FiberBundle InnerProductSpace Laplacian Manifold MeasureTheory
  Metric Real Set TauCeti
open TauCeti.Manifold
open scoped ContDiff Gradient InnerProductSpace Manifold Topology

private local instance instFactFinrankSpace3_hh : Fact (Module.finrank ℝ Space3 = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2
local notation "SphField" => ℝ → ℝ → UnitSphere2 → ℝ
local notation "Sp4" => ℝ × Space3

/-! ### 1. Dilatation Flow, Milne Comparison, Inverse Map, and Conformal Geometry -/

/-- Positive scalings preserve the open future timelike cone `TauCeti.futureCone Space3`. -/
theorem smul_mem_futureLightCone {c : ℝ} (hc : 0 < c) {p : Sp4}
    (hp : p ∈ TauCeti.futureCone Space3) : c • p ∈ TauCeti.futureCone Space3 := by
  rw [TauCeti.mem_futureCone] at hp ⊢; change ‖c • p.2‖ < c * p.1
  rw [norm_smul, Real.norm_of_nonneg hc.le]; exact mul_lt_mul_of_pos_left hp hc

private lemma minkowskiMetric_eval (p u v : Sp4) :
    minkowskiMetric p u v = -(u.1 * v.1) + ⟪u.2, v.2⟫_ℝ := minkowskiMetric_apply p u v

private lemma homotheticConformalMetric_eval (p u v : Sp4) : homotheticConformalMetric p u v =
    -(1 - ‖p.2‖ ^ 2) * (u.1 * v.1) - ⟪p.2, u.2⟫_ℝ * v.1 - u.1 * ⟪p.2, v.2⟫_ℝ + ⟪u.2, v.2⟫_ℝ :=
  homotheticConformalMetric_apply p u v

private lemma toSpanSingleton_comp (c : ℝ) (f : Sp4 →L[ℝ] ℝ) :
    ContinuousLinearMap.toSpanSingleton ℝ c ∘SL f = c • f :=
  ContinuousLinearMap.ext fun _ ↦ mul_comm _ _

/-- Positive-scaling invariance of the homothetic spatial coordinate `χ = x / t`. -/
theorem homotheticSpatialChi_smul {c : ℝ} (hc : 0 < c) (p : Sp4) :
    homotheticSpatialChi (c • p) = homotheticSpatialChi p := by
  rw [homotheticSpatialChi_apply, homotheticSpatialChi_apply]
  change (c * p.1)⁻¹ • (c • p.2) = p.1⁻¹ • p.2
  rw [mul_inv, smul_smul, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

/-- Positive-scaling invariance of the homothetic compactified radius `ρ = ‖x‖ / t`. -/
theorem homotheticRho_smul {c : ℝ} (hc : 0 < c) (p : Sp4) :
    homotheticRho (c • p) = homotheticRho p := by
  rw [homotheticRho_apply, homotheticRho_apply]; change ‖c • p.2‖ / (c * p.1) = ‖p.2‖ / p.1
  rw [norm_smul, Real.norm_of_nonneg hc.le, mul_div_mul_left _ _ hc.ne']

/-- Equivariance of the homothetic time coordinate `τ` under positive dilatations. -/
theorem homotheticTau_smul {c R : ℝ} (hc : 0 < c) (hR : 0 < R) {p : Sp4} (hp : ‖p.2‖ < p.1) :
    homotheticTau R (c • p) = homotheticTau R p + log c := by
  have hp0 : 0 < p.1 := lt_of_le_of_lt (norm_nonneg _) hp
  have hnum : 0 < p.1 ^ 2 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2]
  have heq : ((c * p.1) ^ 2 - ‖c • p.2‖ ^ 2) / (2 * R * (c * p.1)) =
      ((p.1 ^ 2 - ‖p.2‖ ^ 2) / (2 * R * p.1)) * c := by
    rw [norm_smul, Real.norm_of_nonneg hc.le]; field_simp [hc.ne', hR.ne', hp0.ne']
  rw [homotheticTau_apply, show (c • p).1 = c * p.1 from rfl, show (c • p).2 = c • p.2 from rfl,
    heq, log_mul (div_pos hnum (by positivity)).ne' hc.ne', homotheticTau_apply]

/-- Fréchet derivative of `homotheticSpatialChi` away from `p.1 = 0`. -/
theorem hasFDerivAt_homotheticSpatialChi {p : Sp4} (hp : p.1 ≠ 0) :
    HasFDerivAt homotheticSpatialChi (-(p.1 ^ 2)⁻¹ •
      ((ContinuousLinearMap.fst ℝ ℝ Space3).smulRight p.2) +
        p.1⁻¹ • ContinuousLinearMap.snd ℝ ℝ Space3) p := by
  have h1 : HasFDerivAt (fun q : Sp4 ↦ q.1⁻¹)
      (-(p.1 ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ Space3) p :=
    ((hasFDerivAt_inv hp).comp p hasFDerivAt_fst).congr_fderiv (toSpanSingleton_comp _ _)
  rw [homotheticSpatialChi_def]
  exact (h1.smul hasFDerivAt_snd).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
    simp [add_comm, smul_smul])

/-- The dilatation operator annihilates `χ`: `D(χ) = 0`. -/
theorem fderiv_homotheticSpatialChi_self {p : Sp4} (hp : ‖p.2‖ < p.1) :
    fderiv ℝ homotheticSpatialChi p p = 0 := by
  have hp0 : p.1 ≠ 0 := (lt_of_le_of_lt (norm_nonneg _) hp).ne'
  rw [(hasFDerivAt_homotheticSpatialChi hp0).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_smul, neg_mul]
  have h0 : -((p.1 ^ 2)⁻¹ * p.1) + p.1⁻¹ = 0 := by field_simp [hp0]; ring
  rw [← add_smul, h0, zero_smul]

/-- Fréchet derivative of `homotheticRho` when `p.1 ≠ 0` and `p.2 ≠ 0`. -/
theorem hasFDerivAt_homotheticRho {p : Sp4} (hp1 : p.1 ≠ 0) (hp2 : p.2 ≠ 0) :
    HasFDerivAt homotheticRho
      ((p.1⁻¹ * ‖p.2‖⁻¹) • ((innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3)) -
        (‖p.2‖ / p.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ Space3) p := by
  have hd : HasFDerivAt (fun q : Sp4 ↦ q.1⁻¹)
      (-(p.1 ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ Space3) p :=
    ((hasFDerivAt_inv hp1).comp p hasFDerivAt_fst).congr_fderiv (toSpanSingleton_comp _ _)
  simp_rw [homotheticRho_def, div_eq_mul_inv]
  refine (((TauCeti.hasFDerivAt_norm_of_ne hp2).comp p hasFDerivAt_snd).mul hd).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ ?_)
  simp [smul_eq_mul]; field_simp [hp1]; ring

/-- The dilatation operator annihilates `ρ`: `D(ρ) = 0`. -/
theorem fderiv_homotheticRho_self {p : Sp4} (hp : ‖p.2‖ < p.1) (hp2 : p.2 ≠ 0) :
    fderiv ℝ homotheticRho p p = 0 := by
  have hp1 : p.1 ≠ 0 := (lt_of_le_of_lt (norm_nonneg _) hp).ne'
  rw [(hasFDerivAt_homotheticRho hp1 hp2).fderiv]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst', innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
  field_simp [hp1, norm_ne_zero_iff.mpr hp2]; ring

/-- Fréchet derivative of `homotheticTau R` on the open future light cone. -/
theorem hasFDerivAt_homotheticTau {R : ℝ} (hR : 0 < R) {p : Sp4} (hp : ‖p.2‖ < p.1) :
    HasFDerivAt (homotheticTau R)
      (((p.1 ^ 2 + ‖p.2‖ ^ 2) / (p.1 * (p.1 ^ 2 - ‖p.2‖ ^ 2))) •
          ContinuousLinearMap.fst ℝ ℝ Space3 -
        (2 / (p.1 ^ 2 - ‖p.2‖ ^ 2)) •
          ((innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3))) p := by
  have hp0 : 0 < p.1 := lt_of_le_of_lt (norm_nonneg _) hp
  have hnum : 0 < p.1 ^ 2 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2]
  have h1 : HasFDerivAt (fun q : Sp4 ↦ q.1 ^ 2 - ‖q.2‖ ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ Space3 -
        (2 : ℝ) • ((innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3))) p :=
    ((hasFDerivAt_fst.pow 2).sub
      ((hasStrictFDerivAt_norm_sq p.2).hasFDerivAt.comp p hasFDerivAt_snd)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [smul_eq_mul])
  have h2 : HasFDerivAt (fun q : Sp4 ↦ (2 * R * q.1)⁻¹)
      (-((2 * R * p.1) ^ 2)⁻¹ • ((2 * R) • ContinuousLinearMap.fst ℝ ℝ Space3)) p :=
    ((hasFDerivAt_inv (by positivity : 2 * R * p.1 ≠ 0)).comp p
      ((hasFDerivAt_fst.const_mul (2 * R)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp))).congr_fderiv (toSpanSingleton_comp _ _)
  simp_rw [homotheticTau_def, div_eq_mul_inv]
  refine ((h1.mul h2).log (mul_pos hnum (inv_pos.2 (by positivity))).ne').congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ ?_)
  simp only [Pi.mul_apply, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul]
  field_simp [hR.ne', hp0.ne', hnum.ne']; ring

/-- The dilatation operator acts on `τ` as the unit vector field: `D(τ) = 1`. -/
theorem fderiv_homotheticTau_self {R : ℝ} (hR : 0 < R) {p : Sp4} (hp : ‖p.2‖ < p.1) :
    fderiv ℝ (homotheticTau R) p p = 1 := by
  have hp0 : 0 < p.1 := lt_of_le_of_lt (norm_nonneg _) hp
  have hnum : 0 < p.1 ^ 2 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2]
  rw [(hasFDerivAt_homotheticTau hR hp).fderiv]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
  field_simp [hp0.ne', hnum.ne']; ring

/-- Rescaling the length parameter `R ↦ R e^{-c}` shifts homothetic time `τ ↦ τ + c`. -/
theorem homotheticTau_add_shift {R : ℝ} (hR : 0 < R) {p : Sp4} (hp : ‖p.2‖ < p.1) (c : ℝ) :
    homotheticTau (R * exp (-c)) p = homotheticTau R p + c := by
  have hp0 : 0 < p.1 := lt_of_le_of_lt (norm_nonneg _) hp
  have hnum : 0 < p.1 ^ 2 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2]
  have heq : ((p.1 ^ 2 - ‖p.2‖ ^ 2) / (2 * (R * exp (-c)) * p.1)) =
      ((p.1 ^ 2 - ‖p.2‖ ^ 2) / (2 * R * p.1)) * exp c := by
    rw [exp_neg]; field_simp [hR.ne', hp0.ne']
  rw [homotheticTau_apply, homotheticTau_apply, heq,
    log_mul (div_pos hnum (by positivity)).ne' (exp_pos c).ne', log_exp]

/-- Equivalent form of homothetic time `τ = ln(t (1 - ρ²) / (2 R))`. -/
theorem homotheticTau_eq_log_rho (R : ℝ) {p : Sp4} (hp : p.1 ≠ 0) :
    homotheticTau R p = log (p.1 * (1 - (homotheticRho p) ^ 2) / (2 * R)) := by
  rw [homotheticTau_apply, homotheticRho_apply]; congr 1; field_simp [hp]

/-- Reparametrizations `τ̃ = τ + h(χ)` also satisfy `D(τ̃) = 1`. -/
theorem fderiv_homotheticTau_add_comp_chi {R : ℝ} (hR : 0 < R) {p : Sp4} (hp : ‖p.2‖ < p.1)
    {h : Space3 → ℝ} (hh : DifferentiableAt ℝ h (homotheticSpatialChi p)) :
    fderiv ℝ (fun q : Sp4 ↦ homotheticTau R q + h (homotheticSpatialChi q)) p p = 1 := by
  have hp0 : p.1 ≠ 0 := (lt_of_le_of_lt (norm_nonneg _) hp).ne'
  have hs : HasFDerivAt (fun q : Sp4 ↦ homotheticTau R q + h (homotheticSpatialChi q)) _ p :=
    (hasFDerivAt_homotheticTau hR hp).fun_add
      (hh.hasFDerivAt.comp p (hasFDerivAt_homotheticSpatialChi hp0))
  rw [hs.fderiv, add_apply, ContinuousLinearMap.comp_apply,
    ← (hasFDerivAt_homotheticTau hR hp).fderiv, ← (hasFDerivAt_homotheticSpatialChi hp0).fderiv,
    fderiv_homotheticTau_self hR hp, fderiv_homotheticSpatialChi_self hp, map_zero, add_zero]

/-- In Milne coordinates `(τ_M, ξ, σ)`, `t² - ‖x‖² = τ_M²`. -/
theorem milneCoords_lorentz_sq (τM ξ : ℝ) (σ : UnitSphere2) :
    (milneCoords τM ξ σ).1 ^ 2 - ‖(milneCoords τM ξ σ).2‖ ^ 2 = τM ^ 2 := by
  rw [milneCoords_apply, norm_smul, norm_eq_of_mem_sphere σ, mul_one, Real.norm_eq_abs, sq_abs]
  linear_combination τM ^ 2 * Real.cosh_sq_sub_sinh_sq ξ

/-- Milne coordinates with `τ_M > 0` lie inside `TauCeti.futureCone Space3`. -/
theorem milneCoords_mem_futureLightCone {τM : ℝ} (hτM : 0 < τM) (ξ : ℝ) (σ : UnitSphere2) :
    milneCoords τM ξ σ ∈ TauCeti.futureCone Space3 := by
  rw [TauCeti.mem_futureCone, milneCoords_apply, norm_smul, norm_eq_of_mem_sphere σ, mul_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos hτM]
  refine mul_lt_mul_of_pos_left (lt_of_pow_lt_pow_left₀ 2 (Real.cosh_pos ξ).le ?_) hτM
  rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq ξ]

/-- In Milne coordinates (`τ_M > 0`, `ξ ≥ 0`), `ρ = tanh ξ`. -/
theorem homotheticRho_milneCoords {τM : ℝ} (hτM : 0 < τM) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (σ : UnitSphere2) : homotheticRho (milneCoords τM ξ σ) = tanh ξ := by
  rw [homotheticRho_apply, milneCoords_apply, norm_smul, norm_eq_of_mem_sphere σ, mul_one,
    Real.norm_of_nonneg (mul_nonneg hτM.le (sinh_nonneg_iff.mpr hξ)),
    mul_div_mul_left _ _ hτM.ne', Real.tanh_eq_sinh_div_cosh]

/-- Homothetic time in Milne coordinates: `τ = ln(τ_M / (2 R)) + (1 / 2) ln(1 - tanh² ξ)`. -/
theorem homotheticTau_milneCoords {τM R : ℝ} (hτM : 0 < τM) (hR : 0 < R) (ξ : ℝ)
    (σ : UnitSphere2) : homotheticTau R (milneCoords τM ξ σ) =
      log (τM / (2 * R)) + (1 / 2) * log (1 - (tanh ξ) ^ 2) := by
  have hc : 0 < cosh ξ := Real.cosh_pos ξ
  have h1mt : 1 - (tanh ξ) ^ 2 = (cosh ξ) ^ (-2 : ℤ) := by
    rw [Real.tanh_eq_sinh_div_cosh, zpow_neg, zpow_two]; field_simp [hc.ne']
    linarith [Real.cosh_sq_sub_sinh_sq ξ]
  have hlog : (1 / 2 : ℝ) * log (1 - (tanh ξ) ^ 2) = -log (cosh ξ) := by
    rw [h1mt, log_zpow]; push_cast; ring
  have hlhs : ((milneCoords τM ξ σ).1 ^ 2 - ‖(milneCoords τM ξ σ).2‖ ^ 2) /
      (2 * R * (milneCoords τM ξ σ).1) = (τM / (2 * R)) / cosh ξ := by
    rw [milneCoords_lorentz_sq, milneCoords_apply]; field_simp [hτM.ne', hR.ne', hc.ne']
  rw [homotheticTau_apply, hlhs, hlog, log_div (by positivity) hc.ne', sub_eq_add_neg]

/-- The inverse homothetic map sends `ℝ × B(0, 1)` into the open future timelike cone. -/
theorem homotheticToMinkowski_mem_cone {R : ℝ} (hR : 0 < R) {p : Sp4} (hp : ‖p.2‖ < 1) :
    ‖(homotheticToMinkowski R p).2‖ < (homotheticToMinkowski R p).1 := by
  have h1m : 0 < 1 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2]
  have ht : 0 < 2 * R * exp p.1 / (1 - ‖p.2‖ ^ 2) := by positivity
  rw [homotheticToMinkowski_apply, norm_smul, Real.norm_of_nonneg ht.le]
  simpa using mul_lt_mul_of_pos_left hp ht

/-- Left inverse: `(τ, χ) ∘ homotheticToMinkowski = id` on `ℝ × B(0, 1)`. -/
theorem homotheticToMinkowski_left_inv {R : ℝ} (hR : 0 < R) {p : Sp4} (hp : ‖p.2‖ < 1) :
    (homotheticTau R (homotheticToMinkowski R p),
      homotheticSpatialChi (homotheticToMinkowski R p)) = p := by
  have h1m : 0 < 1 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2]
  have ht : 2 * R * exp p.1 / (1 - ‖p.2‖ ^ 2) ≠ 0 := by positivity
  refine Prod.ext ?_ (by rw [homotheticSpatialChi_apply, homotheticToMinkowski_apply, smul_smul,
    inv_mul_cancel₀ ht, one_smul])
  rw [homotheticTau_eq_log_rho R (by simpa [homotheticToMinkowski_apply] using ht),
    homotheticRho_apply, homotheticToMinkowski_apply, norm_smul,
    Real.norm_of_nonneg (div_pos (by positivity) h1m).le]
  have harg : (2 * R * exp p.1 / (1 - ‖p.2‖ ^ 2)) *
      (1 - (2 * R * exp p.1 / (1 - ‖p.2‖ ^ 2) * ‖p.2‖ /
        (2 * R * exp p.1 / (1 - ‖p.2‖ ^ 2))) ^ 2) / (2 * R) = exp p.1 := by
    field_simp [hR.ne', h1m.ne', (exp_pos p.1).ne']
  rw [harg, log_exp]

/-- Right inverse: `homotheticToMinkowski ∘ (τ, χ) = id` on `TauCeti.futureCone Space3`. -/
theorem homotheticToMinkowski_right_inv {R : ℝ} (hR : 0 < R) {q : Sp4} (hq : ‖q.2‖ < q.1) :
    homotheticToMinkowski R (homotheticTau R q, homotheticSpatialChi q) = q := by
  have hq1 : 0 < q.1 := lt_of_le_of_lt (norm_nonneg _) hq
  have hnum : 0 < q.1 ^ 2 - ‖q.2‖ ^ 2 := by nlinarith [norm_nonneg q.2]
  have hnorm : ‖homotheticSpatialChi q‖ = ‖q.2‖ / q.1 := by
    rw [homotheticSpatialChi_apply, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hq1,
      div_eq_inv_mul]
  have ht : 2 * R * exp (homotheticTau R q) / (1 - ‖homotheticSpatialChi q‖ ^ 2) = q.1 := by
    rw [homotheticTau_apply, exp_log (by positivity), hnorm]; field_simp [hR.ne', hq1.ne', hnum.ne']
  rw [homotheticToMinkowski_apply, ht, homotheticSpatialChi_apply, smul_smul,
    mul_inv_cancel₀ hq1.ne', one_smul]

/-- Compactified radius of `homotheticToMinkowski R p` is `‖p.2‖` for `‖p.2‖ < 1`. -/
theorem homotheticRho_homotheticToMinkowski {R : ℝ} (hR : 0 < R) {p : Sp4} (hp : ‖p.2‖ < 1) :
    homotheticRho (homotheticToMinkowski R p) = ‖p.2‖ := by
  have h1m : 0 < 1 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2]
  have ht : 0 < 2 * R * exp p.1 / (1 - ‖p.2‖ ^ 2) := by positivity
  rw [homotheticRho_apply, homotheticToMinkowski_apply, norm_smul, Real.norm_of_nonneg ht.le,
    mul_div_cancel_left₀ _ ht.ne']

/-- Conformal factor `Ω = ((1 - ρ²)/(2 R)) e^{-τ}` equals `t⁻¹`. -/
theorem homotheticOmega_eq_inv_time (R : ℝ) (p : Sp4) :
    homotheticOmega R p.1 ‖p.2‖ = ((homotheticToMinkowski R p).1)⁻¹ := by
  rw [homotheticOmega_apply, homotheticToMinkowski_apply, exp_neg]; field_simp

/-- Fréchet derivative of `homotheticToMinkowski R` away from `‖p.2‖ = 1`. -/
theorem hasFDerivAt_homotheticToMinkowski (R : ℝ) {p : Sp4} (hp : ‖p.2‖ ≠ 1) :
    let t : ℝ := (homotheticToMinkowski R p).1
    let dt : Sp4 →L[ℝ] ℝ := t • ContinuousLinearMap.fst ℝ ℝ Space3 +
      (2 * t / (1 - ‖p.2‖ ^ 2)) • ((innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3))
    HasFDerivAt (homotheticToMinkowski R)
      (dt.prod (dt.smulRight p.2 + t • ContinuousLinearMap.snd ℝ ℝ Space3)) p := by
  intro t dt
  have hden : 1 - ‖p.2‖ ^ 2 ≠ 0 :=
    fun h0 ↦ hp ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith))
  have ht_eq : t = 2 * R * exp p.1 / (1 - ‖p.2‖ ^ 2) := by
    dsimp [t]; rw [homotheticToMinkowski_apply]
  have hexp : HasFDerivAt (fun q : Sp4 ↦ 2 * R * exp q.1)
      ((2 * R * exp p.1) • ContinuousLinearMap.fst ℝ ℝ Space3) p :=
    ((hasFDerivAt_fst.exp).const_mul (2 * R)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [smul_smul, mul_assoc])
  have h1m : HasFDerivAt (fun q : Sp4 ↦ (1 - ‖q.2‖ ^ 2)⁻¹)
      ((2 / (1 - ‖p.2‖ ^ 2) ^ 2) •
        ((innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3))) p := by
    have hc : HasFDerivAt (fun q : Sp4 ↦ 1 - ‖q.2‖ ^ 2)
        (-((2 : ℝ) • ((innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3)))) p :=
      ((hasFDerivAt_const (1 : ℝ) p).sub
        ((hasStrictFDerivAt_norm_sq p.2).hasFDerivAt.comp p hasFDerivAt_snd)).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ by simp [smul_eq_mul])
    refine ((hasFDerivAt_inv hden).comp p hc).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ ?_)
    simp [smul_eq_mul]; ring
  have ht_deriv : HasFDerivAt (fun q : Sp4 ↦ 2 * R * exp q.1 / (1 - ‖q.2‖ ^ 2)) dt p := by
    simp_rw [div_eq_mul_inv]
    refine (hexp.mul h1m).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ ?_)
    simp only [dt, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      smul_eq_mul]; rw [ht_eq]; field_simp [hden]; ring
  have hx_deriv : HasFDerivAt (fun q : Sp4 ↦ (2 * R * exp q.1 / (1 - ‖q.2‖ ^ 2)) • q.2)
      (dt.smulRight p.2 + t • ContinuousLinearMap.snd ℝ ℝ Space3) p :=
    (ht_deriv.smul hasFDerivAt_snd).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
      simp [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, ht_eq, add_comm])
  rw [homotheticToMinkowski_def]; exact ht_deriv.prodMk hx_deriv

/-- Smoothness of `homotheticToMinkowski R` away from `‖p.2‖ = 1`. -/
theorem contDiffAt_homotheticToMinkowski (R : ℝ) {p : Sp4} (hp : ‖p.2‖ ≠ 1) :
    ContDiffAt ℝ ∞ (homotheticToMinkowski R) p := by
  have h1m : 1 - ‖p.2‖ ^ 2 ≠ 0 :=
    fun h0 ↦ hp ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith))
  have ht : ContDiffAt ℝ ∞ (fun q : Sp4 ↦ 2 * R * exp q.1 / (1 - ‖q.2‖ ^ 2)) p :=
    (contDiff_const.mul (contDiff_exp.comp contDiff_fst)).contDiffAt.div
      (contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_snd)).contDiffAt h1m
  rw [homotheticToMinkowski_def]; exact ht.prodMk (ht.smul contDiff_snd.contDiffAt)

/-- **Conformal pullback identity**: `Ω² (Φ* η) = g` for `homotheticToMinkowski R`. -/
theorem homotheticToMinkowski_pullback_metric {R : ℝ} (hR : 0 < R) {p : Sp4} (hp : ‖p.2‖ < 1)
    (u v : Sp4) : (homotheticOmega R p.1 ‖p.2‖) ^ 2 * minkowskiMetric (homotheticToMinkowski R p)
      (fderiv ℝ (homotheticToMinkowski R) p u) (fderiv ℝ (homotheticToMinkowski R) p v) =
      homotheticConformalMetric p u v := by
  have h1m : 0 < 1 - ‖p.2‖ ^ 2 := by nlinarith [norm_nonneg p.2]
  set t : ℝ := (homotheticToMinkowski R p).1
  have ht_pos : 0 < t := by dsimp [t]; rw [homotheticToMinkowski_apply]; positivity
  have hOm : homotheticOmega R p.1 ‖p.2‖ * t = 1 := by
    rw [homotheticOmega_eq_inv_time R p]; exact inv_mul_cancel₀ ht_pos.ne'
  rw [minkowskiMetric_eval, homotheticConformalMetric_eval,
    (hasFDerivAt_homotheticToMinkowski R hp.ne).fderiv]
  simp only [ContinuousLinearMap.prod_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    smul_eq_mul, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hu2 : ⟪u.2, p.2⟫_ℝ = ⟪p.2, u.2⟫_ℝ := real_inner_comm _ _
  simp only [hu2]
  have h1 : (homotheticOmega R p.1 ‖p.2‖) ^ 2 * (t * t) = 1 := by
    linear_combination (homotheticOmega R p.1 ‖p.2‖ * t + 1) * hOm
  set s := 1 - ‖p.2‖ ^ 2
  have hs : ‖p.2‖ ^ 2 = 1 - s := by dsimp [s]; ring
  rw [hs]
  trans homotheticOmega R p.1 ‖p.2‖ ^ 2 * ((t * t) * (-s * (u.1 * v.1) -
      ⟪p.2, u.2⟫_ℝ * v.1 - u.1 * ⟪p.2, v.2⟫_ℝ + ⟪u.2, v.2⟫_ℝ))
  · congr 1; dsimp [t]; field_simp [h1m.ne']; ring
  · rw [← mul_assoc, h1, one_mul]

/-- `homotheticConformalMetric` is a Lorentzian metric of signature `(3, 1)` everywhere on `Sp4`.
-/
theorem isLorentzianMetric_homotheticConformalMetric :
    IsLorentzianMetric 3 homotheticConformalMetric := by
  refine isLorentzianMetric_of_signature_eq (x₀ := ((0 : ℝ), (0 : Space3))) ?_
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  let Q₀ : QuadraticForm ℝ (ℝ × ℝ × ℝ × ℝ) := (-Qsq).prod (Qsq.prod (Qsq.prod Qsq))
  let φ : Sp4 ≃ₗ[ℝ] ℝ × ℝ × ℝ × ℝ :=
    { toFun := fun v ↦ (v.1, v.2 0, v.2 1, v.2 2)
      invFun := fun q ↦ (q.1, (EuclideanSpace.equiv (Fin 3) ℝ).symm ![q.2.1, q.2.2.1, q.2.2.2])
      left_inv := fun v ↦ Prod.ext rfl (by ext i; fin_cases i <;> simp)
      right_inv := fun ⟨_, _, _, _⟩ ↦ by simp
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  let e : (homotheticConformalMetric ((0 : ℝ), (0 : Space3))).toBilinForm.toQuadraticMap
      |>.IsometryEquiv Q₀ :=
    { toLinearEquiv :=
        (NormedSpace.fromTangentSpace ((0 : ℝ), (0 : Space3))).toLinearEquiv.trans φ
      map_app' := fun v ↦ by
        let w : Sp4 := NormedSpace.fromTangentSpace ((0 : ℝ), (0 : Space3)) v
        have hsum : w.2 0 * w.2 0 + (w.2 1 * w.2 1 + w.2 2 * w.2 2) = ⟪w.2, w.2⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; simp; ring
        change -(w.1 * w.1) + (w.2 0 * w.2 0 + (w.2 1 * w.2 1 + w.2 2 * w.2 2)) =
          homotheticConformalMetric ((0 : ℝ), (0 : Space3)) v v
        rw [hsum, homotheticConformalMetric_apply]; simp [w, NormedSpace.fromTangentSpace_apply] }
  have hpd1 : Qsq.PosDef := fun r hr ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hneg1 : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd1).1
  have hpos1 : sigPos Qsq = 1 := by
    have hnd1 := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd1).2
    have hsum1 := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd1
    rw [hneg1, Module.finrank_self] at hsum1; omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
      QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod,
      sigPos_neg, hpos1, hneg1]
  · rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
      QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod,
      sigNeg_neg, hpos1, hneg1]

/-- Time-translation invariance of `homotheticConformalMetric` (`∂_τ` is a symmetry). -/
theorem homotheticConformalMetric_tau_invariant (τ c : ℝ) (χ : Space3) (u v : Sp4) :
    homotheticConformalMetric (τ + c, χ) u v = homotheticConformalMetric (τ, χ) u v := by
  rw [homotheticConformalMetric_eval, homotheticConformalMetric_eval]

/-- Retarded null coordinate formula `t - r = homotheticRetardedU R τ ρ`. -/
theorem homotheticRetardedU_eq (R τ ρ : ℝ) (hρ : ρ ≠ 1) :
    let t := 2 * R * exp τ / (1 - ρ ^ 2)
    t - t * ρ = homotheticRetardedU R τ ρ := by
  intro t; rw [homotheticRetardedU_apply]
  by_cases h1p : 1 + ρ = 0
  · dsimp [t]; rw [show ρ = -1 by linarith]; simp
  · have h1m2 : 1 - ρ ^ 2 ≠ 0 := by
      rw [show 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr hρ.symm) h1p
    dsimp [t]; field_simp [h1m2]; ring

/-- Advanced null coordinate formula `t + r = homotheticAdvancedV R τ ρ`. -/
theorem homotheticAdvancedV_eq (R τ ρ : ℝ) (hρ : ρ ≠ -1) :
    let t := 2 * R * exp τ / (1 - ρ ^ 2)
    t + t * ρ = homotheticAdvancedV R τ ρ := by
  intro t; rw [homotheticAdvancedV_apply]
  by_cases h1m : 1 - ρ = 0
  · dsimp [t]; rw [show ρ = 1 by linarith]; simp
  · have h1m2 : 1 - ρ ^ 2 ≠ 0 := by
      rw [show 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) by ring]
      exact mul_ne_zero h1m fun h ↦ hρ (by linarith)
    dsimp [t]; field_simp [h1m2]; ring

/-- Bondi cut at future null infinity `ℐ⁺` (`ρ = 1`): `u|_{ℐ⁺} = R e^τ`. -/
theorem homotheticRetardedU_at_scri (R τ : ℝ) :
    homotheticRetardedU R τ 1 = R * exp τ := by rw [homotheticRetardedU_apply]; ring

/-- Outgoing radial characteristic speed `c_+ = 1 + ρ` solves the radial null condition. -/
theorem homotheticSpeedPlus_null (ρ : ℝ) :
    -(1 - ρ ^ 2) - 2 * ρ * homotheticSpeedPlus ρ + (homotheticSpeedPlus ρ) ^ 2 = 0 := by
  rw [homotheticSpeedPlus_apply]; ring

/-- Ingoing radial characteristic speed `c_- = -(1 - ρ)` solves the radial null condition. -/
theorem homotheticSpeedMinus_null (ρ : ℝ) :
    -(1 - ρ ^ 2) - 2 * ρ * homotheticSpeedMinus ρ + (homotheticSpeedMinus ρ) ^ 2 = 0 := by
  rw [homotheticSpeedMinus_apply]; ring

private lemma homotheticConformalMetric_radialNull (τ ρ c : ℝ) (σ : UnitSphere2)
    (hc : -(1 - ρ ^ 2) - 2 * ρ * c + c ^ 2 = 0) : homotheticConformalMetric (τ, ρ • (σ : Space3))
      ((1 : ℝ), c • (σ : Space3)) ((1 : ℝ), c • (σ : Space3)) = 0 := by
  rw [homotheticConformalMetric_eval]
  simp only [norm_smul, norm_eq_of_mem_sphere σ, mul_one, Real.norm_eq_abs, sq_abs,
    inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, one_pow, mul_one, one_mul,
    RCLike.conj_to_real]
  linear_combination hc

/-- The vector `(1, c_+ σ)` is null for `homotheticConformalMetric` at `(τ, ρ • σ)`. -/
theorem homotheticConformalMetric_radialNull_plus (τ ρ : ℝ) (σ : UnitSphere2) :
    homotheticConformalMetric (τ, ρ • (σ : Space3))
      ((1 : ℝ), homotheticSpeedPlus ρ • (σ : Space3))
      ((1 : ℝ), homotheticSpeedPlus ρ • (σ : Space3)) = 0 :=
  homotheticConformalMetric_radialNull τ ρ _ σ (homotheticSpeedPlus_null ρ)

/-- The vector `(1, c_- σ)` is null for `homotheticConformalMetric` at `(τ, ρ • σ)`. -/
theorem homotheticConformalMetric_radialNull_minus (τ ρ : ℝ) (σ : UnitSphere2) :
    homotheticConformalMetric (τ, ρ • (σ : Space3))
      ((1 : ℝ), homotheticSpeedMinus ρ • (σ : Space3))
      ((1 : ℝ), homotheticSpeedMinus ρ • (σ : Space3)) = 0 :=
  homotheticConformalMetric_radialNull τ ρ _ σ (homotheticSpeedMinus_null ρ)

/-- At `ℐ⁺` (`ρ = 1`), the ingoing characteristic speed vanishes (`c_-(1) = 0`). -/
theorem homotheticSpeedMinus_at_scri : homotheticSpeedMinus 1 = 0 := by
  rw [homotheticSpeedMinus_apply]; ring

/-- At `ℐ⁺` (`ρ = 1`), the outgoing characteristic speed is `c_+(1) = 2`. -/
theorem homotheticSpeedPlus_at_scri : homotheticSpeedPlus 1 = 2 := by
  rw [homotheticSpeedPlus_apply]; ring

/-! ### 2. Static de Sitter Curvature `R[g] = 12`, Killing Field `∂_τ`, and Wave Equation -/

private def flatCov :
    CovariantDerivative 𝓘(ℝ, Sp4) Sp4 (fun x : Sp4 ↦ TangentSpace 𝓘(ℝ, Sp4) x) where
  toFun Y x := fderiv ℝ Y x
  isCovariantDerivativeOnUniv :=
    { add := fun hσ hσ' _ ↦
        fderiv_add (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hσ)
          (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hσ')
      leibniz := fun {σ g x} hσ hg _ ↦ by
        let σ' : Sp4 → Sp4 := σ
        have h1 := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hσ
        have h2 := mdifferentiableAt_iff_differentiableAt.1 hg
        ext v; let v' : Sp4 := v
        have hs := congrArg (fun L : Sp4 →L[ℝ] Sp4 ↦ L v') (fderiv_smul h2 h1)
        rw [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          TauCeti.mvfderiv_eq_fderiv_apply]
        change fderiv ℝ (g • σ') x v' = g x • fderiv ℝ σ' x v' + fderiv ℝ g x v' • σ' x
        simp only [add_apply, smul_apply] at hs; exact hs }

private def homotheticConnectionForm (p : Sp4) :
    TangentSpace 𝓘(ℝ, Sp4) p →L[ℝ] TangentSpace 𝓘(ℝ, Sp4) p →L[ℝ]
      TangentSpace 𝓘(ℝ, Sp4) p :=
  (LinearMap.mk₂ ℝ (fun u v : Sp4 ↦
      ((homotheticConformalMetric p u v + u.1 * v.1, homotheticConformalMetric p u v • p.2) : Sp4))
    (fun _ _ _ ↦ Prod.ext
      (by simp [homotheticConformalMetric_eval, inner_add_left, inner_add_right]; ring)
      (by simp [homotheticConformalMetric_eval, inner_add_left, inner_add_right, ← add_smul]
          congr 1; ring))
    (fun _ _ _ ↦ Prod.ext
      (by simp [homotheticConformalMetric_eval, inner_smul_left, inner_smul_right]; ring)
      (by simp [homotheticConformalMetric_eval, inner_smul_left, inner_smul_right, smul_smul]
          congr 1; ring))
    (fun _ _ _ ↦ Prod.ext
      (by simp [homotheticConformalMetric_eval, inner_add_right]; ring)
      (by simp [homotheticConformalMetric_eval, inner_add_right, ← add_smul]; congr 1; ring))
    (fun _ _ _ ↦ Prod.ext
      (by simp [homotheticConformalMetric_eval, inner_smul_right]; ring)
      (by simp [homotheticConformalMetric_eval, inner_smul_right, smul_smul]; congr 1; ring)))
    |>.toContinuousBilinearMap

private lemma homotheticConnectionForm_apply (p u v : Sp4) :
    (homotheticConnectionForm p u v : Sp4) =
      (homotheticConformalMetric p u v + u.1 * v.1, homotheticConformalMetric p u v • p.2) := rfl

private lemma hasFDerivAt_homotheticConformalMetric_const (p u v : Sp4) :
    HasFDerivAt (fun y : Sp4 ↦ homotheticConformalMetric y u v)
      ((2 * (u.1 * v.1)) • ((innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3)) -
        v.1 • ((innerSL ℝ u.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3)) -
        u.1 • ((innerSL ℝ v.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3))) p := by
  have hsnd : HasFDerivAt (fun y : Sp4 ↦ y.2) (ContinuousLinearMap.snd ℝ ℝ Space3) p :=
    hasFDerivAt_snd
  have hnsq : HasFDerivAt (fun y : Sp4 ↦ -(1 - ‖y.2‖ ^ 2) * (u.1 * v.1))
      ((2 * (u.1 * v.1)) • ((innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3))) p := by
    refine ((((hasFDerivAt_const (1 : ℝ) p).fun_sub
      ((hasStrictFDerivAt_norm_sq p.2).hasFDerivAt.comp p hsnd)).neg).mul_const
        (u.1 * v.1)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ ?_)
    simp [smul_eq_mul]; ring
  have h1 : HasFDerivAt (fun y : Sp4 ↦ ⟪y.2, u.2⟫_ℝ * v.1)
      (v.1 • ((innerSL ℝ u.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3))) p :=
    ((hsnd.inner ℝ (hasFDerivAt_const u.2 p)).mul_const v.1).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [real_inner_comm])
  have h2 : HasFDerivAt (fun y : Sp4 ↦ u.1 * ⟪y.2, v.2⟫_ℝ)
      (u.1 • ((innerSL ℝ v.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3))) p :=
    ((hsnd.inner ℝ (hasFDerivAt_const v.2 p)).const_mul u.1).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [real_inner_comm])
  refine (((hnsq.fun_sub h1).fun_sub h2).fun_add
    (hasFDerivAt_const ⟪u.2, v.2⟫_ℝ p)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ homotheticConformalMetric_eval y u v)
    |>.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)

private theorem isLeviCivitaConnection_homotheticConformalMetric :
    homotheticConformalMetric.IsLeviCivitaConnection
      (flatCov.addOneForm homotheticConnectionForm) := by
  refine ⟨homotheticConformalMetric.isMetricCompatible_def.2 fun p Y Z hY hZ v ↦ ?_,
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).1
      ((CovariantDerivative.isTorsionFree_iff _).2 fun {X Y x} _ _ ↦ ?_)⟩
  · let Y' : Sp4 → Sp4 := Y; let Z' : Sp4 → Sp4 := Z; let v' : Sp4 := v
    have hYf := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
    have hZf := TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ
    have hY1 : HasFDerivAt (fun y : Sp4 ↦ (Y' y).1) _ p := hasFDerivAt_fst.comp p hYf.hasFDerivAt
    have hY2 : HasFDerivAt (fun y : Sp4 ↦ (Y' y).2) _ p := hasFDerivAt_snd.comp p hYf.hasFDerivAt
    have hZ1 : HasFDerivAt (fun y : Sp4 ↦ (Z' y).1) _ p := hasFDerivAt_fst.comp p hZf.hasFDerivAt
    have hZ2 : HasFDerivAt (fun y : Sp4 ↦ (Z' y).2) _ p := hasFDerivAt_snd.comp p hZf.hasFDerivAt
    have hsnd : HasFDerivAt (fun y : Sp4 ↦ y.2) (ContinuousLinearMap.snd ℝ ℝ Space3) p :=
      hasFDerivAt_snd
    have hnsq : HasFDerivAt (fun y : Sp4 ↦ -(1 - ‖y.2‖ ^ 2))
        ((2 : ℝ) • ((innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3))) p := by
      refine (((hasFDerivAt_const (1 : ℝ) p).fun_sub
        ((hasStrictFDerivAt_norm_sq p.2).hasFDerivAt.comp p hsnd)).neg).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ ?_)
      simp [smul_eq_mul]
    have hd := (((hnsq.fun_mul (hY1.fun_mul hZ1)).fun_sub ((hsnd.inner ℝ hY2).fun_mul hZ1)).fun_sub
      (hY1.fun_mul (hsnd.inner ℝ hZ2))).fun_add (hY2.inner ℝ hZ2)
    have hfun : (fun y : Sp4 ↦ homotheticConformalMetric y (Y y) (Z y)) =
        fun y ↦ -(1 - ‖y.2‖ ^ 2) * ((Y' y).1 * (Z' y).1) - ⟪y.2, (Y' y).2⟫_ℝ * (Z' y).1 -
          (Y' y).1 * ⟪y.2, (Z' y).2⟫_ℝ + ⟪(Y' y).2, (Z' y).2⟫_ℝ :=
      funext fun y ↦ homotheticConformalMetric_eval y (Y y) (Z y)
    rw [TauCeti.mvfderiv_eq_fderiv_apply, hfun]
    let cY : Sp4 := homotheticConnectionForm p (Y' p) v'
    let cZ : Sp4 := homotheticConnectionForm p (Z' p) v'
    change fderiv ℝ (fun y : Sp4 ↦ -(1 - ‖y.2‖ ^ 2) * ((Y' y).1 * (Z' y).1) - ⟪y.2, (Y' y).2⟫_ℝ *
        (Z' y).1 - (Y' y).1 * ⟪y.2, (Z' y).2⟫_ℝ + ⟪(Y' y).2, (Z' y).2⟫_ℝ) p v' =
      homotheticConformalMetric p (fderiv ℝ Y' p v' + cY) (Z' p) +
        homotheticConformalMetric p (Y' p) (fderiv ℝ Z' p v' + cZ)
    rw [hd.fderiv]
    simp only [cY, cZ, homotheticConformalMetric_eval, homotheticConnectionForm_apply,
      add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, smul_eq_mul,
      real_inner_comm _ p.2, real_inner_comm (Z' p).2, real_inner_comm v'.2 (Y' p).2]
    simp [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]; ring
  · let X' : Sp4 → Sp4 := X; let Y' : Sp4 → Sp4 := Y
    let c₁ : Sp4 := homotheticConnectionForm x (Y' x) (X' x)
    let c₂ : Sp4 := homotheticConnectionForm x (X' x) (Y' x)
    have hsym : homotheticConformalMetric x (Y' x) (X' x) =
        homotheticConformalMetric x (X' x) (Y' x) := by
      simp only [homotheticConformalMetric_eval, real_inner_comm (Y' x).2 (X' x).2]; ring
    have hcomm : c₁ = c₂ := Prod.ext
      (by simp only [c₁, c₂, homotheticConnectionForm_apply, hsym, mul_comm])
      (by simp only [c₁, c₂, homotheticConnectionForm_apply, hsym])
    change (fderiv ℝ Y' x (X' x) + c₁) - (fderiv ℝ X' x (Y' x) + c₂) =
      VectorField.mlieBracket 𝓘(ℝ, Sp4) X Y x
    rw [hcomm, VectorField.mlieBracket_eq_lieBracket]
    change (fderiv ℝ Y' x (X' x) + c₂) - (fderiv ℝ X' x (Y' x) + c₂) =
      VectorField.lieBracket ℝ X' Y' x
    rw [VectorField.lieBracket_eq]; abel_nf

/-- Explicit formula for the Levi-Civita connection of `homotheticConformalMetric` on `Sp4`. -/
theorem leviCivitaConnection_homotheticConformalMetric_apply
    {Y : Π y : Sp4, TangentSpace 𝓘(ℝ, Sp4) y} {p : Sp4} (hY : DifferentiableAt ℝ Y p)
    (v : TangentSpace 𝓘(ℝ, Sp4) p) :
    homotheticConformalMetric.leviCivitaConnection Y p v =
      ((fderiv ℝ Y p v + (homotheticConformalMetric p (Y p) v + (Y p : Sp4).1 * (v : Sp4).1,
        homotheticConformalMetric p (Y p) v • p.2) : Sp4) : TangentSpace 𝓘(ℝ, Sp4) p) := by
  rw [homotheticConformalMetric.isLeviCivitaConnection_leviCivitaConnection.uniqueness
    isLeviCivitaConnection_homotheticConformalMetric
    (TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hY) v,
    CovariantDerivative.addOneForm_apply]
  rfl

/-- The coordinate vector field `∂_τ = (1, 0)` is a Killing vector field for
`homotheticConformalMetric` everywhere on `Sp4`. -/
theorem isKillingField_homotheticTime :
    homotheticConformalMetric.IsKillingField homotheticConformalMetric.leviCivitaConnection
      (fun x : Sp4 ↦ (((1 : ℝ), (0 : Space3)) : TangentSpace 𝓘(ℝ, Sp4) x)) := by
  refine (ContMDiffNondegenerateMetric.isKillingField_iff_apply _ _ _).2 fun p u v ↦ ?_
  let u' : Sp4 := u; let v' : Sp4 := v
  have hd : DifferentiableAt ℝ
      (fun x : Sp4 ↦ (((1 : ℝ), (0 : Space3)) : TangentSpace 𝓘(ℝ, Sp4) x)) p :=
    differentiableAt_const _
  rw [leviCivitaConnection_homotheticConformalMetric_apply hd u,
    leviCivitaConnection_homotheticConformalMetric_apply hd v]
  have hf0 : fderiv ℝ (fun _ : Sp4 ↦ ((1 : ℝ), (0 : Space3))) p = 0 := by simp
  change homotheticConformalMetric p (fderiv ℝ (fun _ : Sp4 ↦ ((1 : ℝ), (0 : Space3))) p u' +
      (homotheticConformalMetric p (1, 0) u' + ((1 : ℝ), (0 : Space3)).1 * u'.1,
        homotheticConformalMetric p (1, 0) u' • p.2) : Sp4) v' +
    homotheticConformalMetric p u' (fderiv ℝ (fun _ : Sp4 ↦ ((1 : ℝ), (0 : Space3))) p v' +
      (homotheticConformalMetric p (1, 0) v' + ((1 : ℝ), (0 : Space3)).1 * v'.1,
        homotheticConformalMetric p (1, 0) v' • p.2) : Sp4) = 0
  rw [hf0, zero_apply, zero_add, zero_apply, zero_add]
  simp [homotheticConformalMetric_eval, inner_smul_left, inner_smul_right,
    real_inner_comm _ p.2]; ring

private lemma fderiv_homotheticConnectionForm_const (p w v : Sp4) :
    let dg : Sp4 →L[ℝ] ℝ :=
      (2 * (w.1 * v.1)) • ((innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3)) -
        v.1 • ((innerSL ℝ w.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3)) -
        w.1 • ((innerSL ℝ v.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3))
    HasFDerivAt (fun y : Sp4 ↦ (homotheticConnectionForm y w v : Sp4))
      (dg.prod (dg.smulRight p.2 + homotheticConformalMetric p w v •
        ContinuousLinearMap.snd ℝ ℝ Space3)) p := by
  intro dg
  have hg := hasFDerivAt_homotheticConformalMetric_const p w v
  have h2 : HasFDerivAt (fun y : Sp4 ↦ homotheticConformalMetric y w v • y.2) (dg.smulRight p.2 +
      homotheticConformalMetric p w v • ContinuousLinearMap.snd ℝ ℝ Space3) p := by
    refine (hg.smul hasFDerivAt_snd).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ ?_)
    simp only [add_apply, ContinuousLinearMap.smulRight_apply]; rw [add_comm]
  exact (hg.add_const (w.1 * v.1)).prodMk h2

/-- Constant positive sectional curvature `+1` of the static de Sitter conformal metric:
`R(u, v) w = g(v, w) • u - g(u, w) • v` everywhere on `Sp4`. -/
theorem curvatureTensor_homotheticConformalMetric (p : Sp4) (u v w : TangentSpace 𝓘(ℝ, Sp4) p) :
    homotheticConformalMetric.leviCivitaConnection.curvatureTensor p u v w =
      homotheticConformalMetric p v w • u - homotheticConformalMetric p u w • v := by
  let cov := homotheticConformalMetric.leviCivitaConnection
  let X (a : Sp4) : Π y : Sp4, TangentSpace 𝓘(ℝ, Sp4) y := fun _ ↦ a
  have hX (a : Sp4) : ContMDiff 𝓘(ℝ, Sp4) 𝓘(ℝ, Sp4).tangent ∞ (T% (X a)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  let u' : Sp4 := tangentSpaceCastModel 𝓘(ℝ, Sp4) p u
  let v' : Sp4 := tangentSpaceCastModel 𝓘(ℝ, Sp4) p v
  let w' : Sp4 := tangentSpaceCastModel 𝓘(ℝ, Sp4) p w
  have hinner (a b : Sp4) :
      (fun y : Sp4 ↦ cov (X a) y (X b y)) = fun y ↦ homotheticConnectionForm y a b := by
    funext y; rw [leviCivitaConnection_homotheticConformalMetric_apply (differentiableAt_const a)]
    change ((fderiv ℝ (fun _ : Sp4 ↦ a) y b + (homotheticConformalMetric y a b + a.1 * b.1,
      homotheticConformalMetric y a b • y.2) : Sp4) : TangentSpace 𝓘(ℝ, Sp4) y) = _
    rw [fderiv_const_apply, zero_apply, zero_add]; rfl
  have hbr : VectorField.mlieBracket 𝓘(ℝ, Sp4) (X u') (X v') p = 0 := by
    rw [VectorField.mlieBracket_eq_lieBracket]
    change VectorField.lieBracket ℝ (fun _ : Sp4 ↦ u') (fun _ : Sp4 ↦ v') p = 0
    rw [VectorField.lieBracket_eq]; simp
  rw [show u = X u' p from rfl, show v = X v' p from rfl, show w = X w' p from rfl,
    cov.curvatureTensor_apply p (hX u') (hX v') (hX w'),
    CovariantDerivative.curvatureOperator_apply, hinner w' v', hinner w' u', hbr, map_zero,
    sub_zero]
  have hd_wv := fderiv_homotheticConnectionForm_const p w' v'
  have hd_wu := fderiv_homotheticConnectionForm_const p w' u'
  rw [leviCivitaConnection_homotheticConformalMetric_apply hd_wv.differentiableAt,
    leviCivitaConnection_homotheticConformalMetric_apply hd_wu.differentiableAt,
    hd_wv.fderiv, hd_wu.fderiv]
  let dg (a b : Sp4) : Sp4 →L[ℝ] ℝ :=
    (2 * (a.1 * b.1)) • ((innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3)) -
      b.1 • ((innerSL ℝ a.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3)) -
      a.1 • ((innerSL ℝ b.2).comp (ContinuousLinearMap.snd ℝ ℝ Space3))
  change (((dg w' v' u' + (homotheticConformalMetric p (homotheticConnectionForm p w' v') u' +
      (homotheticConnectionForm p w' v' : Sp4).1 * u'.1), (dg w' v' u' • p.2 +
        homotheticConformalMetric p w' v' • u'.2) +
        homotheticConformalMetric p (homotheticConnectionForm p w' v') u' • p.2) : Sp4) -
    ((dg w' u' v' + (homotheticConformalMetric p (homotheticConnectionForm p w' u') v' +
      (homotheticConnectionForm p w' u' : Sp4).1 * v'.1), (dg w' u' v' • p.2 +
        homotheticConformalMetric p w' u' • v'.2) +
        homotheticConformalMetric p (homotheticConnectionForm p w' u') v' • p.2) : Sp4) : Sp4) =
    ((homotheticConformalMetric p v' w' • u' - homotheticConformalMetric p u' w' • v' : Sp4) :
      TangentSpace 𝓘(ℝ, Sp4) p)
  ext1
  · simp only [dg, homotheticConnectionForm_apply, homotheticConformalMetric_eval, Prod.fst_sub,
      Prod.smul_fst, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm _ p.2,
      real_inner_comm v'.2 w'.2, real_inner_comm u'.2 w'.2, real_inner_comm v'.2 u'.2]; ring
  · simp only [dg, homotheticConnectionForm_apply, homotheticConformalMetric_eval, Prod.snd_sub,
      Prod.smul_snd, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm _ p.2,
      real_inner_comm v'.2 w'.2, real_inner_comm u'.2 w'.2, real_inner_comm v'.2 u'.2]; module

private lemma finrank_sp4 : Module.finrank ℝ Sp4 = 4 := by
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]

/-- Exact Einstein relation `Ric(u, v) = 3 * g(u, v)` for `homotheticConformalMetric` on `Sp4`.
-/
theorem ricciTensor_homotheticConformalMetric (p : Sp4) (u v : TangentSpace 𝓘(ℝ, Sp4) p) :
    homotheticConformalMetric.leviCivitaConnection.ricciTensor p u v =
      3 * homotheticConformalMetric p u v := by
  have hric := CovariantDerivative.ricciTensor_eq_of_curvatureTensor_eq_smul_sub
    homotheticConformalMetric.leviCivitaConnection p
    (homotheticConformalMetric p).toBilinForm fun w a b ↦
      curvatureTensor_homotheticConformalMetric p w a b
  have hlin := congrArg (fun L ↦ L u v) hric
  rw [show Module.finrank ℝ (TangentSpace 𝓘(ℝ, Sp4) p) = 4 from finrank_sp4] at hlin
  rw [hlin]; change ((4 : ℝ) - 1) * homotheticConformalMetric p u v = _; norm_num

/-- Constant scalar curvature `R[g] = 12` for `homotheticConformalMetric` everywhere on `Sp4`
(static de Sitter spacetime, including across `ρ = 1`). -/
theorem scalarCurvature_homotheticConformalMetric (p : Sp4) :
    homotheticConformalMetric.scalarCurvature
      homotheticConformalMetric.leviCivitaConnection p = 12 := by
  have hric : homotheticConformalMetric.leviCivitaConnection.ricciTensor p =
      (3 : ℝ) • (homotheticConformalMetric p).toBilinForm := by
    ext u v; exact ricciTensor_homotheticConformalMetric p u v
  rw [ContMDiffNondegenerateMetric.scalarCurvature_def, hric,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
    show Module.finrank ℝ (TangentSpace 𝓘(ℝ, Sp4) p) = 4 from finrank_sp4]
  norm_num

private lemma hasDerivAt_fderiv_slice_fst {g : ℝ × ℝ → ℝ} {τ ρ : ℝ}
    (hg : DifferentiableAt ℝ g (τ, ρ)) :
    HasDerivAt (fun s ↦ g (s, ρ)) (fderiv ℝ g (τ, ρ) (1, 0)) τ := by
  have hmk : HasDerivAt (fun s : ℝ ↦ (s, ρ)) (1, 0) τ := hasDerivAt_iff_hasFDerivAt.2
    (((hasFDerivAt_id τ).prodMk (hasFDerivAt_const ρ τ)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by ext <;> simp))
  simpa [Function.comp_def] using hg.hasFDerivAt.comp_hasDerivAt τ hmk

private lemma hasDerivAt_fderiv_slice_snd {g : ℝ × ℝ → ℝ} {τ ρ : ℝ}
    (hg : DifferentiableAt ℝ g (τ, ρ)) :
    HasDerivAt (fun r ↦ g (τ, r)) (fderiv ℝ g (τ, ρ) (0, 1)) ρ := by
  have hmk : HasDerivAt (fun r : ℝ ↦ (τ, r)) (0, 1) ρ := hasDerivAt_iff_hasFDerivAt.2
    (((hasFDerivAt_const τ ρ).prodMk (hasFDerivAt_id ρ)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by ext <;> simp))
  simpa [Function.comp_def] using hg.hasFDerivAt.comp_hasDerivAt ρ hmk

private lemma differentiableAt_fderiv_slice {u : ℝ × ℝ → ℝ} {τ ρ : ℝ}
    (hu : ContDiffAt ℝ 2 u (τ, ρ)) (v : ℝ × ℝ) :
    DifferentiableAt ℝ (fun z ↦ fderiv ℝ u z v) (τ, ρ) :=
  ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt one_ne_zero

private lemma hasDerivAt_deriv_slice_fst_fst {u : ℝ → ℝ → ℝ} {τ ρ : ℝ}
    (hu : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ u q.1 q.2) (τ, ρ)) :
    HasDerivAt (fun s ↦ deriv (fun t ↦ u t ρ) s)
      (fderiv ℝ (fun z ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2) z (1, 0)) (τ, ρ) (1, 0)) τ :=
  (hasDerivAt_fderiv_slice_fst (differentiableAt_fderiv_slice hu (1, 0))).congr_of_eventuallyEq
    (((continuous_id.prodMk continuous_const).continuousAt.eventually
      ((hu.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))).mono
      fun _ hs ↦ (hasDerivAt_fderiv_slice_fst hs).deriv)

private lemma hasDerivAt_deriv_slice_fst_snd {u : ℝ → ℝ → ℝ} {τ ρ : ℝ}
    (hu : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ u q.1 q.2) (τ, ρ)) :
    HasDerivAt (fun r ↦ deriv (fun s ↦ u s r) τ)
      (fderiv ℝ (fun z ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2) z (1, 0)) (τ, ρ) (0, 1)) ρ :=
  (hasDerivAt_fderiv_slice_snd (differentiableAt_fderiv_slice hu (1, 0))).congr_of_eventuallyEq
    (((continuous_const.prodMk continuous_id).continuousAt.eventually
      ((hu.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))).mono
      fun _ hr ↦ (hasDerivAt_fderiv_slice_fst hr).deriv)

private lemma hasDerivAt_deriv_slice_snd_fst {u : ℝ → ℝ → ℝ} {τ ρ : ℝ}
    (hu : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ u q.1 q.2) (τ, ρ)) :
    HasDerivAt (fun s ↦ deriv (fun r ↦ u s r) ρ)
      (fderiv ℝ (fun z ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2) z (0, 1)) (τ, ρ) (1, 0)) τ :=
  (hasDerivAt_fderiv_slice_fst (differentiableAt_fderiv_slice hu (0, 1))).congr_of_eventuallyEq
    (((continuous_id.prodMk continuous_const).continuousAt.eventually
      ((hu.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))).mono
      fun _ hs ↦ (hasDerivAt_fderiv_slice_snd hs).deriv)

private lemma hasDerivAt_deriv_slice_snd_snd {u : ℝ → ℝ → ℝ} {τ ρ : ℝ}
    (hu : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ u q.1 q.2) (τ, ρ)) :
    HasDerivAt (fun r ↦ deriv (fun y ↦ u τ y) r)
      (fderiv ℝ (fun z ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ u q.1 q.2) z (0, 1)) (τ, ρ) (0, 1)) ρ :=
  (hasDerivAt_fderiv_slice_snd (differentiableAt_fderiv_slice hu (0, 1))).congr_of_eventuallyEq
    (((continuous_const.prodMk continuous_id).continuousAt.eventually
      ((hu.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))).mono
      fun _ hr ↦ (hasDerivAt_fderiv_slice_snd hr).deriv)

private lemma mixed_deriv_comm {u : ℝ → ℝ → ℝ} {τ ρ : ℝ}
    (hu : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ u q.1 q.2) (τ, ρ)) :
    deriv (fun r ↦ deriv (fun s ↦ u s r) τ) ρ = deriv (fun s ↦ deriv (fun r ↦ u s r) ρ) τ := by
  rw [(hasDerivAt_deriv_slice_fst_snd hu).deriv, (hasDerivAt_deriv_slice_snd_fst hu).deriv]
  exact TauCeti.fderiv_fderiv_apply_comm hu (by simp) (1, 0) (0, 1)

/-- Pullback of the focusing semilinear wave operator under homothetic hyperboloidal coordinates
(`eq:homothetic_wave`): `homotheticWaveLHS p R ψ τ ρ σ = t³ (□_η ϕ + ϕ^p)` for `3 ≤ p`. -/
theorem minkowskiWaveOp_homothetic_pullback {p : ℕ} (hp : 3 ≤ p) {R τ ρ : ℝ}
    (hR : 0 < R) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (σ : UnitSphere2) {ϕ : Sp4 → ℝ} {ψ : SphField}
    (hϕ : ContDiffAt ℝ 2 ϕ
      (2 * R * exp τ / (1 - ρ ^ 2), (2 * R * exp τ / (1 - ρ ^ 2) * ρ) • (σ : Space3)))
    (hψ : ∀ s y (η : UnitSphere2), 0 < y → y < 1 → ψ s y η = (2 * R * exp s / (1 - y ^ 2)) *
      ϕ (2 * R * exp s / (1 - y ^ 2), (2 * R * exp s / (1 - y ^ 2) * y) • (η : Space3))) :
    let t := 2 * R * exp τ / (1 - ρ ^ 2)
    let r := t * ρ
    homotheticWaveLHS p R ψ τ ρ σ =
      t ^ 3 * (minkowskiWaveOp ϕ (t, r • (σ : Space3)) + (ϕ (t, r • (σ : Space3))) ^ p) := by
  intro t r
  have hs0 : 0 < 1 - ρ ^ 2 := by nlinarith
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have hr_pos : 0 < r := mul_pos ht_pos hρ0
  let T : ℝ × ℝ → ℝ := fun q ↦ 2 * R * exp q.1 / (1 - q.2 ^ 2)
  let A : ℝ × ℝ → ℝ := fun q ↦ 2 * q.2 * T q / (1 - q.2 ^ 2)
  let B : ℝ × ℝ → ℝ := fun q ↦ q.2 * A q + T q
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q ↦ (T q, q.2 * T q)
  let f : ℝ × ℝ → ℝ := fun z ↦ ϕ (z.1, z.2 • (σ : Space3))
  have hT_eq : T (τ, ρ) = t := rfl; have hΦ_eq : Φ (τ, ρ) = (t, r) := Prod.ext rfl (mul_comm ρ t)
  have hf : ContDiffAt ℝ 2 f (t, r) :=
    hϕ.comp (t, r) (contDiff_fst.prodMk (contDiff_snd.smul contDiff_const)).contDiffAt
  have hf_diff : DifferentiableAt ℝ f (t, r) := hf.differentiableAt (by norm_num)
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ f) (t, r) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hT_cd : ∀ q : ℝ × ℝ, 1 - q.2 ^ 2 ≠ 0 → ContDiffAt ℝ 2 T q := fun _ hq ↦
    (contDiff_const.mul (contDiff_exp.comp contDiff_fst)).contDiffAt.div
      (contDiff_const.sub (contDiff_snd.pow 2)).contDiffAt hq
  have hinv_at {q : ℝ × ℝ} (hq : 1 - q.2 ^ 2 ≠ 0) :
      HasFDerivAt (fun x : ℝ × ℝ ↦ (1 - x.2 ^ 2)⁻¹)
        ((2 * q.2 / (1 - q.2 ^ 2) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have h2 : HasFDerivAt (fun x : ℝ × ℝ ↦ 1 - x.2 ^ 2)
        ((-2 * q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
      ((hasFDerivAt_const (1 : ℝ) q).fun_sub (hasFDerivAt_snd.pow 2)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
    refine ((hasFDerivAt_inv hq).comp q h2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ ?_)
    simp [smul_eq_mul]; ring
  have hT_at {q : ℝ × ℝ} (hq : 1 - q.2 ^ 2 ≠ 0) : HasFDerivAt T
      (T q • ContinuousLinearMap.fst ℝ ℝ ℝ + A q • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have h1 : HasFDerivAt (fun x : ℝ × ℝ ↦ 2 * R * exp x.1)
        ((2 * R * exp q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
      ((hasFDerivAt_fst.exp).const_mul (2 * R)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [smul_smul, mul_assoc])
    refine ((h1.fun_mul (hinv_at hq)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ ?_)
    simp only [T, A, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]; field_simp [hq]; ring
  have hX_at {q : ℝ × ℝ} (hq : 1 - q.2 ^ 2 ≠ 0) :
      HasFDerivAt (fun x : ℝ × ℝ ↦ x.2 * T x) ((q.2 * T q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        B q • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (hasFDerivAt_snd.mul (hT_at hq)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
      simp [B, smul_eq_mul]; ring)
  have hA_at {q : ℝ × ℝ} (hq : 1 - q.2 ^ 2 ≠ 0) : HasFDerivAt A
      (A q • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * T q * (1 + 3 * q.2 ^ 2) / (1 - q.2 ^ 2) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
    have hnum := (hasFDerivAt_snd.const_mul (2 : ℝ)).fun_mul (hT_at hq)
    refine ((hnum.fun_mul (hinv_at hq)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ ?_)
    simp only [A, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]; field_simp [hq]; ring
  have hB_at {q : ℝ × ℝ} (hq : 1 - q.2 ^ 2 ≠ 0) : HasFDerivAt B
      (B q • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * q.2 * T q * (3 + q.2 ^ 2) /
        (1 - q.2 ^ 2) ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    ((hasFDerivAt_snd.mul (hA_at hq)).fun_add (hT_at hq)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by
        simp only [B, A, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul]; field_simp [hq]; ring)
  let u : ℝ × ℝ → ℝ := fun q ↦ ψ q.1 q.2 σ
  have hg_cd : ContDiffAt ℝ 2 (f ∘ Φ) (τ, ρ) :=
    (by simpa only [hΦ_eq] using hf : ContDiffAt ℝ 2 f (Φ (τ, ρ))).comp (τ, ρ)
      ((hT_cd (τ, ρ) hs0.ne').prodMk (contDiff_snd.contDiffAt.mul (hT_cd (τ, ρ) hs0.ne')))
  have hρ_nhds : ∀ᶠ q : ℝ × ℝ in 𝓝 (τ, ρ), 0 < q.2 ∧ q.2 < 1 :=
    continuousAt_snd.preimage_mem_nhds (Ioo_mem_nhds hρ0 hρ1)
  have hu_ev : u =ᶠ[𝓝 (τ, ρ)] fun q ↦ T q * f (Φ q) := by
    filter_upwards [hρ_nhds] with q hq
    simp only [u, Φ, T, f]; rw [hψ q.1 q.2 σ hq.1 hq.2, mul_comm q.2]
  have hu_cd : ContDiffAt ℝ 2 u (τ, ρ) :=
    ((hT_cd (τ, ρ) hs0.ne').mul hg_cd).congr_of_eventuallyEq hu_ev
  let dΦ :=
    (T (τ, ρ) • ContinuousLinearMap.fst ℝ ℝ ℝ + A (τ, ρ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      ((ρ * T (τ, ρ)) • ContinuousLinearMap.fst ℝ ℝ ℝ + B (τ, ρ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hT0 := hT_at (q := (τ, ρ)) hs0.ne'; have hX0 := hX_at (q := (τ, ρ)) hs0.ne'
  have hA0 := hA_at (q := (τ, ρ)) hs0.ne'; have hB0 := hB_at (q := (τ, ρ)) hs0.ne'
  have hΦ_at0 : HasFDerivAt Φ dΦ (τ, ρ) := hT0.prodMk hX0
  have hg_near : ∀ᶠ q in 𝓝 (τ, ρ), (0 < q.2 ∧ q.2 < 1) ∧ ContDiffAt ℝ 2 f (Φ q) :=
    hρ_nhds.and (hΦ_at0.continuousAt.tendsto.eventually
      (by rw [hΦ_eq]; exact hf.eventually (by simp)))
  have hu_fderiv_ev : ∀ᶠ q in 𝓝 (τ, ρ),
      fderiv ℝ u q (1, 0) = T q * (T q * fderiv ℝ f (Φ q) (1, 0) +
          (q.2 * T q) * fderiv ℝ f (Φ q) (0, 1)) + f (Φ q) * T q ∧
      fderiv ℝ u q (0, 1) = T q * (A q * fderiv ℝ f (Φ q) (1, 0) +
          B q * fderiv ℝ f (Φ q) (0, 1)) + f (Φ q) * A q := by
    filter_upwards [hg_near, Filter.EventuallyEq.fderiv (𝕜 := ℝ) hu_ev] with q hq hdu
    have hqd : 1 - q.2 ^ 2 ≠ 0 := by nlinarith [hq.1.1, hq.1.2]
    have hgq := (hq.2.differentiableAt (by norm_num)).hasFDerivAt.comp q
      ((hT_at hqd).prodMk (hX_at hqd))
    have hprod : fderiv ℝ (fun z ↦ T z * f (Φ z)) q = _ := ((hT_at hqd).fun_mul hgq).fderiv
    rw [hdu, hprod]
    refine ⟨?_, ?_⟩ <;> simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    · rw [show (T q, q.2 * T q) = T q • ((1 : ℝ), (0 : ℝ)) + (q.2 * T q) • (0, 1) by
        ext <;> simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
    · rw [show (A q, B q) = A q • ((1 : ℝ), (0 : ℝ)) + B q • (0, 1) by ext <;> simp,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
  have hf_φ : HasFDerivAt (fun q ↦ f (Φ q)) ((fderiv ℝ f (t, r)).comp dΦ) (τ, ρ) := by
    rw [← hΦ_eq]; exact (by rw [hΦ_eq]; exact hf_diff :
      DifferentiableAt ℝ f (Φ (τ, ρ))).hasFDerivAt.comp (τ, ρ) hΦ_at0
  have hd_φ (v : ℝ × ℝ) : HasFDerivAt (fun q ↦ fderiv ℝ f (Φ q) v)
      (((fderiv ℝ (fderiv ℝ f) (t, r)).flip v).comp dΦ) (τ, ρ) := by
    have hdf_at : DifferentiableAt ℝ (fderiv ℝ f) (Φ (τ, ρ)) := by rw [hΦ_eq]; exact hdf_diff
    have h1 : HasFDerivAt (fun z ↦ fderiv ℝ f z v)
        ((fderiv ℝ (fderiv ℝ f) (Φ (τ, ρ))).flip v) (Φ (τ, ρ)) :=
      (hdf_at.hasFDerivAt.clm_apply (hasFDerivAt_const v (Φ (τ, ρ)))).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
    rw [← hΦ_eq]; exact h1.comp (τ, ρ) hΦ_at0
  have hdu_fst : HasFDerivAt (fun q ↦ fderiv ℝ u q (1, 0)) _ (τ, ρ) :=
    ((hT0.mul ((hT0.mul (hd_φ (1, 0))).fun_add (hX0.mul (hd_φ (0, 1))))).fun_add
      (hf_φ.mul hT0)).congr_of_eventuallyEq (hu_fderiv_ev.mono fun _ h ↦ h.1)
  have hdu_snd : HasFDerivAt (fun q ↦ fderiv ℝ u q (0, 1)) _ (τ, ρ) :=
    ((hT0.mul ((hA0.mul (hd_φ (1, 0))).fun_add (hB0.mul (hd_φ (0, 1))))).fun_add
      (hf_φ.mul hA0)).congr_of_eventuallyEq (hu_fderiv_ev.mono fun _ h ↦ h.2)
  have hu_τ : deriv (fun s ↦ ψ s ρ σ) τ = T (τ, ρ) * (T (τ, ρ) * fderiv ℝ f (t, r) (1, 0) +
      (ρ * T (τ, ρ)) * fderiv ℝ f (t, r) (0, 1)) + f (t, r) * T (τ, ρ) := by
    rw [show deriv (fun s ↦ ψ s ρ σ) τ = deriv (fun s ↦ u (s, ρ)) τ from rfl,
      (hasDerivAt_fderiv_slice_fst (hu_cd.differentiableAt (by norm_num))).deriv]
    simpa only [hΦ_eq] using hu_fderiv_ev.self_of_nhds.1
  have hu_ρ : deriv (fun y ↦ ψ τ y σ) ρ = T (τ, ρ) * (A (τ, ρ) * fderiv ℝ f (t, r) (1, 0) +
      B (τ, ρ) * fderiv ℝ f (t, r) (0, 1)) + f (t, r) * A (τ, ρ) := by
    rw [show deriv (fun y ↦ ψ τ y σ) ρ = deriv (fun y ↦ u (τ, y)) ρ from rfl,
      (hasDerivAt_fderiv_slice_snd (hu_cd.differentiableAt (by norm_num))).deriv]
    simpa only [hΦ_eq] using hu_fderiv_ev.self_of_nhds.2
  have hf_tt : deriv (deriv (fun s ↦ ϕ (s, r • (σ : Space3)))) t =
      fderiv ℝ (fderiv ℝ f) (t, r) (1, 0) (1, 0) := by
    have hclm := hdf_diff.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (t, r))
    rw [show (fun s ↦ ϕ (s, r • (σ : Space3))) = fun s ↦ f (s, r) from rfl,
      (hasDerivAt_deriv_slice_fst_fst (u := fun s y ↦ f (s, y)) hf).deriv, hclm.fderiv]; simp
  have hf_rr : deriv (deriv (fun y ↦ ϕ (t, y • (σ : Space3)))) r =
      fderiv ℝ (fderiv ℝ f) (t, r) (0, 1) (0, 1) := by
    have hclm := hdf_diff.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (t, r))
    rw [show (fun y ↦ ϕ (t, y • (σ : Space3))) = fun y ↦ f (t, y) from rfl,
      (hasDerivAt_deriv_slice_snd_snd (u := fun s y ↦ f (s, y)) hf).deriv, hclm.fderiv]; simp
  have hϕx : ContDiffAt ℝ 2 (fun x : Space3 ↦ ϕ (t, x)) (r • (σ : Space3)) :=
    hϕ.comp (r • (σ : Space3)) (contDiff_const.prodMk contDiff_id).contDiffAt
  have hpol := TauCeti.laplacian_polar_decomp (n := 2) hr_pos hϕx
  let ϕ_sph : UnitSphere2 → ℝ := fun η ↦ ϕ (t, r • (η : Space3))
  have hLB_smul : laplaceBeltrami (𝓡 2) (ψ τ ρ) σ = t * laplaceBeltrami (𝓡 2) ϕ_sph σ := by
    let _ : IsManifold (𝓡 2) ((1 : ℕ∞ω) + 1) UnitSphere2 := by
      simpa only [one_add_one_eq_two] using (inferInstance : IsManifold (𝓡 2) 2 UnitSphere2)
    have hϕ_sph_cd : ContMDiffAt (𝓡 2) 𝓘(ℝ) 2 ϕ_sph σ := by
      have h1 : ContDiffAt ℝ 2 (fun x : Space3 ↦ ϕ (t, r • x)) (σ : Space3) := hϕ.comp (σ : Space3)
        ((contDiff_const (c := t)).prodMk ((contDiff_const (c := r)).smul contDiff_id)).contDiffAt
      exact h1.contMDiffAt.comp σ (contMDiff_coe_sphere (E := Space3) (n := 2) (m := 2) σ)
    have hgr : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
        (fun η ↦ (⟨η, mgradient (𝓡 2) ϕ_sph η⟩ : TangentBundle (𝓡 2) UnitSphere2)) σ :=
      (contMDiffAt_mgradient (n := 1)
        (by simpa only [one_add_one_eq_two] using hϕ_sph_cd)).mdifferentiableAt one_ne_zero
    rw [show ψ τ ρ = t • ϕ_sph from funext fun η ↦ hψ τ ρ η hρ0 hρ1, laplaceBeltrami_def,
      mgradient_smul, TauCeti.Manifold.divergence_smul (𝓡 2) t (mgradient (𝓡 2) ϕ_sph) σ hgr,
      ← laplaceBeltrami_def]
  have hOm_eq : homotheticOmega R τ ρ = t⁻¹ := by
    rw [homotheticOmega_apply, exp_neg]; dsimp [t]; field_simp
  have hψ_val : ψ τ ρ σ = t * ϕ (t, r • (σ : Space3)) := hψ τ ρ σ hρ0 hρ1
  have hnonlin : homotheticOmega R τ ρ ^ (p - 3) * (ψ τ ρ σ) ^ p =
      t ^ 3 * (ϕ (t, r • (σ : Space3))) ^ p := by
    have hp_eq : t ^ (p - 3) * t ^ 3 = t ^ p := by rw [← pow_add, Nat.sub_add_cancel hp]
    rw [hOm_eq, hψ_val, mul_pow, inv_pow, ← hp_eq]; field_simp [ht_pos.ne']
  have hsymm : fderiv ℝ (fderiv ℝ f) (t, r) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ f) (t, r) (1, 0) (0, 1) := by
    have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (0, 1))
      (hdf_diff.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (t, r))).fderiv
    have h2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ ↦ L (1, 0))
      (hdf_diff.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (t, r))).fderiv
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, map_zero, zero_add] at h1 h2
    rw [← h1, ← h2]; exact (TauCeti.fderiv_fderiv_apply_comm hf (by simp) (0, 1) (1, 0)).symm
  have hlin' (a b : ℝ) : fderiv ℝ f (t, r) (a, b) =
      a * fderiv ℝ f (t, r) (1, 0) + b * fderiv ℝ f (t, r) (0, 1) := by
    rw [show (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hbilin' (a b c d : ℝ) : fderiv ℝ (fderiv ℝ f) (t, r) (a, b) (c, d) =
      a * c * fderiv ℝ (fderiv ℝ f) (t, r) (1, 0) (1, 0) +
        (a * d + b * c) * fderiv ℝ (fderiv ℝ f) (t, r) (1, 0) (0, 1) +
        b * d * fderiv ℝ (fderiv ℝ f) (t, r) (0, 1) (0, 1) := by
    have hL : ∀ w : ℝ × ℝ, fderiv ℝ (fderiv ℝ f) (t, r) (a, b) w =
        a * fderiv ℝ (fderiv ℝ f) (t, r) (1, 0) w +
          b * fderiv ℝ (fderiv ℝ f) (t, r) (0, 1) w := fun w ↦ by
      rw [show (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
        map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    rw [hL (c, d),
      show (c, d) = c • ((1 : ℝ), (0 : ℝ)) + d • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_add, map_smul, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, hsymm]; ring
  have hft_eq : f (t, r) = ϕ (t, r • (σ : Space3)) := rfl
  have hA_val : A (τ, ρ) = 2 * ρ * t / (1 - ρ ^ 2) := rfl
  have hB_val : B (τ, ρ) = ρ * (2 * ρ * t / (1 - ρ ^ 2)) + t := rfl
  rw [homotheticWaveLHS_apply, minkowskiWaveOp_apply,
    show (t, r • (σ : Space3)).1 = t from rfl,
    show (t, r • (σ : Space3)).2 = r • (σ : Space3) from rfl,
    hpol, hf_tt, hf_rr,
    (hasDerivAt_fderiv_slice_snd hf_diff).deriv,
    (hasDerivAt_deriv_slice_fst_fst (u := fun s y ↦ u (s, y)) hu_cd).deriv,
    (hasDerivAt_deriv_slice_fst_snd (u := fun s y ↦ u (s, y)) hu_cd).deriv,
    (hasDerivAt_deriv_slice_snd_snd (u := fun s y ↦ u (s, y)) hu_cd).deriv,
    hu_τ, hu_ρ, hdu_fst.fderiv, hdu_snd.fderiv, hLB_smul, hnonlin, hψ_val]
  simp only [Nat.cast_ofNat, dΦ, Pi.mul_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    mul_one, mul_zero, add_zero, zero_add, hΦ_eq, hT_eq]
  rw [hbilin' t (ρ * t) 1 0, hbilin' t (ρ * t) 0 1,
    hbilin' (A (τ, ρ)) (B (τ, ρ)) 1 0, hbilin' (A (τ, ρ)) (B (τ, ρ)) 0 1,
    hlin' t (ρ * t), hlin' (A (τ, ρ)) (B (τ, ρ)), hft_eq, hA_val, hB_val]
  dsimp [ϕ_sph, r]; field_simp [hR.ne', hρ0.ne', hs0.ne', ht_pos.ne']; ring

/-- Equivalence between the Minkowski focusing wave equation `□_η ϕ + ϕ^p = 0` on `𝒞⁺ \ {x=0}`
and the homothetic conformal wave equation `homotheticWaveLHS p R ψ = 0` (`eq:homothetic_wave`).
-/
theorem minkowskiWaveOp_add_pow_eq_zero_iff_homotheticWaveLHS_eq_zero {p : ℕ} (hp : 3 ≤ p)
    {R τ ρ : ℝ} (hR : 0 < R) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (σ : UnitSphere2)
    {ϕ : Sp4 → ℝ} {ψ : SphField}
    (hϕ : ContDiffAt ℝ 2 ϕ
      (2 * R * exp τ / (1 - ρ ^ 2), (2 * R * exp τ / (1 - ρ ^ 2) * ρ) • (σ : Space3)))
    (hψ : ∀ s y (η : UnitSphere2), 0 < y → y < 1 → ψ s y η = (2 * R * exp s / (1 - y ^ 2)) *
      ϕ (2 * R * exp s / (1 - y ^ 2), (2 * R * exp s / (1 - y ^ 2) * y) • (η : Space3))) :
    let t := 2 * R * exp τ / (1 - ρ ^ 2)
    let r := t * ρ
    minkowskiWaveOp ϕ (t, r • (σ : Space3)) + (ϕ (t, r • (σ : Space3))) ^ p = 0 ↔
      homotheticWaveLHS p R ψ τ ρ σ = 0 := by
  intro t r; have hs0 : 0 < 1 - ρ ^ 2 := by nlinarith
  have ht_pos : 0 < t := by dsimp [t]; positivity
  rw [minkowskiWaveOp_homothetic_pullback hp hR hρ0 hρ1 σ hϕ hψ, mul_eq_zero,
    or_iff_right (pow_ne_zero 3 ht_pos.ne')]


end Papers.arxiv_2608_08863
