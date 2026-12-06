module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. Escobedo, J. J. L. Velázquez, "On the onset of correlations in Wave Turbulence close to
singularities", arXiv:2605.02540 (v1), https://arxiv.org/abs/2605.02540. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Papers.arxiv_2605_02540.GaussianInit

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Parameter-Free and Non-Autonomous Gross–Pitaevskii Equations Near Blow-Up

Formalizes Section 5.3 (`\label{S6E10B}`, `\label{equationV}` /
`\label{S6E2}`, lines 2926–3002) of M. Escobedo and J. J. L. Velázquez, *On the onset of
correlations in Wave Turbulence close to singularities* (`arXiv:2605.02540v1`), on canonical
`MeasureTheory.bochnerFourierInv`, `Δ` (`InnerProductSpace.laplacian`), `IsCubicNLSSolution`,
and `IsCircularGaussianField` carriers.

## Main declarations

- `bochnerFourierInv_selfSimilar_scale`, `bochnerFourierInv_selfSimilar_paper`,
  `bochnerFourierInv_selfSimilar_repaired`: 3D inverse Bochner–Fourier scaling (lines 2950–2960).
- `laplacian_comp_smul`, `rescaled_time_S6E10B`, `rescaledCubicNLS_iff`,
  `exists_nonconstant_rescaledCubicNLS_witness`: rescaling to parameter-free NLS.
- `sigmaOfTauBar`, `tauBarOfSigma`, `hasDerivAt_sigmaOfTauBar`, `hasDerivAt_tauBarOfSigma`,
  `sigmaOfTauBar_tauBarOfSigma`, `tauBarOfSigma_sigmaOfTauBar`: `σ̄ ↔ τ̄` power time change.
- `nonAutonomousNLS_transform`, `nonAutonomousNLS_paper_iff`, `nonAutonomousNLS_repaired_iff`:
  transformation to the non-autonomous Gross–Pitaevskii PDE.
- `linearSchrodingerOp`, `nonAutonomousNLSOp`, `tendsto_nonAutonomous_drift_coeff_atBot`,
  `tendsto_nonAutonomous_cubic_coeff_paper_atBot`,
  `tendsto_nonAutonomousNLSOp_sub_linearSchrodingerOp_atBot`,
  `tendsto_nonAutonomousNLSOp_stationary_atBot`, `tendsto_nonAutonomousNLSOp_planeWave_atBot`:
  leading-order free linear Schrödinger limit as `τ̄ → -∞` (lines 3000–3002).
- `correlationFn_one_one_selfSimilar_scale`, `correlation_rescaling_discrepancy`,
  `equationU_circularGaussian_counterexample`: correlation scaling and circular-Gaussian
  discrepancy witness for `\label{equationU}` (line 2972) and line 2998.

## Source correspondence & errata

- `PaperHierarchies4CC_copia_5.tex`, Section 5.3 (lines 2926–3002).
- Errata (`arXiv:2605.02540v1`): line 2947 writes `(-σ̄)^{-(2β + 1)}` vs `\label{S5E5}`'s
  `(-σ̄)^{-(2β + 1/2)}` (both formalized); line 2977 prints `(-t)` for `(-σ̄)` in the intermediate
  step; `\label{equationU}` (line 2972) and line 2998 retain an extra `(-σ̄)^{β - 1}` /
  `(-(2β + 1) τ̄)^{(β - 1) / (2β + 1)}` factor on `E[U* U]` / `E[V* V]`.
-/

public section

namespace Papers.arxiv_2605_02540

open MeasureTheory Complex Filter
open scoped BigOperators Laplacian InnerProductSpace Topology

/-! ### Self-similar scaling of the 3D inverse Bochner–Fourier transform -/

section InverseFourierScaling

/-- **3D inverse Bochner–Fourier self-similar scaling identity**:
for any `β p : ℝ`, `σ < 0`, profile `Φ : Vec3 → ℂ`, and displacement `d : Vec3`,
`bochnerFourierInv (q ↦ (-σ)^{-p} Φ((-σ)^{-β} • q)) d
  = (-σ)^{3β - p} · bochnerFourierInv Φ ((-σ)^β • d)`. -/
theorem bochnerFourierInv_selfSimilar_scale {β p σ : ℝ} (hσ : σ < 0)
    (Φ : Vec3 → ℂ) (d : Vec3) :
    MeasureTheory.bochnerFourierInv
        (fun q : Vec3 ↦ (((-σ) ^ (-p) : ℝ) : ℂ) * Φ (((-σ) ^ (-β)) • q)) d =
      (((-σ) ^ (3 * β - p) : ℝ) : ℂ) *
        MeasureTheory.bochnerFourierInv Φ (((-σ) ^ β) • d) := by
  have hs_pos : 0 < -σ := neg_pos.mpr hσ
  set c : ℝ := (-σ) ^ (-β)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hs_pos _
  have hc_inv : c⁻¹ = (-σ) ^ β := by simp only [c, Real.rpow_neg hs_pos.le, inv_inv]
  rw [MeasureTheory.bochnerFourierInv_def, MeasureTheory.bochnerFourierInv_def]
  let g : Vec3 → ℂ := fun ξ ↦ Complex.exp ((⟪ξ, ((-σ) ^ β) • d⟫_ℝ : ℂ) * Complex.I) • Φ ξ
  have hrew : (fun q : Vec3 ↦
      Complex.exp ((⟪q, d⟫_ℝ : ℂ) * Complex.I) • ((((-σ) ^ (-p) : ℝ) : ℂ) * Φ (c • q))) =
      fun q : Vec3 ↦ (((-σ) ^ (-p) : ℝ) : ℂ) * g (c • q) := by
    ext q; dsimp only [g]
    have hinner : ⟪c • q, ((-σ) ^ β) • d⟫_ℝ = ⟪q, d⟫_ℝ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← hc_inv,
        mul_inv_cancel₀ hc_pos.ne', one_mul]
    rw [hinner, smul_eq_mul, smul_eq_mul]; ring
  rw [hrew, MeasureTheory.integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume g c (hR := hc_pos.le), finrank_vec3]
  have hexpC : (((-σ) ^ (-p) : ℝ) : ℂ) * (((c ^ (3 : ℕ))⁻¹ : ℝ) : ℂ) =
      (((-σ) ^ (3 * β - p) : ℝ) : ℂ) := by
    exact_mod_cast (show (-σ) ^ (-p) * (c ^ (3 : ℕ))⁻¹ = (-σ) ^ (3 * β - p) by
      rw [← inv_pow, hc_inv, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hs_pos.le,
        ← Real.rpow_add hs_pos]
      congr 1; push_cast; ring)
  simp only [Complex.real_smul]
  linear_combination (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * (∫ x : Vec3, g x) * hexpC

/-- Specialization of `bochnerFourierInv_selfSimilar_scale` to `p = 2β + 1`:
`3β - (2β + 1) = β - 1`, yielding `(-σ)^{β - 1} · bochnerFourierInv Φ ((-σ)^β • (x - y))`. -/
theorem bochnerFourierInv_selfSimilar_paper {β σ : ℝ} (hσ : σ < 0)
    (Φ : Vec3 → ℂ) (x y : Vec3) :
    MeasureTheory.bochnerFourierInv
        (fun q : Vec3 ↦ (((-σ) ^ (-(2 * β + 1)) : ℝ) : ℂ) * Φ (((-σ) ^ (-β)) • q)) (x - y) =
      (((-σ) ^ (β - 1) : ℝ) : ℂ) *
        MeasureTheory.bochnerFourierInv Φ (((-σ) ^ β) • (x - y)) := by
  have hexp : 3 * β - (2 * β + 1) = β - 1 := by ring
  simpa only [hexp] using
    bochnerFourierInv_selfSimilar_scale (β := β) (p := 2 * β + 1) hσ Φ (x - y)

/-- Specialization of `bochnerFourierInv_selfSimilar_scale` to `p = 2β + 1/2`:
`3β - (2β + 1/2) = β - 1/2`, yielding `(-σ)^{β - 1/2} · bochnerFourierInv Φ ((-σ)^β • (x - y))`. -/
theorem bochnerFourierInv_selfSimilar_repaired {β σ : ℝ} (hσ : σ < 0)
    (Φ : Vec3 → ℂ) (x y : Vec3) :
    MeasureTheory.bochnerFourierInv
        (fun q : Vec3 ↦ (((-σ) ^ (-(2 * β + 1 / 2)) : ℝ) : ℂ) * Φ (((-σ) ^ (-β)) • q)) (x - y) =
      (((-σ) ^ (β - 1 / 2) : ℝ) : ℂ) *
        MeasureTheory.bochnerFourierInv Φ (((-σ) ^ β) • (x - y)) := by
  have hexp : 3 * β - (2 * β + 1 / 2) = β - 1 / 2 := by ring
  simpa only [hexp] using
    bochnerFourierInv_selfSimilar_scale (β := β) (p := 2 * β + 1 / 2) hσ Φ (x - y)

end InverseFourierScaling

/-! ### Spatial dilation of `Δ` and rescaling to the parameter-free cubic NLS -/

section RescaledCubicNLS

/-- Spatial dilation scaling of the canonical coordinate Laplacian `Δ` on `Vec3`: for any nonzero
real scale `q ≠ 0` and any `f : Vec3 → ℂ`, `Δ (y ↦ f (q • y)) x = q² · Δ f (q • x)`. -/
theorem laplacian_comp_smul {q : ℝ} (hq : q ≠ 0) (f : Vec3 → ℂ) (x : Vec3) :
    Δ (fun y ↦ f (q • y)) x = ((q ^ 2 : ℝ) : ℂ) * Δ f (q • x) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hlap1 : Δ (fun y ↦ f (q • y)) x =
      ∑ d : Fin 3, iteratedFDeriv ℝ 2 (fun y ↦ f (q • y)) x ![b d, b d] :=
    congrArg (· x) (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b)
  have hlap2 : Δ f (q • x) = ∑ d : Fin 3, iteratedFDeriv ℝ 2 f (q • x) ![b d, b d] :=
    congrArg (· (q • x)) (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b)
  rw [hlap1, hlap2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  let e : Vec3 ≃L[ℝ] Vec3 :=
    { toLinearEquiv :=
        { toFun := fun y ↦ q • y, invFun := fun y ↦ q⁻¹ • y
          map_add' := fun y z ↦ smul_add q y z
          map_smul' := fun r y ↦ by simp [smul_comm q r]
          left_inv := fun y ↦ by dsimp; rw [smul_smul, inv_mul_cancel₀ hq, one_smul]
          right_inv := fun y ↦ by dsimp; rw [smul_smul, mul_inv_cancel₀ hq, one_smul] }
      continuous_toFun := continuous_const_smul q
      continuous_invFun := continuous_const_smul q⁻¹ }
  have he (y : Vec3) : e y = q • y := rfl
  rw [show (fun y : Vec3 ↦ f (q • y)) = f ∘ e from rfl, e.iteratedFDeriv_comp_right f x 2]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, he]
  rw [ContinuousMultilinearMap.map_smul_univ]
  simp [pow_two, Complex.real_smul]

/-- Time-scale composition: combining `τ = ε² t` with `τ = ε^{2 / (1 + 2β)} σ̄` gives
`t = ε^{2 / (1 + 2β) - 2} σ̄ = ε^{-4β / (1 + 2β)} σ̄`, i.e., `σ̄ = ε^{4β / (1 + 2β)} t`. -/
theorem rescaled_time_S6E10B {ε β : ℝ} (hε : 0 < ε) (hβ : 1 + 2 * β ≠ 0) (σ : ℝ) :
    2 / (1 + 2 * β) - 2 = -(4 * β) / (1 + 2 * β) ∧
    ε ^ (2 : ℕ) * (ε ^ (2 / (1 + 2 * β) - 2) * σ) = ε ^ (2 / (1 + 2 * β)) * σ ∧
    ε ^ (4 * β / (1 + 2 * β)) * (ε ^ (2 / (1 + 2 * β) - 2) * σ) = σ := by
  have hexp : 2 / (1 + 2 * β) - 2 = -(4 * β) / (1 + 2 * β) := by field_simp [hβ]; ring
  refine ⟨hexp, ?_, ?_⟩
  · rw [← mul_assoc, ← Real.rpow_natCast ε 2, ← Real.rpow_add hε]; congr 2; push_cast; ring
  · rw [hexp, ← mul_assoc, ← Real.rpow_add hε,
      show 4 * β / (1 + 2 * β) + -(4 * β) / (1 + 2 * β) = 0 by ring, Real.rpow_zero, one_mul]

/-- Exact rescaling of the cubic NLS to the parameter-free equation:
for `ε > 0` and `1 + 2β > 0`, `u(t, x) = ε^{(2β - 1) / (2(1 + 2β))} ũ(ε^{4β / (1 + 2β)} t,
ε^{2β / (1 + 2β)} • x)` satisfies `IsCubicNLSSolution ε u` iff `IsCubicNLSSolution 1 ũ`. -/
theorem rescaledCubicNLS_iff {ε β : ℝ} (hε : 0 < ε) (hβ : 0 < 1 + 2 * β)
    (utilde : ℝ → Vec3 → ℂ) :
    let a := ε ^ ((2 * β - 1) / (2 * (1 + 2 * β)))
    let r := ε ^ (4 * β / (1 + 2 * β))
    let q := ε ^ (2 * β / (1 + 2 * β))
    let u : ℝ → Vec3 → ℂ := fun t x ↦ (a : ℂ) * utilde (r * t) (q • x)
    IsCubicNLSSolution ε u ↔ IsCubicNLSSolution 1 utilde := by
  intro a r q u
  rw [isCubicNLSSolution_iff, isCubicNLSSolution_iff]
  have hne : 1 + 2 * β ≠ 0 := hβ.ne'
  have ha_ne : a ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have hr_ne : r ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have hq_ne : q ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have hq2 : q ^ 2 = r := by
    simp only [q, r]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hε.le]; congr 1; push_cast; ring
  have hcubic : ε * a ^ 2 = r := by
    have ha2 : a ^ 2 = ε ^ ((2 * β - 1) / (1 + 2 * β)) := by
      simp only [a]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hε.le]
      congr 1; push_cast; field_simp [hne]
    calc ε * a ^ 2 = ε ^ (1 : ℝ) * ε ^ ((2 * β - 1) / (1 + 2 * β)) := by rw [Real.rpow_one, ha2]
      _ = r := by rw [← Real.rpow_add hε]; simp only [r]; congr 1; field_simp [hne]; ring
  have hpoint (t : ℝ) (x : Vec3) :
      (DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        Complex.I * deriv (fun s ↦ u s x) t =
          -(1 / 2 : ℂ) * Δ (u t) x + (ε : ℂ) * (starRingEnd ℂ (u t x) * u t x) * u t x) ↔
      (DifferentiableAt ℝ (fun s ↦ utilde s (q • x)) (r * t) ∧
        Complex.I * deriv (fun s ↦ utilde s (q • x)) (r * t) =
          -(1 / 2 : ℂ) * Δ (utilde (r * t)) (q • x) +
            ((1 : ℝ) : ℂ) * (starRingEnd ℂ (utilde (r * t) (q • x)) *
              utilde (r * t) (q • x)) * utilde (r * t) (q • x)) := by
    have hdiff_iff : DifferentiableAt ℝ (fun s ↦ u s x) t ↔
        DifferentiableAt ℝ (fun s ↦ utilde s (q • x)) (r * t) := by
      refine ⟨fun h ↦ ?_, fun h ↦ (h.comp t (differentiableAt_id.const_mul r)).const_mul (a : ℂ)⟩
      have hrt : r⁻¹ * (r * t) = t := by field_simp [hr_ne]
      have hinv := ((hrt.symm ▸ h).comp (r * t) (differentiableAt_id.const_mul r⁻¹)).const_mul
        ((a⁻¹ : ℝ) : ℂ)
      refine hinv.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      dsimp only [Function.comp_def, u]
      have hrs : r * (r⁻¹ * s) = s := by field_simp [hr_ne]
      have haC : ((a⁻¹ : ℝ) : ℂ) * (a : ℂ) = 1 := by exact_mod_cast inv_mul_cancel₀ ha_ne
      rw [hrs, ← mul_assoc, haC, one_mul]
    have hlap : Δ (u t) x = ((a * r : ℝ) : ℂ) * Δ (utilde (r * t)) (q • x) := by
      rw [show u t = fun y ↦ (a : ℂ) * utilde (r * t) (q • y) from rfl,
        laplacian_const_mul, laplacian_comp_smul hq_ne, hq2]
      push_cast; ring
    have hnl : (ε : ℂ) * (starRingEnd ℂ (u t x) * u t x) * u t x = ((a * r : ℝ) : ℂ) *
        (((1 : ℝ) : ℂ) * (starRingEnd ℂ (utilde (r * t) (q • x)) *
          utilde (r * t) (q • x)) * utilde (r * t) (q • x)) := by
      simp only [u, map_mul, Complex.conj_ofReal]
      have hcC : (ε : ℂ) * ((a : ℂ) * (a : ℂ)) = (r : ℂ) := by
        exact_mod_cast (by rw [← pow_two]; exact hcubic : ε * (a * a) = r)
      push_cast
      linear_combination (a : ℂ) * (starRingEnd ℂ (utilde (r * t) (q • x)) *
        utilde (r * t) (q • x) * utilde (r * t) (q • x)) * hcC
    have har_ne : ((a * r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero ha_ne hr_ne
    have hderiv_of (hd : DifferentiableAt ℝ (fun s ↦ utilde s (q • x)) (r * t)) :
        deriv (fun s ↦ u s x) t = ((a * r : ℝ) : ℂ) * deriv (fun s ↦ utilde s (q • x)) (r * t) := by
      have h1 : HasDerivAt (fun s : ℝ ↦ r * s) r t := by simpa using (hasDerivAt_id t).const_mul r
      have hcomp : HasDerivAt (fun s : ℝ ↦ utilde (r * s) (q • x))
          (r • deriv (fun s ↦ utilde s (q • x)) (r * t)) t := HasDerivAt.scomp t hd.hasDerivAt h1
      have h2 := hcomp.const_mul (a : ℂ)
      rw [show (fun s ↦ u s x) = fun s ↦ (a : ℂ) * utilde (r * s) (q • x) from rfl,
        h2.deriv, Complex.real_smul]
      push_cast; ring
    refine ⟨fun ⟨hd, heq⟩ ↦ ?_, fun ⟨hd', heq⟩ ↦ ⟨hdiff_iff.mpr hd', ?_⟩⟩
    · have hd' := hdiff_iff.mp hd
      refine ⟨hd', mul_left_cancel₀ har_ne ?_⟩
      rw [hderiv_of hd', hlap, hnl] at heq
      linear_combination heq
    · rw [hderiv_of hd', hlap, hnl]
      linear_combination ((a * r : ℝ) : ℂ) * heq
  refine ⟨fun hu σ z ↦ ?_, fun hutilde t x ↦ (hpoint t x).mpr (hutilde (r * t) (q • x))⟩
  have hinst := (hpoint (r⁻¹ * σ) (q⁻¹ • z)).mp (hu (r⁻¹ * σ) (q⁻¹ • z))
  have hσ : r * (r⁻¹ * σ) = σ := by field_simp [hr_ne]
  have hz : q • q⁻¹ • z = z := by rw [smul_smul, mul_inv_cancel₀ hq_ne, one_smul]
  simpa [hσ, hz] using hinst

/-- Non-constant plane-wave witness for `rescaledCubicNLS_iff`: for any `ε > 0` and
`1 + 2β > 0`, there exists a spatially non-constant parameter-free cubic NLS solution `utilde`
whose rescaled counterpart `u` solves `IsCubicNLSSolution ε u` and is also spatially
non-constant. -/
theorem exists_nonconstant_rescaledCubicNLS_witness {ε β : ℝ} (hε : 0 < ε)
    (hβ : 0 < 1 + 2 * β) :
    ∃ utilde : ℝ → Vec3 → ℂ,
      let a := ε ^ ((2 * β - 1) / (2 * (1 + 2 * β)))
      let r := ε ^ (4 * β / (1 + 2 * β))
      let q := ε ^ (2 * β / (1 + 2 * β))
      let u : ℝ → Vec3 → ℂ := fun t x ↦ (a : ℂ) * utilde (r * t) (q • x)
      IsCubicNLSSolution 1 utilde ∧
      IsCubicNLSSolution ε u ∧
      (∃ z : Vec3, utilde 0 z ≠ utilde 0 0) ∧
      (∃ x : Vec3, u 0 x ≠ u 0 0) := by
  let k₀ : Vec3 := EuclideanSpace.single 0 Real.pi
  let ω : ℝ := ‖k₀‖ ^ 2 / 2 + 1 * Complex.normSq (1 : ℂ)
  let utilde : ℝ → Vec3 → ℂ := fun t z ↦
    (1 : ℂ) * Complex.exp (Complex.I * ((inner ℝ k₀ z - ω * t : ℝ) : ℂ))
  have hutilde : IsCubicNLSSolution 1 utilde := planeWave_isCubicNLSSolution 1 1 k₀
  refine ⟨utilde, ?_⟩
  dsimp only
  let z₁ : Vec3 := EuclideanSpace.single 0 1
  have hz₁ : utilde 0 z₁ ≠ utilde 0 0 := by
    have hinner1 : ⟪k₀, z₁⟫_ℝ = Real.pi := by simp [k₀, z₁, EuclideanSpace.inner_single_left]
    have h0 : utilde 0 0 = 1 := by simp [utilde]
    have h1 : utilde 0 z₁ = -1 := by
      simp only [utilde, hinner1, mul_zero, sub_zero, one_mul]
      rw [mul_comm, Complex.exp_pi_mul_I]
    rw [h1, h0]; norm_num
  have hq_ne : ε ^ (2 * β / (1 + 2 * β)) ≠ 0 := (Real.rpow_pos_of_pos hε _).ne'
  have ha_ne : ((ε ^ ((2 * β - 1) / (2 * (1 + 2 * β))) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hε _).ne'
  refine ⟨hutilde, (rescaledCubicNLS_iff hε hβ utilde).mpr hutilde, ⟨z₁, hz₁⟩,
    ⟨(ε ^ (2 * β / (1 + 2 * β)))⁻¹ • z₁, ?_⟩⟩
  simp only [mul_zero, smul_zero, smul_smul, mul_inv_cancel₀ hq_ne, one_smul, ne_eq,
    mul_eq_mul_left_iff, ha_ne, or_false]
  exact hz₁

end RescaledCubicNLS

/-! ### Power time changes `σ̄ ↔ τ̄` and the non-autonomous Gross–Pitaevskii equation -/

section TimeChangeAndTransform

/-- Forward power time change:
`σ̄(τ̄) = -(-(2β + 1) τ̄)^{1 / (2β + 1)}` for `τ̄ < 0` and `2β + 1 > 0`. -/
noncomputable def sigmaOfTauBar (β τbar : ℝ) : ℝ :=
  -(-(2 * β + 1) * τbar) ^ (1 / (2 * β + 1))

/-- Unfolding lemma for `sigmaOfTauBar`. -/
theorem sigmaOfTauBar_def (β τbar : ℝ) :
    sigmaOfTauBar β τbar = -(-(2 * β + 1) * τbar) ^ (1 / (2 * β + 1)) := by
  rw [sigmaOfTauBar]

/-- Evaluation formula for `sigmaOfTauBar`. -/
@[simp, grind =]
theorem sigmaOfTauBar_apply (β τbar : ℝ) :
    sigmaOfTauBar β τbar = -(-(2 * β + 1) * τbar) ^ (1 / (2 * β + 1)) := by
  rw [sigmaOfTauBar]

/-- For `2β + 1 > 0` and `τ̄ < 0`, `sigmaOfTauBar β τbar < 0`. -/
theorem sigmaOfTauBar_neg {β τbar : ℝ} (hβ : 0 < 2 * β + 1) (hτ : τbar < 0) :
    sigmaOfTauBar β τbar < 0 := by
  rw [sigmaOfTauBar_def, neg_lt_zero]
  exact Real.rpow_pos_of_pos (by nlinarith) _

/-- Exact power relation `(-σ̄(τ̄))^{2β + 1} = -(2β + 1) τ̄`. -/
theorem neg_sigmaOfTauBar_rpow {β τbar : ℝ} (hβ : 0 < 2 * β + 1) (hτ : τbar < 0) :
    (-sigmaOfTauBar β τbar) ^ (2 * β + 1) = -(2 * β + 1) * τbar := by
  have hpos : 0 < -(2 * β + 1) * τbar := by nlinarith
  rw [sigmaOfTauBar_def, neg_neg, ← Real.rpow_mul hpos.le,
    one_div_mul_cancel hβ.ne', Real.rpow_one]

/-- Exact derivative `dσ̄ / dτ̄ = (-σ̄)^{-2β}`:
for `2β + 1 > 0` and `τ̄ < 0`,
`HasDerivAt (sigmaOfTauBar β) ((-sigmaOfTauBar β τbar) ^ (-2 * β)) τbar`. -/
theorem hasDerivAt_sigmaOfTauBar {β τbar : ℝ} (hβ : 0 < 2 * β + 1) (hτ : τbar < 0) :
    HasDerivAt (sigmaOfTauBar β) ((-sigmaOfTauBar β τbar) ^ (-2 * β)) τbar := by
  have hpos : 0 < -(2 * β + 1) * τbar := by nlinarith
  have hβne : 2 * β + 1 ≠ 0 := hβ.ne'
  have hlin : HasDerivAt (fun s : ℝ ↦ -(2 * β + 1) * s) (-(2 * β + 1)) τbar := by
    simpa using (hasDerivAt_id τbar).const_mul (-(2 * β + 1))
  have hrpow := ((Real.hasDerivAt_rpow_const (p := 1 / (2 * β + 1)) (Or.inl hpos.ne')).comp
    τbar hlin).neg
  have hval :
      -(1 / (2 * β + 1) * (-(2 * β + 1) * τbar) ^ (1 / (2 * β + 1) - 1) * -(2 * β + 1)) =
        (-sigmaOfTauBar β τbar) ^ (-2 * β) := by
    rw [sigmaOfTauBar_def, neg_neg, ← Real.rpow_mul hpos.le,
      show 1 / (2 * β + 1) * (-2 * β) = 1 / (2 * β + 1) - 1 by field_simp [hβne]; ring]
    field_simp [hβne]
  rw [← hval]
  exact hrpow

/-- Inverse power time change `τ̄(σ̄) = -(-σ̄)^{2β + 1} / (2β + 1)` for `σ̄ < 0`. -/
noncomputable def tauBarOfSigma (β σ : ℝ) : ℝ :=
  -(-σ) ^ (2 * β + 1) / (2 * β + 1)

/-- Unfolding lemma for `tauBarOfSigma`. -/
theorem tauBarOfSigma_def (β σ : ℝ) :
    tauBarOfSigma β σ = -(-σ) ^ (2 * β + 1) / (2 * β + 1) := by
  rw [tauBarOfSigma]

/-- Evaluation formula for `tauBarOfSigma`. -/
@[simp, grind =]
theorem tauBarOfSigma_apply (β σ : ℝ) :
    tauBarOfSigma β σ = -(-σ) ^ (2 * β + 1) / (2 * β + 1) := by
  rw [tauBarOfSigma]

/-- For `2β + 1 > 0` and `σ < 0`, `tauBarOfSigma β σ < 0`. -/
theorem tauBarOfSigma_neg {β σ : ℝ} (hβ : 0 < 2 * β + 1) (hσ : σ < 0) :
    tauBarOfSigma β σ < 0 := by
  rw [tauBarOfSigma_def, div_lt_iff₀ hβ, zero_mul, neg_lt_zero]
  exact Real.rpow_pos_of_pos (neg_pos.mpr hσ) _

/-- **Exact derivative `dτ̄ / dσ̄ = (-σ̄)^{2β}`**: for `2β + 1 > 0` and `σ < 0`,
`HasDerivAt (tauBarOfSigma β) ((-σ) ^ (2 * β)) σ`. -/
theorem hasDerivAt_tauBarOfSigma {β σ : ℝ} (hβ : 0 < 2 * β + 1) (hσ : σ < 0) :
    HasDerivAt (tauBarOfSigma β) ((-σ) ^ (2 * β)) σ := by
  have hs_pos : 0 < -σ := neg_pos.mpr hσ
  have hβne : 2 * β + 1 ≠ 0 := hβ.ne'
  have h2 := (((Real.hasDerivAt_rpow_const (p := 2 * β + 1) (Or.inl hs_pos.ne')).comp σ
    (hasDerivAt_id σ).neg).neg).div_const (2 * β + 1)
  have hval : -((2 * β + 1) * (-σ) ^ (2 * β + 1 - 1) * -1) / (2 * β + 1) = (-σ) ^ (2 * β) := by
    rw [show 2 * β + 1 - 1 = 2 * β by ring]; field_simp [hβne]
  rw [← hval]
  exact h2

/-- Left-inverse identity `sigmaOfTauBar β (tauBarOfSigma β σ) = σ` for `2β + 1 > 0` and
`σ < 0`. -/
theorem sigmaOfTauBar_tauBarOfSigma {β σ : ℝ} (hβ : 0 < 2 * β + 1) (hσ : σ < 0) :
    sigmaOfTauBar β (tauBarOfSigma β σ) = σ := by
  have hs_pos : 0 < -σ := neg_pos.mpr hσ
  have hβne : 2 * β + 1 ≠ 0 := hβ.ne'
  rw [sigmaOfTauBar_def, tauBarOfSigma_def,
    show -(2 * β + 1) * (-(-σ) ^ (2 * β + 1) / (2 * β + 1)) = (-σ) ^ (2 * β + 1) by
      field_simp [hβne],
    ← Real.rpow_mul hs_pos.le, mul_one_div_cancel hβne, Real.rpow_one, neg_neg]

/-- Right-inverse identity `tauBarOfSigma β (sigmaOfTauBar β τbar) = τbar` for `2β + 1 > 0` and
`τbar < 0`. -/
theorem tauBarOfSigma_sigmaOfTauBar {β τbar : ℝ} (hβ : 0 < 2 * β + 1) (hτ : τbar < 0) :
    tauBarOfSigma β (sigmaOfTauBar β τbar) = τbar := by
  have hβne : 2 * β + 1 ≠ 0 := hβ.ne'
  rw [tauBarOfSigma_def, neg_sigmaOfTauBar_rpow hβ hτ]
  field_simp [hβne]

private lemma fderiv_uncurry_apply_pair {V : ℝ → Vec3 → ℂ} {τbar : ℝ} {z : Vec3}
    (hV : DifferentiableAt ℝ (Function.uncurry V) (τbar, z)) (dr : ℝ) (dw : Vec3) :
    (fderiv ℝ (Function.uncurry V) (τbar, z)) (dr, dw) =
      (dr : ℂ) * deriv (fun r ↦ V r z) τbar + fderiv ℝ (V τbar) z dw := by
  let L : ℝ × Vec3 →L[ℝ] ℂ := fderiv ℝ (Function.uncurry V) (τbar, z)
  have hFV : HasFDerivAt (Function.uncurry V) L (τbar, z) := hV.hasFDerivAt
  have hg₁ : HasFDerivAt (fun r : ℝ ↦ (r, z))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Vec3)) τbar :=
    (hasFDerivAt_id τbar).prodMk (hasFDerivAt_const z τbar)
  have h₁ : HasDerivAt (fun r ↦ V r z) (L (1, 0)) τbar := by
    simpa [Function.comp_def] using (HasFDerivAt.comp τbar hFV hg₁).hasDerivAt
  have h₂ : HasFDerivAt (V τbar)
      (L.comp ((0 : Vec3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec3))) z :=
    hFV.comp z ((hasFDerivAt_const τbar z).prodMk (hasFDerivAt_id z))
  have hsplit : ((dr, dw) : ℝ × Vec3) = dr • ((1 : ℝ), (0 : Vec3)) + (0, dw) := by ext <;> simp
  change L (dr, dw) = (dr : ℂ) * deriv (fun r ↦ V r z) τbar + fderiv ℝ (V τbar) z dw
  rw [hsplit, map_add, map_smul, Complex.real_smul, h₁.deriv, h₂.fderiv]
  rfl

/-- General self-similar transformation to the non-autonomous NLS:
for `2β + 1 > 0`, amplitude exponent `γ : ℝ`, `σ < 0`, and `x : Vec3`, set `z = (-σ)^β • x`,
`τbar = tauBarOfSigma β σ`, and `u(s, y) = (-s)^γ · V(tauBarOfSigma β s, (-s)^β • y)`. If
`Function.uncurry V` is `ℝ`-differentiable at `(τbar, z)`, then `u` satisfies the parameter-free
cubic NLS `i ∂_s u = -(1/2) Δ u + |u|² u` at `(σ, x)` if and only if `V` satisfies
`i ∂_{τ̄} V - i (γ V + β (D_z V)(z)) (-(2β + 1) τ̄)^{-1}
  = -(1/2) Δ_z V + (-(2β + 1) τ̄)^{(2γ - 2β) / (2β + 1)} |V|² V` at `(τbar, z)`,
where `(D_z V)(z) = fderiv ℝ (V τbar) z z` is the radial directional derivative `z · ∇_z V`. -/
theorem nonAutonomousNLS_transform {β γ σ : ℝ} (hβ : 0 < 2 * β + 1) (hσ : σ < 0)
    (V : ℝ → Vec3 → ℂ) (x : Vec3)
    (hV : DifferentiableAt ℝ (Function.uncurry V) (tauBarOfSigma β σ, ((-σ) ^ β) • x)) :
    let z : Vec3 := ((-σ) ^ β) • x
    let τbar : ℝ := tauBarOfSigma β σ
    let u : ℝ → Vec3 → ℂ :=
      fun s y ↦ (((-s) ^ γ : ℝ) : ℂ) * V (tauBarOfSigma β s) (((-s) ^ β) • y)
    (Complex.I * deriv (fun s ↦ u s x) σ =
        -(1 / 2 : ℂ) * Δ (u σ) x + (starRingEnd ℂ (u σ x) * u σ x) * u σ x) ↔
      (Complex.I * deriv (fun r ↦ V r z) τbar -
          Complex.I * ((γ : ℂ) * V τbar z + (β : ℂ) * fderiv ℝ (V τbar) z z) *
            (((-(2 * β + 1) * τbar) ^ (-1 : ℝ) : ℝ) : ℂ) =
        -(1 / 2 : ℂ) * Δ (V τbar) z +
          (((-(2 * β + 1) * τbar) ^ ((2 * γ - 2 * β) / (2 * β + 1)) : ℝ) : ℂ) *
            (starRingEnd ℂ (V τbar z) * V τbar z) * V τbar z) := by
  intro z τbar u
  have hs_pos : 0 < -σ := neg_pos.mpr hσ
  have hβne : 2 * β + 1 ≠ 0 := hβ.ne'
  have hτbar_eq : -(2 * β + 1) * τbar = (-σ) ^ (2 * β + 1) := by
    simp only [τbar, tauBarOfSigma_def]; field_simp [hβne]
  have hneg_deriv : HasDerivAt (fun s : ℝ ↦ -s) (-1) σ := (hasDerivAt_id σ).neg
  have hamp_deriv : HasDerivAt (fun s : ℝ ↦ ((-s) ^ γ : ℝ)) (-γ * (-σ) ^ (γ - 1)) σ := by
    simpa only [Function.comp_def, mul_neg, mul_one, neg_mul] using
      (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hs_pos.ne')).comp σ hneg_deriv
  have hsc_deriv : HasDerivAt (fun s : ℝ ↦ (-s) ^ β) (-β * (-σ) ^ (β - 1)) σ := by
    simpa only [Function.comp_def, mul_neg, mul_one, neg_mul] using
      (Real.hasDerivAt_rpow_const (p := β) (Or.inl hs_pos.ne')).comp σ hneg_deriv
  have hvec_deriv : HasDerivAt (fun s : ℝ ↦ ((-s) ^ β) • x)
      ((-β * (-σ) ^ (-1 : ℝ)) • z) σ := by
    convert hsc_deriv.smul_const x using 1
    simp only [z, smul_smul]; congr 1
    rw [show (-σ) ^ (β - 1) = (-σ) ^ (-1 : ℝ) * (-σ) ^ β by
      rw [← Real.rpow_add hs_pos]; congr 1; ring]; ring
  have hpair_deriv : HasDerivAt (fun s : ℝ ↦ (tauBarOfSigma β s, ((-s) ^ β) • x))
      ((-σ) ^ (2 * β), (-β * (-σ) ^ (-1 : ℝ)) • z) σ :=
    (hasDerivAt_tauBarOfSigma hβ hσ).prodMk hvec_deriv
  have hV_comp : HasDerivAt (fun s : ℝ ↦ V (tauBarOfSigma β s) (((-s) ^ β) • x))
      ((((-σ) ^ (2 * β) : ℝ) : ℂ) * deriv (fun r ↦ V r z) τbar -
        ((β * (-σ) ^ (-1 : ℝ) : ℝ) : ℂ) * fderiv ℝ (V τbar) z z) σ := by
    have hcomp := HasFDerivAt.comp_hasDerivAt σ hV.hasFDerivAt hpair_deriv
    have hval := fderiv_uncurry_apply_pair hV ((-σ) ^ (2 * β)) ((-β * (-σ) ^ (-1 : ℝ)) • z)
    rw [map_smul, Complex.real_smul] at hval
    have hval' : (fderiv ℝ (Function.uncurry V) (τbar, z))
        ((-σ) ^ (2 * β), (-β * (-σ) ^ (-1 : ℝ)) • z) =
        (((-σ) ^ (2 * β) : ℝ) : ℂ) * deriv (fun r ↦ V r z) τbar -
          ((β * (-σ) ^ (-1 : ℝ) : ℝ) : ℂ) * fderiv ℝ (V τbar) z z := by
      rw [hval]; push_cast; ring
    exact hval' ▸ hcomp
  have hu_deriv : HasDerivAt (fun s : ℝ ↦ u s x)
      ((((-σ) ^ γ * (-σ) ^ (2 * β) : ℝ) : ℂ) * deriv (fun r ↦ V r z) τbar -
        ((((-σ) ^ (γ - 1) : ℝ) : ℂ) *
          ((γ : ℂ) * V τbar z + (β : ℂ) * fderiv ℝ (V τbar) z z))) σ := by
    have hmul : HasDerivAt (fun s : ℝ ↦ u s x)
        (((-γ * (-σ) ^ (γ - 1) : ℝ) : ℂ) * V τbar z +
          (((-σ) ^ γ : ℝ) : ℂ) * ((((-σ) ^ (2 * β) : ℝ) : ℂ) * deriv (fun r ↦ V r z) τbar -
            ((β * (-σ) ^ (-1 : ℝ) : ℝ) : ℂ) * fderiv ℝ (V τbar) z z)) σ :=
      hamp_deriv.ofReal_comp.mul hV_comp
    have hpowC : (((-σ) ^ γ : ℝ) : ℂ) * (((-σ) ^ (-1 : ℝ) : ℝ) : ℂ) =
        (((-σ) ^ (γ - 1) : ℝ) : ℂ) := by
      exact_mod_cast (by rw [← Real.rpow_add hs_pos, sub_eq_add_neg] :
        (-σ) ^ γ * (-σ) ^ (-1 : ℝ) = (-σ) ^ (γ - 1))
    refine hmul.congr_deriv ?_
    push_cast
    rw [← hpowC]
    ring
  set P : ℝ := (-σ) ^ (γ + 2 * β)
  have hP_ne : (P : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos hs_pos _).ne'
  have hP_mul : (-σ) ^ γ * (-σ) ^ (2 * β) = P := (Real.rpow_add hs_pos _ _).symm
  have hP_div1 : (-σ) ^ (γ - 1) = P * (-(2 * β + 1) * τbar) ^ (-1 : ℝ) := by
    rw [hτbar_eq, ← Real.rpow_mul hs_pos.le, ← Real.rpow_add hs_pos]; congr 1; ring
  have hP_nl : (-σ) ^ (3 * γ) =
      P * (-(2 * β + 1) * τbar) ^ ((2 * γ - 2 * β) / (2 * β + 1)) := by
    rw [hτbar_eq, ← Real.rpow_mul hs_pos.le, ← Real.rpow_add hs_pos]
    congr 1; field_simp [hβne]; ring
  have hlap : Δ (u σ) x = (P : ℂ) * Δ (V τbar) z := by
    have hq_ne : (-σ) ^ β ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
    rw [show u σ = fun y ↦ (((-σ) ^ γ : ℝ) : ℂ) * V τbar (((-σ) ^ β) • y) from rfl,
      laplacian_const_mul, laplacian_comp_smul hq_ne,
      show ((-σ) ^ β) ^ 2 = (-σ) ^ (2 * β) by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hs_pos.le]; congr 1; push_cast; ring,
      ← mul_assoc]
    congr 1; exact_mod_cast hP_mul
  have hnl : (starRingEnd ℂ (u σ x) * u σ x) * u σ x =
      (P : ℂ) * ((((-(2 * β + 1) * τbar) ^ ((2 * γ - 2 * β) / (2 * β + 1)) : ℝ) : ℂ) *
        (starRingEnd ℂ (V τbar z) * V τbar z) * V τbar z) := by
    simp only [u, map_mul, Complex.conj_ofReal]
    have h3 : (-σ) ^ γ * (-σ) ^ γ * (-σ) ^ γ = (-σ) ^ (3 * γ) := by
      rw [← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos]; congr 1; ring
    have h3C : (((-σ) ^ γ : ℝ) : ℂ) * (((-σ) ^ γ : ℝ) : ℂ) * (((-σ) ^ γ : ℝ) : ℂ) =
        (P : ℂ) * ((((-(2 * β + 1) * τbar) ^ ((2 * γ - 2 * β) / (2 * β + 1)) : ℝ) : ℂ)) := by
      exact_mod_cast (h3.trans hP_nl)
    linear_combination ((starRingEnd ℂ (V τbar z) * V τbar z) * V τbar z) * h3C
  rw [hu_deriv.deriv, hlap, hnl, hP_mul, hP_div1]
  push_cast
  exact ⟨fun h ↦ mul_left_cancel₀ hP_ne (by linear_combination h),
    fun h ↦ by linear_combination (P : ℂ) * h⟩

/-- Specialization `γ = (β - 1) / 2` to the non-autonomous Gross–Pitaevskii equation with
nonlinear exponent `-(β + 1) / (2β + 1)`. -/
theorem nonAutonomousNLS_paper_iff {β σ : ℝ} (hβ : 0 < 2 * β + 1) (hσ : σ < 0)
    (V : ℝ → Vec3 → ℂ) (x : Vec3)
    (hV : DifferentiableAt ℝ (Function.uncurry V) (tauBarOfSigma β σ, ((-σ) ^ β) • x)) :
    let z : Vec3 := ((-σ) ^ β) • x
    let τbar : ℝ := tauBarOfSigma β σ
    let u : ℝ → Vec3 → ℂ := fun s y ↦
      (((-s) ^ ((β - 1) / 2) : ℝ) : ℂ) * V (tauBarOfSigma β s) (((-s) ^ β) • y)
    (Complex.I * deriv (fun s ↦ u s x) σ =
        -(1 / 2 : ℂ) * Δ (u σ) x + (starRingEnd ℂ (u σ x) * u σ x) * u σ x) ↔
      (Complex.I * deriv (fun r ↦ V r z) τbar -
          Complex.I *
            ((((β - 1) / 2 : ℝ) : ℂ) * V τbar z + (β : ℂ) * fderiv ℝ (V τbar) z z) *
            (((-(2 * β + 1) * τbar) ^ (-1 : ℝ) : ℝ) : ℂ) =
        -(1 / 2 : ℂ) * Δ (V τbar) z +
          (((-(2 * β + 1) * τbar) ^ (-((β + 1) / (2 * β + 1))) : ℝ) : ℂ) *
            (starRingEnd ℂ (V τbar z) * V τbar z) * V τbar z) := by
  have hexp : (2 * ((β - 1) / 2) - 2 * β) / (2 * β + 1) = -((β + 1) / (2 * β + 1)) := by ring
  simpa only [hexp] using nonAutonomousNLS_transform (γ := (β - 1) / 2) hβ hσ V x hV

/-- Repaired specialization `γ = (β - 1/2) / 2` matching the self-similar kinetic spectrum
prefactor `(-σ̄)^{-(2β + 1/2)}`, simplifying the cubic nonlinearity exponent to `-1/2` for
every `β`. -/
theorem nonAutonomousNLS_repaired_iff {β σ : ℝ} (hβ : 0 < 2 * β + 1) (hσ : σ < 0)
    (V : ℝ → Vec3 → ℂ) (x : Vec3)
    (hV : DifferentiableAt ℝ (Function.uncurry V) (tauBarOfSigma β σ, ((-σ) ^ β) • x)) :
    let z : Vec3 := ((-σ) ^ β) • x
    let τbar : ℝ := tauBarOfSigma β σ
    let u : ℝ → Vec3 → ℂ := fun s y ↦
      (((-s) ^ ((β - 1 / 2) / 2) : ℝ) : ℂ) * V (tauBarOfSigma β s) (((-s) ^ β) • y)
    (Complex.I * deriv (fun s ↦ u s x) σ =
        -(1 / 2 : ℂ) * Δ (u σ) x + (starRingEnd ℂ (u σ x) * u σ x) * u σ x) ↔
      (Complex.I * deriv (fun r ↦ V r z) τbar -
          Complex.I *
            ((((β - 1 / 2) / 2 : ℝ) : ℂ) * V τbar z + (β : ℂ) * fderiv ℝ (V τbar) z z) *
            (((-(2 * β + 1) * τbar) ^ (-1 : ℝ) : ℝ) : ℂ) =
        -(1 / 2 : ℂ) * Δ (V τbar) z +
          (((-(2 * β + 1) * τbar) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            (starRingEnd ℂ (V τbar z) * V τbar z) * V τbar z) := by
  have hβne : 2 * β + 1 ≠ 0 := hβ.ne'
  have hexp : (2 * ((β - 1 / 2) / 2) - 2 * β) / (2 * β + 1) = -(1 / 2 : ℝ) := by
    field_simp [hβne]; ring
  simpa only [hexp] using nonAutonomousNLS_transform (γ := (β - 1 / 2) / 2) hβ hσ V x hV

end TimeChangeAndTransform

/-! ### Asymptotic leading-order linear Schrödinger limit as `τ̄ → -∞` (lines 3000–3002) -/

section LinearSchrodingerLimit

/-- Free linear Schrödinger PDE operator `i ∂_{τ̄} V(τ̄, z) + (1/2) Δ_z V(τ̄, z)`. -/
noncomputable def linearSchrodingerOp (V : ℝ → Vec3 → ℂ) (τbar : ℝ) (z : Vec3) : ℂ :=
  Complex.I * deriv (fun r ↦ V r z) τbar + (1 / 2 : ℂ) * Δ (V τbar) z

/-- Unfolding lemma for `linearSchrodingerOp`. -/
theorem linearSchrodingerOp_def (V : ℝ → Vec3 → ℂ) (τbar : ℝ) (z : Vec3) :
    linearSchrodingerOp V τbar z =
      Complex.I * deriv (fun r ↦ V r z) τbar + (1 / 2 : ℂ) * Δ (V τbar) z := by
  rw [linearSchrodingerOp]

/-- Evaluation formula for `linearSchrodingerOp`. -/
@[simp, grind =]
theorem linearSchrodingerOp_apply (V : ℝ → Vec3 → ℂ) (τbar : ℝ) (z : Vec3) :
    linearSchrodingerOp V τbar z =
      Complex.I * deriv (fun r ↦ V r z) τbar + (1 / 2 : ℂ) * Δ (V τbar) z := by
  rw [linearSchrodingerOp]

/-- Full non-autonomous Gross–Pitaevskii PDE residual:
`i ∂_{τ̄} V - i (γ V + β (D_z V)(z)) (-(2β + 1) τ̄)^{-1} + (1/2) Δ_z V
  - (-(2β + 1) τ̄)^{(2γ - 2β) / (2β + 1)} |V|² V`. -/
noncomputable def nonAutonomousNLSOp (β γ : ℝ) (V : ℝ → Vec3 → ℂ) (τbar : ℝ) (z : Vec3) : ℂ :=
  Complex.I * deriv (fun r ↦ V r z) τbar -
    Complex.I * ((γ : ℂ) * V τbar z + (β : ℂ) * fderiv ℝ (V τbar) z z) *
      (((-(2 * β + 1) * τbar) ^ (-1 : ℝ) : ℝ) : ℂ) +
    (1 / 2 : ℂ) * Δ (V τbar) z -
    (((-(2 * β + 1) * τbar) ^ ((2 * γ - 2 * β) / (2 * β + 1)) : ℝ) : ℂ) *
      (starRingEnd ℂ (V τbar z) * V τbar z) * V τbar z

/-- Unfolding lemma for `nonAutonomousNLSOp`. -/
theorem nonAutonomousNLSOp_def (β γ : ℝ) (V : ℝ → Vec3 → ℂ) (τbar : ℝ) (z : Vec3) :
    nonAutonomousNLSOp β γ V τbar z =
      Complex.I * deriv (fun r ↦ V r z) τbar -
        Complex.I * ((γ : ℂ) * V τbar z + (β : ℂ) * fderiv ℝ (V τbar) z z) *
          (((-(2 * β + 1) * τbar) ^ (-1 : ℝ) : ℝ) : ℂ) +
        (1 / 2 : ℂ) * Δ (V τbar) z -
        (((-(2 * β + 1) * τbar) ^ ((2 * γ - 2 * β) / (2 * β + 1)) : ℝ) : ℂ) *
          (starRingEnd ℂ (V τbar z) * V τbar z) * V τbar z := by
  rw [nonAutonomousNLSOp]

/-- Evaluation formula for `nonAutonomousNLSOp`. -/
@[simp, grind =]
theorem nonAutonomousNLSOp_apply (β γ : ℝ) (V : ℝ → Vec3 → ℂ) (τbar : ℝ) (z : Vec3) :
    nonAutonomousNLSOp β γ V τbar z =
      Complex.I * deriv (fun r ↦ V r z) τbar -
        Complex.I * ((γ : ℂ) * V τbar z + (β : ℂ) * fderiv ℝ (V τbar) z z) *
          (((-(2 * β + 1) * τbar) ^ (-1 : ℝ) : ℝ) : ℂ) +
        (1 / 2 : ℂ) * Δ (V τbar) z -
        (((-(2 * β + 1) * τbar) ^ ((2 * γ - 2 * β) / (2 * β + 1)) : ℝ) : ℂ) *
          (starRingEnd ℂ (V τbar z) * V τbar z) * V τbar z := by
  rw [nonAutonomousNLSOp]

/-- General negative-power decay `(-(2β + 1) τ̄)^{-p} → 0` as `τ̄ → -∞` for `2β + 1 > 0` and
`p > 0`. -/
theorem tendsto_scaledTauBar_rpow_neg_atBot {β p : ℝ} (hβ : 0 < 2 * β + 1) (hp : 0 < p) :
    Tendsto (fun τbar : ℝ ↦ (-(2 * β + 1) * τbar) ^ (-p)) atBot (nhds 0) := by
  have htop : Tendsto (fun τbar : ℝ ↦ -(2 * β + 1) * τbar) atBot atTop :=
    (Tendsto.const_mul_atTop hβ tendsto_neg_atBot_atTop).congr fun _ ↦ by ring
  exact (tendsto_rpow_neg_atTop hp).comp htop

/-- Asymptotic vanishing of the dilation/drift coefficient `(-(2β + 1) τ̄)^{-1} → 0` as
`τ̄ → -∞` for `2β + 1 > 0`. -/
theorem tendsto_nonAutonomous_drift_coeff_atBot {β : ℝ} (hβ : 0 < 2 * β + 1) :
    Tendsto (fun τbar : ℝ ↦ (-(2 * β + 1) * τbar) ^ (-1 : ℝ)) atBot (nhds 0) :=
  tendsto_scaledTauBar_rpow_neg_atBot hβ one_pos

/-- Asymptotic vanishing of the cubic nonlinearity coefficient
`(-(2β + 1) τ̄)^{-(β + 1) / (2β + 1)} → 0` as `τ̄ → -∞` for `2β + 1 > 0`
(which automatically implies `β + 1 > 1/2 > 0`, including `β = 1/2`). -/
theorem tendsto_nonAutonomous_cubic_coeff_paper_atBot {β : ℝ} (hβ : 0 < 2 * β + 1) :
    Tendsto (fun τbar : ℝ ↦ (-(2 * β + 1) * τbar) ^ (-((β + 1) / (2 * β + 1))))
      atBot (nhds 0) :=
  tendsto_scaledTauBar_rpow_neg_atBot hβ (div_pos (by linarith) hβ)

/-- Asymptotic vanishing of the repaired cubic nonlinearity coefficient
`(-(2β + 1) τ̄)^{-1/2} → 0` as `τ̄ → -∞` for `2β + 1 > 0`. -/
theorem tendsto_nonAutonomous_cubic_coeff_repaired_atBot {β : ℝ} (hβ : 0 < 2 * β + 1) :
    Tendsto (fun τbar : ℝ ↦ (-(2 * β + 1) * τbar) ^ (-(1 / 2 : ℝ))) atBot (nhds 0) :=
  tendsto_scaledTauBar_rpow_neg_atBot hβ (by norm_num)

/-- Asymptotic convergence of the non-autonomous Gross–Pitaevskii operator to the free linear
Schrödinger operator as `τ̄ → -∞`: whenever `2β + 1 > 0`, `γ < β` (which includes both
`γ = (β - 1) / 2` and `γ = (β - 1/2) / 2`), and `(V τ̄ z, fderiv ℝ (V τ̄) z z)` is bounded for
`τ̄` near `-∞`, `nonAutonomousNLSOp β γ V τ̄ z - linearSchrodingerOp V τ̄ z → 0` as `τ̄ → -∞`. -/
theorem tendsto_nonAutonomousNLSOp_sub_linearSchrodingerOp_atBot {β γ : ℝ}
    (hβ : 0 < 2 * β + 1) (hγβ : γ < β) (V : ℝ → Vec3 → ℂ) (z : Vec3)
    (hbd : ∃ C : ℝ, ∀ᶠ τbar in atBot, ‖V τbar z‖ ≤ C ∧ ‖fderiv ℝ (V τbar) z z‖ ≤ C) :
    Tendsto (fun τbar : ℝ ↦ nonAutonomousNLSOp β γ V τbar z - linearSchrodingerOp V τbar z)
      atBot (nhds 0) := by
  obtain ⟨C, hC⟩ := hbd
  let M : ℝ := max C 0
  have hM_nonneg : 0 ≤ M := le_max_right C 0
  let p : ℝ := (2 * β - 2 * γ) / (2 * β + 1)
  have hp_pos : 0 < p := div_pos (by linarith) hβ
  have hupper : Tendsto (fun τbar : ℝ ↦
      (|γ| + |β|) * M * (-(2 * β + 1) * τbar) ^ (-1 : ℝ) +
        M ^ 3 * (-(2 * β + 1) * τbar) ^ (-p)) atBot (nhds 0) := by
    simpa using ((tendsto_nonAutonomous_drift_coeff_atBot hβ).const_mul ((|γ| + |β|) * M)).add
      ((tendsto_scaledTauBar_rpow_neg_atBot hβ hp_pos).const_mul (M ^ 3))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
  filter_upwards [hC, eventually_lt_atBot (0 : ℝ)] with τbar ⟨hV_le, hDV_le⟩ hτ
  have hVM : ‖V τbar z‖ ≤ M := hV_le.trans (le_max_left C 0)
  have hDVM : ‖fderiv ℝ (V τbar) z z‖ ≤ M := hDV_le.trans (le_max_left C 0)
  have hpos_arg : 0 ≤ -(2 * β + 1) * τbar := by nlinarith
  have hd_eq : nonAutonomousNLSOp β γ V τbar z - linearSchrodingerOp V τbar z =
      -(Complex.I * ((γ : ℂ) * V τbar z + (β : ℂ) * fderiv ℝ (V τbar) z z) *
          (((-(2 * β + 1) * τbar) ^ (-1 : ℝ) : ℝ) : ℂ)) -
        (((-(2 * β + 1) * τbar) ^ (-p) : ℝ) : ℂ) *
          (starRingEnd ℂ (V τbar z) * V τbar z) * V τbar z := by
    rw [nonAutonomousNLSOp_def, linearSchrodingerOp_def,
      show (2 * γ - 2 * β) / (2 * β + 1) = -p by dsimp only [p]; ring]; ring
  rw [hd_eq]
  have hc1_nonneg : 0 ≤ (-(2 * β + 1) * τbar) ^ (-1 : ℝ) := Real.rpow_nonneg hpos_arg _
  have hc2_nonneg : 0 ≤ (-(2 * β + 1) * τbar) ^ (-p) := Real.rpow_nonneg hpos_arg _
  have hterm1 : ‖Complex.I * ((γ : ℂ) * V τbar z + (β : ℂ) * fderiv ℝ (V τbar) z z) *
      (((-(2 * β + 1) * τbar) ^ (-1 : ℝ) : ℝ) : ℂ)‖ ≤
      (|γ| + |β|) * M * (-(2 * β + 1) * τbar) ^ (-1 : ℝ) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hc1_nonneg]
    refine mul_le_mul_of_nonneg_right ?_ hc1_nonneg
    calc ‖(γ : ℂ) * V τbar z + (β : ℂ) * fderiv ℝ (V τbar) z z‖
        ≤ |γ| * ‖V τbar z‖ + |β| * ‖fderiv ℝ (V τbar) z z‖ := by
          simpa [Complex.norm_real] using norm_add_le ((γ : ℂ) * V τbar z)
            ((β : ℂ) * fderiv ℝ (V τbar) z z)
      _ ≤ |γ| * M + |β| * M := add_le_add (mul_le_mul_of_nonneg_left hVM (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hDVM (abs_nonneg _))
      _ = (|γ| + |β|) * M := by ring
  have hterm2 : ‖(((-(2 * β + 1) * τbar) ^ (-p) : ℝ) : ℂ) *
      (starRingEnd ℂ (V τbar z) * V τbar z) * V τbar z‖ ≤
      M ^ 3 * (-(2 * β + 1) * τbar) ^ (-p) := by
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg hc2_nonneg]
    have hV2 : ‖V τbar z‖ * ‖V τbar z‖ ≤ M * M := mul_le_mul hVM hVM (norm_nonneg _) hM_nonneg
    have hV3 : ‖V τbar z‖ * ‖V τbar z‖ * ‖V τbar z‖ ≤ M ^ 3 := by
      simpa [pow_three, mul_assoc] using
        mul_le_mul hV2 hVM (norm_nonneg _) (mul_nonneg hM_nonneg hM_nonneg)
    nlinarith
  have htri : ‖-(Complex.I * ((γ : ℂ) * V τbar z + (β : ℂ) * fderiv ℝ (V τbar) z z) *
        (((-(2 * β + 1) * τbar) ^ (-1 : ℝ) : ℝ) : ℂ)) -
      (((-(2 * β + 1) * τbar) ^ (-p) : ℝ) : ℂ) *
        (starRingEnd ℂ (V τbar z) * V τbar z) * V τbar z‖ ≤
      ‖Complex.I * ((γ : ℂ) * V τbar z + (β : ℂ) * fderiv ℝ (V τbar) z z) *
        (((-(2 * β + 1) * τbar) ^ (-1 : ℝ) : ℝ) : ℂ)‖ +
      ‖(((-(2 * β + 1) * τbar) ^ (-p) : ℝ) : ℂ) *
        (starRingEnd ℂ (V τbar z) * V τbar z) * V τbar z‖ := by
    simpa only [norm_neg] using norm_sub_le
      (-(Complex.I * ((γ : ℂ) * V τbar z + (β : ℂ) * fderiv ℝ (V τbar) z z) *
        (((-(2 * β + 1) * τbar) ^ (-1 : ℝ) : ℝ) : ℂ)))
      ((((-(2 * β + 1) * τbar) ^ (-p) : ℝ) : ℂ) *
        (starRingEnd ℂ (V τbar z) * V τbar z) * V τbar z)
  exact htri.trans (add_le_add hterm1 hterm2)

/-- Stationary spatial profile specialization of
`tendsto_nonAutonomousNLSOp_sub_linearSchrodingerOp_atBot`: for any `W : Vec3 → ℂ`, `z : Vec3`,
and `2β + 1 > 0`, `nonAutonomousNLSOp β ((β - 1) / 2) (fun _ ↦ W) τ̄ z -
linearSchrodingerOp (fun _ ↦ W) τ̄ z → 0` as `τ̄ → -∞`. -/
theorem tendsto_nonAutonomousNLSOp_stationary_atBot {β : ℝ} (hβ : 0 < 2 * β + 1)
    (W : Vec3 → ℂ) (z : Vec3) :
    Tendsto (fun τbar : ℝ ↦
        nonAutonomousNLSOp β ((β - 1) / 2) (fun _ ↦ W) τbar z -
          linearSchrodingerOp (fun _ ↦ W) τbar z)
      atBot (nhds 0) :=
  tendsto_nonAutonomousNLSOp_sub_linearSchrodingerOp_atBot (γ := (β - 1) / 2) hβ (by linarith)
    (fun _ ↦ W) z ⟨max ‖W z‖ ‖fderiv ℝ W z z‖,
      Eventually.of_forall fun _ ↦ ⟨le_max_left _ _, le_max_right _ _⟩⟩

/-- Dispersive free plane-wave witness for the `τ̄ → -∞` linear Schrödinger limit:
for `2β + 1 > 0`, amplitude `A : ℂ`, and wave vector `k₀ : Vec3`, the dispersive plane wave
`V(τ̄, z) = A · exp(i (⟪k₀, z⟫ - (|k₀|² / 2) τ̄))` is jointly `ℝ`-differentiable everywhere, solves
`linearSchrodingerOp V τ̄ z = 0` identically, and has vanishing non-autonomous Gross–Pitaevskii
residual `nonAutonomousNLSOp β ((β - 1) / 2) V τ̄ z → 0` as `τ̄ → -∞`. -/
theorem tendsto_nonAutonomousNLSOp_planeWave_atBot {β : ℝ} (hβ : 0 < 2 * β + 1)
    (A : ℂ) (k₀ z : Vec3) :
    let ω : ℝ := ‖k₀‖ ^ 2 / 2
    let V : ℝ → Vec3 → ℂ := fun τbar y ↦
      A * Complex.exp (Complex.I * ((inner ℝ k₀ y - ω * τbar : ℝ) : ℂ))
    (∀ τbar : ℝ, DifferentiableAt ℝ (Function.uncurry V) (τbar, z)) ∧
    (∀ τbar : ℝ, linearSchrodingerOp V τbar z = 0) ∧
    Tendsto (fun τbar : ℝ ↦ nonAutonomousNLSOp β ((β - 1) / 2) V τbar z) atBot (nhds 0) := by
  intro ω V
  have hlin : IsCubicNLSSolution 0 V := by simpa [V, ω] using planeWave_isCubicNLSSolution 0 A k₀
  have hlinOp (τbar : ℝ) : linearSchrodingerOp V τbar z = 0 := by
    obtain ⟨_, heq⟩ := (isCubicNLSSolution_iff 0 V).mp hlin τbar z
    rw [linearSchrodingerOp_def, heq]; simp
  let Lz : Vec3 →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k₀))
  have hdiff (τbar : ℝ) : DifferentiableAt ℝ (Function.uncurry V) (τbar, z) := by
    let φ : ℝ × Vec3 →L[ℝ] ℝ := (innerSL ℝ k₀).comp (ContinuousLinearMap.snd ℝ ℝ Vec3) -
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) ω).comp
        (ContinuousLinearMap.fst ℝ ℝ Vec3)
    rw [show Function.uncurry V = fun p : ℝ × Vec3 ↦ A * Complex.exp (Complex.I * (φ p : ℂ)) by
      ext ⟨r, y⟩; simp [V, φ, mul_comm]]
    exact (Complex.differentiableAt_exp.comp (τbar, z)
      ((Complex.ofRealCLM.differentiableAt.comp (τbar, z) φ.differentiableAt).const_mul
        Complex.I)).const_mul A
  refine ⟨hdiff, hlinOp, ?_⟩
  have hbd : ∃ C : ℝ, ∀ᶠ τbar in atBot, ‖V τbar z‖ ≤ C ∧ ‖fderiv ℝ (V τbar) z z‖ ≤ C := by
    refine ⟨max ‖A‖ (‖A‖ * ‖Lz z‖), Eventually.of_forall fun τbar ↦ ?_⟩
    have hVnorm : ‖V τbar z‖ = ‖A‖ := by
      dsimp only [V]; rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    let c : ℂ := A * Complex.exp (Complex.I * ((-ω * τbar : ℝ) : ℂ))
    have hsep : V τbar = fun y : Vec3 ↦ c * Complex.exp (Lz y) := by
      ext y; simp only [V, c, Lz, smul_apply, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul]
      rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    have hc : HasFDerivAt (fun y : Vec3 ↦ c * Complex.exp (Lz y)) ((V τbar z) • Lz) z := by
      refine ((((Complex.hasDerivAt_exp (Lz z)).hasFDerivAt.restrictScalars ℝ).comp z
        Lz.hasFDerivAt).const_mul c).congr_fderiv ?_
      ext v; rw [congrFun hsep z]; simp [smul_eq_mul]; ring
    have hfderiv : fderiv ℝ (V τbar) z = (V τbar z) • Lz :=
      (congrArg (fun g ↦ fderiv ℝ g z) hsep).trans hc.fderiv
    refine ⟨hVnorm.le.trans (le_max_left _ _), ?_⟩
    rw [hfderiv, smul_apply, smul_eq_mul, norm_mul, hVnorm]
    exact le_max_right _ _
  simpa only [hlinOp, sub_zero] using
    tendsto_nonAutonomousNLSOp_sub_linearSchrodingerOp_atBot (γ := (β - 1) / 2) hβ (by linarith)
      V z hbd

end LinearSchrodingerLimit

/-! ### Correlation rescaling discrepancy (`\label{equationU}`, lines 2972 & 2998) -/

section CorrelationDiscrepancy

/-- Two-point `correlationFn` self-similar scaling:
if `u(s, x, ω) = (-s)^γ · U(s, (-s)^β • x, ω)` with `σ < 0`, then
`correlationFn μ (u σ) 1 1 ![x] ![y]
  = (-σ)^{2γ} · correlationFn μ (U σ) 1 1 ![(-σ)^β • x] ![(-σ)^β • y]`. -/
theorem correlationFn_one_one_selfSimilar_scale {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {β γ σ : ℝ} (hσ : σ < 0) (U : ℝ → Vec3 → Ω → ℂ) (x y : Vec3) :
    let u : ℝ → Vec3 → Ω → ℂ :=
      fun s x' ω ↦ (((-s) ^ γ : ℝ) : ℂ) * U s (((-s) ^ β) • x') ω
    correlationFn μ (u σ) 1 1 ![x] ![y] =
      (((-σ) ^ (2 * γ) : ℝ) : ℂ) *
        correlationFn μ (U σ) 1 1 ![((-σ) ^ β) • x] ![((-σ) ^ β) • y] := by
  intro u
  have hs_pos : 0 < -σ := neg_pos.mpr hσ
  have hpowC : (((-σ) ^ γ : ℝ) : ℂ) * (((-σ) ^ γ : ℝ) : ℂ) = (((-σ) ^ (2 * γ) : ℝ) : ℂ) := by
    exact_mod_cast (show (-σ) ^ γ * (-σ) ^ γ = (-σ) ^ (2 * γ) by
      rw [← Real.rpow_add hs_pos]; congr 1; ring)
  rw [correlationFn_def, correlationFn_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, u, map_mul, Complex.conj_ofReal]
  linear_combination
    (starRingEnd ℂ (U σ (((-σ) ^ β) • x) ω) * U σ (((-σ) ^ β) • y) ω) * hpowC

/-- Abstract correlation rescaling discrepancy:
if `E[u*(x) u(y)] = (-σ)^{2γ} E[U*(z) U(w)]` matches `(-σ)^{2γ} Ψ`, then `E[U*(z) U(w)] = Ψ`
whereas `(-σ)^{2γ} E[U*(z) U(w)] ≠ Ψ` whenever `σ < 0`, `-σ ≠ 1`, `γ ≠ 0`, and `Ψ ≠ 0`. -/
theorem correlation_rescaling_discrepancy {γ σ : ℝ} (hσ : σ < 0) (hγ : γ ≠ 0) (hσ1 : -σ ≠ 1)
    {E_UU Ψ : ℂ} (hΨ : Ψ ≠ 0)
    (hmatch : (((-σ) ^ (2 * γ) : ℝ) : ℂ) * E_UU = (((-σ) ^ (2 * γ) : ℝ) : ℂ) * Ψ) :
    E_UU = Ψ ∧ (((-σ) ^ (2 * γ) : ℝ) : ℂ) * E_UU ≠ Ψ := by
  have hs_pos : 0 < -σ := neg_pos.mpr hσ
  have hfac_ne : (((-σ) ^ (2 * γ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos hs_pos _).ne'
  have hEUU : E_UU = Ψ := mul_left_cancel₀ hfac_ne hmatch
  refine ⟨hEUU, fun heq ↦ ?_⟩
  rw [hEUU] at heq
  have h1R : (-σ) ^ (2 * γ) = 1 := by
    exact_mod_cast mul_right_cancel₀ hΨ (heq.trans (one_mul Ψ).symm)
  have h0 : 2 * γ = 0 :=
    (Real.rpow_right_inj hs_pos hσ1).mp (h1R.trans (Real.rpow_zero (-σ)).symm)
  exact hγ (by linarith)

/-- Concrete circular-Gaussian random-field counterexample for correlation rescaling: on the
translation-invariant circular complex Gaussian random field `(Ω, μ, u₀)` with covariance
`Ψ(z) = exp(-‖z‖² / 2)` (`Ψ(0) = 1`) from `exists_translationInvariant_isCircularGaussianField`,
setting `U(σ, z, ω) = u₀(z, ω)`, `V(τ̄, z, ω) = u₀(z, ω)`, `β = 1/2`, `σ₀ = -4`,
`τ₀ = tauBarOfSigma (1/2) (-4) = -8`, and `u(σ, x, ω) = (-σ)^{(β - 1) / 2} U(σ, (-σ)^β • x, ω)`:
`u` satisfies `E[u*(x) u(y)] = (-σ)^{β - 1} Ψ((-σ)^β • (x - y))` for all `σ < 0` and
`x, y ∈ Vec3` with `E[U*(0) U(0)] = Ψ(0) = 1`, whereas the retained outer prefactors at
`σ₀ = -4` and `τ₀ = -8` both give `1/2 ≠ 1 = Ψ(0)`. -/
theorem equationU_circularGaussian_counterexample :
    let Ψ : Vec3 → ℝ := fun z ↦ Real.exp (-‖z‖ ^ 2 / 2)
    let β : ℝ := 1 / 2
    let σ₀ : ℝ := -4
    let τ₀ : ℝ := tauBarOfSigma β σ₀
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (u₀ : Vec3 → Ω → ℂ),
      IsCircularGaussianField μ u₀ Ψ ∧
      let U : ℝ → Vec3 → Ω → ℂ := fun _ z ω ↦ u₀ z ω
      let V : ℝ → Vec3 → Ω → ℂ := fun _ z ω ↦ u₀ z ω
      let u : ℝ → Vec3 → Ω → ℂ :=
        fun s x ω ↦ (((-s) ^ ((β - 1) / 2) : ℝ) : ℂ) * U s (((-s) ^ β) • x) ω
      τ₀ = -8 ∧
      (∀ σ < 0, ∀ x y : Vec3,
        correlationFn μ (u σ) 1 1 ![x] ![y] =
          (((-σ) ^ (β - 1) : ℝ) : ℂ) * (Ψ (((-σ) ^ β) • (x - y)) : ℂ)) ∧
      correlationFn μ (U σ₀) 1 1 ![0] ![0] = (Ψ 0 : ℂ) ∧
      (Ψ 0 : ℂ) = 1 ∧
      ((((-σ₀) ^ (β - 1) : ℝ) : ℂ) * correlationFn μ (U σ₀) 1 1 ![0] ![0] = (1 / 2 : ℂ)) ∧
      ((((-σ₀) ^ (β - 1) : ℝ) : ℂ) * correlationFn μ (U σ₀) 1 1 ![0] ![0] ≠ (Ψ 0 : ℂ)) ∧
      (((-(2 * β + 1) * τ₀) ^ ((β - 1) / (2 * β + 1)) : ℝ) : ℂ) *
          correlationFn μ (V τ₀) 1 1 ![0] ![0] = (1 / 2 : ℂ) ∧
      (((-(2 * β + 1) * τ₀) ^ ((β - 1) / (2 * β + 1)) : ℝ) : ℂ) *
          correlationFn μ (V τ₀) 1 1 ![0] ![0] ≠ (Ψ 0 : ℂ) := by
  intro Ψ β σ₀ τ₀
  obtain ⟨Ω, hMeas, μ, u₀, hField, hΨ0, _, _, _, _⟩ :=
    exists_translationInvariant_isCircularGaussianField
  refine ⟨Ω, hMeas, μ, u₀, hField, ?_⟩
  dsimp only
  have hτ₀ : τ₀ = -8 := by
    simp only [τ₀, tauBarOfSigma_def, β, σ₀]
    norm_num
  have hU_corr (z w : Vec3) : correlationFn μ u₀ 1 1 ![z] ![w] = (Ψ (z - w) : ℂ) := by
    rw [correlationFn_def]
    simpa only [Fin.prod_univ_one, Matrix.cons_val_zero] using hField.cov_eq z w
  have hu_scale (σ : ℝ) (hσ : σ < 0) (x y : Vec3) :
      correlationFn μ
        (fun x' ω ↦ (((-σ) ^ ((β - 1) / 2) : ℝ) : ℂ) * u₀ (((-σ) ^ β) • x') ω) 1 1 ![x] ![y] =
      (((-σ) ^ (β - 1) : ℝ) : ℂ) * (Ψ (((-σ) ^ β) • (x - y)) : ℂ) := by
    have h1 := correlationFn_one_one_selfSimilar_scale μ (β := β) (γ := (β - 1) / 2) hσ
      (fun _ z ω ↦ u₀ z ω) x y
    rw [h1, show 2 * ((β - 1) / 2) = β - 1 by ring, hU_corr, smul_sub]
  have hΨ0C : (Ψ 0 : ℂ) = 1 := by exact_mod_cast hΨ0
  have hU00 : correlationFn μ u₀ 1 1 ![0] ![0] = (Ψ 0 : ℂ) := by simpa using hU_corr 0 0
  have hpow4 : (-σ₀) ^ (β - 1) = (1 / 2 : ℝ) := by
    rw [show -σ₀ = (2 : ℝ) ^ (2 : ℕ) by dsimp [σ₀]; norm_num,
      show β - 1 = -(1 / 2 : ℝ) by dsimp [β]; norm_num,
      ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have hpow16 : (-(2 * β + 1) * τ₀) ^ ((β - 1) / (2 * β + 1)) = (1 / 2 : ℝ) := by
    rw [show -(2 * β + 1) * τ₀ = (2 : ℝ) ^ (4 : ℕ) by rw [hτ₀]; dsimp [β]; norm_num,
      show (β - 1) / (2 * β + 1) = -(1 / 4 : ℝ) by dsimp [β]; norm_num,
      ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num),
      show ((4 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have hpow4C : (((-σ₀) ^ (β - 1) : ℝ) : ℂ) = (1 / 2 : ℂ) := by rw [hpow4]; push_cast; rfl
  have hpow16C : (((-(2 * β + 1) * τ₀) ^ ((β - 1) / (2 * β + 1)) : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [hpow16]; push_cast; rfl
  refine ⟨hτ₀, hu_scale, hU00, hΨ0C, ?_, ?_, ?_, ?_⟩
  · rw [hpow4C, hU00, hΨ0C, mul_one]
  · rw [hpow4C, hU00, hΨ0C, mul_one]; norm_num
  · rw [hpow16C, hU00, hΨ0C, mul_one]
  · rw [hpow16C, hU00, hΨ0C, mul_one]; norm_num

end CorrelationDiscrepancy

end Papers.arxiv_2605_02540
