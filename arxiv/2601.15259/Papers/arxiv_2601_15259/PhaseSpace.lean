module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Kogelbauer, "Non-Hydrodynamic
   Solutions to the linear Density-dependent BGK equation", arXiv:2601.15259v1,
   https://arxiv.org/abs/2601.15259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.PenroseStability
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Phase-Space Geometry, Global Maxwellian, and Torus Fourier Analysis

Phase-space geometry on $\mathbb{T}^d \times \mathbb{R}^d$, inner-product/norm helpers for the
integer wave-vector embedding `MeasureTheory.intModeToEuclid`, $L^2$ and slice-reduction lemmas for
the normalized global Maxwellian `MeasureTheory.standardMaxwellian`, inverse-Maxwellian weighted
velocity measure, torus Fourier characters, spatial Fourier coefficients, and the $\mathbb{R}^d$
Fourier transform for `arXiv:2601.15259v1`.

## Main declarations

* `Papers.arxiv_2601_15259.PeriodicTorus`, `Papers.arxiv_2601_15259.torusTranslate`,
  `Papers.arxiv_2601_15259.inner_intModeToEuclid`,
  `Papers.arxiv_2601_15259.norm_sq_intModeToEuclid`: $2\pi$-periodic $d$-torus, shifts, and
  canonical integer wave-vector helpers (`MeasureTheory.intModeToEuclid`).
* `Papers.arxiv_2601_15259.maxwellianWeightedVelMeasure`,
  `Papers.arxiv_2601_15259.memLp_standardMaxwellian_two`,
  `Papers.arxiv_2601_15259.integral_standardMaxwellian_sq`,
  `Papers.arxiv_2601_15259.integral_standardMaxwellian_exp_neg_I_inner`,
  `Papers.arxiv_2601_15259.integrable_standardMaxwellian_comp_inner`,
  `Papers.arxiv_2601_15259.integral_standardMaxwellian_comp_inner`: $L^2$ moments,
  inverse-Maxwellian weighted velocity measure, characteristic function, and rotational 1D
  Gaussian slice reduction for `MeasureTheory.standardMaxwellian`.
* `Papers.arxiv_2601_15259.torusFourierChar`, `Papers.arxiv_2601_15259.spatialFourierCoeff`,
  `Papers.arxiv_2601_15259.fourierTransformRd`: torus characters, orthogonality, spatial
  Fourier coefficients, and $\mathbb{R}^d$ Fourier transform.

## Source correspondence

* `main.tex` (`arXiv:2601.15259v1`): Section 2.1
  (`\label{defphi}`, lines 75--124) and Section 4.1 (`\label{calcZ}`
  rotational slice reduction, eq. 325).

## Formalization Notes

* None in this module (the unweighted vs. inverse-Maxwellian $L^2$ normalization note is recorded
  in `Papers/arxiv_2601_15259/BGKModel.lean` and `README.md#formalization-notes`).
-/

public section

noncomputable section

open Complex Filter Function InnerProductSpace MeasureTheory Real Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2601_15259

/-! ### 1. Phase-Space Carriers, Wave Vectors, and Torus Translation -/

/-- Positivity of the fundamental torus period $2\pi$ on `AddCircle (2 * Real.pi)`. -/
local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- The $d$-dimensional $2\pi$-periodic torus $\mathbb{T}^d = (\mathbb{R}/2\pi\mathbb{Z})^d$. -/
abbrev PeriodicTorus (d : ℕ) : Type := Fin d → AddCircle (2 * Real.pi)

local notation:max "VelSpace " d:max => EuclideanSpace ℝ (Fin d)
local notation:max "PhaseSpace " d:max => PeriodicTorus d × EuclideanSpace ℝ (Fin d)

/-- Total Haar volume of `PeriodicTorus d` is $(2\pi)^d$. -/
theorem volume_univ_periodicTorus (d : ℕ) :
    (volume : Measure (PeriodicTorus d)) Set.univ = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  change Measure.pi (fun _ : Fin d ↦ (volume : Measure (AddCircle (2 * Real.pi)))) Set.univ = _
  rw [Measure.pi_univ]
  simp only [AddCircle.measure_univ (2 * Real.pi), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow Real.two_pi_pos.le]

/-- Real total volume `(volume : Measure (PeriodicTorus d)).real Set.univ = (2 * Real.pi) ^ d`. -/
theorem volume_real_univ_periodicTorus (d : ℕ) :
    (volume : Measure (PeriodicTorus d)).real Set.univ = (2 * Real.pi) ^ d := by
  rw [measureReal_def, volume_univ_periodicTorus, ENNReal.toReal_ofReal (by positivity)]

private lemma two_pi_rpow_neg_mul_pow (d : ℕ) :
    (2 * Real.pi) ^ (-(d : ℝ)) * (2 * Real.pi) ^ d = 1 := by
  rw [← Real.rpow_natCast, ← Real.rpow_add Real.two_pi_pos, neg_add_cancel, Real.rpow_zero]

/-- Euclidean inner product of `MeasureTheory.intModeToEuclid k` with $v \in \mathbb{R}^d$. -/
theorem inner_intModeToEuclid (d : ℕ) (k : Fin d → ℤ) (v : VelSpace d) :
    ⟪intModeToEuclid k, v⟫_ℝ = ∑ j : Fin d, (k j : ℝ) * v.ofLp j := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [intModeToEuclid_apply, mul_comm]

/-- Squared Euclidean norm of `MeasureTheory.intModeToEuclid k` as the sum of squared integer
coordinates. -/
theorem norm_sq_intModeToEuclid (d : ℕ) (k : Fin d → ℤ) :
    ‖intModeToEuclid k‖ ^ 2 = ∑ j : Fin d, (k j : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [intModeToEuclid_apply]

/-- Translation of $x \in \mathbb{T}^d$ along a Euclidean displacement $y \in \mathbb{R}^d$. -/
def torusTranslate {d : ℕ} (x : PeriodicTorus d) (y : VelSpace d) : PeriodicTorus d :=
  fun j ↦ x j + (y.ofLp j : AddCircle (2 * Real.pi))
theorem torusTranslate_def {d : ℕ} (x : PeriodicTorus d) (y : VelSpace d) :
    torusTranslate x y = fun j ↦ x j + (y.ofLp j : AddCircle (2 * Real.pi)) := (rfl)
@[simp, grind =] theorem torusTranslate_apply {d : ℕ} (x : PeriodicTorus d) (y : VelSpace d)
    (j : Fin d) : torusTranslate x y j = x j + (y.ofLp j : AddCircle (2 * Real.pi)) := (rfl)
@[simp] theorem torusTranslate_zero {d : ℕ} (x : PeriodicTorus d) :
    torusTranslate x 0 = x := by ext j; simp [QuotientAddGroup.mk_zero]
@[simp] theorem torusTranslate_add {d : ℕ} (x : PeriodicTorus d) (y z : VelSpace d) :
    torusTranslate (torusTranslate x y) z = torusTranslate x (y + z) := by
  ext j; simp [add_assoc, QuotientAddGroup.mk_add]
/-- Action of `torusTranslate` on lifted Euclidean coordinates. -/
theorem torusTranslate_coe {d : ℕ} (x : Fin d → ℝ) (y : VelSpace d) :
    torusTranslate (fun j ↦ (x j : AddCircle (2 * Real.pi))) y =
      fun j ↦ ((x j + y.ofLp j : ℝ) : AddCircle (2 * Real.pi)) := by
  ext j; simp [QuotientAddGroup.mk_add]

/-! ### 2. Global Maxwellian Moments, Weighted Velocity Measure, and 1D Slice Reduction -/

private lemma standardMaxwellian_eq_paper (d : ℕ) (v : VelSpace d) :
    standardMaxwellian d v = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2) := by
  simp [standardMaxwellian_apply, globalMaxwellian_apply]

private lemma standardMaxwellian_pos_paper (d : ℕ) (v : VelSpace d) :
    0 < standardMaxwellian d v :=
  globalMaxwellian_pos one_pos one_pos 0 v

private lemma continuous_standardMaxwellian_paper (d : ℕ) : Continuous (standardMaxwellian d) :=
  (contDiff_standardMaxwellian d).continuous

private lemma integrable_rexp_neg_mul_sq_norm (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : VelSpace d ↦ Real.exp (-b * ‖v‖ ^ 2)) := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (show 0 < (b : ℂ).re by simpa using hb) 0 (0 : VelSpace d)
  refine (Complex.reCLM.integrable_comp hc).congr (Eventually.of_forall fun v ↦ ?_)
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [show -(b : ℂ) * (‖v‖ : ℂ) ^ 2 + 0 * (⟪(0 : VelSpace d), v⟫_ℝ : ℂ) =
    ((-b * ‖v‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_re]

private lemma standardMaxwellian_sq_eq (d : ℕ) (v : VelSpace d) :
    (standardMaxwellian d v) ^ 2 = (2 * Real.pi) ^ (-(d : ℝ)) * Real.exp (-1 * ‖v‖ ^ 2) := by
  rw [standardMaxwellian_eq_paper, mul_pow, sq ((2 * Real.pi) ^ _), sq (Real.exp _),
    ← Real.rpow_add Real.two_pi_pos, ← Real.exp_add]; congr 2 <;> ring

/-- Square-integrability `MemLp (standardMaxwellian d) 2 volume` of the global Maxwellian. -/
theorem memLp_standardMaxwellian_two (d : ℕ) :
    MeasureTheory.MemLp (standardMaxwellian d) 2 MeasureTheory.volume := by
  rw [memLp_two_iff_integrable_sq (continuous_standardMaxwellian_paper d).aestronglyMeasurable]
  simp_rw [standardMaxwellian_sq_eq]; exact (integrable_rexp_neg_mul_sq_norm d one_pos).const_mul _

/-- Exact $L^2$ square integral $\int_{\mathbb{R}^d} \phi(v)^2\,dv = (4\pi)^{-d/2}$. -/
theorem integral_standardMaxwellian_sq (d : ℕ) :
    (∫ v : VelSpace d, (standardMaxwellian d v) ^ 2) = (4 * Real.pi) ^ (-(d : ℝ) / 2) := by
  simp_rw [standardMaxwellian_sq_eq, integral_const_mul]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm one_pos, div_one, finrank_euclideanSpace_fin]
  have h1 : (2 * Real.pi) ^ (-(d : ℝ)) =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.pi ^ (-(d : ℝ) / 2) := by
    conv_lhs => rw [show -(d : ℝ) = (2 : ℝ) * (-(d : ℝ) / 2) by ring]
    rw [Real.rpow_mul Real.two_pi_pos.le,
      show (2 * Real.pi) ^ (2 : ℝ) = 4 * Real.pi * Real.pi by rw [Real.rpow_two]; ring,
      Real.mul_rpow (by positivity) Real.pi_pos.le]
  rw [h1, mul_assoc, ← Real.rpow_add Real.pi_pos, show -(d : ℝ) / 2 + d / 2 = 0 by ring,
    Real.rpow_zero, mul_one]

/-- Inverse-Maxwellian weighted velocity measure $\phi(v)^{-1}\,dv$ on $\mathbb{R}^d$. -/
def maxwellianWeightedVelMeasure (d : ℕ) : MeasureTheory.Measure (VelSpace d) :=
  MeasureTheory.volume.withDensity (fun v : VelSpace d ↦ ENNReal.ofReal (standardMaxwellian d v)⁻¹)
theorem maxwellianWeightedVelMeasure_def (d : ℕ) :
    maxwellianWeightedVelMeasure d =
      MeasureTheory.volume.withDensity
        (fun v : VelSpace d ↦ ENNReal.ofReal (standardMaxwellian d v)⁻¹) :=
  (rfl)
/-- Sigma-finiteness of `maxwellianWeightedVelMeasure d`. -/
instance instSigmaFiniteMaxwellianWeightedVelMeasure (d : ℕ) :
    SigmaFinite (maxwellianWeightedVelMeasure d) :=
  SigmaFinite.withDensity_of_ne_top (Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top)

/-- Square-integrability of $\phi$ with respect to `maxwellianWeightedVelMeasure d`. -/
theorem memLp_standardMaxwellian_two_weighted (d : ℕ) :
    MeasureTheory.MemLp (fun v : VelSpace d ↦ (standardMaxwellian d v : ℂ)) 2
      (maxwellianWeightedVelMeasure d) := by
  have hc : Continuous (fun v : VelSpace d ↦ (standardMaxwellian d v : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_standardMaxwellian_paper d)
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable, maxwellianWeightedVelMeasure_def]
  have hw : Continuous (fun v : VelSpace d ↦ (standardMaxwellian d v)⁻¹) :=
    (continuous_standardMaxwellian_paper d).inv₀ fun v ↦ (standardMaxwellian_pos_paper d v).ne'
  rw [integrable_withDensity_iff hw.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (integrable_standardMaxwellian d).congr (Eventually.of_forall fun v ↦ ?_)
  have hpos := standardMaxwellian_pos_paper d v
  dsimp only
  rw [Complex.norm_real, Real.norm_of_nonneg hpos.le,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le), sq, mul_assoc, mul_inv_cancel₀ hpos.ne',
    mul_one]

/-- Integrability of $\phi(v) e^{-\mathrm{i} \langle \xi, v\rangle}$ on $\mathbb{R}^d$. -/
theorem integrable_standardMaxwellian_exp_neg_I_inner (d : ℕ) (ξ : VelSpace d) :
    MeasureTheory.Integrable (fun v : VelSpace d ↦
      (standardMaxwellian d v : ℂ) * Complex.exp (-Complex.I * (⟪ξ, v⟫_ℝ : ℂ))) := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (by norm_num : 0 < (1 / 2 : ℂ).re) (-Complex.I) ξ
  refine (hc.const_mul (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ)).congr
    (Eventually.of_forall fun v ↦ ?_)
  dsimp only; rw [standardMaxwellian_eq_paper, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc,
    ← Complex.exp_add]; congr 2; push_cast; ring

/-- Multivariate Gaussian characteristic function
$\int_{\mathbb{R}^d} \phi(v) e^{-\mathrm{i} \langle \xi, v\rangle}\,dv = e^{-\|\xi\|^2 / 2}$. -/
theorem integral_standardMaxwellian_exp_neg_I_inner (d : ℕ) (ξ : VelSpace d) :
    (∫ v : VelSpace d,
        (standardMaxwellian d v : ℂ) * Complex.exp (-Complex.I * (⟪ξ, v⟫_ℝ : ℂ))) =
      Complex.exp (-((‖ξ‖ : ℂ) ^ 2) / 2) := by
  have heq : (fun v : VelSpace d ↦
        (standardMaxwellian d v : ℂ) * Complex.exp (-Complex.I * (⟪ξ, v⟫_ℝ : ℂ))) =
      fun v ↦ (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        cexp (-(1 / 2 : ℂ) * (‖v‖ : ℂ) ^ 2 + (-Complex.I) * (⟪ξ, v⟫_ℝ : ℂ)) := by
    ext v; rw [standardMaxwellian_eq_paper, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc,
      ← Complex.exp_add]; congr 2; push_cast; ring
  rw [heq, integral_const_mul,
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (by norm_num : 0 < (1 / 2 : ℂ).re) (-Complex.I) ξ, Fintype.card_fin, ← mul_assoc]
  have hpow : (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ ((d : ℂ) / 2) = 1 := by
    rw [show (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      show ((d : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow Real.two_pi_pos.le, ← Complex.ofReal_mul,
      ← Real.rpow_add Real.two_pi_pos, show -(d : ℝ) / 2 + d / 2 = 0 by ring,
      Real.rpow_zero, Complex.ofReal_one]
  rw [hpow, one_mul]; congr 1; simp [Complex.I_sq]; ring

private def sliceProdFactor (m : ℕ) (r : ℝ) (g : ℝ → ℂ) (j : Fin (m + 1)) : ℝ → ℂ :=
  if j = 0 then
    fun w ↦ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ((Real.exp (-(w ^ 2 / 2)) : ℂ) * g (r * w))
  else
    fun w ↦ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * (Real.exp (-(w ^ 2 / 2)) : ℂ)

private lemma exists_slice_measurableEquiv {m : ℕ} {ξ : VelSpace (m + 1)} (hξ : ξ ≠ 0)
    (g : ℝ → ℂ) : ∃ Φ : (Fin (m + 1) → ℝ) ≃ᵐ VelSpace (m + 1),
      MeasurePreserving Φ volume volume ∧ ∀ y : Fin (m + 1) → ℝ,
        (standardMaxwellian (m + 1) (Φ y) : ℂ) * g ⟪ξ, Φ y⟫_ℝ =
          ∏ j : Fin (m + 1), sliceProdFactor m ‖ξ‖ g j (y j) := by
  let u₀ : VelSpace (m + 1) := ‖ξ‖⁻¹ • ξ
  have hnorm : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
  have horth : Orthonormal ℝ (({(0 : Fin (m + 1))} : Set (Fin (m + 1))).domRestrict
      (fun _ ↦ u₀)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩; simp only [Set.mem_singleton_iff] at hi hj; subst hi hj; simp [hnorm]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (ι := Fin (m + 1)) (by simp) horth
  let Φ := (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).trans
    b.repr.symm.toHomeomorph.toMeasurableEquiv
  refine ⟨Φ, b.repr.symm.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin (m + 1))),
    fun y ↦ ?_⟩
  have hξb : ξ = ‖ξ‖ • b 0 := by
    rw [hb 0 (Set.mem_singleton 0), smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hξ), one_smul]
  have hb_y : ⟪b 0, Φ y⟫_ℝ = y 0 := by
    simpa [Φ] using (b.repr_apply_apply (b.repr.symm (WithLp.toLp 2 y)) 0).symm
  have hinner : ⟪ξ, Φ y⟫_ℝ = ‖ξ‖ * y 0 := by
    conv_lhs => rw [hξb]
    rw [real_inner_smul_left, hb_y]
  have hconst : (((2 * Real.pi) ^ (-((m + 1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) =
      ∏ _j : Fin (m + 1), ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
    have hsq : ((Real.sqrt (2 * Real.pi)) ^ (m + 1))⁻¹ =
        (2 * Real.pi) ^ (-((m + 1 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.two_pi_pos.le,
        ← Real.rpow_neg Real.two_pi_pos.le]; congr 1; ring
    exact_mod_cast hsq.symm
  have hexp : ((Real.exp (-‖Φ y‖ ^ 2 / 2) : ℝ) : ℂ) =
      ∏ j : Fin (m + 1), (Real.exp (-(y j ^ 2 / 2)) : ℂ) := by
    have hn : -‖Φ y‖ ^ 2 / 2 = ∑ j : Fin (m + 1), -(y j ^ 2 / 2) := by
      change -‖b.repr.symm (WithLp.toLp 2 y)‖ ^ 2 / 2 = _
      rw [b.repr.symm.norm_map, EuclideanSpace.norm_eq,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ by positivity)]
      simp only [Real.norm_eq_abs, sq_abs]; rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    rw [hn, Real.exp_sum, Complex.ofReal_prod]
  rw [hinner, Fin.prod_univ_succ]; simp only [sliceProdFactor, ↓reduceIte, Fin.succ_ne_zero]
  rw [standardMaxwellian_eq_paper, Complex.ofReal_mul, hconst, hexp, Fin.prod_univ_succ,
    Fin.prod_univ_succ, Finset.prod_mul_distrib]; ring

private lemma integrable_and_integral_oneDim_gaussian :
    Integrable (fun w : ℝ ↦ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        (Real.exp (-(w ^ 2 / 2)) : ℂ)) ∧
      (∫ w : ℝ, ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * (Real.exp (-(w ^ 2 / 2)) : ℂ)) = 1 := by
  have h1 := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  have heq : (fun w : ℝ ↦ (Real.exp (-(w ^ 2 / 2)) : ℂ)) =
      fun w ↦ Complex.ofRealCLM (Real.exp (-(1 / 2 : ℝ) * w ^ 2)) := by
    ext w; simp only [Complex.ofRealCLM_apply]; congr 2; ring
  have h2 : Integrable (fun w : ℝ ↦ (Real.exp (-(w ^ 2 / 2)) : ℂ)) := by
    rw [heq]; exact Complex.ofRealCLM.integrable_comp h1
  refine ⟨h2.const_mul _, ?_⟩
  rw [integral_const_mul, heq, Complex.ofRealCLM.integral_comp_comm h1, Complex.ofRealCLM_apply,
    integral_gaussian (1 / 2 : ℝ), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne')]

/-- **Rotational 1D Gaussian slice integrability**: for nonzero $\xi \in \mathbb{R}^d$, if
$w \mapsto e^{-w^2/2} g(\|\xi\| w)$ is integrable on $\mathbb{R}$, then
$v \mapsto \phi(v) g(\langle \xi, v\rangle)$ is integrable on $\mathbb{R}^d$. -/
theorem integrable_standardMaxwellian_comp_inner {d : ℕ} {ξ : VelSpace d} (hξ : ξ ≠ 0)
    {g : ℝ → ℂ}
    (hg : MeasureTheory.Integrable (fun w : ℝ ↦ (Real.exp (-(w ^ 2 / 2)) : ℂ) * g (‖ξ‖ * w))) :
    MeasureTheory.Integrable
      (fun v : VelSpace d ↦ (standardMaxwellian d v : ℂ) * g ⟪ξ, v⟫_ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact hξ (Subsingleton.elim _ _))
  obtain ⟨Φ, hmp, hΦ⟩ := exists_slice_measurableEquiv hξ g
  rw [← hmp.integrable_comp_emb Φ.measurableEmbedding]
  refine (Integrable.fin_nat_prod (f := sliceProdFactor m ‖ξ‖ g) fun j ↦ ?_).congr
    (Eventually.of_forall fun y ↦ (hΦ y).symm)
  by_cases hj : j = 0
  · subst hj; simp only [sliceProdFactor, ↓reduceIte]
    exact hg.const_mul (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹)
  · simp only [sliceProdFactor, hj, ↓reduceIte]; exact integrable_and_integral_oneDim_gaussian.1

/-- **Rotational 1D Gaussian slice reduction**: for nonzero $\xi \in \mathbb{R}^d$,
$\int_{\mathbb{R}^d} \phi(v) g(\langle \xi, v\rangle)\,dv =
(2\pi)^{-1/2} \int_{\mathbb{R}} e^{-w^2/2} g(\|\xi\| w)\,dw$. -/
theorem integral_standardMaxwellian_comp_inner {d : ℕ} {ξ : VelSpace d} (hξ : ξ ≠ 0) {g : ℝ → ℂ}
    (hg : MeasureTheory.Integrable (fun w : ℝ ↦ (Real.exp (-(w ^ 2 / 2)) : ℂ) * g (‖ξ‖ * w))) :
    (∫ v : VelSpace d, (standardMaxwellian d v : ℂ) * g ⟪ξ, v⟫_ℝ) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
        ∫ w : ℝ, (Real.exp (-(w ^ 2 / 2)) : ℂ) * g (‖ξ‖ * w) := by
  let _ := integrable_standardMaxwellian_comp_inner hξ hg
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by rintro rfl; exact hξ (Subsingleton.elim _ _))
  obtain ⟨Φ, hmp, hΦ⟩ := exists_slice_measurableEquiv hξ g
  rw [← hmp.integral_comp Φ.measurableEmbedding, integral_congr_ae (Eventually.of_forall hΦ),
    integral_fin_nat_prod_volume_eq_prod (sliceProdFactor m ‖ξ‖ g), Fin.prod_univ_succ]
  simp only [sliceProdFactor, ↓reduceIte, Fin.succ_ne_zero]
  rw [integrable_and_integral_oneDim_gaussian.2, Finset.prod_const_one, mul_one,
    integral_const_mul]

/-! ### 3. Torus Fourier Characters, Spatial Fourier Coefficients, and $\mathbb{R}^d$ Transforms -/

/-- The spatial Fourier character $e^{\mathrm{i} k \cdot x} = \prod_{j=1}^d e^{\mathrm{i} k_j x_j}$
on `PeriodicTorus d`. -/
def torusFourierChar {d : ℕ} (k : Fin d → ℤ) (x : PeriodicTorus d) : ℂ :=
  ∏ j : Fin d, fourier (k j) (x j)
theorem torusFourierChar_def {d : ℕ} (k : Fin d → ℤ) (x : PeriodicTorus d) :
    torusFourierChar k x = ∏ j : Fin d, fourier (k j) (x j) := (rfl)
@[simp, grind =] theorem torusFourierChar_zero {d : ℕ} (x : PeriodicTorus d) :
    torusFourierChar 0 x = 1 := by simp [torusFourierChar_def]
@[simp] theorem torusFourierChar_eval_zero {d : ℕ} (k : Fin d → ℤ) :
    torusFourierChar k 0 = 1 := by simp [torusFourierChar_def]
/-- Reversing the wave vector conjugates the Fourier character. -/
theorem torusFourierChar_neg {d : ℕ} (k : Fin d → ℤ) (x : PeriodicTorus d) :
    torusFourierChar (-k) x = star (torusFourierChar k x) := by
  rw [torusFourierChar_def, torusFourierChar_def, Complex.star_def, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by simp
/-- Multiplicativity of Fourier characters in the wave vector. -/
theorem torusFourierChar_add {d : ℕ} (k m : Fin d → ℤ) (x : PeriodicTorus d) :
    torusFourierChar (k + m) x = torusFourierChar k x * torusFourierChar m x := by
  rw [torusFourierChar_def, torusFourierChar_def, torusFourierChar_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ fourier_add
/-- Product of a torus Fourier character with the conjugate of another. -/
theorem torusFourierChar_mul_star {d : ℕ} (k m : Fin d → ℤ) (x : PeriodicTorus d) :
    torusFourierChar k x * star (torusFourierChar m x) = torusFourierChar (k - m) x := by
  rw [← torusFourierChar_neg, ← torusFourierChar_add, sub_eq_add_neg]
/-- Unit modulus $|e^{\mathrm{i} k \cdot x}| = 1$ of every torus Fourier character. -/
@[simp, grind =] theorem norm_torusFourierChar {d : ℕ} (k : Fin d → ℤ) (x : PeriodicTorus d) :
    ‖torusFourierChar k x‖ = 1 := by
  rw [torusFourierChar_def, norm_prod]
  exact Finset.prod_eq_one fun j _ ↦ by rw [fourier_apply, Circle.norm_coe]
/-- Continuity of every torus Fourier character. -/
@[fun_prop] theorem continuous_torusFourierChar {d : ℕ} (k : Fin d → ℤ) :
    Continuous (torusFourierChar k) := by rw [funext (torusFourierChar_def k)]; fun_prop

/-- Explicit exponential formula for `torusFourierChar` on lifted Euclidean coordinates. -/
theorem torusFourierChar_coe {d : ℕ} (k : Fin d → ℤ) (y : Fin d → ℝ) :
    torusFourierChar k (fun j ↦ (y j : AddCircle (2 * Real.pi))) =
      Complex.exp (Complex.I * ∑ j : Fin d, (k j : ℂ) * (y j : ℂ)) := by
  rw [torusFourierChar_def, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [fourier_coe_apply]; congr 1
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp [hpi]

/-- Translation covariance of `torusFourierChar` under `torusTranslate`. -/
theorem torusFourierChar_torusTranslate {d : ℕ} (k : Fin d → ℤ) (x : PeriodicTorus d)
    (y : VelSpace d) :
    torusFourierChar k (torusTranslate x y) =
      torusFourierChar k x * Complex.exp (Complex.I * (⟪intModeToEuclid k, y⟫_ℝ : ℂ)) := by
  have hmul : torusFourierChar k (torusTranslate x y) = torusFourierChar k x *
      torusFourierChar k (fun j ↦ (y.ofLp j : AddCircle (2 * Real.pi))) := by
    simp_rw [torusFourierChar_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp only [torusTranslate_apply, fourier_apply, zsmul_add, AddCircle.toCircle_add,
        Circle.coe_mul]
  rw [hmul, torusFourierChar_coe, inner_intModeToEuclid]; congr 3; push_cast; rfl

private lemma integral_fourier_addCircle_two_pi (n : ℤ) :
    (∫ t : AddCircle (2 * Real.pi), fourier n t) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hn
  · subst hn; simp only [fourier_zero, integral_const, measureReal_def,
      AddCircle.measure_univ (2 * Real.pi), ENNReal.toReal_ofReal Real.two_pi_pos.le,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_one]
  · exact integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hn Real.two_pi_pos)

/-- Haar integral $\int_{\mathbb{T}^d} e^{\mathrm{i} k \cdot x}\,dx = (2\pi)^d \delta_{k,0}$. -/
theorem integral_torusFourierChar {d : ℕ} (k : Fin d → ℤ) :
    (∫ x : PeriodicTorus d, torusFourierChar k x) =
      if k = 0 then ((2 * Real.pi) ^ d : ℂ) else 0 := by
  simp_rw [torusFourierChar_def]
  rw [integral_fintype_prod_volume_eq_prod
    (f := fun j (t : AddCircle (2 * Real.pi)) ↦ fourier (k j) t)]
  split_ifs with hk
  · subst hk; simp only [Pi.zero_apply, integral_fourier_addCircle_two_pi, ↓reduceIte,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · obtain ⟨j₀, hj₀⟩ : ∃ j : Fin d, k j ≠ 0 := by by_contra! h; exact hk (funext h)
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [integral_fourier_addCircle_two_pi]; simp [hj₀]

/-- Orthonormality $(2\pi)^{-d} \int_{\mathbb{T}^d} e^{\mathrm{i} k \cdot x}
(e^{\mathrm{i} m \cdot x})^*\,dx = \delta_{k,m}$. -/
theorem integral_torusFourierChar_mul_star {d : ℕ} (k m : Fin d → ℤ) :
    (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
        (∫ x : PeriodicTorus d, torusFourierChar k x * star (torusFourierChar m x)) =
      if k = m then 1 else 0 := by
  simp_rw [torusFourierChar_mul_star, integral_torusFourierChar, sub_eq_zero]
  split_ifs with hkm
  · exact_mod_cast two_pi_rpow_neg_mul_pow d
  · simp

/-- The $k$-th spatial Fourier coefficient
$\hat{f}_k(v) = (2\pi)^{-d} \int_{\mathbb{T}^d} f(x, v) (e^{\mathrm{i} k \cdot x})^*\,dx$. -/
def spatialFourierCoeff {d : ℕ} (f : PhaseSpace d → ℂ) (k : Fin d → ℤ) (v : VelSpace d) : ℂ :=
  (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
    ∫ x : PeriodicTorus d, f (x, v) * star (torusFourierChar k x)
theorem spatialFourierCoeff_def {d : ℕ} (f : PhaseSpace d → ℂ) (k : Fin d → ℤ) :
    spatialFourierCoeff f k = fun v ↦ (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
      ∫ x : PeriodicTorus d, f (x, v) * star (torusFourierChar k x) := (rfl)
theorem spatialFourierCoeff_apply {d : ℕ} (f : PhaseSpace d → ℂ) (k : Fin d → ℤ) (v : VelSpace d) :
    spatialFourierCoeff f k v = (((2 * Real.pi) ^ (-(d : ℝ)) : ℝ) : ℂ) *
      ∫ x : PeriodicTorus d, f (x, v) * star (torusFourierChar k x) := (rfl)

/-- The normalized Fourier transform on $\mathbb{R}^d$,
$\hat{f}(\xi) = (2\pi)^{-d/2} \int_{\mathbb{R}^d} f(x)
e^{-\mathrm{i} \langle x, \xi\rangle}\,dx$. -/
def fourierTransformRd {d : ℕ} (f : VelSpace d → ℂ) (ξ : VelSpace d) : ℂ :=
  (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
    ∫ x : VelSpace d, f x * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ))
theorem fourierTransformRd_def {d : ℕ} (f : VelSpace d → ℂ) :
    fourierTransformRd f = fun ξ ↦ (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      ∫ x : VelSpace d, f x * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) := (rfl)
theorem fourierTransformRd_apply {d : ℕ} (f : VelSpace d → ℂ) (ξ : VelSpace d) :
    fourierTransformRd f ξ = (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      ∫ x : VelSpace d, f x * Complex.exp (-Complex.I * (⟪ξ, x⟫_ℝ : ℂ)) := (rfl)

end Papers.arxiv_2601_15259
end
end
