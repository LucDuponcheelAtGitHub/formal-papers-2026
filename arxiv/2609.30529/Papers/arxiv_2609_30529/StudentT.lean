module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge P. Arpasi, "The importance of the
   change-of-variables integration technique in deriving the PDFs of important probability
   distributions", arXiv:2609.30529 (v1), https://arxiv.org/abs/2609.30529. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.StudentT.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gamma
import Papers.arxiv_2609_30529.ChangeOfVariables
import Papers.arxiv_2609_30529.ChiSquared
import Papers.arxiv_2609_30529.GammaBeta
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.StudentT.ChiSquared

/-!
# The Probability Density Function of Student's t-Distribution

Formalization of Section 5 (`change.tex:455-586`) of Jorge Pedraza Arpasi, *The importance of
the change-of-variables integration technique in deriving the PDFs of important probability
distributions* (`arXiv:2609.30529v1`). All results are proved under standard Lean axioms.

## Main declarations and source correspondence

- Almost-parabolic map & Figure 3 (`eq:student`, `fig:student`, `change.tex:472-489`):
  `almostParabolicMap`, `almostParabolicInv`, `almostParabolicMap_bijOn`,
  `fderivAlmostParabolicMap`, `hasFDerivAt_almostParabolicMap`, `fderiv_almostParabolicMap`,
  `det_fderiv_almostParabolicMap`, `almostParabolicMap_image_Icc`.
- Joint density & marginalization (`eq:independent`, `change.tex:490-533`):
  `studentJointPDFReal`, `studentJointPDFReal_eq_transformed`, `hasPDF_studentPair_via_diffeo`,
  `integral_studentJointPDFReal_eq_studentTPDFReal`,
  `hasLaw_studentRatio_via_changeOfVariables`, `hasPDF_studentRatio_via_changeOfVariables`,
  `map_div_sqrt_chiSquaredMeasure_eq_withDensity`.
- Special cases `ν = 1, 2, 3` (`change.tex:536-542`): `studentTPDFReal_one_eq_cauchy`,
  `studentTPDFReal_one_eq_cauchyPDFReal`, `studentTPDFReal_two_eq`, `studentTPDFReal_three_eq`.
- Gaussian limit `ν → ∞` via Stirling (`eq:tz1`, `eq:tz2`, `change.tex:544-586`) & errata:
  `studentKernel_tendsto_exp`, `exponent_decomp_counterexample`, `exponent_decomp_repair`,
  `studentKernel_decomp_repair`, `stirling_exact_equality_counterexample`,
  `gamma_stirling_asymptotic_tendsto`, `gamma_add_one_stirling_asymptotic_tendsto`,
  `stirling_wrong_sqrt_factor_counterexample`,
  `studentConst_tendsto_inv_sqrt_two_pi_via_stirling`,
  `tendsto_studentTPDFReal_atTop_via_stirling`, `tendsto_studentTPDFReal_atTop_explicit`.
-/

public section

namespace Papers.arxiv_2609_30529

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal Real Topology

/-! ## Almost-Parabolic Transformation -/

/-- The almost-parabolic transformation `T(u, v) = (u * √(v / n), v)`. -/
@[nolint defsWithUnderscore]
def almostParabolicMap (n u v : ℝ) : ℝ × ℝ := (u * Real.sqrt (v / n), v)

theorem almostParabolicMap_def :
    almostParabolicMap = fun n u v ↦ (u * Real.sqrt (v / n), v) := by rfl

@[simp] theorem almostParabolicMap_apply (n u v : ℝ) :
    almostParabolicMap n u v = (u * Real.sqrt (v / n), v) := by rfl

/-- The inverse almost-parabolic transformation `T⁻¹(x, y) = (x / √(y / n), y)`. -/
@[nolint defsWithUnderscore]
def almostParabolicInv (n x y : ℝ) : ℝ × ℝ := (x / Real.sqrt (y / n), y)

theorem almostParabolicInv_def :
    almostParabolicInv = fun n x y ↦ (x / Real.sqrt (y / n), y) := by rfl

@[simp] theorem almostParabolicInv_apply (n x y : ℝ) :
    almostParabolicInv n x y = (x / Real.sqrt (y / n), y) := by rfl

/-- `almostParabolicMap n` maps `ℝ × (0, ∞)` into `ℝ × (0, ∞)`. -/
theorem almostParabolicMap_mapsTo (n : ℝ) :
    Set.MapsTo (Function.uncurry (almostParabolicMap n))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
  fun _ hp ↦ ⟨Set.mem_univ _, hp.2⟩

/-- `almostParabolicInv n` maps `ℝ × (0, ∞)` into `ℝ × (0, ∞)`. -/
theorem almostParabolicInv_mapsTo (n : ℝ) :
    Set.MapsTo (Function.uncurry (almostParabolicInv n))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
  fun _ hq ↦ ⟨Set.mem_univ _, hq.2⟩

/-- `almostParabolicInv n` is a left inverse to `almostParabolicMap n` on `ℝ × (0, ∞)`. -/
theorem almostParabolicInv_almostParabolicMap {n : ℝ} (hn : 0 < n) {p : ℝ × ℝ}
    (hp : p ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ)) :
    Function.uncurry (almostParabolicInv n) (Function.uncurry (almostParabolicMap n) p) = p := by
  rcases p with ⟨u, v⟩
  have hs : Real.sqrt (v / n) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hp.2 hn)).ne'
  simp only [Function.uncurry_apply_pair, almostParabolicMap_apply, almostParabolicInv_apply]
  exact Prod.ext (mul_div_cancel_right₀ u hs) rfl

/-- `almostParabolicMap n` is a left inverse to `almostParabolicInv n` on `ℝ × (0, ∞)`. -/
theorem almostParabolicMap_almostParabolicInv {n : ℝ} (hn : 0 < n) {q : ℝ × ℝ}
    (hq : q ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ)) :
    Function.uncurry (almostParabolicMap n) (Function.uncurry (almostParabolicInv n) q) = q := by
  rcases q with ⟨x, y⟩
  have hs : Real.sqrt (y / n) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hq.2 hn)).ne'
  simp only [Function.uncurry_apply_pair, almostParabolicInv_apply, almostParabolicMap_apply]
  exact Prod.ext (div_mul_cancel₀ x hs) rfl

/-- For `0 < n`, `Function.uncurry (almostParabolicMap n)` is a bijection from `ℝ × (0, ∞)`
onto itself. -/
theorem almostParabolicMap_bijOn {n : ℝ} (hn : 0 < n) :
    Set.BijOn (Function.uncurry (almostParabolicMap n))
      (Set.univ ×ˢ Set.Ioi (0 : ℝ)) (Set.univ ×ˢ Set.Ioi (0 : ℝ)) :=
  Set.InvOn.bijOn
    ⟨fun _ hp ↦ almostParabolicInv_almostParabolicMap hn hp,
      fun _ hq ↦ almostParabolicMap_almostParabolicInv hn hq⟩
    (almostParabolicMap_mapsTo n) (almostParabolicInv_mapsTo n)

/-- Explicit Fréchet derivative of `Function.uncurry (almostParabolicMap n)` at `(u, v)`. -/
@[nolint defsWithUnderscore]
def fderivAlmostParabolicMap (n u v : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (Real.sqrt (v / n) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (u / (2 * n * Real.sqrt (v / n))) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem fderivAlmostParabolicMap_def :
    fderivAlmostParabolicMap = fun n u v ↦
      (Real.sqrt (v / n) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (u / (2 * n * Real.sqrt (v / n))) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ) := by rfl

@[simp] theorem fderivAlmostParabolicMap_apply (n u v : ℝ) (d : ℝ × ℝ) :
    fderivAlmostParabolicMap n u v d =
      (Real.sqrt (v / n) * d.1 + u / (2 * n * Real.sqrt (v / n)) * d.2, d.2) := by
  rw [fderivAlmostParabolicMap_def]; simp [smul_eq_mul]

/-- Fréchet differentiability of `Function.uncurry (almostParabolicMap n)` for `0 < n, 0 < v`. -/
theorem hasFDerivAt_almostParabolicMap {n u v : ℝ} (hn : 0 < n) (hv : 0 < v) :
    HasFDerivAt (Function.uncurry (almostParabolicMap n))
      (fderivAlmostParabolicMap n u v) (u, v) := by
  have hdiv : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 / n)
      ((n⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, v))).mul_const n⁻¹).congr_fderiv
      (ContinuousLinearMap.ext fun d ↦ by simp [smul_eq_mul, mul_comm])
  have hsqrt : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.sqrt (p.2 / n))
      ((1 / (2 * Real.sqrt (v / n)) * n⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) :=
    ((Real.hasDerivAt_sqrt (div_pos hv hn).ne').comp_hasFDerivAt (u, v) hdiv).congr_fderiv
      (ContinuousLinearMap.ext fun d ↦ by simp [smul_eq_mul]; ring)
  have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * Real.sqrt (p.2 / n))
      (Real.sqrt (v / n) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (u / (2 * n * Real.sqrt (v / n))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) :=
    ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, v))).mul hsqrt).congr_fderiv
      (ContinuousLinearMap.ext fun d ↦ by simp [smul_eq_mul]; ring)
  have heq : Function.uncurry (almostParabolicMap n) =
      fun p : ℝ × ℝ ↦ (p.1 * Real.sqrt (p.2 / n), p.2) := by ext ⟨_, _⟩ <;> rfl
  rw [heq, fderivAlmostParabolicMap_def]
  exact hfst.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, v)))

/-- Exact `fderiv` of `Function.uncurry (almostParabolicMap n)` on `ℝ × (0, ∞)`. -/
theorem fderiv_almostParabolicMap {n u v : ℝ} (hn : 0 < n) (hv : 0 < v) :
    fderiv ℝ (Function.uncurry (almostParabolicMap n)) (u, v) = fderivAlmostParabolicMap n u v :=
  (hasFDerivAt_almostParabolicMap hn hv).fderiv

/-- Jacobian determinant of the almost-parabolic transformation: `det DT(u, v) = √(v / n)`. -/
theorem det_fderiv_almostParabolicMap {n u v : ℝ} (hn : 0 < n) (hv : 0 < v) :
    (fderiv ℝ (Function.uncurry (almostParabolicMap n)) (u, v)).det = Real.sqrt (v / n) := by
  rw [fderiv_almostParabolicMap hn hv]
  have hmat : fderivAlmostParabolicMap n u v = (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
      !![Real.sqrt (v / n), u / (2 * n * Real.sqrt (v / n)); 0, 1]).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun d ↦ Prod.ext
      (by simp [Matrix.toLin_finTwoProd_apply]) (by simp [Matrix.toLin_finTwoProd_apply])
  rw [hmat, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

/-- Image of `[u₁, u₂] × [v₁, v₂]` (`0 < v₁`) under the almost-parabolic transformation. -/
theorem almostParabolicMap_image_Icc {n u₁ u₂ v₁ v₂ : ℝ} (hn : 0 < n) (hv₁ : 0 < v₁) :
    (Function.uncurry (almostParabolicMap n)) '' (Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂) =
      {p : ℝ × ℝ | v₁ ≤ p.2 ∧ p.2 ≤ v₂ ∧
        u₁ * Real.sqrt (p.2 / n) ≤ p.1 ∧ p.1 ≤ u₂ * Real.sqrt (p.2 / n)} := by
  ext ⟨x, y⟩; constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, ⟨hv1', hv2'⟩⟩, hxy⟩
    simp only [Function.uncurry_apply_pair, almostParabolicMap_apply] at hxy
    rcases Prod.ext_iff.mp hxy with ⟨rfl, rfl⟩
    exact ⟨hv1', hv2', mul_le_mul_of_nonneg_right hu1 (Real.sqrt_nonneg _),
      mul_le_mul_of_nonneg_right hu2 (Real.sqrt_nonneg _)⟩
  · rintro ⟨hy1, hy2, hx1, hx2⟩
    have hs : 0 < Real.sqrt (y / n) := Real.sqrt_pos.mpr (div_pos (hv₁.trans_le hy1) hn)
    refine ⟨(x / Real.sqrt (y / n), y),
      ⟨⟨(le_div_iff₀ hs).mpr hx1, (div_le_iff₀ hs).mpr hx2⟩, ⟨hy1, hy2⟩⟩, ?_⟩
    simp only [Function.uncurry_apply_pair, almostParabolicMap_apply]
    exact Prod.ext (div_mul_cancel₀ x hs.ne') rfl

/-! ## Joint Density and Marginalization to Student's t PDF -/

/-- Joint density of `(X / √(Y / n), Y)` for independent `X ~ N(0, 1)` and `Y ~ χ²(n)`. -/
@[nolint defsWithUnderscore]
def studentJointPDFReal (n u v : ℝ) : ℝ :=
  if 0 < v then
    (1 / (2 ^ ((n + 1) / 2) * Real.sqrt (n * Real.pi) * Real.Gamma (n / 2))) *
      v ^ ((n - 1) / 2) * Real.exp (-(v / 2) * (u ^ 2 / n + 1))
  else 0

theorem studentJointPDFReal_def :
    studentJointPDFReal = fun n u v ↦
      if 0 < v then
        (1 / (2 ^ ((n + 1) / 2) * Real.sqrt (n * Real.pi) * Real.Gamma (n / 2))) *
          v ^ ((n - 1) / 2) * Real.exp (-(v / 2) * (u ^ 2 / n + 1))
      else 0 := by rfl

@[simp] theorem studentJointPDFReal_apply (n u v : ℝ) :
    studentJointPDFReal n u v =
      if 0 < v then
        (1 / (2 ^ ((n + 1) / 2) * Real.sqrt (n * Real.pi) * Real.Gamma (n / 2))) *
          v ^ ((n - 1) / 2) * Real.exp (-(v / 2) * (u ^ 2 / n + 1))
      else 0 := by rfl

/-- Explicit formula for `studentJointPDFReal n u v` when `0 < v`. -/
theorem studentJointPDFReal_of_pos {n u v : ℝ} (hv : 0 < v) :
    studentJointPDFReal n u v =
      (1 / (2 ^ ((n + 1) / 2) * Real.sqrt (n * Real.pi) * Real.Gamma (n / 2))) *
        v ^ ((n - 1) / 2) * Real.exp (-(v / 2) * (u ^ 2 / n + 1)) := by simp [hv]

/-- For `v ≤ 0`, `studentJointPDFReal n u v` vanishes. -/
theorem studentJointPDFReal_of_nonpos {n u v : ℝ} (hv : v ≤ 0) :
    studentJointPDFReal n u v = 0 := by simp [not_lt.mpr hv]

/-- Nonnegativity of `studentJointPDFReal n u v` for `0 < n`. -/
theorem studentJointPDFReal_nonneg {n : ℝ} (hn : 0 < n) (u v : ℝ) :
    0 ≤ studentJointPDFReal n u v := by
  by_cases hv : 0 < v
  · rw [studentJointPDFReal_of_pos hv]
    have hG : 0 < Real.Gamma (n / 2) := Real.Gamma_pos_of_pos (half_pos hn)
    positivity
  · rw [studentJointPDFReal_of_nonpos (not_lt.mp hv)]

/-- Pointwise change-of-variables factorization matching the transformed Gaussian and chi-squared
densities multiplied by the Jacobian `√(v / n)`. -/
theorem studentJointPDFReal_eq_transformed {n u v : ℝ} (hn : 0 < n) (hv : 0 < v) :
    ProbabilityTheory.gaussianPDFReal 0 1 (almostParabolicMap n u v).1 *
        TauCeti.Probability.chiSquaredPDFReal n (almostParabolicMap n u v).2 *
        Real.sqrt (v / n) =
      studentJointPDFReal n u v := by
  rw [almostParabolicMap_apply, gaussianPDFReal_zero_one, chiSquaredPDFReal_eq_gammaPDFReal_half,
    gammaPDFReal, ite_eq_left hv.le, studentJointPDFReal_of_pos hv]
  have h2half : (1 / 2 : ℝ) ^ (n / 2) = (2 ^ (n / 2))⁻¹ := by
    rw [one_div, Real.inv_rpow two_pos.le]
  have h2 : (2 : ℝ) ^ ((n + 1) / 2) = 2 ^ (n / 2) * Real.sqrt 2 := by
    rw [show (n + 1) / 2 = n / 2 + 1 / 2 by ring, Real.rpow_add two_pos, ← Real.sqrt_eq_rpow]
  have hv_pow : v ^ (n / 2 - 1) * Real.sqrt v = v ^ ((n - 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hv]; congr 1; ring
  have hexp : Real.exp (-((u * Real.sqrt (v / n)) ^ 2 / 2)) * Real.exp (-(1 / 2 * v)) =
      Real.exp (-(v / 2) * (u ^ 2 / n + 1)) := by
    rw [← Real.exp_add, mul_pow, Real.sq_sqrt (div_pos hv hn).le]
    congr 1; field_simp [hn.ne']; ring
  have hvn : Real.sqrt (v / n) = Real.sqrt v / Real.sqrt n := Real.sqrt_div hv.le n
  have hne : Real.sqrt 2 ≠ 0 ∧ Real.sqrt Real.pi ≠ 0 ∧ Real.sqrt n ≠ 0 ∧
      Real.Gamma (n / 2) ≠ 0 ∧ (2 : ℝ) ^ (n / 2) ≠ 0 :=
    ⟨by positivity, by positivity, by positivity, (Real.Gamma_pos_of_pos (half_pos hn)).ne',
      by positivity⟩
  rw [h2half, h2, Real.sqrt_mul hn.le Real.pi, Real.sqrt_mul zero_le_two Real.pi, hvn]
  calc (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ *
        Real.exp (-((u * (Real.sqrt v / Real.sqrt n)) ^ 2 / 2)) *
        ((2 ^ (n / 2))⁻¹ / Real.Gamma (n / 2) * v ^ (n / 2 - 1) * Real.exp (-(1 / 2 * v))) *
        (Real.sqrt v / Real.sqrt n)
      = (1 / (2 ^ (n / 2) * Real.sqrt 2 * (Real.sqrt n * Real.sqrt Real.pi) *
          Real.Gamma (n / 2))) * (v ^ (n / 2 - 1) * Real.sqrt v) *
          (Real.exp (-((u * Real.sqrt (v / n)) ^ 2 / 2)) * Real.exp (-(1 / 2 * v))) := by
        rw [hvn]; field_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]
    _ = _ := by rw [hv_pow, hexp]

private theorem volume_snd_eq_zero : volume {q : ℝ × ℝ | q.2 = 0} = 0 := by
  rw [show {q : ℝ × ℝ | q.2 = 0} = Set.univ ×ˢ {(0 : ℝ)} by ext ⟨_, _⟩; simp,
    Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- For independent `X ~ N(0, 1)` and `Y ~ χ²(n)` (`n > 0`), `(X / √(Y / n), Y)` has
probability density `studentJointPDFReal n`. -/
theorem hasPDF_studentPair_via_diffeo {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {n : ℝ} (hn : 0 < n) (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (TauCeti.Probability.chiSquaredMeasure n) P) :
    HasPDF (fun ω ↦ (X ω / Real.sqrt (Y ω / n), Y ω)) P volume ∧
      pdf (fun ω ↦ (X ω / Real.sqrt (Y ω / n), Y ω)) P volume =ᵐ[volume]
        fun p ↦ ENNReal.ofReal (studentJointPDFReal n p.1 p.2) := by
  have hX_wd : HasLaw X (volume.withDensity (gaussianPDF 0 1)) P := by
    rwa [gaussianReal_of_var_ne_zero 0 one_ne_zero] at hX
  have hX_hasPDF : HasPDF X P volume := TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_gaussianPDF 0 1).aemeasurable hX_wd
  have hX_pdf := TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_gaussianPDF 0 1).aemeasurable hX_wd
  have hY_hasPDF : HasPDF Y P volume := hasPDF_of_hasLaw_chiSquaredMeasure hn hY
  have hY_pdf : pdf Y P volume =ᵐ[volume] fun y ↦ ENNReal.ofReal (chiSquaredPDFReal n y) :=
    (pdf_eq_chiSquaredPDF_of_hasLaw_chiSquaredMeasure hn hY).trans
      (.of_forall fun y ↦ chiSquaredPDF_eq_ofReal n y)
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioi (0 : ℝ)
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioi
  have hSupp : ∀ᵐ q ∂volume.restrict Sᶜ,
      gaussianPDFReal 0 1 q.1 * chiSquaredPDFReal n q.2 = 0 := by
    rw [ae_restrict_iff' hS.compl]
    have hzero : ∀ᵐ q : ℝ × ℝ ∂volume, q.2 ≠ 0 := by
      rw [ae_iff]; simp only [ne_eq, not_not]; exact volume_snd_eq_zero
    filter_upwards [hzero] with q hq0 hqS
    have hle : q.2 ≤ 0 := by by_contra hlt; exact hqS ⟨Set.mem_univ _, not_le.mp hlt⟩
    rw [chiSquaredPDFReal_of_neg (lt_of_le_of_ne hle hq0), mul_zero]
  have hPhi_meas :
      AEMeasurable (Function.uncurry (almostParabolicInv n)) (volume.restrict S) := by
    rw [show Function.uncurry (almostParabolicInv n) =
        fun q : ℝ × ℝ ↦ (q.1 / Real.sqrt (q.2 / n), q.2) from funext fun ⟨_, _⟩ ↦ rfl]
    exact Measurable.aemeasurable (by fun_prop)
  have hhas := hasPDF_map_of_diffeo_indep hX_hasPDF hY_hasPDF hXY hS hS
    (almostParabolicMap_bijOn hn) (fun _ hp ↦ almostParabolicInv_almostParabolicMap hn hp)
    (fun p hp ↦ (hasFDerivAt_almostParabolicMap hn hp.2).hasFDerivWithinAt) hX_pdf hY_pdf
    (gaussianPDFReal_nonneg 0 1) (chiSquaredPDFReal_nonneg hn.le) hSupp hPhi_meas
  have hpdf := pdf_map_of_diffeo_indep hX_hasPDF hY_hasPDF hXY hS hS
    (almostParabolicMap_bijOn hn) (fun _ hp ↦ almostParabolicInv_almostParabolicMap hn hp)
    (fun p hp ↦ (hasFDerivAt_almostParabolicMap hn hp.2).hasFDerivWithinAt) hX_pdf hY_pdf
    (gaussianPDFReal_nonneg 0 1) (chiSquaredPDFReal_nonneg hn.le) hSupp hPhi_meas
  refine ⟨hhas, hpdf.trans (.of_forall fun p ↦ ?_)⟩
  by_cases hp : p ∈ S
  · have hv : 0 < p.2 := hp.2
    have hdet : |(fderivAlmostParabolicMap n p.1 p.2).det| = Real.sqrt (p.2 / n) := by
      rw [← fderiv_almostParabolicMap hn hv, det_fderiv_almostParabolicMap hn hv,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    dsimp only
    rw [Set.indicator_of_mem hp, Function.uncurry_apply_pair, hdet,
      studentJointPDFReal_eq_transformed hn hv]
  · have hv : p.2 ≤ 0 := by by_contra hlt; exact hp ⟨Set.mem_univ _, not_le.mp hlt⟩
    dsimp only
    rw [Set.indicator_of_notMem hp, studentJointPDFReal_of_nonpos hv, ENNReal.ofReal_zero]

private theorem integrableOn_studentJointPDFReal {n : ℝ} (hn : 0 < n) (u : ℝ) :
    IntegrableOn (studentJointPDFReal n u) (Set.Ioi 0) := by
  let a : ℝ := (n + 1) / 2
  let r : ℝ := (u ^ 2 / n + 1) / 2
  have ha : 0 < a := by positivity
  have hr : 0 < r := by positivity
  let C : ℝ := (1 / (2 ^ a * Real.sqrt (n * Real.pi) * Real.Gamma (n / 2))) *
    (Real.Gamma a / r ^ a)
  refine ((integrable_gammaPDFReal ha hr).const_mul C).integrableOn.congr_fun
    (fun v hv ↦ ?_) measurableSet_Ioi
  have hv_pos : 0 < v := hv
  dsimp only
  rw [studentJointPDFReal_of_pos hv_pos, gammaPDFReal, ite_eq_left hv_pos.le]
  have hGamma : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hrpow : r ^ a ≠ 0 := (Real.rpow_pos_of_pos hr a).ne'
  dsimp only [C, a]
  rw [show -(r * v) = -(v / 2) * (u ^ 2 / n + 1) by dsimp only [r]; ring,
    show (n + 1) / 2 - 1 = (n - 1) / 2 by ring]
  field_simp [hGamma, hrpow]

/-- Marginalizing `studentJointPDFReal n u v` over `v ∈ (0, ∞)` yields `studentTPDFReal n u`
via the substitution `t = (v / 2) * (u ^ 2 / n + 1)`. -/
theorem integral_studentJointPDFReal_eq_studentTPDFReal {n : ℝ} (hn : 0 < n) (u : ℝ) :
    (∫ v in Set.Ioi (0 : ℝ), studentJointPDFReal n u v) =
      TauCeti.Probability.studentTPDFReal n u := by
  let a : ℝ := (n + 1) / 2
  let r : ℝ := (u ^ 2 / n + 1) / 2
  have ha : 0 < a := by positivity
  have hr : 0 < r := by positivity
  let C : ℝ := 1 / (2 ^ a * Real.sqrt (n * Real.pi) * Real.Gamma (n / 2))
  have hcongr : Set.EqOn (studentJointPDFReal n u)
      (fun v ↦ C * (r ^ (-a) * (r * ((r * v) ^ (a - 1) * Real.exp (-(r * v))))))
      (Set.Ioi 0) := fun v hv ↦ by
    have hv_pos : 0 < v := hv
    dsimp only
    rw [studentJointPDFReal_of_pos hv_pos, Real.mul_rpow hr.le hv_pos.le]
    have hpow : r ^ (-a) * (r * r ^ (a - 1)) = 1 := by
      calc r ^ (-a) * (r * r ^ (a - 1))
          = r ^ (-a) * (r ^ (1 : ℝ) * r ^ (a - 1)) := by rw [Real.rpow_one]
        _ = r ^ (-a) * r ^ (1 + (a - 1)) := by rw [Real.rpow_add hr]
        _ = r ^ (-a + (1 + (a - 1))) := (Real.rpow_add hr _ _).symm
        _ = 1 := by rw [show -a + (1 + (a - 1)) = 0 by ring, Real.rpow_zero]
    calc C * v ^ ((n - 1) / 2) * Real.exp (-(v / 2) * (u ^ 2 / n + 1))
        = C * ((r ^ (-a) * (r * r ^ (a - 1))) * v ^ ((n - 1) / 2) *
            Real.exp (-(v / 2) * (u ^ 2 / n + 1))) := by rw [hpow, one_mul]; ring
      _ = C * (r ^ (-a) * (r * (r ^ (a - 1) * v ^ (a - 1) * Real.exp (-(r * v))))) := by
          rw [show a - 1 = (n - 1) / 2 by dsimp only [a]; ring,
            show -(r * v) = -(v / 2) * (u ^ 2 / n + 1) by dsimp only [r]; ring]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul, integral_const_mul,
    integral_const_mul, MeasureTheory.integral_comp_mul_left_Ioi
      (fun t ↦ t ^ (a - 1) * Real.exp (-t)) 0 hr, mul_zero, smul_eq_mul,
    mul_inv_cancel_left₀ hr.ne', ← gammaIntegral_apply a, gammaIntegral_eq_Real_Gamma ha,
    studentTPDFReal_of_pos hn]
  have hr_pow : r ^ (-a) = 2 ^ a * (1 + u ^ 2 / n) ^ (-a) := by
    have h2 : (2 : ℝ)⁻¹ ^ (-a) = 2 ^ a := by
      rw [Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv]
    calc r ^ (-a) = ((2 : ℝ)⁻¹ * (1 + u ^ 2 / n)) ^ (-a) := by congr 1; dsimp only [r]; ring
      _ = (2 : ℝ)⁻¹ ^ (-a) * (1 + u ^ 2 / n) ^ (-a) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = 2 ^ a * (1 + u ^ 2 / n) ^ (-a) := by rw [h2]
  have h2a_ne : (2 : ℝ) ^ a ≠ 0 := by positivity
  rw [hr_pow]; dsimp only [C, a]; field_simp [h2a_ne]

/-- Change-of-variables derivation of `HasLaw (fun ω ↦ X ω / √(Y ω / n)) (studentTMeasure n) P`
by marginalizing the joint density of `(X / √(Y / n), Y)`. -/
theorem hasLaw_studentRatio_via_changeOfVariables {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {n : ℝ} (hn : 0 < n) (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (TauCeti.Probability.chiSquaredMeasure n) P) :
    HasLaw (fun ω ↦ X ω / Real.sqrt (Y ω / n)) (TauCeti.Probability.studentTMeasure n) P := by
  let Z : Ω → ℝ × ℝ := fun ω ↦ (X ω / Real.sqrt (Y ω / n), Y ω)
  obtain ⟨hZ_pdf, hZ_eq⟩ := hasPDF_studentPair_via_diffeo hn hXY hX hY
  have hZ_meas : AEMeasurable Z P := hZ_pdf.aemeasurable
  refine ⟨measurable_fst.comp_aemeasurable hZ_meas, ?_⟩
  have hZ_map : P.map Z = (volume : Measure (ℝ × ℝ)).withDensity
      (fun p ↦ ENNReal.ofReal (studentJointPDFReal n p.1 p.2)) :=
    (map_eq_withDensity_pdf Z P volume).trans (withDensity_congr_ae hZ_eq)
  have hratio_map : P.map (fun ω ↦ X ω / Real.sqrt (Y ω / n)) = (P.map Z).map Prod.fst := by
    rw [show (fun ω ↦ X ω / Real.sqrt (Y ω / n)) = Prod.fst ∘ Z from rfl,
      ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hZ_meas]
  rw [hratio_map, hZ_map, TauCeti.Probability.studentTMeasure_def]
  ext A hA
  rw [Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA),
    withDensity_apply _ hA, ← lintegral_indicator (measurable_fst hA), ← lintegral_indicator hA]
  have hAE_meas : AEMeasurable
      (fun p : ℝ × ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
        ENNReal.ofReal (studentJointPDFReal n p.1 p.2)) (volume.prod volume) := by
    refine AEMeasurable.mul ((measurable_const.indicator hA).comp measurable_fst).aemeasurable ?_
    rw [studentJointPDFReal_def]
    exact ((Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (by fun_prop) measurable_const).ennreal_ofReal).aemeasurable
  have hind : (Set.indicator (Prod.fst ⁻¹' A)
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (studentJointPDFReal n p.1 p.2)) =
      fun p : ℝ × ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
        ENNReal.ofReal (studentJointPDFReal n p.1 p.2) := by
    ext ⟨u, v⟩; by_cases hu : u ∈ A <;> simp [hu]
  rw [hind, Measure.volume_eq_prod ℝ ℝ, lintegral_prod _ hAE_meas]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ A
  · simp only [Set.indicator_of_mem hu, one_mul]
    rw [show (∫⁻ v, ENNReal.ofReal (studentJointPDFReal n u v)) =
        ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal (studentJointPDFReal n u v) from by
      rw [← lintegral_indicator measurableSet_Ioi]
      exact lintegral_congr fun v ↦ by by_cases hv : 0 < v <;> simp [Set.mem_Ioi, hv],
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_studentJointPDFReal hn u)
        (ae_of_all _ fun v ↦ studentJointPDFReal_nonneg hn u v),
      integral_studentJointPDFReal_eq_studentTPDFReal hn u, studentTPDF_eq_ofReal]
  · simp [Set.indicator_of_notMem hu]

/-- Marginalizing `(X / √(Y / n), Y)` yields `HasPDF` and the Student's `t` density
`studentTPDF n`. -/
theorem hasPDF_studentRatio_via_changeOfVariables {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {n : ℝ} (hn : 0 < n) (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P)
    (hY : HasLaw Y (TauCeti.Probability.chiSquaredMeasure n) P) :
    HasPDF (fun ω ↦ X ω / Real.sqrt (Y ω / n)) P volume ∧
      pdf (fun ω ↦ X ω / Real.sqrt (Y ω / n)) P volume =ᵐ[volume]
        TauCeti.Probability.studentTPDF n :=
  have hlaw := hasLaw_studentRatio_via_changeOfVariables hn hXY hX hY
  ⟨hasPDF_of_hasLaw_studentTMeasure hlaw, pdf_eq_studentTPDF_of_hasLaw_studentTMeasure hlaw⟩

/-- Consistency with `TauCeti.Probability.map_div_sqrt_chiSquaredMeasure`. -/
theorem map_div_sqrt_chiSquaredMeasure_eq_withDensity {n : ℝ} (hn : 0 < n) :
    ((gaussianReal 0 1).prod (TauCeti.Probability.chiSquaredMeasure n)).map
        (fun z : ℝ × ℝ ↦ z.1 / Real.sqrt (z.2 / n)) =
      volume.withDensity (TauCeti.Probability.studentTPDF n) := by
  rw [TauCeti.Probability.map_div_sqrt_chiSquaredMeasure hn,
    TauCeti.Probability.studentTMeasure_def]

/-! ## Special Cases `ν = 1, 2, 3` -/

/-- For `ν = 1`, Student's `t` PDF reduces to `(1 / π) * (1 / (t ^ 2 + 1))`. -/
theorem studentTPDFReal_one_eq_cauchy (t : ℝ) :
    TauCeti.Probability.studentTPDFReal 1 t = (1 / Real.pi) * (1 / (t ^ 2 + 1)) := by
  rw [studentTPDFReal_of_pos one_pos, show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
    gamma_one_eq_one, Real.sqrt_mul zero_le_one, Real.sqrt_one, one_mul,
    gamma_one_half_eq_sqrt_pi_via_beta, Real.rpow_neg_one, div_one,
    Real.mul_self_sqrt Real.pi_pos.le]
  ring

/-- For `ν = 1`, Student's `t` PDF coincides with `cauchyPDFReal 0 1`. -/
theorem studentTPDFReal_one_eq_cauchyPDFReal (t : ℝ) :
    TauCeti.Probability.studentTPDFReal 1 t = ProbabilityTheory.cauchyPDFReal 0 1 t := by
  rw [studentTPDFReal_one_eq_cauchy, cauchyPDFReal_def]; simp [one_div]

/-- For `ν = 2`, Student's `t` PDF equals `(1 / (2 * √2)) * (1 / (t ^ 2 / 2 + 1)) ^ (3 / 2)`. -/
theorem studentTPDFReal_two_eq (t : ℝ) :
    TauCeti.Probability.studentTPDFReal 2 t =
      (1 / (2 * Real.sqrt 2)) * (1 / (t ^ 2 / 2 + 1)) ^ (3 / 2 : ℝ) := by
  rw [studentTPDFReal_of_pos two_pos, show ((2 : ℝ) + 1) / 2 = 3 / 2 by norm_num,
    show (2 : ℝ) / 2 = 1 by norm_num, gamma_three_halves_eq, gamma_one_eq_one,
    Real.sqrt_mul zero_le_two Real.pi, Real.rpow_neg (by positivity : 0 ≤ 1 + t ^ 2 / 2),
    ← Real.inv_rpow (by positivity : 0 ≤ 1 + t ^ 2 / 2),
    show (1 + t ^ 2 / 2)⁻¹ = 1 / (t ^ 2 / 2 + 1) by ring]
  have hp : Real.sqrt Real.pi ≠ 0 := by positivity
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [hp, h2]

/-- For `ν = 3`, Student's `t` PDF equals `(2 / (π * √3)) * (1 / (t ^ 2 / 3 + 1)) ^ 2`. -/
theorem studentTPDFReal_three_eq (t : ℝ) :
    TauCeti.Probability.studentTPDFReal 3 t =
      (2 / (Real.pi * Real.sqrt 3)) * (1 / (t ^ 2 / 3 + 1)) ^ (2 : ℝ) := by
  rw [studentTPDFReal_of_pos (by norm_num), show ((3 : ℝ) + 1) / 2 = 2 by norm_num,
    gamma_two_eq_one, gamma_three_halves_eq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3) Real.pi,
    Real.rpow_neg (by positivity : 0 ≤ 1 + t ^ 2 / 3),
    ← Real.inv_rpow (by positivity : 0 ≤ 1 + t ^ 2 / 3),
    show (1 + t ^ 2 / 3)⁻¹ = 1 / (t ^ 2 / 3 + 1) by ring]
  have hp : Real.sqrt Real.pi ≠ 0 := by positivity
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  calc 1 / (Real.sqrt 3 * Real.sqrt Real.pi * (Real.sqrt Real.pi / 2)) *
        (1 / (t ^ 2 / 3 + 1)) ^ (2 : ℝ)
      = (2 / ((Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.sqrt 3)) *
          (1 / (t ^ 2 / 3 + 1)) ^ (2 : ℝ) := by field_simp [hp, h3]
    _ = (2 / (Real.pi * Real.sqrt 3)) * (1 / (t ^ 2 / 3 + 1)) ^ (2 : ℝ) := by rw [hsq]

/-! ## Asymptotic Limit `ν → ∞` via Stirling and Errata -/

/-- Kernel convergence `(t ^ 2 / ν + 1) ^ (-((ν + 1) / 2)) → exp (-(t ^ 2) / 2)` as `ν → ∞`. -/
theorem studentKernel_tendsto_exp (t : ℝ) :
    Tendsto (fun ν : ℝ ↦ (t ^ 2 / ν + 1) ^ (-((ν + 1) / 2))) atTop
      (𝓝 (Real.exp (-(t ^ 2) / 2))) := by
  have hpow1 := (Real.tendsto_one_add_div_rpow_exp (t ^ 2)).rpow_const (p := -(1 / 2 : ℝ))
    (Or.inl (Real.exp_pos (t ^ 2)).ne')
  have hdiv : Tendsto (fun ν : ℝ ↦ 1 + t ^ 2 / ν) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have hrem := (by rwa [add_zero] at hdiv : Tendsto _ atTop (𝓝 (1 : ℝ))).rpow_const
    (p := -(1 / 2 : ℝ)) (Or.inl one_ne_zero)
  have hprod := hpow1.mul hrem
  rw [Real.one_rpow, mul_one, ← Real.exp_mul, show t ^ 2 * -(1 / 2 : ℝ) = -(t ^ 2) / 2 by ring]
    at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
  have hpos : 0 < 1 + t ^ 2 / ν := by positivity
  rw [← Real.rpow_mul hpos.le, ← Real.rpow_add hpos, add_comm (t ^ 2 / ν) 1]
  congr 1; ring

/-- Erratum counterexample: for all `t ≠ 0` and `0 < ν`,
`(ν / t ^ 2) * (t ^ 2 / 2 * (-1 + 1 / ν))` equals `-(ν - 1) / 2`, not `-((ν + 1) / 2)`. -/
theorem exponent_decomp_counterexample :
    ∀ t ν : ℝ, t ≠ 0 → 0 < ν →
      (ν / t ^ 2) * (t ^ 2 / 2 * (-1 + 1 / ν)) ≠ -((ν + 1) / 2) := by
  intro t ν ht hν h
  have hsimp : (ν / t ^ 2) * (t ^ 2 / 2 * (-1 + 1 / ν)) = -(ν - 1) / 2 := by
    field_simp [ht, hν.ne']; ring
  rw [hsimp] at h; linarith

/-- Repaired exponent decomposition: replacing `-1 + 1 / ν` with `-1 - 1 / ν` recovers
`-((ν + 1) / 2)` for `t ≠ 0` and `0 < ν`. -/
theorem exponent_decomp_repair {t ν : ℝ} (ht : t ≠ 0) (hν : 0 < ν) :
    (ν / t ^ 2) * (t ^ 2 / 2 * (-1 - 1 / ν)) = -((ν + 1) / 2) := by
  field_simp [ht, hν.ne']; ring

/-- Repaired power factorization of the Student kernel for `t ≠ 0` and `0 < ν`. -/
theorem studentKernel_decomp_repair {t ν : ℝ} (ht : t ≠ 0) (hν : 0 < ν) :
    (t ^ 2 / ν + 1) ^ (-((ν + 1) / 2)) =
      ((t ^ 2 / ν + 1) ^ (ν / t ^ 2)) ^ (t ^ 2 / 2 * (-1 - 1 / ν)) := by
  rw [← Real.rpow_mul (by positivity : 0 ≤ t ^ 2 / ν + 1), exponent_decomp_repair ht hν]

/-- Erratum counterexample: Stirling's formula is not an exact equality at `x = 1`, since
`Γ(1) = 1 > √(2π) / e`. -/
theorem stirling_exact_equality_counterexample :
    Real.Gamma 1 ≠ (1 / Real.exp 1) ^ (1 : ℝ) * Real.sqrt (2 * Real.pi * 1) := by
  have hpi : 2 * Real.pi < (Real.exp 1) ^ 2 := by
    have hp : Real.pi < 3.15 := Real.pi_lt_d2
    have he : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
    nlinarith
  have hsqrt : Real.sqrt (2 * Real.pi) < Real.exp 1 := by
    rw [← Real.sqrt_sq (Real.exp_pos 1).le]; exact Real.sqrt_lt_sqrt (by positivity) hpi
  rw [gamma_one_eq_one, Real.rpow_one, mul_one, one_div_mul_eq_div]
  exact ne_of_gt ((div_lt_one (Real.exp_pos 1)).mpr hsqrt)

/-- Stirling's asymptotic formula for `Real.Gamma x`:
`Real.Gamma x / ((x / e) ^ x * √(2π / x)) → 1` as `x → ∞`, proved from
`TauCeti.abs_log_norm_Gamma_sub_stirling_le`. -/
theorem gamma_stirling_asymptotic_tendsto :
    Tendsto (fun x : ℝ ↦ Real.Gamma x / ((x / Real.exp 1) ^ x * Real.sqrt (2 * Real.pi / x)))
      atTop (𝓝 1) := by
  let S : ℝ → ℝ := fun x ↦ (x / Real.exp 1) ^ x * Real.sqrt (2 * Real.pi / x)
  have hlog : Tendsto (fun x : ℝ ↦ Real.log (Real.Gamma x / S x)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have harg : |(x : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
      rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]; linarith [Real.pi_pos]
    have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (half_pos Real.pi_pos)
      (half_lt_self Real.pi_pos) harg (Complex.ofReal_ne_zero.mpr hx.ne')
    have hSx : 0 < S x := mul_pos (Real.rpow_pos_of_pos (div_pos hx (Real.exp_pos 1)) x)
      (Real.sqrt_pos.mpr (div_pos (by positivity) hx))
    have hlogS : Real.log (S x) = (x - 1 / 2) * Real.log x - x + Real.log (2 * Real.pi) / 2 := by
      dsimp only [S]
      rw [Real.log_mul (Real.rpow_pos_of_pos (div_pos hx (Real.exp_pos 1)) x).ne'
          (Real.sqrt_pos.mpr (div_pos (by positivity) hx)).ne',
        Real.log_rpow (div_pos hx (Real.exp_pos 1)), Real.log_div hx.ne' (Real.exp_pos 1).ne',
        Real.log_exp, Real.sqrt_eq_rpow, Real.log_rpow (div_pos (by positivity) hx),
        Real.log_div (by positivity) hx.ne']
      ring
    rw [Real.norm_eq_abs, Real.log_div (Real.Gamma_pos_of_pos hx).ne' hSx.ne', hlogS]
    rw [Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hx).le, Complex.norm_real,
      Real.norm_of_nonneg hx.le, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Real.cos_pi_div_two, sub_zero, one_pow, one_mul] at hst
    exact hst
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (Real.log (Real.Gamma x / S x))) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hlog
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hSx : 0 < S x := mul_pos (Real.rpow_pos_of_pos (div_pos hx (Real.exp_pos 1)) x)
    (Real.sqrt_pos.mpr (div_pos (by positivity) hx))
  exact Real.exp_log (div_pos (Real.Gamma_pos_of_pos hx) hSx)

/-- Factorial Stirling asymptotic `Real.Gamma (x + 1) / ((x / e) ^ x * √(2π x)) → 1`
as `x → ∞`. -/
theorem gamma_add_one_stirling_asymptotic_tendsto :
    Tendsto
      (fun x : ℝ ↦ Real.Gamma (x + 1) / ((x / Real.exp 1) ^ x * Real.sqrt (2 * Real.pi * x)))
      atTop (𝓝 1) := by
  refine gamma_stirling_asymptotic_tendsto.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.Gamma_add_one hx.ne', show 2 * Real.pi * x = x ^ 2 * (2 * Real.pi / x) by
    field_simp [hx.ne'], Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  field_simp [hx.ne']

/-- Erratum counterexample for the missing `1 / x` factor in Stirling's approximation for `Γ(x)`:
`Real.Gamma x / ((x / e) ^ x * √(2π x))` converges to `0`, and therefore does not converge
to `1`. -/
theorem stirling_wrong_sqrt_factor_counterexample :
    Tendsto (fun x : ℝ ↦ Real.Gamma x / ((x / Real.exp 1) ^ x * Real.sqrt (2 * Real.pi * x)))
      atTop (𝓝 0) ∧
      ¬ Tendsto (fun x : ℝ ↦ Real.Gamma x / ((x / Real.exp 1) ^ x * Real.sqrt (2 * Real.pi * x)))
        atTop (𝓝 1) := by
  have hzero :
      Tendsto (fun x : ℝ ↦ Real.Gamma x / ((x / Real.exp 1) ^ x * Real.sqrt (2 * Real.pi * x)))
        atTop (𝓝 0) := by
    have hmul := gamma_stirling_asymptotic_tendsto.mul tendsto_inv_atTop_zero
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [show 2 * Real.pi * x = x ^ 2 * (2 * Real.pi / x) by field_simp [hx.ne'],
      Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
    field_simp [hx.ne']
  exact ⟨hzero, fun h1 ↦ zero_ne_one (tendsto_nhds_unique hzero h1)⟩

/-- Convergence of the Student's `t` normalizing constant `Γ((ν + 1)/2) / (√(ν π) Γ(ν/2))` to
`1 / √(2 π)` as `ν → ∞`, proved via Stirling's asymptotic `gamma_stirling_asymptotic_tendsto`
and `((ν + 1) / ν) ^ ν → exp 1`. -/
theorem studentConst_tendsto_inv_sqrt_two_pi_via_stirling :
    Tendsto
      (fun ν : ℝ ↦ Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2)))
      atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
  let S : ℝ → ℝ := fun x ↦ (x / Real.exp 1) ^ x * Real.sqrt (2 * Real.pi / x)
  have h_half : Tendsto (fun ν : ℝ ↦ ν / 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun ν hν ↦ by linarith⟩
  have h_half_succ : Tendsto (fun ν : ℝ ↦ (ν + 1) / 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun ν hν ↦ by linarith⟩
  have hq : Tendsto (fun ν : ℝ ↦ (Real.Gamma ((ν + 1) / 2) / S ((ν + 1) / 2)) /
      (Real.Gamma (ν / 2) / S (ν / 2))) atTop (𝓝 1) := by
    have hdiv := (gamma_stirling_asymptotic_tendsto.comp h_half_succ).div
      (gamma_stirling_asymptotic_tendsto.comp h_half) one_ne_zero
    rw [div_one] at hdiv; exact hdiv.congr fun _ ↦ rfl
  have h_e : Tendsto (fun ν : ℝ ↦ ((ν + 1) / ν) ^ ν) atTop (𝓝 (Real.exp 1)) :=
    (Real.tendsto_one_add_div_rpow_exp 1).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
      rw [show 1 + 1 / ν = (ν + 1) / ν by field_simp [hν.ne']])
  have h_main : Tendsto (fun ν : ℝ ↦ (1 / Real.sqrt (2 * Real.pi)) *
      Real.sqrt (((ν + 1) / ν) ^ ν / Real.exp 1)) atTop (𝓝 (1 / Real.sqrt (2 * Real.pi))) := by
    simpa [div_self (Real.exp_pos 1).ne'] using
      ((h_e.div_const (Real.exp 1)).sqrt).const_mul (1 / Real.sqrt (2 * Real.pi))
  have h_prod := hq.mul h_main
  rw [one_mul] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hpow_split : ((ν + 1) / 2 / Real.exp 1) ^ ((ν + 1) / 2) =
      ((ν + 1) / (2 * Real.exp 1)) ^ (ν / 2) * Real.sqrt ((ν + 1) / (2 * Real.exp 1)) := by
    rw [show (ν + 1) / 2 / Real.exp 1 = (ν + 1) / (2 * Real.exp 1) by ring,
      show (ν + 1) / 2 = ν / 2 + 1 / 2 by ring, Real.rpow_add (by positivity),
      ← Real.sqrt_eq_rpow]
  have hpow_quot : ((ν + 1) / (2 * Real.exp 1)) ^ (ν / 2) /
      (ν / 2 / Real.exp 1) ^ (ν / 2) = Real.sqrt (((ν + 1) / ν) ^ ν) := by
    rw [show ν / 2 / Real.exp 1 = ν / (2 * Real.exp 1) by ring,
      ← Real.div_rpow (by positivity) (by positivity),
      show (ν + 1) / (2 * Real.exp 1) / (ν / (2 * Real.exp 1)) = (ν + 1) / ν by
        field_simp [hν.ne', he.ne'],
      show ν / 2 = ν * (1 / 2) by ring, Real.rpow_mul (by positivity), ← Real.sqrt_eq_rpow]
  have hS_ratio : S ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * S (ν / 2)) =
      (1 / Real.sqrt (2 * Real.pi)) * Real.sqrt (((ν + 1) / ν) ^ ν / Real.exp 1) := by
    dsimp only [S]
    rw [hpow_split]
    have hq1 : ((ν + 1) / (2 * Real.exp 1)) ^ (ν / 2) =
        Real.sqrt (((ν + 1) / ν) ^ ν) * (ν / 2 / Real.exp 1) ^ (ν / 2) := by
      rw [← hpow_quot, div_mul_cancel₀ _ (Real.rpow_pos_of_pos (by positivity) _).ne']
    rw [hq1, Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_div (by positivity), Real.sqrt_div (by positivity), Real.sqrt_div hν.le,
      Real.sqrt_div (by positivity), Real.sqrt_mul zero_le_two (Real.exp 1),
      Real.sqrt_mul hν.le Real.pi, Real.sqrt_mul zero_le_two Real.pi]
    have hpos : Real.sqrt 2 ≠ 0 ∧ Real.sqrt Real.pi ≠ 0 ∧ Real.sqrt (Real.exp 1) ≠ 0 ∧
        Real.sqrt ν ≠ 0 ∧ Real.sqrt (ν + 1) ≠ 0 ∧ (ν / 2 / Real.exp 1) ^ (ν / 2) ≠ 0 :=
      ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
        (Real.rpow_pos_of_pos (by positivity) _).ne'⟩
    field_simp [hpos.1, hpos.2.1, hpos.2.2.1, hpos.2.2.2.1, hpos.2.2.2.2.1, hpos.2.2.2.2.2]
  have hne : Real.Gamma ((ν + 1) / 2) ≠ 0 ∧ Real.Gamma (ν / 2) ≠ 0 ∧
      S ((ν + 1) / 2) ≠ 0 ∧ S (ν / 2) ≠ 0 ∧ Real.sqrt (ν * Real.pi) ≠ 0 :=
    ⟨(Real.Gamma_pos_of_pos (by positivity)).ne', (Real.Gamma_pos_of_pos (by positivity)).ne',
      (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr (by positivity))).ne',
      (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.sqrt_pos.mpr (by positivity))).ne',
      (Real.sqrt_pos.mpr (by positivity)).ne'⟩
  rw [← hS_ratio]; field_simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]

/-- Pointwise convergence of Student's `t` PDF `studentTPDFReal ν t` to the standard Gaussian
density `gaussianPDFReal 0 1 t` as `ν → ∞`, proved via Stirling's asymptotic. -/
theorem tendsto_studentTPDFReal_atTop_via_stirling (t : ℝ) :
    Tendsto (fun ν : ℝ ↦ TauCeti.Probability.studentTPDFReal ν t) atTop
      (𝓝 (ProbabilityTheory.gaussianPDFReal 0 1 t)) := by
  have hmul := studentConst_tendsto_inv_sqrt_two_pi_via_stirling.mul (studentKernel_tendsto_exp t)
  rw [gaussianPDFReal_zero_one, ← one_div, show -(t ^ 2 / 2) = -(t ^ 2) / 2 by ring]
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
  rw [studentTPDFReal_of_pos hν, add_comm 1 (t ^ 2 / ν)]

/-- Explicit form of the `ν → ∞` limit of Student's `t` PDF:
`studentTPDFReal ν t → (1 / √(2π)) * exp (-(t ^ 2) / 2)`. -/
theorem tendsto_studentTPDFReal_atTop_explicit (t : ℝ) :
    Tendsto (fun ν : ℝ ↦ TauCeti.Probability.studentTPDFReal ν t) atTop
      (𝓝 (1 / Real.sqrt (2 * Real.pi) * Real.exp (-(t ^ 2) / 2))) := by
  simpa [gaussianPDFReal_zero_one, one_div, neg_div] using
    tendsto_studentTPDFReal_atTop_via_stirling t

end

end Papers.arxiv_2609_30529

end
