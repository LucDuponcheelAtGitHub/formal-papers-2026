module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Eduardo Nakano, Cecilia
   Castro, "Tail representations for absolute, signed-power, inverse, and logarithmic moments",
   arXiv:2606.14019 (v2), https://arxiv.org/abs/2606.14019. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Beta.Cdf
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Inverse Moments and Lower-End Behavior

This file formalizes Section 4 ("Inverse moments and lower-end behavior") and the inverse-moment
row of the Section 6 summary table of Roberto Vila, Eduardo Nakano, and Cecilia Castro,
*Tail representations for absolute, signed-power, inverse, and logarithmic moments*
(`arXiv:2606.14019v2`), under standard Lean axioms.

## Main results

* `Papers.«arxiv-2606.14019».lintegral_rpow_neg_eq_lintegral_leftLim_cdf` and
  `Papers.«arxiv-2606.14019».lintegral_rpow_neg_eq_lintegral_cdf`:
  the extended-real inverse-moment representations
  `𝔼[X ^ (-q)] = q ∫_(0, ∞) t ^ (-q - 1) F_X(t⁻) dt = q ∫_(0, ∞) t ^ (-q - 1) F_X(t) dt`
  in `[0, ∞]` for `X > 0` almost surely and `q > 0`, together with the Bochner integral versions
  `Papers.«arxiv-2606.14019».integral_rpow_neg_eq_integral_leftLim_cdf` and
  `Papers.«arxiv-2606.14019».integral_rpow_neg_eq_integral_cdf`.
* `Papers.«arxiv-2606.14019».integrableOn_Ici_one_rpow_neg_sub_one_mul_cdf`,
  `Papers.«arxiv-2606.14019».integral_Ioi_one_rpow_neg_sub_one_mul_cdf_le`, and
  `Papers.«arxiv-2606.14019».integrable_rpow_neg_iff_integrableOn_Ioo_cdf`:
  automatic finiteness of the `[1, ∞)` tail integral (bounded by `1 / q`) and the resulting
  near-zero governing criterion `𝔼[X ^ (-q)] < ∞ ↔ ∫_(0, 1) t ^ (-q - 1) F_X(t) dt < ∞`.
* `Papers.«arxiv-2606.14019».integrable_rpow_neg_iff_lt_of_cdf_asymptotic_zero`:
  when `F_X(t) ∼ c t ^ α` as `t ↓ 0` with `c > 0` and `α > 0`, the inverse moment `𝔼[X ^ (-q)]`
  is finite if and only if `q < α`.
* `Papers.«arxiv-2606.14019».tendsto_cdf_betaMeasure_div_rpow_zero`,
  `Papers.«arxiv-2606.14019».integrable_rpow_neg_betaMeasure_iff`, and
  `Papers.«arxiv-2606.14019».integral_rpow_neg_betaMeasure`:
  for `X ∼ Beta(a, b)` with `a, b > 0`, `F_X(t) ∼ t ^ a / (a B(a, b))` as `t ↓ 0`, so
  `𝔼[X ^ (-q)] < ∞ ↔ q < a`, in agreement with direct beta integration giving
  `𝔼[X ^ (-q)] = B(a - q, b) / B(a, b)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_14019

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}

/-! ### Left limits of cumulative distribution functions and countable jumps -/

/-- The left limit of any cumulative distribution function is nonnegative. -/
theorem leftLim_cdf_nonneg (μ : Measure ℝ) (t : ℝ) : 0 ≤ leftLim (cdf μ) t :=
  (cdf_nonneg μ (t - 1)).trans ((monotone_cdf μ).le_leftLim (by linarith))

/-- The left limit of any cumulative distribution function is bounded above by the cumulative
distribution function itself. -/
theorem leftLim_cdf_le_cdf (μ : Measure ℝ) (t : ℝ) : leftLim (cdf μ) t ≤ cdf μ t :=
  (monotone_cdf μ).leftLim_le le_rfl

/-- The left limit of any cumulative distribution function is bounded above by `1`. -/
theorem leftLim_cdf_le_one (μ : Measure ℝ) (t : ℝ) : leftLim (cdf μ) t ≤ 1 :=
  (leftLim_cdf_le_cdf μ t).trans (cdf_le_one μ t)

/-- The left limit of any cumulative distribution function is Borel measurable. -/
theorem measurable_leftLim_cdf (μ : Measure ℝ) : Measurable (leftLim (cdf μ)) :=
  (monotone_cdf μ).leftLim.measurable

/-- A cumulative distribution function differs from its left limit at most at countably many
points, because a monotone function on `ℝ` has at most countably many discontinuity points. -/
theorem countable_leftLim_cdf_ne (μ : Measure ℝ) :
    {t : ℝ | leftLim (cdf μ) t ≠ cdf μ t}.Countable := by
  have hsub : {t : ℝ | leftLim (cdf μ) t ≠ cdf μ t} ⊆ {t : ℝ | ¬ContinuousAt (cdf μ) t} :=
    fun t ht hcont ↦
      ht ((monotone_cdf μ).continuousWithinAt_Iio_iff_leftLim_eq.mp hcont.continuousWithinAt)
  exact (monotone_cdf μ).countable_not_continuousAt.mono hsub

/-- The left limit `F(t⁻)` and the right-continuous cumulative distribution function `F(t)` agree
almost everywhere with respect to any measure with null singletons (in particular, Lebesgue
measure). -/
theorem leftLim_cdf_ae_eq (μ ν : Measure ℝ) [NullSingletonClass ν] :
    leftLim (cdf μ) =ᵐ[ν] cdf μ :=
  (countable_leftLim_cdf_ne μ).measure_zero ν

/-- For an almost-everywhere measurable random variable `X`, the left limit `F_X(t⁻)` of its
cumulative distribution function is the probability `P.real {ω | X ω < t}`. -/
theorem leftLim_cdf_map [IsProbabilityMeasure P] (hX : AEMeasurable X P) (t : ℝ) :
    leftLim (cdf (P.map X)) t = P.real {ω | X ω < t} := by
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  rw [Measure.leftLim_cdf, map_measureReal_apply_of_aemeasurable hX measurableSet_Iio]
  rfl

/-- Extended-real form of `leftLim_cdf_map`: `ENNReal.ofReal (F_X(t⁻)) = P {ω | X ω < t}`. -/
private lemma ofReal_leftLim_cdf_map [IsProbabilityMeasure P] (hX : AEMeasurable X P) (t : ℝ) :
    ENNReal.ofReal (leftLim (cdf (P.map X)) t) = P {ω | X ω < t} := by
  rw [leftLim_cdf_map hX t, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]

/-! ### Theorem 4.1: Inverse-moment representations via the layer-cake identity -/

/-- Applying the layer-cake representation to `X⁻¹` with exponent `q > 0` expresses `𝔼[X ^ (-q)]`
as `q ∫_(0, ∞) s ^ (q - 1) P(X < s⁻¹) ds = q ∫_(0, ∞) s ^ (q - 1) F_X((s⁻¹)⁻) ds`. -/
theorem lintegral_rpow_neg_eq_lintegral_inv_leftLim_cdf [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ (-q)) ∂P =
      ENNReal.ofReal q *
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (q - 1) * leftLim (cdf (P.map X)) s⁻¹) := by
  have hinv_nn : 0 ≤ᵐ[P] fun ω ↦ (X ω)⁻¹ :=
    hpos.mono fun ω hω ↦ inv_nonneg.mpr hω.le
  have hrew : (fun ω ↦ ENNReal.ofReal (X ω ^ (-q))) =ᵐ[P]
      fun ω ↦ ENNReal.ofReal ((X ω)⁻¹ ^ q) := by
    filter_upwards [hpos] with ω hω
    rw [Real.rpow_neg hω.le, Real.inv_rpow hω.le]
  rw [lintegral_congr_ae hrew,
    lintegral_rpow_eq_lintegral_meas_lt_mul P hinv_nn hX.inv hq]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hset : ({ω | s < (X ω)⁻¹} : Set Ω) =ᵐ[P] {ω | X ω < s⁻¹} := by
    filter_upwards [hpos] with ω hω
    exact lt_inv_comm₀ hs hω
  rw [measure_congr hset, ← ofReal_leftLim_cdf_map hX s⁻¹,
    ← ENNReal.ofReal_mul (leftLim_cdf_nonneg _ _), mul_comm]

/-- The change of variables `t = s⁻¹` on `(0, ∞)` transforms `∫_(0, ∞) t ^ (-q - 1) g(t) dt` into
`∫_(0, ∞) s ^ (q - 1) g(s⁻¹) ds`. -/
theorem lintegral_Ioi_rpow_neg_sub_one_mul (g : ℝ → ℝ) (q : ℝ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-q - 1) * g t) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (q - 1) * g s⁻¹) := by
  have himg : Inv.inv '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨s, hs, hst⟩ ↦ hst ▸ inv_pos.mpr hs,
      fun ht ↦ ⟨t⁻¹, inv_pos.mpr ht, inv_inv t⟩⟩
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt Inv.inv (-(s ^ 2)⁻¹) (Ioi 0) s :=
    fun s hs ↦ (hasDerivAt_inv hs.out.ne').hasDerivWithinAt
  have hcov := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv
    inv_injective.injOn (fun t ↦ ENNReal.ofReal (t ^ (-q - 1) * g t))
  rw [himg] at hcov
  rw [hcov]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs_pos : 0 < s := hs
  have hsq_pos : 0 < (s ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hs_pos)
  rw [abs_neg, abs_of_pos hsq_pos, ← ENNReal.ofReal_mul hsq_pos.le]
  congr 1
  have hpow : (s ^ 2)⁻¹ * (s⁻¹) ^ (-q - 1) = s ^ (q - 1) := by
    rw [← Real.rpow_two, ← Real.rpow_neg hs_pos.le, Real.inv_rpow hs_pos.le,
      ← Real.rpow_neg hs_pos.le, ← Real.rpow_add hs_pos]
    congr 1
    ring
  rw [← mul_assoc, hpow]

/-- **Inverse-moment representation with left-continuous distribution function**.
For `X > 0` almost surely and `q > 0`,
`𝔼[X ^ (-q)] = q ∫_(0, ∞) t ^ (-q - 1) F_X(t⁻) dt` in `[0, ∞]`. -/
theorem lintegral_rpow_neg_eq_lintegral_leftLim_cdf [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ (-q)) ∂P =
      ENNReal.ofReal q *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-q - 1) * leftLim (cdf (P.map X)) t) := by
  rw [lintegral_rpow_neg_eq_lintegral_inv_leftLim_cdf hX hpos hq,
    lintegral_Ioi_rpow_neg_sub_one_mul]

/-- **Inverse-moment representation with cumulative distribution function**.
For `X > 0` almost surely and `q > 0`,
`𝔼[X ^ (-q)] = q ∫_(0, ∞) t ^ (-q - 1) F_X(t) dt` in `[0, ∞]`. -/
theorem lintegral_rpow_neg_eq_lintegral_cdf [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ (-q)) ∂P =
      ENNReal.ofReal q *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (-q - 1) * cdf (P.map X) t) := by
  rw [lintegral_rpow_neg_eq_lintegral_leftLim_cdf hX hpos hq]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [leftLim_cdf_ae_eq (P.map X) (volume.restrict (Ioi (0 : ℝ)))] with t ht
  rw [ht]

/-- The Lebesgue integral of `t ^ (-q - 1) F_X(t⁻)` equals the Lebesgue integral of
`t ^ (-q - 1) F_X(t)` on any measurable set, since `F_X(t⁻)` and `F_X(t)` differ at most on a
countable set. -/
theorem setLIntegral_rpow_neg_sub_one_mul_leftLim_cdf_eq (μ : Measure ℝ) (q : ℝ) (s : Set ℝ) :
    ∫⁻ t in s, ENNReal.ofReal (t ^ (-q - 1) * leftLim (cdf μ) t) =
      ∫⁻ t in s, ENNReal.ofReal (t ^ (-q - 1) * cdf μ t) := by
  refine lintegral_congr_ae ?_
  filter_upwards [leftLim_cdf_ae_eq μ (volume.restrict s)] with t ht
  rw [ht]

/-- The Bochner integral of `t ^ (-q - 1) F_X(t⁻)` equals the Bochner integral of
`t ^ (-q - 1) F_X(t)` on any set, since `F_X(t⁻)` and `F_X(t)` differ at most on a countable
set. -/
theorem setIntegral_rpow_neg_sub_one_mul_leftLim_cdf_eq (μ : Measure ℝ) (q : ℝ) (s : Set ℝ) :
    ∫ t in s, t ^ (-q - 1) * leftLim (cdf μ) t = ∫ t in s, t ^ (-q - 1) * cdf μ t := by
  refine integral_congr_ae ?_
  filter_upwards [leftLim_cdf_ae_eq μ (volume.restrict s)] with t ht
  rw [ht]

/-- Integrability of `t ^ (-q - 1) F_X(t⁻)` and `t ^ (-q - 1) F_X(t)` on any set are equivalent. -/
theorem integrableOn_rpow_neg_sub_one_mul_leftLim_cdf_iff (μ : Measure ℝ) (q : ℝ) (s : Set ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-q - 1) * leftLim (cdf μ) t) s ↔
      IntegrableOn (fun t : ℝ ↦ t ^ (-q - 1) * cdf μ t) s := by
  refine integrable_congr ?_
  filter_upwards [leftLim_cdf_ae_eq μ (volume.restrict s)] with t ht
  rw [ht]

/-- For `X > 0` almost surely and `q > 0`, `X ^ (-q)` is integrable if and only if
`t ↦ t ^ (-q - 1) * cdf (P.map X) t` is integrable on `(0, ∞)`. -/
theorem integrable_rpow_neg_iff_integrableOn_Ioi_cdf [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) {q : ℝ} (hq : 0 < q) :
    Integrable (fun ω ↦ X ω ^ (-q)) P ↔
      IntegrableOn (fun t : ℝ ↦ t ^ (-q - 1) * cdf (P.map X) t) (Ioi 0) := by
  have hX_nn : 0 ≤ᵐ[P] fun ω ↦ X ω ^ (-q) :=
    hpos.mono fun ω hω ↦ Real.rpow_nonneg hω.le _
  have hX_mble : AEStronglyMeasurable (fun ω ↦ X ω ^ (-q)) P :=
    (hX.pow_const (-q)).aestronglyMeasurable
  have hcdf_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ t ^ (-q - 1) * cdf (P.map X) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.out.le _) (cdf_nonneg _ _)
  have hcdf_mble : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-q - 1) * cdf (P.map X) t)
      (volume.restrict (Ioi 0)) :=
    ((measurable_id.pow_const (-q - 1)).mul (monotone_cdf _).measurable).aestronglyMeasurable
  rw [Integrable, IntegrableOn, Integrable, and_iff_right hX_mble, and_iff_right hcdf_mble,
    hasFiniteIntegral_iff_ofReal hX_nn, hasFiniteIntegral_iff_ofReal hcdf_nn,
    lintegral_rpow_neg_eq_lintegral_cdf hX hpos hq]
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  refine ⟨fun h ↦ lt_top_iff_ne_top.mpr fun htop ↦ h.ne ?_,
    fun h ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top h⟩
  rw [htop, ENNReal.mul_top hq0]

/-- For `X > 0` almost surely and `q > 0`, `X ^ (-q)` is integrable if and only if
`t ↦ t ^ (-q - 1) * leftLim (cdf (P.map X)) t` is integrable on `(0, ∞)`. -/
theorem integrable_rpow_neg_iff_integrableOn_Ioi_leftLim_cdf [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) {q : ℝ} (hq : 0 < q) :
    Integrable (fun ω ↦ X ω ^ (-q)) P ↔
      IntegrableOn (fun t : ℝ ↦ t ^ (-q - 1) * leftLim (cdf (P.map X)) t) (Ioi 0) := by
  rw [integrable_rpow_neg_iff_integrableOn_Ioi_cdf hX hpos hq,
    integrableOn_rpow_neg_sub_one_mul_leftLim_cdf_iff]

/-- **Bochner integral inverse-moment representation (cumulative distribution function)**.
For `X > 0` almost surely and `q > 0` with `X ^ (-q)` integrable,
`∫ ω, X ω ^ (-q) ∂P = q * ∫ t in Ioi 0, t ^ (-q - 1) * cdf (P.map X) t`. -/
theorem integral_rpow_neg_eq_integral_cdf [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) {q : ℝ} (hq : 0 < q)
    (hint : Integrable (fun ω ↦ X ω ^ (-q)) P) :
    ∫ ω, X ω ^ (-q) ∂P = q * ∫ t in Ioi (0 : ℝ), t ^ (-q - 1) * cdf (P.map X) t := by
  have hX_nn : 0 ≤ᵐ[P] fun ω ↦ X ω ^ (-q) :=
    hpos.mono fun ω hω ↦ Real.rpow_nonneg hω.le _
  have hcdf_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun t : ℝ ↦ t ^ (-q - 1) * cdf (P.map X) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.out.le _) (cdf_nonneg _ _)
  have hcdf_mble : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-q - 1) * cdf (P.map X) t)
      (volume.restrict (Ioi 0)) :=
    ((measurable_id.pow_const (-q - 1)).mul (monotone_cdf _).measurable).aestronglyMeasurable
  rw [integral_eq_lintegral_of_nonneg_ae hX_nn hint.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hcdf_nn hcdf_mble,
    lintegral_rpow_neg_eq_lintegral_cdf hX hpos hq,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.le]

/-- **Bochner integral inverse-moment representation (left-continuous distribution function)**.
For `X > 0` almost surely and `q > 0` with `X ^ (-q)` integrable,
`∫ ω, X ω ^ (-q) ∂P = q * ∫ t in Ioi 0, t ^ (-q - 1) * leftLim (cdf (P.map X)) t`. -/
theorem integral_rpow_neg_eq_integral_leftLim_cdf [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) {q : ℝ} (hq : 0 < q)
    (hint : Integrable (fun ω ↦ X ω ^ (-q)) P) :
    ∫ ω, X ω ^ (-q) ∂P =
      q * ∫ t in Ioi (0 : ℝ), t ^ (-q - 1) * leftLim (cdf (P.map X)) t := by
  rw [integral_rpow_neg_eq_integral_cdf hX hpos hq hint,
    setIntegral_rpow_neg_sub_one_mul_leftLim_cdf_eq]

/-! ### Upper-tail finiteness on `[1, ∞)` and the near-zero governing criterion -/

/-- For `q > 0`, the reference upper-tail integral `∫_(1, ∞) t ^ (-q - 1) dt` equals `1 / q`. -/
theorem integral_Ioi_one_rpow_neg_sub_one {q : ℝ} (hq : 0 < q) :
    ∫ t : ℝ in Ioi 1, t ^ (-q - 1) = 1 / q := by
  rw [integral_Ioi_rpow_of_lt (by linarith : -q - 1 < -1) zero_lt_one, Real.one_rpow]
  ring

/-- For any measure `μ` on `ℝ`, `c > 0`, and `q > 0`, `t ↦ t ^ (-q - 1) * cdf μ t` is integrable
on `(c, ∞)` because `0 ≤ cdf μ t ≤ 1` and `t ^ (-q - 1)` is integrable on `(c, ∞)`. -/
theorem integrableOn_Ioi_rpow_neg_sub_one_mul_cdf (μ : Measure ℝ) {c q : ℝ}
    (hc : 0 < c) (hq : 0 < q) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-q - 1) * cdf μ t) (Ioi c) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := -q - 1) (by linarith) hc).mono'
    (((measurable_id.pow_const (-q - 1)).mul (monotone_cdf μ).measurable).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := hc.trans ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _) (cdf_nonneg μ t))]
  exact mul_le_of_le_one_right (Real.rpow_nonneg ht_pos.le _) (cdf_le_one μ t)

/-- The part of the inverse-moment integral over `(1, ∞)` is always integrable for `q > 0`. -/
theorem integrableOn_Ioi_one_rpow_neg_sub_one_mul_cdf (μ : Measure ℝ) {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-q - 1) * cdf μ t) (Ioi 1) :=
  integrableOn_Ioi_rpow_neg_sub_one_mul_cdf μ zero_lt_one hq

/-- The part of the inverse-moment integral over `[1, ∞)` is always integrable for `q > 0`. -/
theorem integrableOn_Ici_one_rpow_neg_sub_one_mul_cdf (μ : Measure ℝ) {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-q - 1) * cdf μ t) (Ici 1) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_Ioi_one_rpow_neg_sub_one_mul_cdf μ hq

/-- The part of the inverse-moment integral over `(1, ∞)` is bounded above by `1 / q`. -/
theorem integral_Ioi_one_rpow_neg_sub_one_mul_cdf_le (μ : Measure ℝ) {q : ℝ} (hq : 0 < q) :
    ∫ t : ℝ in Ioi 1, t ^ (-q - 1) * cdf μ t ≤ 1 / q := by
  rw [← integral_Ioi_one_rpow_neg_sub_one hq]
  refine setIntegral_mono_on (integrableOn_Ioi_one_rpow_neg_sub_one_mul_cdf μ hq)
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one) measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := zero_lt_one.trans ht
  exact mul_le_of_le_one_right (Real.rpow_nonneg ht_pos.le _) (cdf_le_one μ t)

/-- The part of the inverse-moment integral over `[1, ∞)` is bounded above by `1 / q`. -/
theorem integral_Ici_one_rpow_neg_sub_one_mul_cdf_le (μ : Measure ℝ) {q : ℝ} (hq : 0 < q) :
    ∫ t : ℝ in Ici 1, t ^ (-q - 1) * cdf μ t ≤ 1 / q := by
  rw [integral_Ici_eq_integral_Ioi]
  exact integral_Ioi_one_rpow_neg_sub_one_mul_cdf_le μ hq

/-- For any measure `μ` on `ℝ`, `r > 0`, and `q > 0`, `t ↦ t ^ (-q - 1) * cdf μ t` is integrable
on `(0, ∞)` if and only if it is integrable on `(0, r)`. -/
theorem integrableOn_Ioi_zero_rpow_neg_sub_one_mul_cdf_iff_Ioo (μ : Measure ℝ) {r q : ℝ}
    (hr : 0 < r) (hq : 0 < q) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-q - 1) * cdf μ t) (Ioi 0) ↔
      IntegrableOn (fun t : ℝ ↦ t ^ (-q - 1) * cdf μ t) (Ioo 0 r) := by
  rw [← Ioc_union_Ioi_eq_Ioi hr.le, integrableOn_union,
    and_iff_left (integrableOn_Ioi_rpow_neg_sub_one_mul_cdf μ hr hq),
    integrableOn_Ioc_iff_integrableOn_Ioo]

/-- **Near-zero governing criterion for inverse moments** (`(0, 1)` form).
For `X > 0` almost surely and `q > 0`, `𝔼[X ^ (-q)] < ∞` if and only if
`∫_(0, 1) t ^ (-q - 1) F_X(t) dt < ∞`. -/
theorem integrable_rpow_neg_iff_integrableOn_Ioo_cdf [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) {q : ℝ} (hq : 0 < q) :
    Integrable (fun ω ↦ X ω ^ (-q)) P ↔
      IntegrableOn (fun t : ℝ ↦ t ^ (-q - 1) * cdf (P.map X) t) (Ioo 0 1) := by
  rw [integrable_rpow_neg_iff_integrableOn_Ioi_cdf hX hpos hq,
    integrableOn_Ioi_zero_rpow_neg_sub_one_mul_cdf_iff_Ioo (P.map X) zero_lt_one hq]

/-- **Near-zero governing criterion for inverse moments** (`(0, 1]` form).
For `X > 0` almost surely and `q > 0`, `𝔼[X ^ (-q)] < ∞` if and only if
`∫_(0, 1] t ^ (-q - 1) F_X(t) dt < ∞`. -/
theorem integrable_rpow_neg_iff_integrableOn_Ioc_cdf [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) {q : ℝ} (hq : 0 < q) :
    Integrable (fun ω ↦ X ω ^ (-q)) P ↔
      IntegrableOn (fun t : ℝ ↦ t ^ (-q - 1) * cdf (P.map X) t) (Ioc 0 1) := by
  rw [integrable_rpow_neg_iff_integrableOn_Ioo_cdf hX hpos hq,
    integrableOn_Ioc_iff_integrableOn_Ioo]

private lemma lintegral_ofReal_lt_top_iff_integrable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (h_nn : 0 ≤ᵐ[μ] f) (h_mble : AEStronglyMeasurable f μ) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ⊤ ↔ Integrable f μ := by
  rw [Integrable, and_iff_right h_mble, hasFiniteIntegral_iff_ofReal h_nn]

/-- **Extended-real near-zero governing criterion for inverse moments**.
For `X > 0` almost surely and `q > 0`,
`∫⁻ ω, ENNReal.ofReal (X ω ^ (-q)) ∂P < ⊤` if and only if
`∫⁻ t in Ioo 0 1, ENNReal.ofReal (t ^ (-q - 1) * cdf (P.map X) t) < ⊤`. -/
theorem lintegral_rpow_neg_lt_top_iff_lintegral_Ioo_cdf_lt_top [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) {q : ℝ} (hq : 0 < q) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ (-q)) ∂P < ⊤ ↔
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (t ^ (-q - 1) * cdf (P.map X) t) < ⊤ := by
  have hX_nn : 0 ≤ᵐ[P] fun ω ↦ X ω ^ (-q) :=
    hpos.mono fun ω hω ↦ Real.rpow_nonneg hω.le _
  have hX_mble : AEStronglyMeasurable (fun ω ↦ X ω ^ (-q)) P :=
    (hX.pow_const (-q)).aestronglyMeasurable
  have hcdf_nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ t ^ (-q - 1) * cdf (P.map X) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (cdf_nonneg _ _)
  have hcdf_mble : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-q - 1) * cdf (P.map X) t)
      (volume.restrict (Ioo 0 1)) :=
    ((measurable_id.pow_const (-q - 1)).mul (monotone_cdf _).measurable).aestronglyMeasurable
  rw [lintegral_ofReal_lt_top_iff_integrable hX_nn hX_mble,
    lintegral_ofReal_lt_top_iff_integrable hcdf_nn hcdf_mble,
    ← IntegrableOn, integrable_rpow_neg_iff_integrableOn_Ioo_cdf hX hpos hq]

/-! ### Power behavior at zero -/

/-- Equivalence between the two standard ways of writing `F(t) ∼ c t ^ α` as `t ↓ 0` for `c > 0`:
`F(t) / (c t ^ α) → 1` and `t ^ (-α) F(t) → c`. -/
theorem tendsto_cdf_div_const_mul_rpow_nhdsGT_zero_iff (μ : Measure ℝ) {c α : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ cdf μ t / (c * t ^ α)) (𝓝[>] 0) (𝓝 1) ↔
      Tendsto (fun t : ℝ ↦ t ^ (-α) * cdf μ t) (𝓝[>] 0) (𝓝 c) := by
  constructor
  · intro h
    have hmul := h.const_mul c
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Real.rpow_neg ht.le]
    field_simp [hc.ne']
  · intro h
    have hdiv := h.div_const c
    rw [div_self hc.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Real.rpow_neg ht.le]
    field_simp [hc.ne']

/-- If `F(t) ∼ c t ^ α` as `t ↓ 0` with `c > 0` and `q > 0`, then
`t ↦ t ^ (-q - 1) F(t)` is integrable on `(0, 1)` if and only if `q < α`. -/
theorem integrableOn_Ioo_rpow_neg_sub_one_mul_cdf_iff_lt (μ : Measure ℝ) {q c α : ℝ}
    (hq : 0 < q) (hc : 0 < c)
    (htend : Tendsto (fun t : ℝ ↦ cdf μ t / (c * t ^ α)) (𝓝[>] 0) (𝓝 1)) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-q - 1) * cdf μ t) (Ioo 0 1) ↔ q < α := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), cdf μ t / (c * t ^ α) ∈ Ioo (1 / 2 : ℝ) 2 :=
    htend (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨r, hr, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  rw [← integrableOn_Ioi_zero_rpow_neg_sub_one_mul_cdf_iff_Ioo μ zero_lt_one hq,
    integrableOn_Ioi_zero_rpow_neg_sub_one_mul_cdf_iff_Ioo μ hr hq]
  have hLower : ∀ t ∈ Ioo (0 : ℝ) r,
      (c / 2) * t ^ (α - q - 1) ≤ t ^ (-q - 1) * cdf μ t := by
    intro t ht
    have hmem : cdf μ t / (c * t ^ α) ∈ Ioo (1 / 2 : ℝ) 2 := hsub ht
    have hct : 0 < c * t ^ α := mul_pos hc (Real.rpow_pos_of_pos ht.1 α)
    have hcdf_ge : (c / 2) * t ^ α ≤ cdf μ t := by
      have h1 := (lt_div_iff₀ hct).mp hmem.1
      linarith
    calc
      (c / 2) * t ^ (α - q - 1)
        = t ^ (-q - 1) * ((c / 2) * t ^ α) := by
          rw [show α - q - 1 = -q - 1 + α by ring, Real.rpow_add ht.1]
          ring
      _ ≤ t ^ (-q - 1) * cdf μ t :=
          mul_le_mul_of_nonneg_left hcdf_ge (Real.rpow_nonneg ht.1.le _)
  have hUpper : ∀ t ∈ Ioo (0 : ℝ) r,
      t ^ (-q - 1) * cdf μ t ≤ (2 * c) * t ^ (α - q - 1) := by
    intro t ht
    have hmem : cdf μ t / (c * t ^ α) ∈ Ioo (1 / 2 : ℝ) 2 := hsub ht
    have hct : 0 < c * t ^ α := mul_pos hc (Real.rpow_pos_of_pos ht.1 α)
    have hcdf_le : cdf μ t ≤ (2 * c) * t ^ α := by
      have h2 := (div_lt_iff₀ hct).mp hmem.2
      linarith
    calc
      t ^ (-q - 1) * cdf μ t
        ≤ t ^ (-q - 1) * ((2 * c) * t ^ α) :=
          mul_le_mul_of_nonneg_left hcdf_le (Real.rpow_nonneg ht.1.le _)
      _ = (2 * c) * t ^ (α - q - 1) := by
          rw [show α - q - 1 = -q - 1 + α by ring, Real.rpow_add ht.1]
          ring
  have hiff : IntegrableOn (fun t : ℝ ↦ t ^ (-q - 1) * cdf μ t) (Ioo 0 r) ↔
      IntegrableOn (fun t : ℝ ↦ t ^ (α - q - 1)) (Ioo 0 r) := by
    constructor
    · intro hint
      have hmono : IntegrableOn (fun t : ℝ ↦ (c / 2) * t ^ (α - q - 1)) (Ioo 0 r) := by
        refine hint.mono'
          ((measurable_id.pow_const (α - q - 1)).const_mul (c / 2)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hnn : 0 ≤ (c / 2) * t ^ (α - q - 1) :=
          mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _)
        rw [Real.norm_of_nonneg hnn]
        exact hLower t ht
      have hc2 : IsUnit (c / 2) := isUnit_iff_ne_zero.mpr (by positivity)
      exact (integrable_const_mul_iff hc2 _).mp hmono
    · intro hint
      refine (hint.const_mul (2 * c)).mono'
        (((measurable_id.pow_const (-q - 1)).mul (monotone_cdf μ).measurable).aestronglyMeasurable)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hnn : 0 ≤ t ^ (-q - 1) * cdf μ t :=
        mul_nonneg (Real.rpow_nonneg ht.1.le _) (cdf_nonneg μ t)
      rw [Real.norm_of_nonneg hnn]
      exact hUpper t ht
  rw [hiff, intervalIntegral.integrableOn_Ioo_rpow_iff hr]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Power behavior at zero and inverse-moment finiteness**.
Let `X > 0` almost surely and `q > 0`. If `F_X(t) ∼ c t ^ α` as `t ↓ 0` with `c > 0`,
then `𝔼[X ^ (-q)] < ∞` (i.e., `X ^ (-q)` is integrable) if and only if `q < α`. -/
theorem integrable_rpow_neg_iff_lt_of_cdf_asymptotic_zero [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) {q c α : ℝ}
    (hq : 0 < q) (hc : 0 < c)
    (htend : Tendsto (fun t : ℝ ↦ cdf (P.map X) t / (c * t ^ α)) (𝓝[>] 0) (𝓝 1)) :
    Integrable (fun ω ↦ X ω ^ (-q)) P ↔ q < α := by
  rw [integrable_rpow_neg_iff_integrableOn_Ioo_cdf hX hpos hq,
    integrableOn_Ioo_rpow_neg_sub_one_mul_cdf_iff_lt (P.map X) hq hc htend]

/-- **Power behavior at zero and inverse-moment finiteness (product-limit form)**.
If `t ^ (-α) * F_X(t) → c` as `t ↓ 0` with `c > 0`, then for `X > 0` almost surely
and `q > 0`, `X ^ (-q)` is integrable if and only if `q < α`. -/
theorem integrable_rpow_neg_iff_lt_of_tendsto_rpow_neg_mul_cdf_zero [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) {q c α : ℝ}
    (hq : 0 < q) (hc : 0 < c)
    (htend : Tendsto (fun t : ℝ ↦ t ^ (-α) * cdf (P.map X) t) (𝓝[>] 0) (𝓝 c)) :
    Integrable (fun ω ↦ X ω ^ (-q)) P ↔ q < α :=
  integrable_rpow_neg_iff_lt_of_cdf_asymptotic_zero hX hpos hq hc
    ((tendsto_cdf_div_const_mul_rpow_nhdsGT_zero_iff (P.map X) hc).mpr htend)

/-- **Power behavior at zero and inverse-moment finiteness (extended-real form)**.
If `F_X(t) ∼ c t ^ α` as `t ↓ 0` with `c > 0`, then for `X > 0` almost surely and `q > 0`,
`∫⁻ ω, ENNReal.ofReal (X ω ^ (-q)) ∂P < ⊤ ↔ q < α`. -/
theorem lintegral_rpow_neg_lt_top_iff_lt_of_cdf_asymptotic_zero [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) {q c α : ℝ}
    (hq : 0 < q) (hc : 0 < c)
    (htend : Tendsto (fun t : ℝ ↦ cdf (P.map X) t / (c * t ^ α)) (𝓝[>] 0) (𝓝 1)) :
    ∫⁻ ω, ENNReal.ofReal (X ω ^ (-q)) ∂P < ⊤ ↔ q < α := by
  rw [lintegral_rpow_neg_lt_top_iff_lintegral_Ioo_cdf_lt_top hX hpos hq]
  have hcdf_nn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ t ^ (-q - 1) * cdf (P.map X) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (cdf_nonneg _ _)
  have hcdf_mble : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-q - 1) * cdf (P.map X) t)
      (volume.restrict (Ioo 0 1)) :=
    ((measurable_id.pow_const (-q - 1)).mul (monotone_cdf _).measurable).aestronglyMeasurable
  rw [lintegral_ofReal_lt_top_iff_integrable hcdf_nn hcdf_mble,
    ← IntegrableOn, integrableOn_Ioo_rpow_neg_sub_one_mul_cdf_iff_lt (P.map X) hq hc htend]

/-! ### Beta distribution inverse moments -/

/-- For `t ∈ [0, 1)`, `u ∈ [0, t]`, and any real exponent `p`, `(1 - u) ^ p` lies between
`min 1 ((1 - t) ^ p)` and `max 1 ((1 - t) ^ p)`. -/
private lemma min_le_one_sub_rpow_and_le_max {t u : ℝ} (ht : t < 1) (hu : u ∈ Icc 0 t) (p : ℝ) :
    min 1 ((1 - t) ^ p) ≤ (1 - u) ^ p ∧ (1 - u) ^ p ≤ max 1 ((1 - t) ^ p) := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht
  have htu : 1 - t ≤ 1 - u := sub_le_sub_left hu.2 1
  have hu1 : 1 - u ≤ 1 := sub_le_self 1 hu.1
  rcases le_total 0 p with hp | hp
  · have hle1 : (1 - t) ^ p ≤ (1 - u) ^ p := Real.rpow_le_rpow h1t.le htu hp
    have hle2 : (1 - u) ^ p ≤ 1 :=
      (Real.rpow_le_rpow (h1t.le.trans htu) hu1 hp).trans_eq (Real.one_rpow p)
    exact ⟨(min_le_right _ _).trans hle1, hle2.trans (le_max_left _ _)⟩
  · have hle1 : 1 ≤ (1 - u) ^ p :=
      (Real.one_rpow p).symm.trans_le (Real.rpow_le_rpow_of_nonpos (h1t.trans_le htu) hu1 hp)
    have hle2 : (1 - u) ^ p ≤ (1 - t) ^ p :=
      Real.rpow_le_rpow_of_nonpos h1t htu hp
    exact ⟨(min_le_left _ _).trans hle1, hle2.trans (le_max_right _ _)⟩

/-- **Near-zero CDF asymptotic for the Beta distribution**.
For `a, b > 0`, as `t ↓ 0`,
`cdf (betaMeasure a b) t ∼ t ^ a / (a * B(a, b))`. -/
theorem tendsto_cdf_betaMeasure_div_rpow_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦
      cdf (betaMeasure a b) t / (t ^ a / (a * ProbabilityTheory.beta a b)))
      (𝓝[>] 0) (𝓝 1) := by
  have h1t : Tendsto (fun t : ℝ ↦ (1 - t) ^ (b - 1)) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun t : ℝ ↦ (1 - t) ^ (b - 1)) 0 := by
      refine ContinuousAt.rpow_const (by fun_prop) (Or.inl ?_)
      norm_num
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hmin : Tendsto (fun t : ℝ ↦ min (1 : ℝ) ((1 - t) ^ (b - 1))) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).min h1t
  have hmax : Tendsto (fun t : ℝ ↦ max (1 : ℝ) ((1 - t) ^ (b - 1))) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).max h1t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hII_u : IntervalIntegrable (fun u : ℝ ↦ u ^ (a - 1)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hII_beta : IntervalIntegrable (fun u : ℝ ↦ u ^ (a - 1) * (1 - u) ^ (b - 1)) volume 0 t :=
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb
        ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩
    have hint_u : ∫ u in (0 : ℝ)..t, u ^ (a - 1) = t ^ a / a := by
      rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]
    have hmono : (t ^ a / a) * min 1 ((1 - t) ^ (b - 1)) ≤
        ∫ u in (0 : ℝ)..t, u ^ (a - 1) * (1 - u) ^ (b - 1) := by
      have h1 := intervalIntegral.integral_mono_on ht.1.le
        (hII_u.mul_const (min 1 ((1 - t) ^ (b - 1)))) hII_beta fun u hu ↦
          mul_le_mul_of_nonneg_left (min_le_one_sub_rpow_and_le_max ht.2 hu (b - 1)).1
            (Real.rpow_nonneg hu.1 _)
      rwa [intervalIntegral.integral_mul_const, hint_u] at h1
    have hpos_ta : 0 < t ^ a / a := div_pos (Real.rpow_pos_of_pos ht.1 a) ha
    have hpos_beta : 0 < ProbabilityTheory.beta a b := beta_pos ha hb
    rw [cdf_betaMeasure_eq ha hb t,
      regularizedIncompleteBeta_def_of_mem_Icc ha hb ⟨ht.1.le, ht.2.le⟩,
      show t ^ a / (a * ProbabilityTheory.beta a b) = (t ^ a / a) / ProbabilityTheory.beta a b
        by ring,
      div_div_div_cancel_right₀ hpos_beta.ne', le_div_iff₀ hpos_ta, mul_comm]
    exact hmono
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hII_u : IntervalIntegrable (fun u : ℝ ↦ u ^ (a - 1)) volume 0 t :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hII_beta : IntervalIntegrable (fun u : ℝ ↦ u ^ (a - 1) * (1 - u) ^ (b - 1)) volume 0 t :=
      TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow ha hb
        ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩
    have hint_u : ∫ u in (0 : ℝ)..t, u ^ (a - 1) = t ^ a / a := by
      rw [integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow ha.ne', sub_zero]
    have hmono : ∫ u in (0 : ℝ)..t, u ^ (a - 1) * (1 - u) ^ (b - 1) ≤
        (t ^ a / a) * max 1 ((1 - t) ^ (b - 1)) := by
      have h1 := intervalIntegral.integral_mono_on ht.1.le hII_beta
        (hII_u.mul_const (max 1 ((1 - t) ^ (b - 1)))) fun u hu ↦
          mul_le_mul_of_nonneg_left (min_le_one_sub_rpow_and_le_max ht.2 hu (b - 1)).2
            (Real.rpow_nonneg hu.1 _)
      rwa [intervalIntegral.integral_mul_const, hint_u] at h1
    have hpos_ta : 0 < t ^ a / a := div_pos (Real.rpow_pos_of_pos ht.1 a) ha
    have hpos_beta : 0 < ProbabilityTheory.beta a b := beta_pos ha hb
    rw [cdf_betaMeasure_eq ha hb t,
      regularizedIncompleteBeta_def_of_mem_Icc ha hb ⟨ht.1.le, ht.2.le⟩,
      show t ^ a / (a * ProbabilityTheory.beta a b) = (t ^ a / a) / ProbabilityTheory.beta a b
        by ring,
      div_div_div_cancel_right₀ hpos_beta.ne', div_le_iff₀ hpos_ta, mul_comm]
    exact hmono

/-- **Inverse-moment finiteness for the Beta distribution via near-zero power behavior**.
Applying `integrable_rpow_neg_iff_lt_of_cdf_asymptotic_zero` to `betaMeasure a b`
with `a, b, q > 0` shows that `x ↦ x ^ (-q)` is integrable under `Beta(a, b)` if and only if
`q < a`. -/
theorem integrable_rpow_neg_betaMeasure_iff_of_near_zero {a b q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hq : 0 < q) :
    Integrable (fun x : ℝ ↦ x ^ (-q)) (betaMeasure a b) ↔ q < a := by
  let _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  have hpos : ∀ᵐ x ∂betaMeasure a b, 0 < x :=
    (ae_mem_Ioo_betaMeasure a b).mono fun _ hx ↦ hx.1
  have hc : 0 < (a * ProbabilityTheory.beta a b)⁻¹ :=
    inv_pos.mpr (mul_pos ha (beta_pos ha hb))
  have htend : Tendsto (fun t : ℝ ↦
      cdf ((betaMeasure a b).map id) t / ((a * ProbabilityTheory.beta a b)⁻¹ * t ^ a))
      (𝓝[>] 0) (𝓝 1) := by
    simpa [Measure.map_id, div_eq_inv_mul] using tendsto_cdf_betaMeasure_div_rpow_zero ha hb
  exact integrable_rpow_neg_iff_lt_of_cdf_asymptotic_zero measurable_id.aemeasurable
    hpos hq hc htend

/-- **Direct Beta integration criterion for inverse moments**.
Direct evaluation against the Beta density shows that `x ↦ x ^ (-q)` is integrable under
`betaMeasure a b` (`a, b > 0`) if and only if `q < a`, agreeing with the near-zero tail
criterion. -/
theorem integrable_rpow_neg_betaMeasure_iff {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : ℝ ↦ x ^ (-q)) (betaMeasure a b) ↔ q < a := by
  have h := integrable_rpow_mul_one_sub_rpow_betaMeasure_iff (α := a) (β := b) (q := -q) (s := 0)
    ha hb
  simp only [Real.rpow_zero, mul_one, add_zero, hb, and_true] at h
  rw [h]
  exact ⟨fun h' ↦ by linarith, fun h' ↦ by linarith⟩

/-- **Closed-form inverse moment of the Beta distribution**.
For `a, b > 0` and `q < a`,
`∫ x, x ^ (-q) ∂betaMeasure a b = B(a - q, b) / B(a, b)`. -/
theorem integral_rpow_neg_betaMeasure {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hqa : q < a) :
    ∫ x, x ^ (-q) ∂betaMeasure a b =
      ProbabilityTheory.beta (a - q) b / ProbabilityTheory.beta a b := by
  have h := integral_rpow_mul_one_sub_rpow_betaMeasure (α := a) (β := b) (q := -q) (s := 0)
    ha hb (by linarith) (by linarith)
  simpa [sub_eq_add_neg] using h

end Papers.arxiv_2606_14019
