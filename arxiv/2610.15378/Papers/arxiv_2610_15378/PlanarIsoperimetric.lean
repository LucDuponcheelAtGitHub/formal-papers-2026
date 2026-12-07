module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert L. Frank and Paata Ivanisvili,
   "The sharp constant in the Chang--Marshall inequality", arXiv:2610.15378 (v2),
   https://arxiv.org/abs/2610.15378v2. Original paper copyright (c) 2026 Rupert L. Frank and
   Paata Ivanisvili, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import PaperLib.Analysis.Complex.HardySpace.Disk
public import TauCeti.Analysis.Green.Examples.CurveArea.SignedArea

import TauCeti.Analysis.Calculus.MetricVariation
import TauCeti.Analysis.Fourier.AreaEnergy

/-!
# Planar Isoperimetric Inequality for Closed $C^1$ Curves and Unit-Circle $L^2$ Cauchy–Schwarz

Parametric arc length `Complex.curveLength` and algebraic signed area `Complex.curveSignedArea` for
planar curves $\eta : [0, T] \to \mathbb{C}$, the planar isoperimetric inequality
$4\pi |\mathcal{A}_\gamma| \le L_\gamma^2$ for closed continuously differentiable curves allowing
stationary points and self-intersections, and the continuous unit-circle $L^2$ Cauchy–Schwarz
inequality together with its pointwise squared proportionality characterization in the equality
case.

## Main declarations

- **Planar curve length and algebraic signed area**:
  - `Complex.curveLength`, `Complex.curveLength_def`: parametric length
    $L_\eta = \int_0^T \|\eta'(t)\|\,\mathrm{d}t$.
  - `Complex.curveSignedArea`, `Complex.curveSignedArea_def`: algebraic signed area
    $\mathcal{A}_\eta = \frac{1}{2}\int_0^T \mathrm{Im}(\overline{\eta(t)}\,\eta'(t))\,\mathrm{d}t$.
  - `Complex.curveLength_zero`, `Complex.curveSignedArea_zero`, `Complex.curveLength_const`,
    `Complex.curveSignedArea_const`, `Complex.curveLength_nonneg`.
  - `Complex.curveLength_eq_of_hasDerivAt`, `Complex.curveSignedArea_eq_of_hasDerivAt`,
    `Complex.curveLength_eq_integral_derivWithin`,
    `Complex.curveSignedArea_eq_integral_derivWithin`.
  - `Complex.curveSignedArea_eq_signedArea`, `Complex.ofReal_curveLength_eq_eVariationOn`.
  - `Complex.curveLength_circleMap_abs`, `Complex.curveLength_circleMap`,
    `Complex.curveSignedArea_circleMap`,
    `Complex.four_pi_mul_abs_curveSignedArea_circleMap_eq_curveLength_sq`.
- **Planar isoperimetric inequality for closed $C^1$ curves**:
  - `Complex.four_pi_mul_abs_curveSignedArea_le_curveLength_sq`:
    $4\pi |\mathcal{A}_\eta| \le L_\eta^2$ for closed $C^1$ curves on $[0, T]$.
  - `Complex.four_pi_mul_curveSignedArea_le_curveLength_sq`: oriented corollary
    $4\pi \mathcal{A}_\eta \le L_\eta^2$.
- **Unit-circle $L^2$ Cauchy–Schwarz and pointwise equality**:
  - `Complex.sq_integral_mul_le_unitCircleMeasure`:
    $\bigl(\int_{\mathbb{T}} u v\,\mathrm{d}\mu\bigr)^2 \le
    \bigl(\int_{\mathbb{T}} u^2\,\mathrm{d}\mu\bigr)
    \bigl(\int_{\mathbb{T}} v^2\,\mathrm{d}\mu\bigr)$ for continuous
    $u, v : \mathbb{C} \to \mathbb{R}$ on the unit circle.
  - `Complex.exists_pos_sq_eq_of_sq_integral_mul_eq_unitCircleMeasure`: when both $L^2(\mu)$ norms
    are positive and Cauchy–Schwarz holds with equality, there exists $C > 0$ such that
    $u(z)^2 = C\,v(z)^2$ for every $z$ on the unit circle.

## Source correspondence

In Rupert L. Frank and Paata Ivanisvili, *The sharp constant in the Chang--Marshall inequality*
(`arXiv:2610.15378v2`, `main__CM_.tex`):

- Section 2 (`\label{sec:geometry}`, lines 126–140): definitions of $L_\gamma$ and
  $\mathcal{A}_\gamma$ in `Complex.curveLength` and `Complex.curveSignedArea`, together with
  metric-variation and signed-area bridges `Complex.ofReal_curveLength_eq_eVariationOn` and
  `Complex.curveSignedArea_eq_signedArea`.
- Section 2, Lemma 3 (`\label{lem:iso}`, Eq. `\label{eq:iso}`, lines 141–159):
  `Complex.four_pi_mul_abs_curveSignedArea_le_curveLength_sq` and
  `Complex.four_pi_mul_curveSignedArea_le_curveLength_sq`.
- Section 3 (`\label{sec:radial}`, Eq. `\label{eq:monotonicitycs}` and Eq. `\label{eq:CS-equality}`,
  lines 264–296): `Complex.sq_integral_mul_le_unitCircleMeasure` and
  `Complex.exists_pos_sq_eq_of_sq_integral_mul_eq_unitCircleMeasure`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Metric Set intervalIntegral
open scoped Real ENNReal Interval

namespace Complex

/-! ### Planar Curve Length and Algebraic Signed Area -/

section CurveLengthAndArea

/-- Parametric length $L_\eta = \int_0^T \|\eta'(t)\|\,\mathrm{d}t$ of a planar curve
$\eta : \mathbb{R} \to \mathbb{C}$ over $[0, T]$. -/
noncomputable def curveLength (η : ℝ → ℂ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ‖deriv η t‖

/-- Algebraic signed area
$\mathcal{A}_\eta = \frac{1}{2}\int_0^T \mathrm{Im}(\overline{\eta(t)}\,\eta'(t))\,\mathrm{d}t$ of
a planar curve $\eta : \mathbb{R} \to \mathbb{C}$ over $[0, T]$. -/
noncomputable def curveSignedArea (η : ℝ → ℂ) (T : ℝ) : ℝ :=
  (1 / 2) * ∫ t in (0 : ℝ)..T, (star (η t) * deriv η t).im

/-- Unfolding formula for `Complex.curveLength`. -/
theorem curveLength_def (η : ℝ → ℂ) (T : ℝ) :
    curveLength η T = ∫ t in (0 : ℝ)..T, ‖deriv η t‖ := by rfl

/-- Unfolding formula for `Complex.curveSignedArea`. -/
theorem curveSignedArea_def (η : ℝ → ℂ) (T : ℝ) :
    curveSignedArea η T = (1 / 2) * ∫ t in (0 : ℝ)..T, (star (η t) * deriv η t).im := by rfl

@[simp, grind =]
theorem curveLength_zero (η : ℝ → ℂ) : curveLength η 0 = 0 := by
  simp [curveLength_def]

@[simp, grind =]
theorem curveSignedArea_zero (η : ℝ → ℂ) : curveSignedArea η 0 = 0 := by
  simp [curveSignedArea_def]

@[simp]
theorem curveLength_const (c : ℂ) (T : ℝ) : curveLength (fun _ ↦ c) T = 0 := by
  simp [curveLength_def]

@[simp]
theorem curveSignedArea_const (c : ℂ) (T : ℝ) : curveSignedArea (fun _ ↦ c) T = 0 := by
  simp [curveSignedArea_def]

/-- Over a nonnegative parameter interval $[0, T]$ with $0 \le T$, the parametric curve length
`Complex.curveLength` is nonnegative. -/
theorem curveLength_nonneg {η : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) : 0 ≤ curveLength η T := by
  rw [curveLength_def]
  exact intervalIntegral.integral_nonneg hT fun _ _ ↦ norm_nonneg _

/-- Evaluation of `Complex.curveLength` from a pointwise derivative $\eta'$ on the unordered
interval between $0$ and $T$. -/
theorem curveLength_eq_of_hasDerivAt {η η' : ℝ → ℂ} {T : ℝ}
    (hη' : ∀ t ∈ uIcc 0 T, HasDerivAt η (η' t) t) :
    curveLength η T = ∫ t in (0 : ℝ)..T, ‖η' t‖ := by
  rw [curveLength_def]
  exact intervalIntegral.integral_congr fun t ht ↦ by rw [(hη' t ht).deriv]

/-- Evaluation of `Complex.curveSignedArea` from a pointwise derivative $\eta'$ on the unordered
interval between $0$ and $T$. -/
theorem curveSignedArea_eq_of_hasDerivAt {η η' : ℝ → ℂ} {T : ℝ}
    (hη' : ∀ t ∈ uIcc 0 T, HasDerivAt η (η' t) t) :
    curveSignedArea η T = (1 / 2) * ∫ t in (0 : ℝ)..T, (star (η t) * η' t).im := by
  rw [curveSignedArea_def]
  congr 1
  exact intervalIntegral.integral_congr fun t ht ↦ by rw [(hη' t ht).deriv]

/-- For $0 \le T$, `Complex.curveLength` agrees with the integral of the norm of the relative
derivative `derivWithin η (Set.Icc 0 T)`. -/
theorem curveLength_eq_integral_derivWithin {η : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) :
    curveLength η T = ∫ t in (0 : ℝ)..T, ‖derivWithin η (Icc 0 T) t‖ := by
  rw [curveLength_def]
  exact intervalIntegral.integral_congr_Ioo_of_le hT fun t ht ↦ by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- For $0 \le T$, `Complex.curveSignedArea` agrees with the algebraic area integral computed using
`derivWithin η (Set.Icc 0 T)`. -/
theorem curveSignedArea_eq_integral_derivWithin {η : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T) :
    curveSignedArea η T =
      (1 / 2) * ∫ t in (0 : ℝ)..T, (star (η t) * derivWithin η (Icc 0 T) t).im := by
  rw [curveSignedArea_def]
  congr 1
  exact intervalIntegral.integral_congr_Ioo_of_le hT fun t ht ↦ by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- Agreement of `Complex.curveSignedArea` with `TauCeti.signedArea` on $[0, T]$. -/
theorem curveSignedArea_eq_signedArea (η : ℝ → ℂ) (T : ℝ) :
    curveSignedArea η T = TauCeti.signedArea η 0 T := by
  rw [curveSignedArea_def, TauCeti.signedArea_def, one_div, inv_mul_eq_div]
  refine congrArg (· / 2) (intervalIntegral.integral_congr fun t _ ↦ ?_)
  simp [sub_eq_add_neg]

/-- For $0 \le T$ and a $C^1$ curve $\eta$ on $[0, T]$, the extended nonnegative real value of
`Complex.curveLength η T` equals the metric total variation `eVariationOn η (Set.Icc 0 T)`. -/
theorem ofReal_curveLength_eq_eVariationOn {η : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hη : ContDiffOn ℝ 1 η (Icc 0 T)) :
    ENNReal.ofReal (curveLength η T) = eVariationOn η (Icc 0 T) := by
  have hη_uIcc : ContDiffOn ℝ 1 η (uIcc 0 T) := by simpa only [uIcc_of_le hT] using hη
  have hAC : AbsolutelyContinuousOnInterval η 0 T := hη_uIcc.absolutelyContinuousOnInterval
  rw [curveLength_def, intervalIntegral.integral_of_le hT,
    ofReal_integral_norm_eq_lintegral_eNorm hAC.integrableOn_deriv_Ioc,
    TauCeti.eVariationOn_eq_lintegral_enorm_derivWithin hη,
    restrict_Ioc_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Icc]
  exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]

/-- Over $[0, 2\pi]$, the circle parametrization `circleMap c R` has length $2\pi |R|$. -/
@[simp, grind =]
theorem curveLength_circleMap_abs (c : ℂ) (R : ℝ) :
    curveLength (circleMap c R) (2 * π) = 2 * π * |R| := by
  rw [curveLength_eq_of_hasDerivAt fun t _ ↦ hasDerivAt_circleMap c R t]
  have hnorm : ∀ t : ℝ, ‖circleMap 0 R t * I‖ = |R| := fun t ↦ by
    rw [norm_mul, norm_I, mul_one, norm_circleMap_zero]
  simp_rw [hnorm]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Over $[0, 2\pi]$, the circle parametrization `circleMap c R` of radius $R \ge 0$ has length
$2\pi R$. -/
theorem curveLength_circleMap {c : ℂ} {R : ℝ} (hR : 0 ≤ R) :
    curveLength (circleMap c R) (2 * π) = 2 * π * R := by
  rw [curveLength_circleMap_abs, abs_of_nonneg hR]

/-- Over $[0, 2\pi]$, the circle parametrization `circleMap c R` encloses algebraic signed area
$\pi R^2$. -/
@[simp, grind =]
theorem curveSignedArea_circleMap (c : ℂ) (R : ℝ) :
    curveSignedArea (circleMap c R) (2 * π) = π * R ^ 2 := by
  rw [curveSignedArea_eq_signedArea]
  simpa only [zero_add] using TauCeti.signedArea_circleMap c R 0

/-- Circles `circleMap c R` traversed once over $[0, 2\pi]$ attain equality in the planar
isoperimetric inequality $4\pi |\mathcal{A}| = L^2$. -/
theorem four_pi_mul_abs_curveSignedArea_circleMap_eq_curveLength_sq (c : ℂ) (R : ℝ) :
    4 * π * |curveSignedArea (circleMap c R) (2 * π)| =
      curveLength (circleMap c R) (2 * π) ^ 2 := by
  rw [curveSignedArea_circleMap, curveLength_circleMap_abs,
    abs_of_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg R)), mul_pow, sq_abs]
  ring

end CurveLengthAndArea

/-! ### Planar Isoperimetric Inequality for Closed $C^1$ Curves -/

section PlanarIsoperimetric

/-- **Planar isoperimetric inequality for closed $C^1$ curves**: for $0 \le T$ and any
continuously differentiable curve $\eta : \mathbb{R} \to \mathbb{C}$ on $[0, T]$ with
$\eta(0) = \eta(T)$, one has $4\pi |\mathcal{A}_\eta| \le L_\eta^2$, allowing stationary points and
self-intersections. -/
theorem four_pi_mul_abs_curveSignedArea_le_curveLength_sq {η : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hη : ContDiffOn ℝ 1 η (Icc 0 T)) (hclosed : η 0 = η T) :
    4 * π * |curveSignedArea η T| ≤ curveLength η T ^ 2 := by
  have hη_uIcc : ContDiffOn ℝ 1 η (uIcc 0 T) := by simpa only [uIcc_of_le hT] using hη
  have hAC : AbsolutelyContinuousOnInterval η 0 T := hη_uIcc.absolutelyContinuousOnInterval
  have harea : TauCeti.rectifiableSignedArea η 0 T = curveSignedArea η T := by
    rw [hAC.rectifiableSignedArea_eq_signedArea hT, curveSignedArea_eq_signedArea]
  have hlen : (eVariationOn η (Icc 0 T)).toReal = curveLength η T := by
    rw [← ofReal_curveLength_eq_eVariationOn hT hη,
      ENNReal.toReal_ofReal (curveLength_nonneg hT)]
  have hiso := TauCeti.four_pi_mul_abs_rectifiableSignedArea_le hη.continuousOn hclosed
  rwa [harea, hlen] at hiso

/-- Oriented form of the planar isoperimetric inequality for closed $C^1$ curves: for $0 \le T$
and $\eta$ continuously differentiable on $[0, T]$ with $\eta(0) = \eta(T)$, one has
$4\pi \mathcal{A}_\eta \le L_\eta^2$. -/
theorem four_pi_mul_curveSignedArea_le_curveLength_sq {η : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hη : ContDiffOn ℝ 1 η (Icc 0 T)) (hclosed : η 0 = η T) :
    4 * π * curveSignedArea η T ≤ curveLength η T ^ 2 :=
  (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
    (four_pi_mul_abs_curveSignedArea_le_curveLength_sq hT hη hclosed)

end PlanarIsoperimetric

/-! ### Unit-Circle $L^2$ Cauchy–Schwarz and Pointwise Equality -/

section UnitCircleCauchySchwarz

private lemma continuous_comp_unitCircleParam {u : ℂ → ℝ} (hu : ContinuousOn u (sphere (0 : ℂ) 1)) :
    Continuous (fun θ : ℝ ↦ u (unitCircleParam θ)) :=
  hu.comp_continuous continuous_unitCircleParam fun θ ↦ by
    simpa only [unitCircleSet_def] using unitCircleParam_mem_unitCircleSet θ

private lemma integrable_unitCircleMeasure_of_continuousOn {w : ℂ → ℝ}
    (hw : ContinuousOn w (sphere (0 : ℂ) 1)) :
    Integrable w unitCircleMeasure :=
  integrable_unitCircleMeasure_iff.mpr
    ((continuous_comp_unitCircleParam hw).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)

private lemma integral_sub_mul_sq_unitCircleMeasure {u v : ℂ → ℝ}
    (hu : ContinuousOn u (sphere (0 : ℂ) 1)) (hv : ContinuousOn v (sphere (0 : ℂ) 1)) (t : ℝ) :
    ∫ z, (u z - t * v z) ^ 2 ∂unitCircleMeasure =
      (∫ z, u z ^ 2 ∂unitCircleMeasure) -
        2 * t * (∫ z, u z * v z ∂unitCircleMeasure) +
        t ^ 2 * (∫ z, v z ^ 2 ∂unitCircleMeasure) := by
  have hu2 : Integrable (fun z ↦ u z ^ 2) unitCircleMeasure :=
    integrable_unitCircleMeasure_of_continuousOn (hu.pow 2)
  have hv2 : Integrable (fun z ↦ v z ^ 2) unitCircleMeasure :=
    integrable_unitCircleMeasure_of_continuousOn (hv.pow 2)
  have huv : Integrable (fun z ↦ u z * v z) unitCircleMeasure :=
    integrable_unitCircleMeasure_of_continuousOn (hu.mul hv)
  have hlin : (fun z ↦ (u z - t * v z) ^ 2) =
      fun z ↦ (u z ^ 2 - (2 * t) * (u z * v z)) + t ^ 2 * v z ^ 2 := by
    ext z; ring
  rw [hlin,
    integral_add (f := fun z ↦ u z ^ 2 - (2 * t) * (u z * v z)) (g := fun z ↦ t ^ 2 * v z ^ 2)
      (hu2.sub (huv.const_mul (2 * t))) (hv2.const_mul (t ^ 2)),
    integral_sub (f := fun z ↦ u z ^ 2) (g := fun z ↦ (2 * t) * (u z * v z))
      hu2 (huv.const_mul (2 * t)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

/-- **Cauchy–Schwarz inequality on the unit circle**: for real-valued functions $u, v$ continuous
on the unit circle $\{z \in \mathbb{C} : \|z\| = 1\}$, one has
$\bigl(\int u v\,\mathrm{d}\mu\bigr)^2 \le
\bigl(\int u^2\,\mathrm{d}\mu\bigr)\bigl(\int v^2\,\mathrm{d}\mu\bigr)$ with respect to the
normalized arc-length probability measure `Complex.unitCircleMeasure`. -/
theorem sq_integral_mul_le_unitCircleMeasure {u v : ℂ → ℝ}
    (hu : ContinuousOn u (sphere (0 : ℂ) 1)) (hv : ContinuousOn v (sphere (0 : ℂ) 1)) :
    (∫ z, u z * v z ∂unitCircleMeasure) ^ 2 ≤
      (∫ z, u z ^ 2 ∂unitCircleMeasure) * (∫ z, v z ^ 2 ∂unitCircleMeasure) := by
  set Iuu : ℝ := ∫ z, u z ^ 2 ∂unitCircleMeasure
  set Iuv : ℝ := ∫ z, u z * v z ∂unitCircleMeasure
  set Ivv : ℝ := ∫ z, v z ^ 2 ∂unitCircleMeasure
  have hquad : ∀ t : ℝ, 0 ≤ Iuu - 2 * t * Iuv + t ^ 2 * Ivv := fun t ↦ by
    rw [← integral_sub_mul_sq_unitCircleMeasure hu hv t]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hvv_nonneg : 0 ≤ Ivv := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hvv_nonneg.eq_or_lt with hvv0 | hvv_pos
  · have huv0 : Iuv = 0 := by
      by_contra huv_ne
      have h := hquad ((Iuu + 1) / (2 * Iuv))
      rw [← hvv0, mul_zero, add_zero] at h
      have hcancel : 2 * ((Iuu + 1) / (2 * Iuv)) * Iuv = Iuu + 1 := by
        field_simp [huv_ne]
      linarith
    rw [huv0, ← hvv0]
    simp
  · have h := hquad (Iuv / Ivv)
    have hne : Ivv ≠ 0 := hvv_pos.ne'
    have hmul : 0 ≤ (Iuu - 2 * (Iuv / Ivv) * Iuv + (Iuv / Ivv) ^ 2 * Ivv) * Ivv :=
      mul_nonneg h hvv_pos.le
    have hident :
        (Iuu - 2 * (Iuv / Ivv) * Iuv + (Iuv / Ivv) ^ 2 * Ivv) * Ivv = Iuu * Ivv - Iuv ^ 2 := by
      field_simp [hne]
      ring
    linarith

/-- **Pointwise equality characterization for unit-circle Cauchy–Schwarz**: if real-valued
functions $u, v$ are continuous on $\{z \in \mathbb{C} : \|z\| = 1\}$, have strictly positive
$L^2$ integrals against `Complex.unitCircleMeasure`, and satisfy
$\bigl(\int u v\,\mathrm{d}\mu\bigr)^2 =
\bigl(\int u^2\,\mathrm{d}\mu\bigr)\bigl(\int v^2\,\mathrm{d}\mu\bigr)$, then there exists a
constant $C > 0$ such that $u(z)^2 = C\,v(z)^2$ for every $z$ on the unit circle. -/
theorem exists_pos_sq_eq_of_sq_integral_mul_eq_unitCircleMeasure {u v : ℂ → ℝ}
    (hu : ContinuousOn u (sphere (0 : ℂ) 1)) (hv : ContinuousOn v (sphere (0 : ℂ) 1))
    (hu_pos : 0 < ∫ z, u z ^ 2 ∂unitCircleMeasure)
    (hv_pos : 0 < ∫ z, v z ^ 2 ∂unitCircleMeasure)
    (heq : (∫ z, u z * v z ∂unitCircleMeasure) ^ 2 =
      (∫ z, u z ^ 2 ∂unitCircleMeasure) * (∫ z, v z ^ 2 ∂unitCircleMeasure)) :
    ∃ C > 0, ∀ z ∈ sphere (0 : ℂ) 1, u z ^ 2 = C * v z ^ 2 := by
  set Iuu : ℝ := ∫ z, u z ^ 2 ∂unitCircleMeasure
  set Iuv : ℝ := ∫ z, u z * v z ∂unitCircleMeasure
  set Ivv : ℝ := ∫ z, v z ^ 2 ∂unitCircleMeasure
  set t₀ : ℝ := Iuv / Ivv
  have hvv_ne : Ivv ≠ 0 := hv_pos.ne'
  have ht₀_sq : t₀ ^ 2 = Iuu / Ivv := by
    dsimp only [t₀]
    rw [div_pow, heq]
    field_simp [hvv_ne]
  refine ⟨t₀ ^ 2, ht₀_sq ▸ div_pos hu_pos hv_pos, fun z hz ↦ ?_⟩
  have hint_zero : ∫ w, (u w - t₀ * v w) ^ 2 ∂unitCircleMeasure = 0 := by
    rw [integral_sub_mul_sq_unitCircleMeasure hu hv t₀]
    dsimp only [Iuu, Iuv, Ivv, t₀]
    calc
      Iuu - 2 * (Iuv / Ivv) * Iuv + (Iuv / Ivv) ^ 2 * Ivv
        = Iuu - Iuv ^ 2 / Ivv := by field_simp [hvv_ne]; ring
      _ = 0 := by rw [heq, mul_div_cancel_right₀ _ hvv_ne, sub_self]
  let g : ℝ → ℝ := fun θ ↦ (u (unitCircleParam θ) - t₀ * v (unitCircleParam θ)) ^ 2
  have hg_cont : Continuous g :=
    ((continuous_comp_unitCircleParam hu).sub
      (continuous_const.mul (continuous_comp_unitCircleParam hv))).pow 2
  have hg_int_zero : ∫ θ in (0 : ℝ)..(2 * π), g θ = 0 := by
    rw [integral_unitCircleMeasure_eq, smul_eq_mul,
      mul_eq_zero_iff_left (inv_ne_zero Real.two_pi_pos.ne')] at hint_zero
    exact hint_zero
  have hg_zero : ∀ θ ∈ Icc 0 (2 * π), g θ = 0 := fun θ hθ ↦ by
    by_contra hne
    have hpos : 0 < g θ := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    have hint_pos : 0 < ∫ t in (0 : ℝ)..(2 * π), g t :=
      intervalIntegral.integral_pos Real.two_pi_pos hg_cont.continuousOn
        (fun _ _ ↦ sq_nonneg _) ⟨θ, hθ, hpos⟩
    linarith
  obtain ⟨θ, hθ, rfl⟩ : z ∈ circleMap 0 1 '' Ioc 0 (2 * π) := by
    rw [image_circleMap_Ioc, abs_one]
    exact hz
  rw [← unitCircleParam_eq_circleMap θ]
  have hsub : u (unitCircleParam θ) - t₀ * v (unitCircleParam θ) = 0 :=
    sq_eq_zero_iff.mp (hg_zero θ (Ioc_subset_Icc_self hθ))
  rw [sub_eq_zero.mp hsub, mul_pow]

end UnitCircleCauchySchwarz

end Complex
