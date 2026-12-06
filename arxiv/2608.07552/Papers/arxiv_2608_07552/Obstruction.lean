module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumic Sarkar, "Exact Contraction Rates via
   the Berkson--Porta Representation: A Sharp Threshold and Its Herglotz-Kernel Obstruction",
   arXiv:2608.07552 (2026-08-01), https://arxiv.org/abs/2608.07552. Original paper copyright (c)
   2026 Soumic Sarkar, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PositiveRealPart
public import Papers.arxiv_2608_07552.Reduction
public import Papers.arxiv_2608_07552.Threshold
public import TauCeti.Analysis.Complex.Herglotz
public import TauCeti.MeasureTheory.Group.Circle

import PaperLib.Analysis.Bochner.CaratheodoryToeplitz
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Obstruction to a General Threshold and Rotational Covariance of the Herglotz Kernel

This module formalizes Section 5 and Appendix A of
Soumic Sarkar, *Exact Contraction Rates via the Berkson--Porta Representation: A Sharp Threshold and
Its Herglotz-Kernel Obstruction* (`arXiv:2608.07552`), together with the exact horodisc locus
characterizing where the pointwise inequality holds for the extremal Carathéodory function. Every
result in this module is proved under standard Lean axioms.

## Main declarations

- `extremalCaratheodory`, `re_extremalCaratheodory`, `isCaratheodoryOnDisc_extremalCaratheodory`,
  `deriv_extremalCaratheodory`, `bpLambda_extremalCaratheodory`,
  `bpLambda_extremalCaratheodory_neg_real`, `localContractionRate_extremal_neg_real`,
  `not_isIntrinsicallyContracting_extremal`: the extremal Carathéodory function
  `p(z) = a (1 + z) / (1 - z)` and its strict violation of `λ_local ≥ 2 a` along `(-1, 0)`.
- `bpLambda_extremalCaratheodory_neg_real_div`, `strictAntiOn_extremalRatio`,
  `tendsto_extremalRatio_zero`, `tendsto_extremalRatio_one`: monotone degradation of the ratio
  `λ_local(-r) / (2 a) = (1 - r)^2 / (1 + r)^2` from `1` to `0`.
- `bpLambda_extremalCaratheodory_sub_eq`, `two_mul_le_bpLambda_extremalCaratheodory_iff`,
  `two_mul_lt_bpLambda_extremalCaratheodory_iff`, `not_extremal_fails_ae`: exact algebraic
  factorization showing `bpLambda (extremalCaratheodory a) z ≥ 2 a` holds on the entire horodisc
  `‖z - 1 / 2‖ ≤ 1 / 2` of positive planar Lebesgue measure (refuting the prose claim that the
  inequality fails everywhere except `0` / almost everywhere on `D`).
- `herglotzAtom`, `herglotzKernelPhi`, `herglotzKernelPhi_eq_explicit`, `herglotzAtom_eq_one_comp`,
  `bpLambda_herglotzAtom_eq_one`, `herglotzKernelPhi_eq_one`, `herglotzKernelPhi_neg_mul`:
  rotational covariance of the Herglotz kernel functional.
- `herglotz_representation_existsUnique`, `hasDerivAt_herglotzTransform`,
  `bpLambda_herglotzTransform_sub_eq_integral`, `bpLambda_sub_eq_integral_herglotzKernelPhi`,
  `herglotzKernelPhi_neg_mul_lt_zero`, `herglotzKernelPhi_neg_mul_circle_lt_zero`: unique Herglotz
  measure representation, integral representation of `Λ[p](z) - 2 a`,
  and negativity of `Φ(-r ξ, ξ)`.
- `herglotzTransform_smul_dirac`, `real_univ_smul_dirac`, `bpLambda_smul_herglotzAtom_neg_mul_lt`,
  `cubicHerglotzMeasure`, `isFiniteMeasure_cubicHerglotzMeasure`,
  `cubicHerglotzMeasure_density_circleMap`, `herglotzTransform_cubicHerglotzMeasure`,
  `cubicHerglotzMeasure_real_univ`, `herglotzTransform_cubicHerglotzMeasure_eq_familyCaratheodory`:
  point-mass concentration versus the smooth density `a (1 - c cos 2φ)` of the cubic family.

## Source correspondence

In `sn-article.tex`:

- `\label{prop:extremalfails}` (Section 5.1): `extremalCaratheodory`, `re_extremalCaratheodory`,
  `isCaratheodoryOnDisc_extremalCaratheodory`, `deriv_extremalCaratheodory`,
  `bpLambda_extremalCaratheodory`, `bpLambda_extremalCaratheodory_neg_real`,
  `localContractionRate_extremal_neg_real`, `not_isIntrinsicallyContracting_extremal`.
- `\label{rem:severityoffail}` (Section 5.1): `bpLambda_extremalCaratheodory_neg_real_div`,
  `strictAntiOn_extremalRatio`, `tendsto_extremalRatio_zero`, `tendsto_extremalRatio_one`.
- `\label{secA1}`, `\label{cor:covarianceapplied}` (Appendix A):
  `herglotzAtom`, `herglotzKernelPhi`, `herglotzKernelPhi_eq_explicit`, `herglotzAtom_eq_one_comp`,
  `bpLambda_herglotzAtom_eq_one`, `herglotzKernelPhi_eq_one`, `herglotzKernelPhi_neg_mul`.
- `\label{lem:herglotz}`, `\label{rem:concentration}` (Section 5.2):
  `herglotz_representation_existsUnique`, `hasDerivAt_herglotzTransform`,
  `bpLambda_herglotzTransform_sub_eq_integral`, `bpLambda_sub_eq_integral_herglotzKernelPhi`,
  `herglotzKernelPhi_neg_mul_lt_zero`, `herglotzKernelPhi_neg_mul_circle_lt_zero`,
  `herglotzTransform_smul_dirac`, `real_univ_smul_dirac`, `bpLambda_smul_herglotzAtom_neg_mul_lt`,
  `cubicHerglotzMeasure`, `isFiniteMeasure_cubicHerglotzMeasure`,
  `cubicHerglotzMeasure_density_circleMap`, `herglotzTransform_cubicHerglotzMeasure`,
  `cubicHerglotzMeasure_real_univ`, `herglotzTransform_cubicHerglotzMeasure_eq_familyCaratheodory`.

## Formalization notes

In `sn-article.tex` (Abstract, Section 1, Section 5, Section 5.3, and Section 7), the prose states
that for `p(z) = a (1 + z) / (1 - z)` the pointwise inequality `λ_local(z) ≥ 2 a` fails "everywhere
on `D` except at the origin" / "almost everywhere on `D`". In fact, for every `z ∈ Metric.ball 0 1`,
`bpLambda (extremalCaratheodory a) z - 2 a = 8 a (z.re - ‖z‖^2) (1 - z.re) / ‖1 - z‖^4`
(`bpLambda_extremalCaratheodory_sub_eq`), so for `a > 0` the inequality holds precisely on the
closed horodisc `{z ∈ Metric.ball 0 1 | ‖z - 1 / 2‖ ≤ 1 / 2}` (strictly on the open horodisc
`Metric.ball (1 / 2) (1 / 2)`, which has positive planar Lebesgue measure; `not_extremal_fails_ae`).
Proposition `\label{prop:extremalfails}` itself only asserts failure along the negative real ray
`z = -r`, `r ∈ (0, 1)`, which holds without modification and suffices for the global obstruction.
-/

public section

namespace Papers.arxiv_2608_07552

open Complex Filter MeasureTheory Metric Set Topology

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma neg_ofReal_mem_ball {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    -(r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  exact hr.2

private lemma one_sub_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ≠ 0 := by
  intro h
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hz_eq : z = 1 := by linear_combination -h
  subst hz_eq
  norm_num at hz1

/-! ### Explicit extremal Carathéodory counterexample -/

section ExtremalCounterexample

/-- The scaled extremal Carathéodory function `p(z) = a * (1 + z) / (1 - z)`. -/
noncomputable def extremalCaratheodory (a : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ) * Complex.cayleyCaratheodoryKernel z

/-- Definitional expansion of `extremalCaratheodory`. -/
theorem extremalCaratheodory_def (a : ℝ) :
    extremalCaratheodory a = fun z : ℂ ↦ (a : ℂ) * Complex.cayleyCaratheodoryKernel z := by
  funext z; rw [extremalCaratheodory]

/-- Pointwise evaluation formula for `extremalCaratheodory`. -/
@[simp, grind =]
theorem extremalCaratheodory_apply (a : ℝ) (z : ℂ) :
    extremalCaratheodory a z = (a : ℂ) * Complex.cayleyCaratheodoryKernel z := by
  rw [extremalCaratheodory]

/-- Rational formula `extremalCaratheodory a z = a * ((1 + z) / (1 - z))`. -/
theorem extremalCaratheodory_eq_div (a : ℝ) (z : ℂ) :
    extremalCaratheodory a z = (a : ℂ) * ((1 + z) / (1 - z)) := by
  rw [extremalCaratheodory_apply, Complex.cayleyCaratheodoryKernel_apply]

/-- Value of `extremalCaratheodory` at the origin: `p(0) = a`. -/
theorem extremalCaratheodory_zero (a : ℝ) : extremalCaratheodory a 0 = (a : ℂ) := by
  simp [extremalCaratheodory_apply]

/-- Classical Poisson-kernel real part identity for `extremalCaratheodory`: for `z ≠ 1`,
`Re(a (1 + z) / (1 - z)) = a (1 - ‖z‖^2) / ‖1 - z‖^2`. -/
theorem re_extremalCaratheodory (a : ℝ) {z : ℂ} (hz : z ≠ 1) :
    (extremalCaratheodory a z).re = a * (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by
  have hden : ‖1 - z‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz.symm))
  rw [extremalCaratheodory_eq_div, Complex.re_ofReal_mul, Complex.div_re,
    Complex.normSq_eq_norm_sq]
  simp only [add_re, sub_re, one_re, add_im, sub_im, one_im, zero_add, zero_sub]
  rw [norm_sq_eq_re_sq_add_im_sq z]
  field_simp [hden]
  ring

/-- For `a ≥ 0`, `extremalCaratheodory a` lies in `Complex.IsCaratheodoryOnDisc` and satisfies
`extremalCaratheodory a 0 = a`. -/
theorem isCaratheodoryOnDisc_extremalCaratheodory {a : ℝ} (ha : 0 ≤ a) :
    IsCaratheodoryOnDisc (extremalCaratheodory a) ∧ extremalCaratheodory a 0 = (a : ℂ) := by
  refine ⟨?_, extremalCaratheodory_zero a⟩
  have hscaled := Complex.isCaratheodoryOnDisc_cayleyCaratheodoryKernel.real_smul ha
  have heq : a • Complex.cayleyCaratheodoryKernel = extremalCaratheodory a := by
    funext z; simp [extremalCaratheodory_apply, Complex.real_smul]
  rwa [heq] at hscaled

/-- Derivative of `extremalCaratheodory a` at any `z ≠ 1`. -/
theorem hasDerivAt_extremalCaratheodory (a : ℝ) {z : ℂ} (hz : z ≠ 1) :
    HasDerivAt (extremalCaratheodory a) (2 * (a : ℂ) / (1 - z) ^ 2) z := by
  have hne : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have hq : HasDerivAt (fun w : ℂ ↦ (1 + w) / (1 - w)) (2 / (1 - z) ^ 2) z :=
    (((hasDerivAt_id' z).const_add (1 : ℂ)).div
      ((hasDerivAt_id' z).const_sub (1 : ℂ)) hne).congr_deriv (by ring)
  have hmul : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * ((1 + w) / (1 - w)))
      (2 * (a : ℂ) / (1 - z) ^ 2) z :=
    (hq.const_mul (a : ℂ)).congr_deriv (by ring)
  have heq : (fun w : ℂ ↦ (a : ℂ) * ((1 + w) / (1 - w))) = extremalCaratheodory a :=
    funext fun w ↦ (extremalCaratheodory_eq_div a w).symm
  rwa [heq] at hmul

/-- Derivative formula `deriv (extremalCaratheodory a) z = 2 a / (1 - z)^2` for `z ≠ 1`. -/
theorem deriv_extremalCaratheodory (a : ℝ) {z : ℂ} (hz : z ≠ 1) :
    deriv (extremalCaratheodory a) z = 2 * (a : ℂ) / (1 - z) ^ 2 :=
  (hasDerivAt_extremalCaratheodory a hz).deriv

/-- Explicit Berkson--Porta contraction functional for `extremalCaratheodory a` on the open unit
disc. -/
theorem bpLambda_extremalCaratheodory (a : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bpLambda (extremalCaratheodory a) z =
      2 * a * (1 + ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 + 4 * a * (z / (1 - z) ^ 2).re := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hzne : z ≠ 1 := (sub_ne_zero.mp (one_sub_ne_zero_of_mem_ball hz)).symm
  have hden : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z]
  rw [bpLambda_apply, re_extremalCaratheodory a hzne, deriv_extremalCaratheodory a hzne]
  have hterm1 : 2 * (a * (1 - ‖z‖ ^ 2) / ‖1 - z‖ ^ 2) * (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) =
      2 * a * (1 + ‖z‖ ^ 2) / ‖1 - z‖ ^ 2 := by field_simp [hden]
  have hterm2 : 2 * (z * (2 * (a : ℂ) / (1 - z) ^ 2)).re = 4 * a * (z / (1 - z) ^ 2).re := by
    rw [show z * (2 * (a : ℂ) / (1 - z) ^ 2) = ((2 * a : ℝ) : ℂ) * (z / (1 - z) ^ 2) by
      push_cast; ring, Complex.re_ofReal_mul]
    ring
  rw [hterm1, hterm2]

/-- **Obstruction along the negative real radius**: for `a > 0` and
every `r ∈ (0, 1)`, `Λ[p](-r) = 2 a (1 - r)^2 / (1 + r)^2 < 2 a`. -/
theorem bpLambda_extremalCaratheodory_neg_real {a r : ℝ} (ha : 0 < a)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    bpLambda (extremalCaratheodory a) (-(r : ℂ)) = 2 * a * (1 - r) ^ 2 / (1 + r) ^ 2 ∧
      bpLambda (extremalCaratheodory a) (-(r : ℂ)) < 2 * a := by
  have h1r : 0 < 1 + r := by linarith [hr.1]
  have hval : bpLambda (extremalCaratheodory a) (-(r : ℂ)) =
      2 * a * (1 - r) ^ 2 / (1 + r) ^ 2 := by
    rw [bpLambda_extremalCaratheodory a (neg_ofReal_mem_ball hr)]
    have hnorm_neg : ‖-(r : ℂ)‖ = r := by
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    have h1sub : (1 : ℂ) - -(r : ℂ) = ((1 + r : ℝ) : ℂ) := by push_cast; ring
    have hnorm_sub : ‖(1 : ℂ) - -(r : ℂ)‖ = 1 + r := by
      rw [h1sub, Complex.norm_real, Real.norm_of_nonneg h1r.le]
    have hre_div : (-(r : ℂ) / ((1 : ℂ) - -(r : ℂ)) ^ 2).re = -r / (1 + r) ^ 2 := by
      rw [h1sub, show -(r : ℂ) / ((1 + r : ℝ) : ℂ) ^ 2 = (((-r / (1 + r) ^ 2 : ℝ) : ℂ)) by
        push_cast; ring, Complex.ofReal_re]
    rw [hnorm_neg, hnorm_sub, hre_div]
    field_simp [pow_ne_zero 2 h1r.ne']
    ring
  refine ⟨hval, ?_⟩
  rw [hval, div_lt_iff₀ (pow_pos h1r 2)]
  have hsq : (1 - r) ^ 2 < (1 + r) ^ 2 := by nlinarith [hr.1]
  nlinarith

/-- Same strict failure along the negative real radius expressed directly via
`localContractionRate`. -/
theorem localContractionRate_extremal_neg_real {a r : ℝ} (ha : 0 < a)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    localContractionRate (fun z ↦ -z * extremalCaratheodory a z) (-(r : ℂ)) =
        2 * a * (1 - r) ^ 2 / (1 + r) ^ 2 ∧
      localContractionRate (fun z ↦ -z * extremalCaratheodory a z) (-(r : ℂ)) < 2 * a := by
  have hdiff : DifferentiableOn ℂ (extremalCaratheodory a) (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isCaratheodoryOnDisc_extremalCaratheodory ha.le).1).1
  rw [localContractionRate_eq_bpLambda hdiff (fun _ _ ↦ rfl) (neg_ofReal_mem_ball hr)]
  exact bpLambda_extremalCaratheodory_neg_real ha hr

/-- Any holomorphic semigroup generated by the extremal vector field `f(z) = -z p(z)` with
`p = extremalCaratheodory a` (`a > 0`) fails to be intrinsically contracting on the unit disc at
its linearized rate `a`. -/
theorem not_isIntrinsicallyContracting_extremal {a : ℝ} {φ : ℝ → ℂ → ℂ} (ha : 0 < a)
    (hφ : IsInfinitesimalGeneratorOf (-(fun z ↦ -z * extremalCaratheodory a z)) φ) :
    ¬ IsIntrinsicallyContracting φ a := by
  have hr : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  rw [isIntrinsicallyContracting_iff]
  exact not_isIntrinsicallyContractingOn_of_localContractionRate_lt Set.Subset.rfl hφ
    (neg_ofReal_mem_ball hr) (localContractionRate_extremal_neg_real ha hr).2

/-- Non-vacuity witness for `not_isIntrinsicallyContracting_extremal`: the extremal Berkson--Porta
generator generates a holomorphic semigroup fixing `0` that is not intrinsically contracting at
rate `a`. -/
theorem exists_semigroup_extremal_not_isIntrinsicallyContracting {a : ℝ} (ha : 0 < a) :
    ∃ φ : ℝ → ℂ → ℂ,
      IsInfinitesimalGeneratorOf (-(fun z ↦ -z * extremalCaratheodory a z)) φ ∧
        (∀ t ≥ 0, φ t 0 = 0) ∧ ¬ IsIntrinsicallyContracting φ a := by
  obtain ⟨φ, hφ, hfix⟩ :=
    exists_semigroup_of_berksonPorta (isCaratheodoryOnDisc_extremalCaratheodory ha.le).1
      (fun _ _ ↦ rfl)
  exact ⟨φ, hφ, hfix, not_isIntrinsicallyContracting_extremal ha hφ⟩

end ExtremalCounterexample

/-! ### Severity of failure across the radius -/

section SeverityOfFailure

/-- Normalized local rate ratio along the negative real radius:
`Λ[p](-r) / (2 a) = (1 - r)^2 / (1 + r)^2`. -/
theorem bpLambda_extremalCaratheodory_neg_real_div {a r : ℝ} (ha : 0 < a)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    bpLambda (extremalCaratheodory a) (-(r : ℂ)) / (2 * a) = (1 - r) ^ 2 / (1 + r) ^ 2 := by
  rw [(bpLambda_extremalCaratheodory_neg_real ha hr).1]
  have h2a : 2 * a ≠ 0 := by positivity
  field_simp [h2a]

/-- The extremal rate ratio `r ↦ (1 - r)^2 / (1 + r)^2` is strictly decreasing on `[0, 1)`. -/
theorem strictAntiOn_extremalRatio :
    StrictAntiOn (fun r : ℝ ↦ (1 - r) ^ 2 / (1 + r) ^ 2) (Set.Ico 0 1) := by
  intro x hx y hy hxy
  rw [div_lt_div_iff₀ (by nlinarith [hy.1]) (by nlinarith [hx.1])]
  have hdiff : (1 - x) ^ 2 * (1 + y) ^ 2 - (1 - y) ^ 2 * (1 + x) ^ 2 =
      4 * (y - x) * (1 - x * y) := by ring
  have hxy_lt : x * y < 1 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hpos : 0 < 4 * (y - x) * (1 - x * y) := by nlinarith
  linarith

/-- As `r → 0⁺`, the extremal rate ratio converges to `1`. -/
theorem tendsto_extremalRatio_zero :
    Tendsto (fun r : ℝ ↦ (1 - r) ^ 2 / (1 + r) ^ 2) (𝓝[>] 0) (𝓝 1) := by
  have hcont : ContinuousAt (fun r : ℝ ↦ (1 - r) ^ 2 / (1 + r) ^ 2) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- As `r → 1⁻`, the extremal rate ratio vanishes. -/
theorem tendsto_extremalRatio_one :
    Tendsto (fun r : ℝ ↦ (1 - r) ^ 2 / (1 + r) ^ 2) (𝓝[<] 1) (𝓝 0) := by
  have hcont : ContinuousAt (fun r : ℝ ↦ (1 - r) ^ 2 / (1 + r) ^ 2) 1 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

end SeverityOfFailure

/-! ### Exact horodisc locus and disproof of almost-everywhere failure -/

section HorodiscLocus

/-- Exact algebraic factorization of `Λ[p](z) - 2 a` for `p = extremalCaratheodory a` on the entire
open unit disc: `Λ[p](z) - 2 a = 8 a (z.re - ‖z‖^2) (1 - z.re) / ‖1 - z‖^4`. -/
theorem bpLambda_extremalCaratheodory_sub_eq (a : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bpLambda (extremalCaratheodory a) z - 2 * a =
      8 * a * ((z.re - ‖z‖ ^ 2) * (1 - z.re)) / ‖1 - z‖ ^ 4 := by
  have hnorm_ne : ‖1 - z‖ ≠ 0 := norm_ne_zero_iff.mpr (one_sub_ne_zero_of_mem_ball hz)
  rw [bpLambda_extremalCaratheodory a hz]
  have hn1z : ‖1 - z‖ ^ 2 = (1 - z.re) ^ 2 + z.im ^ 2 := by
    rw [norm_sq_eq_re_sq_add_im_sq]; simp only [sub_re, one_re, sub_im, one_im, zero_sub]; ring
  have hre_div : (z / (1 - z) ^ 2).re =
      (z.re * ((1 - z.re) ^ 2 - z.im ^ 2) - 2 * z.im ^ 2 * (1 - z.re)) / ‖1 - z‖ ^ 4 := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq, norm_pow,
      show (‖1 - z‖ ^ 2) ^ 2 = ‖1 - z‖ ^ 4 by ring]
    have hsq_re : ((1 - z) ^ 2).re = (1 - z.re) ^ 2 - z.im ^ 2 := by
      rw [sq, Complex.mul_re]; simp only [sub_re, one_re, sub_im, one_im, zero_sub]; ring
    have hsq_im : ((1 - z) ^ 2).im = -2 * (1 - z.re) * z.im := by
      rw [sq, Complex.mul_im]; simp only [sub_re, one_re, sub_im, one_im, zero_sub]; ring
    rw [hsq_re, hsq_im]
    ring
  rw [hre_div]
  have hpow4 : ‖1 - z‖ ^ 4 = (‖1 - z‖ ^ 2) ^ 2 := by ring
  field_simp [pow_ne_zero 2 hnorm_ne, pow_ne_zero 4 hnorm_ne]
  rw [hpow4, hn1z, norm_sq_eq_re_sq_add_im_sq z]
  ring

private lemma norm_sub_half_sq (z : ℂ) :
    ‖z - (1 / 2 : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - z.re + 1 / 4 := by
  have h1 : ‖z - (1 / 2 : ℂ)‖ ^ 2 = (z.re - 1 / 2) ^ 2 + z.im ^ 2 := by
    rw [norm_sq_eq_re_sq_add_im_sq]; simp
  linarith [norm_sq_eq_re_sq_add_im_sq z]

/-- **Exact horodisc locus (non-strict)**: for `a > 0` and `z ∈ Metric.ball (0 : ℂ) 1`,
`2 a ≤ bpLambda (extremalCaratheodory a) z` holds if and only if `‖z - 1 / 2‖ ≤ 1 / 2`. -/
theorem two_mul_le_bpLambda_extremalCaratheodory_iff {a : ℝ} (ha : 0 < a)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    2 * a ≤ bpLambda (extremalCaratheodory a) z ↔ ‖z - (1 / 2 : ℂ)‖ ≤ 1 / 2 := by
  have h1_re : 0 < 1 - z.re := by
    linarith [(Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)]
  have h1z_pos : 0 < ‖1 - z‖ ^ 4 := pow_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_mem_ball hz)) 4
  rw [← sub_nonneg, bpLambda_extremalCaratheodory_sub_eq a hz, div_nonneg_iff]
  have hnum_iff : 0 ≤ 8 * a * ((z.re - ‖z‖ ^ 2) * (1 - z.re)) ↔ ‖z‖ ^ 2 ≤ z.re :=
    ⟨fun h ↦ by
      have hfac := nonneg_of_mul_nonneg_right h (by positivity)
      linarith [nonneg_of_mul_nonneg_left hfac h1_re],
      fun h ↦ mul_nonneg (by positivity) (mul_nonneg (by linarith) h1_re.le)⟩
  have hball_iff : ‖z - (1 / 2 : ℂ)‖ ≤ 1 / 2 ↔ ‖z‖ ^ 2 ≤ z.re := by
    have hsq : ‖z - (1 / 2 : ℂ)‖ ≤ 1 / 2 ↔ ‖z - (1 / 2 : ℂ)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
        fun h ↦ nonneg_le_nonneg_of_sq_le_sq (by norm_num) (by simpa [sq] using h)⟩
    rw [hsq, norm_sub_half_sq]
    constructor <;> intro h <;> linarith
  exact ⟨fun h ↦ h.elim (fun h1 ↦ hball_iff.mpr (hnum_iff.mp h1.1))
      (fun h2 ↦ absurd h2.2 (not_le.mpr h1z_pos)),
    fun h ↦ Or.inl ⟨hnum_iff.mpr (hball_iff.mp h), h1z_pos.le⟩⟩

/-- **Exact horodisc locus (strict)**: for `a > 0` and `z ∈ Metric.ball (0 : ℂ) 1`,
`2 a < bpLambda (extremalCaratheodory a) z` holds if and only if
`z ∈ Metric.ball (1 / 2 : ℂ) (1 / 2)`. -/
theorem two_mul_lt_bpLambda_extremalCaratheodory_iff {a : ℝ} (ha : 0 < a)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    2 * a < bpLambda (extremalCaratheodory a) z ↔ z ∈ Metric.ball (1 / 2 : ℂ) (1 / 2) := by
  have h1_re : 0 < 1 - z.re := by
    linarith [(Complex.re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)]
  have h1z_pos : 0 < ‖1 - z‖ ^ 4 := pow_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_mem_ball hz)) 4
  rw [← sub_pos, bpLambda_extremalCaratheodory_sub_eq a hz, div_pos_iff_of_pos_right h1z_pos,
    Metric.mem_ball, dist_eq_norm]
  have hnum_iff : 0 < 8 * a * ((z.re - ‖z‖ ^ 2) * (1 - z.re)) ↔ ‖z‖ ^ 2 < z.re :=
    ⟨fun h ↦ by
      have hfac := pos_of_mul_pos_right h (by positivity)
      linarith [pos_of_mul_pos_left hfac h1_re.le],
      fun h ↦ mul_pos (by positivity) (mul_pos (by linarith) h1_re)⟩
  have hball_iff : ‖z - (1 / 2 : ℂ)‖ < 1 / 2 ↔ ‖z‖ ^ 2 < z.re := by
    have hsq : ‖z - (1 / 2 : ℂ)‖ < 1 / 2 ↔ ‖z - (1 / 2 : ℂ)‖ ^ 2 < (1 / 2 : ℝ) ^ 2 :=
      ⟨fun h ↦ pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero,
        fun h ↦ by nlinarith [norm_nonneg (z - (1 / 2 : ℂ))]⟩
    rw [hsq, norm_sub_half_sq]
    constructor <;> intro h <;> linarith
  exact hnum_iff.trans hball_iff.symm

/-- **Disproof of almost-everywhere failure**: for `a > 0`, the open horodisc
`Metric.ball (1 / 2) (1 / 2)` lies entirely inside the locus where
`2 a < bpLambda (extremalCaratheodory a) z`, so the set where `2 a ≤ bpLambda ...` has strictly
positive planar Lebesgue measure. -/
theorem not_extremal_fails_ae {a : ℝ} (ha : 0 < a) :
    (Metric.ball (1 / 2 : ℂ) (1 / 2) ⊆
        {z ∈ Metric.ball (0 : ℂ) 1 | 2 * a < bpLambda (extremalCaratheodory a) z}) ∧
      0 < volume {z ∈ Metric.ball (0 : ℂ) 1 | 2 * a ≤ bpLambda (extremalCaratheodory a) z} := by
  have hsub_lt : Metric.ball (1 / 2 : ℂ) (1 / 2) ⊆
      {z ∈ Metric.ball (0 : ℂ) 1 | 2 * a < bpLambda (extremalCaratheodory a) z} := by
    intro z hz
    have hnorm : ‖z - (1 / 2 : ℂ)‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hzB : z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      have htri := norm_add_le (z - (1 / 2 : ℂ)) (1 / 2 : ℂ)
      have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [sub_add_cancel, hhalf] at htri
      linarith
    exact ⟨hzB, (two_mul_lt_bpLambda_extremalCaratheodory_iff ha hzB).mpr hz⟩
  refine ⟨hsub_lt, ?_⟩
  exact (Metric.measure_ball_pos volume (1 / 2 : ℂ) (by norm_num)).trans_le
    (measure_mono fun z hz ↦ ⟨(hsub_lt hz).1, (hsub_lt hz).2.le⟩)

end HorodiscLocus

/-! ### Rotational covariance of the Herglotz kernel -/

section RotationalCovariance

/-- The unit point-mass Carathéodory atom `p_ξ(z) = (ξ + z) / (ξ - z)`. -/
noncomputable def herglotzAtom (ξ z : ℂ) : ℂ :=
  (ξ + z) / (ξ - z)

/-- Definitional expansion of `herglotzAtom`. -/
theorem herglotzAtom_def (ξ : ℂ) : herglotzAtom ξ = fun z : ℂ ↦ (ξ + z) / (ξ - z) := by
  funext z; rw [herglotzAtom]

/-- Pointwise evaluation formula for `herglotzAtom`. -/
@[simp, grind =]
theorem herglotzAtom_apply (ξ z : ℂ) : herglotzAtom ξ z = (ξ + z) / (ξ - z) := by
  rw [herglotzAtom]

/-- At `ξ = 1`, `herglotzAtom 1` coincides with `Complex.cayleyCaratheodoryKernel`. -/
theorem herglotzAtom_one (z : ℂ) : herglotzAtom 1 z = Complex.cayleyCaratheodoryKernel z := by
  rw [herglotzAtom_apply, Complex.cayleyCaratheodoryKernel_apply]

/-- Complex derivative of `herglotzAtom ξ` away from the pole `z = ξ`. -/
theorem hasDerivAt_herglotzAtom {ξ z : ℂ} (hz : z ≠ ξ) :
    HasDerivAt (herglotzAtom ξ) (2 * ξ / (ξ - z) ^ 2) z := by
  have hne : ξ - z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [herglotzAtom_def]
  exact (((hasDerivAt_id' z).const_add ξ).div
    ((hasDerivAt_id' z).const_sub ξ) hne).congr_deriv (by ring)

/-- The Herglotz kernel contraction integrand `Φ(z, ξ) = Λ[p_ξ](z) - 2`. -/
noncomputable def herglotzKernelPhi (z ξ : ℂ) : ℝ :=
  bpLambda (herglotzAtom ξ) z - 2

/-- Definitional expansion of `herglotzKernelPhi`. -/
theorem herglotzKernelPhi_def (z ξ : ℂ) :
    herglotzKernelPhi z ξ = bpLambda (herglotzAtom ξ) z - 2 := by
  rw [herglotzKernelPhi]

/-- Pointwise evaluation formula for `herglotzKernelPhi`. -/
@[simp, grind =]
theorem herglotzKernelPhi_apply (z ξ : ℂ) :
    herglotzKernelPhi z ξ = bpLambda (herglotzAtom ξ) z - 2 := by
  rw [herglotzKernelPhi]

private lemma herglotzKernelPhi_eq_of_ne {ξ z : ℂ} (hz : z ≠ ξ) :
    herglotzKernelPhi z ξ =
      2 * ((ξ + z) / (ξ - z)).re * (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) +
        2 * (z * (2 * ξ / (ξ - z) ^ 2)).re - 2 := by
  rw [herglotzKernelPhi_apply, bpLambda_apply, herglotzAtom_apply,
    (hasDerivAt_herglotzAtom hz).deriv]

/-- Explicit derivative-free formula for `herglotzKernelPhi z ξ` for unimodular `ξ` and
`z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem herglotzKernelPhi_eq_explicit {ξ z : ℂ} (hξ : ‖ξ‖ = 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    herglotzKernelPhi z ξ =
      2 * (1 + ‖z‖ ^ 2) / ‖ξ - z‖ ^ 2 + 4 * (z * ξ / (ξ - z) ^ 2).re - 2 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hzne : z ≠ ξ := by intro h; subst h; linarith
  have hden : 1 - ‖z‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg z]
  have hre : ((ξ + z) / (ξ - z)).re = (1 - ‖z‖ ^ 2) / ‖ξ - z‖ ^ 2 := by
    have hns_ξ : ξ.re ^ 2 + ξ.im ^ 2 = 1 := by
      linarith [norm_sq_eq_re_sq_add_im_sq ξ, show ‖ξ‖ ^ 2 = 1 by rw [hξ, one_pow]]
    rw [Complex.div_re, Complex.normSq_eq_norm_sq, ← add_div]
    simp only [add_re, sub_re, add_im, sub_im]
    congr 1
    linear_combination hns_ξ + norm_sq_eq_re_sq_add_im_sq z
  rw [herglotzKernelPhi_eq_of_ne hzne, hre]
  have hterm1 : 2 * ((1 - ‖z‖ ^ 2) / ‖ξ - z‖ ^ 2) * (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) =
      2 * (1 + ‖z‖ ^ 2) / ‖ξ - z‖ ^ 2 := by field_simp [hden]
  have hterm2 : 2 * (z * (2 * ξ / (ξ - z) ^ 2)).re = 4 * (z * ξ / (ξ - z) ^ 2).re := by
    rw [show z * (2 * ξ / (ξ - z) ^ 2) = ((2 : ℝ) : ℂ) * (z * ξ / (ξ - z) ^ 2) by
      push_cast; ring, Complex.re_ofReal_mul]
    ring
  rw [hterm1, hterm2]

/-- **Rotational covariance of the Herglotz atom**: for unimodular `ξ`
and every `z : ℂ`, `p_ξ(z) = p_1(conj ξ * z)`. -/
theorem herglotzAtom_eq_one_comp {ξ : ℂ} (hξ : ‖ξ‖ = 1) (z : ℂ) :
    herglotzAtom ξ z = herglotzAtom 1 (starRingEnd ℂ ξ * z) := by
  have hξ_ne : ξ ≠ 0 := by intro h; subst h; norm_num at hξ
  have hmul_conj : ξ * starRingEnd ℂ ξ = 1 := by rw [Complex.mul_conj', hξ]; norm_num
  have hnum : ξ * (1 + starRingEnd ℂ ξ * z) = ξ + z := by
    calc ξ * (1 + starRingEnd ℂ ξ * z) = ξ + (ξ * starRingEnd ℂ ξ) * z := by ring
      _ = ξ + z := by rw [hmul_conj, one_mul]
  have hden : ξ * (1 - starRingEnd ℂ ξ * z) = ξ - z := by
    calc ξ * (1 - starRingEnd ℂ ξ * z) = ξ - (ξ * starRingEnd ℂ ξ) * z := by ring
      _ = ξ - z := by rw [hmul_conj, one_mul]
  rw [herglotzAtom_apply, herglotzAtom_apply, eq_comm, ← mul_div_mul_left _ _ hξ_ne, hnum, hden]

/-- **Rotational covariance of the Berkson--Porta functional**: for
unimodular `ξ` and `z ∈ Metric.ball (0 : ℂ) 1`, `Λ[p_ξ](z) = Λ[p_1](conj ξ * z)`. -/
theorem bpLambda_herglotzAtom_eq_one {ξ z : ℂ} (hξ : ‖ξ‖ = 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bpLambda (herglotzAtom ξ) z = bpLambda (herglotzAtom 1) (starRingEnd ℂ ξ * z) := by
  let w : ℂ := starRingEnd ℂ ξ * z
  have hnorm_w : ‖w‖ = ‖z‖ := by simp [w, hξ]
  have hw_ne : w ≠ 1 := by
    intro h
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [← hnorm_w, h, norm_one] at hz1
    exact lt_irrefl 1 hz1
  have hcomp_eq : herglotzAtom ξ = fun u : ℂ ↦ herglotzAtom 1 (starRingEnd ℂ ξ * u) :=
    funext fun u ↦ herglotzAtom_eq_one_comp hξ u
  have hd1 : HasDerivAt (herglotzAtom 1) (deriv (herglotzAtom 1) w) w :=
    (hasDerivAt_herglotzAtom hw_ne).differentiableAt.hasDerivAt
  have hd_rot : HasDerivAt (fun u : ℂ ↦ starRingEnd ℂ ξ * u) (starRingEnd ℂ ξ) z := by
    simpa using (hasDerivAt_id z).const_mul (starRingEnd ℂ ξ)
  have hd_comp : HasDerivAt (herglotzAtom ξ) (deriv (herglotzAtom 1) w * starRingEnd ℂ ξ) z := by
    rw [hcomp_eq]; exact hd1.comp z hd_rot
  rw [bpLambda_apply, bpLambda_apply, herglotzAtom_eq_one_comp hξ z, hd_comp.deriv]
  change 2 * (herglotzAtom 1 w).re * (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) +
      2 * (z * (deriv (herglotzAtom 1) w * starRingEnd ℂ ξ)).re =
    2 * (herglotzAtom 1 w).re * (1 + ‖w‖ ^ 2) / (1 - ‖w‖ ^ 2) +
      2 * (w * deriv (herglotzAtom 1) w).re
  rw [hnorm_w, show z * (deriv (herglotzAtom 1) w * starRingEnd ℂ ξ) =
      w * deriv (herglotzAtom 1) w by dsimp [w]; ring]

/-- Rotational covariance of `herglotzKernelPhi`: `Φ(z, ξ) = Φ(conj ξ * z, 1)`. -/
theorem herglotzKernelPhi_eq_one {ξ z : ℂ} (hξ : ‖ξ‖ = 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    herglotzKernelPhi z ξ = herglotzKernelPhi (starRingEnd ℂ ξ * z) 1 := by
  simp only [herglotzKernelPhi_apply, bpLambda_herglotzAtom_eq_one hξ hz]

/-- **Evaluation along the antipodal ray**: for `r ∈ (0, 1)` and
unimodular `ξ`, `Φ(-r ξ, ξ) = Φ(-r, 1)`. -/
theorem herglotzKernelPhi_neg_mul {r : ℝ} {ξ : ℂ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hξ : ‖ξ‖ = 1) :
    herglotzKernelPhi (-(r : ℂ) * ξ) ξ = herglotzKernelPhi (-(r : ℂ)) 1 := by
  have hz : -(r : ℂ) * ξ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le, hξ, mul_one]
    exact hr.2
  have hconj_mul : starRingEnd ℂ ξ * ξ = 1 := by rw [Complex.conj_mul', hξ]; norm_num
  rw [herglotzKernelPhi_eq_one hξ hz,
    show starRingEnd ℂ ξ * (-(r : ℂ) * ξ) = -(r : ℂ) * (starRingEnd ℂ ξ * ξ) by ring,
    hconj_mul, mul_one]

end RotationalCovariance

/-! ### Herglotz representation, kernel negativity, and concentration -/

section HerglotzObstruction

/-- **Unique Herglotz representation**: every function `p` in
`Complex.IsCaratheodoryOnDisc` with real value `p(0) = a` is the Herglotz transform of a unique
finite positive measure `μ` on `Circle`, with total mass `μ.real Set.univ = a`. -/
theorem herglotz_representation_existsUnique {p : ℂ → ℂ} {a : ℝ}
    (hp : IsCaratheodoryOnDisc p) (hp0 : p 0 = (a : ℂ)) :
    ∃! μ : Measure Circle, IsFiniteMeasure μ ∧ μ.real Set.univ = a ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = μ.herglotzTransform z := by
  obtain ⟨hdiff, hre⟩ := isCaratheodoryOnDisc_iff.mp hp
  obtain ⟨μ, hμ, hrep⟩ := TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add hdiff hre
  have him : (p 0).im = 0 := by rw [hp0, Complex.ofReal_im]
  have hrep' : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = μ.herglotzTransform z := fun z hz ↦ by
    simpa [him] using hrep z hz
  have hmass : μ.real Set.univ = a := by
    have h0 := hrep' 0 (mem_ball_self one_pos)
    rw [hp0, MeasureTheory.Measure.herglotzTransform_zero] at h0
    exact (Complex.ofReal_inj.mp h0).symm
  refine ⟨μ, ⟨hμ, hmass, hrep'⟩, ?_⟩
  rintro ν ⟨hν, _, hν_rep⟩
  have : IsFiniteMeasure μ := hμ
  have : IsFiniteMeasure ν := hν
  exact MeasureTheory.Measure.ext_of_herglotzTransform_eq fun z hz ↦
    (hν_rep z hz).symm.trans (hrep' z hz)

private lemma coe_sub_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (ξ : Circle) :
    (ξ : ℂ) - z ≠ 0 := by
  rw [sub_ne_zero]; rintro rfl; simp at hz

private lemma continuous_herglotzIntegrand {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Continuous fun ξ : Circle ↦ ((ξ : ℂ) + z) / ((ξ : ℂ) - z) :=
  (continuous_subtype_val.add continuous_const).div
    (continuous_subtype_val.sub continuous_const) (coe_sub_ne_zero_of_mem_ball hz)

private lemma continuous_herglotzDerivIntegrand {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Continuous fun ξ : Circle ↦ 2 * (ξ : ℂ) / ((ξ : ℂ) - z) ^ 2 :=
  (continuous_const.mul continuous_subtype_val).div
    ((continuous_subtype_val.sub continuous_const).pow 2)
    fun ξ ↦ pow_ne_zero 2 (coe_sub_ne_zero_of_mem_ball hz ξ)

/-- Differentiation under the integral sign for the Herglotz transform of any finite positive
measure on `Circle`. -/
theorem hasDerivAt_herglotzTransform (μ : Measure Circle) [IsFiniteMeasure μ]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt μ.herglotzTransform (∫ ξ : Circle, 2 * (ξ : ℂ) / ((ξ : ℂ) - z) ^ 2 ∂μ) z := by
  rw [funext μ.herglotzTransform_def]
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  set ε : ℝ := (1 - ‖z‖) / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; linarith
  have hball : Metric.ball z ε ⊆ Metric.ball (0 : ℂ) 1 := fun w hw ↦ by
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_add_norm_sub' w z, mem_ball_iff_norm.mp hw]
  have hdist : ∀ w ∈ Metric.ball z ε, ∀ ξ : Circle, ε ≤ ‖(ξ : ℂ) - w‖ := fun w hw ξ ↦ by
    have h₂ := norm_sub_norm_le (ξ : ℂ) w
    rw [Circle.norm_coe] at h₂
    linarith [mem_ball_iff_norm.mp hw, norm_le_norm_add_norm_sub' w z]
  have hderiv : ∀ ξ : Circle, ∀ w ∈ Metric.ball z ε,
      HasDerivAt (fun w : ℂ ↦ ((ξ : ℂ) + w) / ((ξ : ℂ) - w))
        (2 * (ξ : ℂ) / ((ξ : ℂ) - w) ^ 2) w := fun ξ w hw ↦
    (((hasDerivAt_id' w).const_add (ξ : ℂ)).div ((hasDerivAt_id' w).const_sub (ξ : ℂ))
      (coe_sub_ne_zero_of_mem_ball (hball hw) ξ)).congr_deriv (by ring)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ 2 / ε ^ 2)
    (ball_mem_nhds z hε) ?_
    ((continuous_herglotzIntegrand hz).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (continuous_herglotzDerivIntegrand hz).aestronglyMeasurable ?_
    (integrable_const _) (ae_of_all _ hderiv)).2
  · filter_upwards [ball_mem_nhds z hε] with w hw
    exact (continuous_herglotzIntegrand (hball hw)).aestronglyMeasurable
  · refine ae_of_all _ fun ξ w hw ↦ ?_
    rw [norm_div, norm_mul, norm_pow, Circle.norm_coe, Complex.norm_ofNat, mul_one]
    gcongr
    exact hdist w hw ξ

/-- Integral representation of the excess contraction rate `Λ[μ.herglotzTransform](z) - 2 μ(S¹)`
against the Herglotz kernel `herglotzKernelPhi`. -/
theorem bpLambda_herglotzTransform_sub_eq_integral (μ : Measure Circle) [IsFiniteMeasure μ]
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bpLambda μ.herglotzTransform z - 2 * μ.real Set.univ =
      ∫ ξ : Circle, herglotzKernelPhi z (ξ : ℂ) ∂μ := by
  have hint1 : Integrable (fun ξ : Circle ↦ ((ξ : ℂ) + z) / ((ξ : ℂ) - z)) μ :=
    (continuous_herglotzIntegrand hz).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun ξ : Circle ↦ 2 * (ξ : ℂ) / ((ξ : ℂ) - z) ^ 2) μ :=
    (continuous_herglotzDerivIntegrand hz).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hre1 : (μ.herglotzTransform z).re =
      ∫ ξ : Circle, (((ξ : ℂ) + z) / ((ξ : ℂ) - z)).re ∂μ := by
    rw [MeasureTheory.Measure.herglotzTransform_def, ← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm hint1]; rfl
  have hre2 : (z * deriv μ.herglotzTransform z).re =
      ∫ ξ : Circle, (z * (2 * (ξ : ℂ) / ((ξ : ℂ) - z) ^ 2)).re ∂μ := by
    rw [(hasDerivAt_herglotzTransform μ hz).deriv, ← integral_const_mul,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hint2.const_mul z)]; rfl
  have hterm1 : 2 * (μ.herglotzTransform z).re * (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) =
      ∫ ξ : Circle,
        2 * (((ξ : ℂ) + z) / ((ξ : ℂ) - z)).re * (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) ∂μ := by
    rw [hre1, ← integral_const_mul, ← integral_mul_const, ← integral_div]
  have hterm2 : 2 * (z * deriv μ.herglotzTransform z).re =
      ∫ ξ : Circle, 2 * (z * (2 * (ξ : ℂ) / ((ξ : ℂ) - z) ^ 2)).re ∂μ := by
    rw [hre2, ← integral_const_mul]
  have hterm3 : 2 * μ.real Set.univ = ∫ _ : Circle, (2 : ℝ) ∂μ := by
    rw [integral_const, smul_eq_mul, mul_comm]
  have hg1_int : Integrable
      (fun ξ : Circle ↦ 2 * (((ξ : ℂ) + z) / ((ξ : ℂ) - z)).re * (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2))
      μ :=
    ((((Complex.reCLM.integrable_comp hint1).const_mul 2).mul_const _).div_const _)
  have hg2_int : Integrable
      (fun ξ : Circle ↦ 2 * (z * (2 * (ξ : ℂ) / ((ξ : ℂ) - z) ^ 2)).re) μ :=
    (Complex.reCLM.integrable_comp (hint2.const_mul z)).const_mul 2
  have hg12_int : Integrable
      (fun ξ : Circle ↦
        2 * (((ξ : ℂ) + z) / ((ξ : ℂ) - z)).re * (1 + ‖z‖ ^ 2) / (1 - ‖z‖ ^ 2) +
          2 * (z * (2 * (ξ : ℂ) / ((ξ : ℂ) - z) ^ 2)).re) μ :=
    hg1_int.add hg2_int
  rw [bpLambda_apply, hterm1, hterm2, hterm3, ← integral_add hg1_int hg2_int,
    ← integral_sub hg12_int (integrable_const _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  exact (herglotzKernelPhi_eq_of_ne (sub_ne_zero.mp (coe_sub_ne_zero_of_mem_ball hz ξ)).symm).symm

/-- Combined Herglotz representation for `p` and integral formula for `Λ[p](z) - 2 a`. -/
theorem bpLambda_sub_eq_integral_herglotzKernelPhi {p : ℂ → ℂ} {a : ℝ}
    (hp : IsCaratheodoryOnDisc p) (hp0 : p 0 = (a : ℂ)) :
    ∃! μ : Measure Circle, IsFiniteMeasure μ ∧ μ.real Set.univ = a ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, p z = μ.herglotzTransform z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        bpLambda p z - 2 * a = ∫ ξ : Circle, herglotzKernelPhi z (ξ : ℂ) ∂μ := by
  obtain ⟨μ, ⟨hμ, hmass, hrep⟩, huniq⟩ := herglotz_representation_existsUnique hp hp0
  have : IsFiniteMeasure μ := hμ
  refine ⟨μ, ⟨hμ, hmass, hrep, fun z hz ↦ ?_⟩, fun ν ⟨hν, hm, hr, _⟩ ↦ huniq ν ⟨hν, hm, hr⟩⟩
  have hev : p =ᶠ[𝓝 z] μ.herglotzTransform :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hrep
  rw [show bpLambda p z = bpLambda μ.herglotzTransform z by
    rw [bpLambda_apply, bpLambda_apply, hrep z hz, hev.deriv_eq], ← hmass]
  exact bpLambda_herglotzTransform_sub_eq_integral μ hz

/-- **Negativity of the Herglotz contraction kernel**:
`Φ(-r ξ, ξ) < 0` for every `r ∈ (0, 1)` and every unimodular `ξ : ℂ`. -/
theorem herglotzKernelPhi_neg_mul_lt_zero {r : ℝ} {ξ : ℂ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hξ : ‖ξ‖ = 1) :
    herglotzKernelPhi (-(r : ℂ) * ξ) ξ < 0 := by
  rw [herglotzKernelPhi_neg_mul hr hξ, herglotzKernelPhi_apply]
  have heq : herglotzAtom 1 = extremalCaratheodory 1 :=
    funext fun w ↦ by rw [herglotzAtom_one, extremalCaratheodory_apply, Complex.ofReal_one, one_mul]
  rw [heq]
  linarith [(bpLambda_extremalCaratheodory_neg_real zero_lt_one hr).2]

/-- Circle-typed version of `herglotzKernelPhi_neg_mul_lt_zero`. -/
theorem herglotzKernelPhi_neg_mul_circle_lt_zero {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (ξ : Circle) :
    herglotzKernelPhi (-(r : ℂ) * (ξ : ℂ)) (ξ : ℂ) < 0 :=
  herglotzKernelPhi_neg_mul_lt_zero hr (Circle.norm_coe ξ)

/-! #### Point-mass concentration versus smooth cubic density -/

/-- The Herglotz transform of a scaled Dirac point mass `a • δ_{ξ₀}` is `a * herglotzAtom ξ₀`. -/
theorem herglotzTransform_smul_dirac {a : ℝ} (ha : 0 ≤ a) (ξ₀ : Circle) (z : ℂ) :
    (ENNReal.ofReal a • Measure.dirac ξ₀).herglotzTransform z =
      (a : ℂ) * herglotzAtom (ξ₀ : ℂ) z := by
  rw [MeasureTheory.Measure.herglotzTransform_def, integral_smul_measure,
    ENNReal.toReal_ofReal ha, integral_dirac, Complex.real_smul, herglotzAtom_apply]

/-- Total mass of the scaled Dirac point mass `a • δ_{ξ₀}` on `Circle`. -/
theorem real_univ_smul_dirac {a : ℝ} (ha : 0 ≤ a) (ξ₀ : Circle) :
    (ENNReal.ofReal a • Measure.dirac ξ₀).real Set.univ = a := by
  simp [Measure.real_def, ENNReal.toReal_ofReal ha]

/-- For a scaled point-mass Carathéodory function `z ↦ a * herglotzAtom ξ₀ z`, the excess
contraction rate evaluates to `a * Φ(z, ξ₀)`. -/
theorem bpLambda_smul_herglotzAtom_sub_eq {a : ℝ} (ha : 0 ≤ a) (ξ₀ : Circle)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    bpLambda (fun w ↦ (a : ℂ) * herglotzAtom (ξ₀ : ℂ) w) z - 2 * a =
      a * herglotzKernelPhi z (ξ₀ : ℂ) := by
  let μ : Measure Circle := ENNReal.ofReal a • Measure.dirac ξ₀
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, ENNReal.ofReal_lt_top]⟩
  have heq : (fun w ↦ (a : ℂ) * herglotzAtom (ξ₀ : ℂ) w) = μ.herglotzTransform :=
    funext fun w ↦ (herglotzTransform_smul_dirac ha ξ₀ w).symm
  rw [heq, ← real_univ_smul_dirac ha ξ₀, bpLambda_herglotzTransform_sub_eq_integral μ hz]
  simp [μ, integral_smul_measure, ENNReal.toReal_ofReal ha, integral_dirac, smul_eq_mul]

/-- A point-mass measure `a • δ_{ξ₀}` (`a > 0`) violates `Λ ≥ 2 a` along the entire antipodal ray
`z = -r ξ₀`, `r ∈ (0, 1)`. -/
theorem bpLambda_smul_herglotzAtom_neg_mul_lt {a r : ℝ} (ha : 0 < a) (ξ₀ : Circle)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    bpLambda (fun z ↦ (a : ℂ) * herglotzAtom (ξ₀ : ℂ) z) (-(r : ℂ) * (ξ₀ : ℂ)) < 2 * a := by
  have hz : -(r : ℂ) * (ξ₀ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le, Circle.norm_coe, mul_one]
    exact hr.2
  have hsub := bpLambda_smul_herglotzAtom_sub_eq ha.le ξ₀ hz
  have hprod := mul_neg_of_pos_of_neg ha (herglotzKernelPhi_neg_mul_circle_lt_zero hr ξ₀)
  linarith

/-- The smooth Herglotz representing measure of the cubic family `p_c(z) = a (1 - c z^2)`, with
density `a (1 - c Re(ζ^2))` with respect to normalized arc length on `Circle`. -/
noncomputable def cubicHerglotzMeasure (a c : ℝ) : Measure Circle :=
  TauCeti.circleDensityMeasure fun ζ : ℂ ↦ a * (1 - c * (ζ ^ 2).re)

/-- Definitional expansion of `cubicHerglotzMeasure`. -/
theorem cubicHerglotzMeasure_def (a c : ℝ) :
    cubicHerglotzMeasure a c =
      TauCeti.circleDensityMeasure fun ζ : ℂ ↦ a * (1 - c * (ζ ^ 2).re) := by
  rw [cubicHerglotzMeasure]

/-- Pointwise evaluation formula for `cubicHerglotzMeasure`. -/
@[simp, grind =]
theorem cubicHerglotzMeasure_apply (a c : ℝ) :
    cubicHerglotzMeasure a c =
      TauCeti.circleDensityMeasure fun ζ : ℂ ↦ a * (1 - c * (ζ ^ 2).re) := by
  rw [cubicHerglotzMeasure]

/-- `cubicHerglotzMeasure a c` is a finite positive Borel measure on `Circle`. -/
theorem isFiniteMeasure_cubicHerglotzMeasure (a c : ℝ) :
    IsFiniteMeasure (cubicHerglotzMeasure a c) := by
  rw [cubicHerglotzMeasure_def]
  have hcont : Continuous fun ζ : ℂ ↦ a * (1 - c * (ζ ^ 2).re) := by fun_prop
  exact TauCeti.isFiniteMeasure_circleDensityMeasure
    (hcont.continuousOn.circleIntegrable zero_le_one)

/-- Boundary angular formula for the cubic density:
`a (1 - c Re((e^{i φ})^2)) = a (1 - c cos(2 φ))`. -/
theorem cubicHerglotzMeasure_density_circleMap (a c φ : ℝ) :
    a * (1 - c * ((circleMap 0 1 φ) ^ 2).re) = a * (1 - c * Real.cos (2 * φ)) := by
  have hexp : (circleMap 0 1 φ) ^ 2 = Complex.exp (((2 * φ : ℝ) : ℂ) * Complex.I) := by
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hexp, Complex.exp_ofReal_mul_I_re]

/-- For `a > 0` and `|c| < 1`, the Herglotz transform of `cubicHerglotzMeasure a c` recovers the
cubic Carathéodory function `z ↦ a (1 - c z^2)` on `Metric.ball (0 : ℂ) 1`. -/
theorem herglotzTransform_cubicHerglotzMeasure {a c : ℝ} (ha : 0 < a) (hc : |c| < 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (cubicHerglotzMeasure a c).herglotzTransform z = (a : ℂ) * (1 - (c : ℂ) * z ^ 2) := by
  let f : ℂ → ℂ := fun w ↦ (a : ℂ) * (1 - (c : ℂ) * w ^ 2)
  have hf_cl : DiffContOnCl ℂ f (Metric.ball 0 1) := (by fun_prop : Differentiable ℂ f).diffContOnCl
  have hφ_nonneg : ∀ ζ ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ a * (1 - c * (ζ ^ 2).re) := fun ζ hζ ↦ by
    have hnorm : ‖ζ‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hζ
    have hre_le : |(ζ ^ 2).re| ≤ 1 := by
      calc |(ζ ^ 2).re| ≤ ‖ζ ^ 2‖ := Complex.abs_re_le_norm (ζ ^ 2)
        _ = ‖ζ‖ ^ 2 := norm_pow ζ 2
        _ = 1 := by rw [hnorm, one_pow]
    have hmul : c * (ζ ^ 2).re ≤ 1 :=
      (le_abs_self _).trans <| (abs_mul _ _).le.trans <|
        (mul_le_mul hc.le hre_le (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact mul_nonneg ha.le (by linarith)
  have hφ_cont : Continuous fun θ : ℝ ↦ a * (1 - c * ((circleMap 0 1 θ) ^ 2).re) := by fun_prop
  have havg := hf_cl.circleAverage_herglotzRieszKernel_smul_re_add hz
  have hf0_im : (f 0).im = 0 := by simp [f]
  rw [hf0_im, Complex.ofReal_zero, zero_mul, add_zero] at havg
  rw [cubicHerglotzMeasure_def, MeasureTheory.Measure.herglotzTransform_def,
    TauCeti.integral_circleDensityMeasure hφ_cont.aestronglyMeasurable hφ_nonneg
      (fun ζ : ℂ ↦ (ζ + z) / (ζ - z))]
  change _ = f z
  rw [← havg]
  congr 1
  funext ζ
  rw [show (f ζ).re = a * (1 - c * (ζ ^ 2).re) by simp [f], herglotzRieszKernel_def]
  simp [Complex.real_smul, mul_comm]

/-- Total mass of `cubicHerglotzMeasure a c` for `a > 0` and `|c| < 1`:
`(cubicHerglotzMeasure a c).real Set.univ = a`. -/
theorem cubicHerglotzMeasure_real_univ {a c : ℝ} (ha : 0 < a) (hc : |c| < 1) :
    (cubicHerglotzMeasure a c).real Set.univ = a := by
  have h0 := herglotzTransform_cubicHerglotzMeasure ha hc (mem_ball_self one_pos)
  rw [MeasureTheory.Measure.herglotzTransform_zero] at h0
  simp only [zero_pow two_ne_zero, mul_zero, sub_zero, mul_one] at h0
  exact Complex.ofReal_inj.mp h0

/-- For `a > 0` and `|c| < 1`, `cubicHerglotzMeasure a c` is the unique Herglotz representing
measure of `familyCaratheodory a c`. -/
theorem herglotzTransform_cubicHerglotzMeasure_eq_familyCaratheodory {a c : ℝ} (ha : 0 < a)
    (hc : |c| < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (cubicHerglotzMeasure a c).herglotzTransform z = familyCaratheodory a c z := by
  rw [familyCaratheodory_apply]
  exact herglotzTransform_cubicHerglotzMeasure ha hc hz

end HerglotzObstruction

end Papers.arxiv_2608_07552
