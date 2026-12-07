module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Govind Menon, Rakshak Adhikari, "Further
   Results on Null and Force-free Electromagnetic Fields", arXiv:2603.14046 (v1),
   https://arxiv.org/abs/2603.14046. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_14046.CMetricGeometry

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.DifferentialForm.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

/-!
# Appendix 5.2: C-Metric Optical Coordinate and Null Force-Free Family

This module builds on `Papers.arxiv_2603_14046.CMetricGeometry` to formalize the electromagnetic
solutions and formula-correction analysis of Appendix 5.2 of Govind Menon and Rakshak Adhikari,
*Further Results on Null and Force-free Electromagnetic Fields*, `arXiv:2603.14046v1`
(lines 821--833):

* The local optical coordinate $\beta(t, x, y, \varphi) = t - \int_{y_0}^y H(\eta)^{-1}\,d\eta$
  on `cMetricSubdomain A M y₁ y₂`, satisfying $l(\beta) = 0$ (`cMetric_mvfderiv_beta_l`).
* The repaired 3+2-function null force-free family `cMetricFieldForm` defined by
  $F = (x + y)\,\bigl(l^\flat \wedge (A_0(\beta, x, \varphi)\,\alpha^\flat +
  B_0(\beta, x, \varphi)\,s^\flat)\bigr)$ with
  $B_0 = \int_0^\varphi \bigl((2AMx^3 + x^2 - 1)\,\partial_x A_0(\beta, x, \phi) +
  (3AMx^2 + x)\,A_0(\beta, x, \phi)\bigr)\,d\phi + \tilde{B}(\beta, x)$, proving
  `cMetricFieldForm_isClosed`, `cMetricFieldForm_isNull`, `cMetricFieldForm_current_mem_span`,
  and `cMetricFieldForm_isForceFree`.
* The counterexample `errata_cMetric_printed_not_closed`, showing that replacing
  $\partial_x A_0$ by the printed $\partial_\varphi A_0$ fails $dF = 0$.

## Source correspondence

* `Arxiv_macro.tex`: Appendix 5.2 (lines 801--833; geometric setup in `CMetricGeometry`, optical
  coordinate and FFE family in lines 821--833). See `README.md#formalization-notes` for the
  integrand differentiation-variable correction in `errata_cMetric_printed_not_closed`.
-/

public section

open Bundle Filter Lorentzian MeasureTheory Module Set TauCeti TauCeti.Manifold
open TopologicalSpace VectorField
open scoped BigOperators ContDiff Interval Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2603_14046

local notation "ℝ4" => EuclideanSpace ℝ (Fin 4)
local notation "I4" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

private def cVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
private def cVec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]
private def cVec4 (t x y φ : ℝ) : ℝ4 := WithLp.toLp 2 ![t, x, y, φ]

private theorem cVec2_eq_smul (a b : ℝ) :
    cVec2 a b = a • EuclideanSpace.single 0 (1 : ℝ) + b • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp [cVec2, PiLp.toLp_apply]

private theorem cVec3_eq_smul (a b c : ℝ) :
    cVec3 a b c = a • EuclideanSpace.single 0 (1 : ℝ) +
      b • EuclideanSpace.single 1 (1 : ℝ) + c • EuclideanSpace.single 2 (1 : ℝ) := by
  ext i; fin_cases i <;> simp [cVec3, PiLp.toLp_apply]

private theorem cMetricDomain_nondeg {A M : ℝ} (hA : A ≠ 0) {p : ℝ4}
    (hp : p ∈ cMetricDomain A M) :
    p 1 + p 2 ≠ 0 ∧ 0 < cMetricG A M (p 1) := by
  have hss := ((isNullTetrad_iff _ _ _ _ _).mp
    (cMetricOn_isNullTetrad (cMetricDomain A M) A M hA Subset.rfl) ⟨p, hp⟩).1
  simp only [cMetricOn_diag_apply, cMetricSOn_coord_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, mul_zero, add_zero, zero_add] at hss
  refine ⟨fun hr0 ↦ ?_, not_le.mp fun hG0 ↦ ?_⟩
  · rw [hr0] at hss; simp only [zero_mul, mul_zero] at hss; norm_num at hss
  · rw [Real.sqrt_eq_zero_of_nonpos hG0] at hss
    simp only [mul_zero] at hss; norm_num at hss

private theorem rough_funSMulₗ {U : Opens ℝ4} {k : ℕ} (g : C^∞⟮I4, U; ℝ⟯)
    (φ : SmoothForm I4 U ℝ k) (x : U) :
    (SmoothForm.funSMulₗ g φ).1 x = g x • φ.1 x :=
  congrFun (SmoothForm.coe_funSMulₗ g φ) x

private theorem differentiableAt_fun_div {f g : ℝ4 → ℝ} {p : ℝ4}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (hg0 : g p ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ f y / g y) p :=
  (hf.fun_mul (hg.fun_inv hg0)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)

/-! ### 1. Optical Coordinate $\beta$ and Repaired Null Force-Free Family -/

section CMetricOpticalAndFFE

/-- Open coordinate subdomain $\{p \in \mathrm{cMetricDomain} \mid y_1 < y < y_2\}$ on which
the optical coordinate $\beta = t - \int_{y_0}^y H(\eta)^{-1}\,d\eta$ is smooth. -/
def cMetricSubdomain (A M y₁ y₂ : ℝ) : Opens ℝ4 where
  carrier := {p | p ∈ cMetricDomain A M ∧ p 2 ∈ Set.Ioo y₁ y₂}
  is_open' := (cMetricDomain A M).isOpen.inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 2 : ℝ4 →L[ℝ] ℝ).continuous)

/-- `cMetricSubdomain A M y₁ y₂` is contained in `cMetricDomain A M`. -/
theorem cMetricSubdomain_subset (A M y₁ y₂ : ℝ) :
    (cMetricSubdomain A M y₁ y₂ : Set ℝ4) ⊆ cMetricDomain A M :=
  fun _ hp ↦ hp.1

/-- Local optical coordinate
$\beta(t, x, y, \varphi) = t - \int_{(y_1+y_2)/2}^y H(\eta)^{-1}\,d\eta$ on
`cMetricSubdomain A M y₁ y₂`. -/
def cMetricBeta (A M y₁ y₂ : ℝ) (p : cMetricSubdomain A M y₁ y₂) : ℝ :=
  p.1 0 - ∫ η in ((y₁ + y₂) / 2)..p.1 2, (cMetricH A M η)⁻¹

private def cMetricBetaI (A M y₁ y₂ : ℝ) (y : ℝ) : ℝ :=
  ∫ η in ((y₁ + y₂) / 2)..y, (cMetricH A M η)⁻¹

private theorem cMetricBetaI_hasDerivAt {A M y₁ y₂ y : ℝ}
    (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η) (hy : y ∈ Set.Ioo y₁ y₂) :
    HasDerivAt (cMetricBetaI A M y₁ y₂) (cMetricH A M y)⁻¹ y := by
  have hy0 : (y₁ + y₂) / 2 ∈ Set.Ioo y₁ y₂ := by
    have h12 : y₁ < y₂ := hy.1.trans hy.2
    constructor <;> linarith
  have hcont : ContinuousOn (fun η ↦ (cMetricH A M η)⁻¹) (Set.Ioo y₁ y₂) :=
    (cMetricH_contDiff A M).continuous.continuousOn.inv₀ fun η hη ↦ (hH η hη).ne'
  have hint : IntervalIntegrable (fun η ↦ (cMetricH A M η)⁻¹) volume ((y₁ + y₂) / 2) y :=
    (hcont.mono ((convex_Ioo y₁ y₂).ordConnected.uIcc_subset hy0 hy)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivAt_right hint
    (hcont.stronglyMeasurableAtFilter isOpen_Ioo y hy)
    (hcont.continuousAt (isOpen_Ioo.mem_nhds hy))

private theorem cMetricBeta_contDiffOn {A M y₁ y₂ : ℝ}
    (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η) :
    ContDiffOn ℝ ∞ (fun p : ℝ4 ↦ p 0 - cMetricBetaI A M y₁ y₂ (p 2))
      (cMetricSubdomain A M y₁ y₂) := by
  have hI : ContDiffOn ℝ ∞ (cMetricBetaI A M y₁ y₂) (Set.Ioo y₁ y₂) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun y hy ↦ (cMetricBetaI_hasDerivAt hH hy).differentiableAt.differentiableWithinAt,
      ?_⟩
    have heq : Set.EqOn (deriv (cMetricBetaI A M y₁ y₂)) (fun η ↦ 1 / cMetricH A M η)
        (Set.Ioo y₁ y₂) := fun y hy ↦ by
      rw [(cMetricBetaI_hasDerivAt hH hy).deriv]; simp only [one_div]
    refine (contDiffOn_const.div (cMetricH_contDiff A M).contDiffOn
      fun η hη ↦ (hH η hη).ne').congr heq
  exact (EuclideanSpace.proj 0 : ℝ4 →L[ℝ] ℝ).contDiff.contDiffOn.sub
    (hI.comp (EuclideanSpace.proj 2 : ℝ4 →L[ℝ] ℝ).contDiff.contDiffOn fun _ hp ↦ hp.2)

/-- Smoothness of `cMetricBeta` on `cMetricSubdomain A M y₁ y₂`. -/
theorem cMetricBeta_contMDiff {A M y₁ y₂ : ℝ} (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η) :
    ContMDiff I4 𝓘(ℝ, ℝ) ∞ (cMetricBeta A M y₁ y₂) := by
  rw [show cMetricBeta A M y₁ y₂ =
      fun p : cMetricSubdomain A M y₁ y₂ ↦ p.1 0 - cMetricBetaI A M y₁ y₂ (p.1 2) from rfl]
  exact ((contMDiffOn_iff_contDiffOn.mpr (cMetricBeta_contDiffOn hH)).comp_contMDiff
    contMDiff_subtype_val fun p ↦ p.2)

private theorem cMetricBeta_fderiv {A M y₁ y₂ : ℝ}
    (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η) (p : cMetricSubdomain A M y₁ y₂) :
    let β₀ : ℝ4 → ℝ := fun q ↦ q 0 - cMetricBetaI A M y₁ y₂ (q 2)
    DifferentiableAt ℝ β₀ p.1 ∧
    (∀ i : Fin 4, HasDerivAt (fun τ : ℝ ↦ β₀ (p.1 + τ • EuclideanSpace.single i (1 : ℝ)))
      (![1, 0, -(cMetricH A M (p.1 2))⁻¹, 0] i) 0) := by
  intro β₀
  have hcd := (cMetricBeta_contDiffOn hH).differentiableOn (by simp) p.1 p.2
  refine ⟨hcd.differentiableAt ((cMetricSubdomain A M y₁ y₂).isOpen.mem_nhds p.2), fun i ↦ ?_⟩
  fin_cases i
  · change HasDerivAt (fun τ : ℝ ↦ β₀ (p.1 + τ • EuclideanSpace.single (0 : Fin 4) (1 : ℝ))) 1 0
    have h0 : HasDerivAt (fun τ : ℝ ↦ p.1 0 + τ - cMetricBetaI A M y₁ y₂ (p.1 2)) 1 0 :=
      (((hasDerivAt_const (0 : ℝ) (p.1 0)).add (hasDerivAt_id (0 : ℝ))).sub_const _).congr_deriv
        (by ring)
    exact h0.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [β₀])
  · change HasDerivAt (fun τ : ℝ ↦ β₀ (p.1 + τ • EuclideanSpace.single (1 : Fin 4) (1 : ℝ))) 0 0
    exact (hasDerivAt_const (0 : ℝ) (β₀ p.1)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [β₀])
  · change HasDerivAt (fun τ : ℝ ↦ β₀ (p.1 + τ • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)))
      (-(cMetricH A M (p.1 2))⁻¹) 0
    have hy := (cMetricBetaI_hasDerivAt hH p.2.2).comp_of_eq (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) (p.1 2)).add (hasDerivAt_id (0 : ℝ))) (add_zero _).symm
    have h2 : HasDerivAt (fun τ : ℝ ↦ p.1 0 - cMetricBetaI A M y₁ y₂ (p.1 2 + τ))
        (-(cMetricH A M (p.1 2))⁻¹) 0 :=
      ((hasDerivAt_const (0 : ℝ) (p.1 0)).sub hy).congr_deriv (by ring)
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [β₀])
  · change HasDerivAt (fun τ : ℝ ↦ β₀ (p.1 + τ • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))) 0 0
    exact (hasDerivAt_const (0 : ℝ) (β₀ p.1)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [β₀])

/-- The optical coordinate $\beta$ is constant along $l$: $l(\beta) = 0$. -/
theorem cMetric_mvfderiv_beta_l {A M y₁ y₂ : ℝ} (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η)
    (p : cMetricSubdomain A M y₁ y₂) :
    mvfderiv I4 (cMetricBeta A M y₁ y₂) p
      (cMetricLOn (cMetricSubdomain A M y₁ y₂) A M
        (cMetricSubdomain_subset A M y₁ y₂) p) = 0 := by
  obtain ⟨hβd, hβp⟩ := cMetricBeta_fderiv hH p
  have hβ_eq : ∀ q : cMetricSubdomain A M y₁ y₂,
      cMetricBeta A M y₁ y₂ q = q.1 0 - cMetricBetaI A M y₁ y₂ (q.1 2) := fun _ ↦ rfl
  rw [mvfderiv_coord_eq_sum_partial (cMetricSubdomain A M y₁ y₂) hβ_eq hβd hβp]
  have hHp : cMetricH A M (p.1 2) ≠ 0 := (hH _ p.2.2).ne'
  simp only [Fin.sum_univ_four, cMetricLOn_coord_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, mul_one, mul_zero, add_zero]
  field_simp [hHp]; ring

/-- Amplitude $A_0(\beta, x, \varphi)$ evaluated on `cMetricSubdomain A M y₁ y₂`. -/
def cMetricA0 (A M y₁ y₂ : ℝ) (A₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : cMetricSubdomain A M y₁ y₂) : ℝ :=
  A₀ (WithLp.toLp 2 ![cMetricBeta A M y₁ y₂ p, p.1 1, p.1 3])

private def cMetricB0Core (A M : ℝ) (j : Fin 3) (A₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Btilde : EuclideanSpace ℝ (Fin 2) → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∫ ϕ in (0 : ℝ)..q 2,
      ((2 * A * M * q 1 ^ 3 + q 1 ^ 2 - 1) *
          fderiv ℝ A₀ (WithLp.toLp 2 ![q 0, q 1, ϕ]) (EuclideanSpace.single j (1 : ℝ)) +
        (3 * A * M * q 1 ^ 2 + q 1) * A₀ (WithLp.toLp 2 ![q 0, q 1, ϕ]))) +
    Btilde (WithLp.toLp 2 ![q 0, q 1])

private def cMetricB0Fun (A M : ℝ) (A₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Btilde : EuclideanSpace ℝ (Fin 2) → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  cMetricB0Core A M 1 A₀ Btilde q

/-- Repaired magnetic-sector amplitude
$B_0(\beta, x, \varphi) = \int_0^\varphi \bigl((2AMx^3 + x^2 - 1)\,\partial_x A_0(\beta, x, \phi)
+ (3AMx^2 + x)\,A_0(\beta, x, \phi)\bigr)\,d\phi + \tilde{B}(\beta, x)$
on `cMetricSubdomain A M y₁ y₂`. -/
def cMetricB0 (A M y₁ y₂ : ℝ) (A₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Btilde : EuclideanSpace ℝ (Fin 2) → ℝ) (p : cMetricSubdomain A M y₁ y₂) : ℝ :=
  cMetricB0Fun A M A₀ Btilde (WithLp.toLp 2 ![cMetricBeta A M y₁ y₂ p, p.1 1, p.1 3])

private theorem contDiff_cMetricB0Core (A M : ℝ) (j : Fin 3)
    {A₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hA₀ : ContDiff ℝ ∞ A₀)
    {Btilde : EuclideanSpace ℝ (Fin 2) → ℝ} (hBt : ContDiff ℝ ∞ Btilde) :
    ContDiff ℝ ∞ (cMetricB0Core A M j A₀ Btilde) := by
  have hdA : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 3) ↦
      fderiv ℝ A₀ x (EuclideanSpace.single j (1 : ℝ))) :=
    ((ContDiff.fderiv_right hA₀ (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply
      contDiff_const).of_le (by simp)
  let K : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun q s ↦
    (2 * A * M * q 1 ^ 3 + q 1 ^ 2 - 1) *
        fderiv ℝ A₀ (cVec3 (q 0) (q 1) (q 2 * s)) (EuclideanSpace.single j (1 : ℝ)) +
      (3 * A * M * q 1 ^ 2 + q 1) * A₀ (cVec3 (q 0) (q 1) (q 2 * s))
  have hK_cd : ContDiff ℝ (⊤ : ℕ∞) K.uncurry := by
    have harg :
        (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ cVec3 (p.1 0) (p.1 1) (p.1 2 * p.2)) =
        fun p ↦ (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p.1 •
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p.1 •
            EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p.1 * p.2) •
            EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
      funext fun _ ↦ cVec3_eq_smul _ _ _
    have harg_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ cVec3 (p.1 0) (p.1 1) (p.1 2 * p.2)) := by
      rw [harg]; fun_prop
    have hdA_arg := hdA.comp harg_cd
    have hA_arg := (hA₀.of_le (by simp)).comp harg_cd
    have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ p.1 1) :=
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
        contDiff_fst
    exact (((((contDiff_const.mul (hp1.pow 3)).add (hp1.pow 2)).sub contDiff_const).mul
        hdA_arg).add
      (((contDiff_const.mul (hp1.pow 2)).add hp1).mul hA_arg))
  have hInt : ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin 3) ↦
      ∫ s in Set.Ioc (0 : ℝ) 1, K q s) :=
    ContDiff.parametric_integral isCompact_Icc Ioc_subset_Icc_self (by simp) hK_cd
  have hBt_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : EuclideanSpace ℝ (Fin 3) ↦
      Btilde (cVec2 (q 0) (q 1))) := by
    have harg2 : (fun q : EuclideanSpace ℝ (Fin 3) ↦ cVec2 (q 0) (q 1)) = fun q ↦
        (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
      funext fun _ ↦ cVec2_eq_smul _ _
    rw [show (fun q : EuclideanSpace ℝ (Fin 3) ↦ Btilde (cVec2 (q 0) (q 1))) =
        Btilde ∘ fun q : EuclideanSpace ℝ (Fin 3) ↦ cVec2 (q 0) (q 1) from rfl, harg2]
    exact (hBt.of_le (by simp)).comp (by fun_prop)
  have hEq : cMetricB0Core A M j A₀ Btilde = fun q ↦
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q *
        (∫ s in Set.Ioc (0 : ℝ) 1, K q s) + Btilde (cVec2 (q 0) (q 1)) := by
    funext q
    simp only [cMetricB0Core, EuclideanSpace.coe_proj]
    congr 1
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hch := intervalIntegral.smul_integral_comp_mul_left
      (fun ϕ ↦ (2 * A * M * q 1 ^ 3 + q 1 ^ 2 - 1) *
          fderiv ℝ A₀ (cVec3 (q 0) (q 1) ϕ) (EuclideanSpace.single j (1 : ℝ)) +
        (3 * A * M * q 1 ^ 2 + q 1) * A₀ (cVec3 (q 0) (q 1) ϕ)) (q 2)
      (a := (0 : ℝ)) (b := 1)
    simp only [smul_eq_mul, mul_zero, mul_one] at hch
    exact hch.symm
  rw [hEq]
  exact ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.mul
    hInt).add hBt_cd

private theorem contDiff_cMetricB0Fun (A M : ℝ) {A₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hA₀ : ContDiff ℝ ∞ A₀) {Btilde : EuclideanSpace ℝ (Fin 2) → ℝ} (hBt : ContDiff ℝ ∞ Btilde) :
    ContDiff ℝ ∞ (cMetricB0Fun A M A₀ Btilde) :=
  contDiff_cMetricB0Core A M 1 hA₀ hBt

private theorem cMetric_betaCoord_contDiffOn {A M y₁ y₂ : ℝ}
    (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η) :
    ContDiffOn ℝ ∞ (fun q : ℝ4 ↦ cVec3 (q 0 - cMetricBetaI A M y₁ y₂ (q 2)) (q 1) (q 3))
      (cMetricSubdomain A M y₁ y₂) := by
  rw [show (fun q : ℝ4 ↦ cVec3 (q 0 - cMetricBetaI A M y₁ y₂ (q 2)) (q 1) (q 3)) = fun q ↦
      (q 0 - cMetricBetaI A M y₁ y₂ (q 2)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (EuclideanSpace.proj 1 : ℝ4 →L[ℝ] ℝ) q • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (EuclideanSpace.proj 3 : ℝ4 →L[ℝ] ℝ) q • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) from
    funext fun q ↦ cVec3_eq_smul _ _ _]
  exact (((cMetricBeta_contDiffOn hH).smul contDiffOn_const).add
    ((EuclideanSpace.proj 1 : ℝ4 →L[ℝ] ℝ).contDiff.contDiffOn.smul contDiffOn_const)).add
    ((EuclideanSpace.proj 3 : ℝ4 →L[ℝ] ℝ).contDiff.contDiffOn.smul contDiffOn_const)

private theorem cMetric_wave3_t_add_H_y {A M y₁ y₂ : ℝ}
    (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η) {F₃ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF₃ : ContDiff ℝ ∞ F₃) (p : cMetricSubdomain A M y₁ y₂) :
    let F₀ : ℝ4 → ℝ := fun q ↦ F₃ (cVec3 (q 0 - cMetricBetaI A M y₁ y₂ (q 2)) (q 1) (q 3))
    DifferentiableAt ℝ F₀ p.1 ∧
    fderiv ℝ F₀ p.1 (EuclideanSpace.single 0 1) +
      cMetricH A M (p.1 2) * fderiv ℝ F₀ p.1 (EuclideanSpace.single 2 1) = 0 := by
  intro F₀
  have hF₀_cd : ContDiffOn ℝ ∞ F₀ (cMetricSubdomain A M y₁ y₂) :=
    hF₃.comp_contDiffOn (cMetric_betaCoord_contDiffOn hH)
  have hF₀_d : DifferentiableAt ℝ F₀ p.1 :=
    (hF₀_cd.differentiableOn (by simp) p.1 p.2).differentiableAt
      ((cMetricSubdomain A M y₁ y₂).isOpen.mem_nhds p.2)
  have hF3_d : DifferentiableAt ℝ F₃ (cVec3 (cMetricBeta A M y₁ y₂ p) (p.1 1) (p.1 3)) :=
    hF₃.differentiable (by simp) _
  obtain ⟨_, hβp⟩ := cMetricBeta_fderiv hH p
  have hβ0 : HasDerivAt (fun τ : ℝ ↦ (p.1 + τ • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 0 -
      cMetricBetaI A M y₁ y₂ ((p.1 + τ • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) 2)) 1 0 := by
    simpa only [Matrix.cons_val_zero] using hβp 0
  have hβ2 : HasDerivAt (fun τ : ℝ ↦ (p.1 + τ • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 0 -
      cMetricBetaI A M y₁ y₂ ((p.1 + τ • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) 2))
      (-(cMetricH A M (p.1 2))⁻¹) 0 := by
    simpa only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using hβp 2
  let c₀ : EuclideanSpace ℝ (Fin 3) :=
    p.1 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      p.1 3 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hpart (i : Fin 4) (hi : i = 0 ∨ i = 2) (d : ℝ)
      (hd : HasDerivAt (fun τ : ℝ ↦ (p.1 + τ • EuclideanSpace.single i (1 : ℝ)) 0 -
        cMetricBetaI A M y₁ y₂ ((p.1 + τ • EuclideanSpace.single i (1 : ℝ)) 2)) d 0) :
      HasDerivAt (fun τ : ℝ ↦ F₀ (p.1 + τ • EuclideanSpace.single i (1 : ℝ)))
        (d * fderiv ℝ F₃ (cVec3 (cMetricBeta A M y₁ y₂ p) (p.1 1) (p.1 3))
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 := by
    have hl : HasDerivAt (fun τ : ℝ ↦ cVec3 ((p.1 + τ • EuclideanSpace.single i (1 : ℝ)) 0 -
        cMetricBetaI A M y₁ y₂ ((p.1 + τ • EuclideanSpace.single i (1 : ℝ)) 2))
        ((p.1 + τ • EuclideanSpace.single i (1 : ℝ)) 1)
        ((p.1 + τ • EuclideanSpace.single i (1 : ℝ)) 3))
        (d • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 := by
      have heq : (fun τ : ℝ ↦ cVec3 ((p.1 + τ • EuclideanSpace.single i (1 : ℝ)) 0 -
          cMetricBetaI A M y₁ y₂ ((p.1 + τ • EuclideanSpace.single i (1 : ℝ)) 2))
          ((p.1 + τ • EuclideanSpace.single i (1 : ℝ)) 1)
          ((p.1 + τ • EuclideanSpace.single i (1 : ℝ)) 3)) =
          fun τ : ℝ ↦ ((p.1 + τ • EuclideanSpace.single i (1 : ℝ)) 0 -
            cMetricBetaI A M y₁ y₂ ((p.1 + τ • EuclideanSpace.single i (1 : ℝ)) 2)) •
              EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + c₀ := by
        funext τ; rw [cVec3_eq_smul, add_assoc]; rcases hi with rfl | rfl <;> simp [c₀]
      rw [heq]
      exact (hd.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add_const c₀
    have hc := hF3_d.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
      (by simp [cVec3, cMetricBeta, cMetricBetaI])
    convert hc
    · rfl
    · simp only [map_smul, smul_eq_mul]
  rw [(hasDerivAt_coord_add hF₀_d 0).unique
      ((hpart 0 (Or.inl rfl) 1 hβ0).congr_deriv (one_mul _)),
    (hasDerivAt_coord_add hF₀_d 2).unique (hpart 2 (Or.inr rfl) _ hβ2)]
  have hHp : cMetricH A M (p.1 2) ≠ 0 := (hH _ p.2.2).ne'
  refine ⟨hF₀_d, by field_simp [hHp]; ring⟩

private theorem cMetric_xy_contMDiff (A M y₁ y₂ : ℝ) :
    ContMDiff I4 𝓘(ℝ, ℝ) ∞ (fun q : cMetricSubdomain A M y₁ y₂ ↦ q.1 1 + q.1 2) :=
  ((EuclideanSpace.proj 1 : ℝ4 →L[ℝ] ℝ).contMDiff.add
    (EuclideanSpace.proj 2 : ℝ4 →L[ℝ] ℝ).contMDiff).comp contMDiff_subtype_val

private theorem cMetric_betaCoord_contMDiff {A M y₁ y₂ : ℝ}
    (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η) :
    ContMDiff I4 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun q : cMetricSubdomain A M y₁ y₂ ↦ cVec3 (cMetricBeta A M y₁ y₂ q) (q.1 1) (q.1 3)) :=
  (contMDiffOn_iff_contDiffOn.mpr (cMetric_betaCoord_contDiffOn hH)).comp_contMDiff
    contMDiff_subtype_val fun q ↦ q.2

private theorem cMetric_coord3_contMDiff {A M y₁ y₂ : ℝ}
    (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η)
    {F₃ : EuclideanSpace ℝ (Fin 3) → ℝ} (hF₃ : ContDiff ℝ ∞ F₃) :
    ContMDiff I4 𝓘(ℝ, ℝ) ∞
      (fun q : cMetricSubdomain A M y₁ y₂ ↦
        F₃ (cVec3 (cMetricBeta A M y₁ y₂ q) (q.1 1) (q.1 3))) :=
  hF₃.contMDiff.comp (cMetric_betaCoord_contMDiff hH)

private theorem cMetricA0_contMDiff {A M y₁ y₂ : ℝ}
    (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η)
    {A₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hA₀ : ContDiff ℝ ∞ A₀) :
    ContMDiff I4 𝓘(ℝ, ℝ) ∞ (cMetricA0 A M y₁ y₂ A₀) :=
  cMetric_coord3_contMDiff hH hA₀

private theorem cMetricB0_contMDiff {A M y₁ y₂ : ℝ}
    (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η)
    {A₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hA₀ : ContDiff ℝ ∞ A₀)
    {Btilde : EuclideanSpace ℝ (Fin 2) → ℝ} (hBt : ContDiff ℝ ∞ Btilde) :
    ContMDiff I4 𝓘(ℝ, ℝ) ∞ (cMetricB0 A M y₁ y₂ A₀ Btilde) :=
  cMetric_coord3_contMDiff hH (contDiff_cMetricB0Fun A M hA₀ hBt)

private theorem cMetric_xy_mul_contMDiff (A M y₁ y₂ : ℝ)
    {f : cMetricSubdomain A M y₁ y₂ → ℝ} (hf : ContMDiff I4 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff I4 𝓘(ℝ, ℝ) ∞ (fun q : cMetricSubdomain A M y₁ y₂ ↦ (q.1 1 + q.1 2) * f q) :=
  (cMetric_xy_contMDiff A M y₁ y₂).mul hf

private theorem cMetric_neg_xy_mul_contMDiff (A M y₁ y₂ : ℝ)
    {f : cMetricSubdomain A M y₁ y₂ → ℝ} (hf : ContMDiff I4 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff I4 𝓘(ℝ, ℝ) ∞ (fun q : cMetricSubdomain A M y₁ y₂ ↦ -(q.1 1 + q.1 2) * f q) :=
  (cMetric_xy_contMDiff A M y₁ y₂).neg.mul hf

private theorem cMetric_section_lincomb_contMDiff {U : Opens ℝ4}
    {f₁ f₂ : U → ℝ} (hf₁ : ContMDiff I4 𝓘(ℝ, ℝ) ∞ f₁) (hf₂ : ContMDiff I4 𝓘(ℝ, ℝ) ∞ f₂)
    (s₁ s₂ : Cₛ^∞⟮I4; ℝ4, fun q : U ↦ TangentSpace I4 q⟯) :
    ContMDiff I4 ((I4).prod I4) ∞
      (fun x : U ↦ (⟨x, f₁ x • s₁ x + f₂ x • s₂ x⟩ :
        TotalSpace ℝ4 (fun q : U ↦ TangentSpace I4 q))) :=
  (hf₁.smul_section s₁.contMDiff).add_section (hf₂.smul_section s₂.contMDiff)

private def cMetricFieldFormOf (A M : ℝ) (hA : A ≠ 0) (y₁ y₂ : ℝ)
    (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η)
    (A₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (hA₀ : ContDiff ℝ ∞ A₀)
    (B₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (hB₀ : ContDiff ℝ ∞ B₀) :
    SmoothForm I4 (cMetricSubdomain A M y₁ y₂) ℝ 2 :=
  let U := cMetricSubdomain A M y₁ y₂
  let hsub := cMetricSubdomain_subset A M y₁ y₂
  let g := cMetricOn U A M hA hsub
  let fA : C^∞⟮I4, U; ℝ⟯ :=
    ⟨fun q ↦ (q.1 1 + q.1 2) * cMetricA0 A M y₁ y₂ A₀ q,
      cMetric_xy_mul_contMDiff A M y₁ y₂ (cMetricA0_contMDiff hH hA₀)⟩
  let fB : C^∞⟮I4, U; ℝ⟯ :=
    ⟨fun q ↦ (q.1 1 + q.1 2) * B₀ (cVec3 (cMetricBeta A M y₁ y₂ q) (q.1 1) (q.1 3)),
      cMetric_xy_mul_contMDiff A M y₁ y₂ (cMetric_coord3_contMDiff hH hB₀)⟩
  SmoothForm.funSMulₗ fA
      (SmoothForm.wedge (flatForm g (cMetricLOn U A M hsub))
        (flatForm g (cMetricAlphaOn U A M hsub))) +
    SmoothForm.funSMulₗ fB
      (SmoothForm.wedge (flatForm g (cMetricLOn U A M hsub))
        (flatForm g (cMetricSOn U A M hsub)))

private theorem cMetricFieldFormOf_apply (A M : ℝ) (hA : A ≠ 0) (y₁ y₂ : ℝ)
    (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η)
    (A₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (hA₀ : ContDiff ℝ ∞ A₀)
    (B₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (hB₀ : ContDiff ℝ ∞ B₀)
    (p : cMetricSubdomain A M y₁ y₂) (v w : TangentSpace I4 p) :
    let U := cMetricSubdomain A M y₁ y₂
    let tv := tangentCoordEquiv U p v
    let tw := tangentCoordEquiv U p w
    let Gx := Real.sqrt (cMetricG A M (p.1 1))
    let Hy := cMetricH A M (p.1 2)
    let A0p := cMetricA0 A M y₁ y₂ A₀ p
    let B0p := B₀ (cVec3 (cMetricBeta A M y₁ y₂ p) (p.1 1) (p.1 3))
    (cMetricFieldFormOf A M hA y₁ y₂ hH A₀ hA₀ B₀ hB₀).1 p ![v, w] =
      ((-tv 0 / A ^ 2 + tv 2 / (A ^ 2 * Hy)) *
          (-(A0p * Gx / A) * tw 3 + (B0p / (A * Gx)) * tw 1) -
        (-tw 0 / A ^ 2 + tw 2 / (A ^ 2 * Hy)) *
          (-(A0p * Gx / A) * tv 3 + (B0p / (A * Gx)) * tv 1)) := by
  intro U tv tw Gx Hy A0p B0p
  obtain ⟨hr, hG⟩ := cMetricDomain_nondeg hA (cMetricSubdomain_subset A M y₁ y₂ p.2)
  have hHy : Hy ≠ 0 := (hH _ p.2.2).ne'
  have hsG : Gx ≠ 0 := Real.sqrt_ne_zero'.mpr hG
  have hsq : Gx ^ 2 = cMetricG A M (p.1 1) := Real.sq_sqrt hG.le
  dsimp only [cMetricFieldFormOf]
  erw [SmoothForm.add_toRoughForm]
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply]
  erw [SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ]
  simp only [ContinuousAlternatingMap.smul_apply, SmoothForm.wedge_apply_one_one,
    flatForm_apply, cMetricOn_diag_apply, cMetricLOn_coord_apply, cMetricAlphaOn_coord_apply,
    cMetricSOn_coord_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ContMDiffMap.coeFn_mk,
    smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add]
  dsimp only [U, tv, tw, Gx, Hy, A0p, B0p] at hHy hsG hsq ⊢
  generalize Real.sqrt (cMetricG A M (p.1 1)) = sG at hsG hsq ⊢
  rw [← hsq]; field_simp [hA, hr, hsG, hHy]; ring

/-- Smooth 2-form $F = (x + y)\,\bigl(l^\flat \wedge (A_0(\beta, x, \varphi)\,\alpha^\flat +
B_0(\beta, x, \varphi)\,s^\flat)\bigr)$ on `cMetricSubdomain A M y₁ y₂`. -/
def cMetricFieldForm (A M : ℝ) (hA : A ≠ 0) (y₁ y₂ : ℝ)
    (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η)
    (A₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (hA₀ : ContDiff ℝ ∞ A₀)
    (Btilde : EuclideanSpace ℝ (Fin 2) → ℝ) (hBt : ContDiff ℝ ∞ Btilde) :
    SmoothForm I4 (cMetricSubdomain A M y₁ y₂) ℝ 2 :=
  cMetricFieldFormOf A M hA y₁ y₂ hH A₀ hA₀ (cMetricB0Fun A M A₀ Btilde)
    (contDiff_cMetricB0Fun A M hA₀ hBt)

/-- Coordinate evaluation of `cMetricFieldForm` on arbitrary tangent vectors `(v, w)`. -/
theorem cMetricFieldForm_apply (A M : ℝ) (hA : A ≠ 0) (y₁ y₂ : ℝ)
    (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η)
    (A₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (hA₀ : ContDiff ℝ ∞ A₀)
    (Btilde : EuclideanSpace ℝ (Fin 2) → ℝ) (hBt : ContDiff ℝ ∞ Btilde)
    (p : cMetricSubdomain A M y₁ y₂) (v w : TangentSpace I4 p) :
    let U := cMetricSubdomain A M y₁ y₂
    let tv := tangentCoordEquiv U p v
    let tw := tangentCoordEquiv U p w
    let Gx := Real.sqrt (cMetricG A M (p.1 1))
    let Hy := cMetricH A M (p.1 2)
    let A0p := cMetricA0 A M y₁ y₂ A₀ p
    let B0p := cMetricB0 A M y₁ y₂ A₀ Btilde p
    (cMetricFieldForm A M hA y₁ y₂ hH A₀ hA₀ Btilde hBt).1 p ![v, w] =
      ((-tv 0 / A ^ 2 + tv 2 / (A ^ 2 * Hy)) *
          (-(A0p * Gx / A) * tw 3 + (B0p / (A * Gx)) * tw 1) -
        (-tw 0 / A ^ 2 + tw 2 / (A ^ 2 * Hy)) *
          (-(A0p * Gx / A) * tv 3 + (B0p / (A * Gx)) * tv 1)) := by
  intro U tv tw Gx Hy A0p B0p
  exact cMetricFieldFormOf_apply A M hA y₁ y₂ hH A₀ hA₀ (cMetricB0Fun A M A₀ Btilde)
    (contDiff_cMetricB0Fun A M hA₀ hBt) p v w

/-- The repaired C-metric 2-form `cMetricFieldForm` is closed ($dF = 0$). -/
theorem cMetricFieldForm_isClosed (A M : ℝ) (hA : A ≠ 0) (y₁ y₂ : ℝ)
    (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η)
    (A₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (hA₀ : ContDiff ℝ ∞ A₀)
    (Btilde : EuclideanSpace ℝ (Fin 2) → ℝ) (hBt : ContDiff ℝ ∞ Btilde) :
    (cMetricFieldForm A M hA y₁ y₂ hH A₀ hA₀ Btilde hBt).IsClosed := by
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
  intro p
  let U := cMetricSubdomain A M y₁ y₂
  let F := cMetricFieldForm A M hA y₁ y₂ hH A₀ hA₀ Btilde hBt
  let β_fn : ℝ4 → ℝ := fun q ↦ q 0 - cMetricBetaI A M y₁ y₂ (q 2)
  let A_fn : ℝ4 → ℝ := fun q ↦ A₀ (cVec3 (β_fn q) (q 1) (q 3))
  let B_fn : ℝ4 → ℝ := fun q ↦ cMetricB0Fun A M A₀ Btilde (cVec3 (β_fn q) (q 1) (q 3))
  have hBfun := contDiff_cMetricB0Fun A M hA₀ hBt
  obtain ⟨hAd, hAtHy⟩ := cMetric_wave3_t_add_H_y hH hA₀ p
  obtain ⟨hBd, hBtHy⟩ := cMetric_wave3_t_add_H_y hH hBfun p
  have hG : 0 < cMetricG A M (p.1 1) :=
    (cMetricDomain_nondeg hA (cMetricSubdomain_subset A M y₁ y₂ p.2)).2
  have hHy : 0 < cMetricH A M (p.1 2) := hH _ p.2.2
  have hsG_ne : Real.sqrt (cMetricG A M (p.1 1)) ≠ 0 := Real.sqrt_ne_zero'.mpr hG
  have hsq : Real.sqrt (cMetricG A M (p.1 1)) ^ 2 = cMetricG A M (p.1 1) := Real.sq_sqrt hG.le
  have hp1 : DifferentiableAt ℝ (fun q : ℝ4 ↦ q 1) p.1 :=
    (EuclideanSpace.proj 1 : ℝ4 →L[ℝ] ℝ).differentiableAt
  have hp2 : DifferentiableAt ℝ (fun q : ℝ4 ↦ q 2) p.1 :=
    (EuclideanSpace.proj 2 : ℝ4 →L[ℝ] ℝ).differentiableAt
  have hG_at : DifferentiableAt ℝ (fun q : ℝ4 ↦ cMetricG A M (q 1)) p.1 :=
    (hasDerivAt_cMetricG A M (p.1 1)).differentiableAt.comp p.1 hp1
  have hH_at : DifferentiableAt ℝ (fun q : ℝ4 ↦ cMetricH A M (q 2)) p.1 :=
    (hasDerivAt_cMetricH A M (p.1 2)).differentiableAt.comp p.1 hp2
  have hsqG_at : DifferentiableAt ℝ (fun q : ℝ4 ↦ Real.sqrt (cMetricG A M (q 1))) p.1 :=
    ((Real.contDiffAt_sqrt (n := ∞) hG.ne').differentiableAt (by simp)).comp p.1 hG_at
  have hAx : fderiv ℝ A_fn p.1 (EuclideanSpace.single 1 1) =
      fderiv ℝ A₀ (cVec3 (β_fn p.1) (p.1 1) (p.1 3)) (EuclideanSpace.single 1 1) := by
    have hl : HasDerivAt (fun τ : ℝ ↦ cVec3 (β_fn p.1) (p.1 1 + τ) (p.1 3))
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 := by
      let c₀ : EuclideanSpace ℝ (Fin 3) :=
        β_fn p.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          p.1 3 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
      have heq : (fun τ : ℝ ↦ cVec3 (β_fn p.1) (p.1 1 + τ) (p.1 3)) = fun τ : ℝ ↦
          (p.1 1 + τ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) + c₀ := by
        funext τ; rw [cVec3_eq_smul]; dsimp only [c₀]; abel
      rw [heq]
      have hd : HasDerivAt (fun τ : ℝ ↦ p.1 1 + τ) (0 + 1) 0 :=
        (hasDerivAt_const (0 : ℝ) (p.1 1)).add (hasDerivAt_id (0 : ℝ))
      simpa using (hd.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).add_const c₀
    have hc := (hA₀.differentiable (by simp)
      (cVec3 (β_fn p.1) (p.1 1) (p.1 3))).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
      (by simp [cVec3])
    exact (hasDerivAt_coord_add hAd 1).unique
      (hc.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp [β_fn]))
  have hBφ : fderiv ℝ B_fn p.1 (EuclideanSpace.single 3 1) =
      (2 * A * M * p.1 1 ^ 3 + p.1 1 ^ 2 - 1) *
          fderiv ℝ A₀ (cVec3 (β_fn p.1) (p.1 1) (p.1 3)) (EuclideanSpace.single 1 1) +
        (3 * A * M * p.1 1 ^ 2 + p.1 1) * A_fn p.1 := by
    let g_φ : ℝ → ℝ := fun ϕ ↦ (2 * A * M * p.1 1 ^ 3 + p.1 1 ^ 2 - 1) *
        fderiv ℝ A₀ (cVec3 (β_fn p.1) (p.1 1) ϕ) (EuclideanSpace.single 1 1) +
      (3 * A * M * p.1 1 ^ 2 + p.1 1) * A₀ (cVec3 (β_fn p.1) (p.1 1) ϕ)
    have hcont : Continuous g_φ := by
      have hA' := (ContDiff.fderiv_right hA₀ (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply
        (contDiff_const (c := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
      have hl : ContDiff ℝ ∞ (fun ϕ : ℝ ↦ cVec3 (β_fn p.1) (p.1 1) ϕ) := by
        rw [show (fun ϕ : ℝ ↦ cVec3 (β_fn p.1) (p.1 1) ϕ) = fun ϕ ↦
            β_fn p.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
              p.1 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
              ϕ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) from
            funext fun ϕ ↦ cVec3_eq_smul _ _ _]
        exact contDiff_const.add (contDiff_id.smul contDiff_const)
      exact ((contDiff_const.mul (hA'.comp hl)).add
        (contDiff_const.mul (hA₀.comp hl))).continuous
    have hint := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := p.1 3)
      (hcont.intervalIntegrable _ _) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    have hlin : HasDerivAt (fun τ : ℝ ↦ p.1 3 + τ) 1 0 :=
      ((hasDerivAt_const (0 : ℝ) (p.1 3)).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
    have hint' : HasDerivAt (fun u : ℝ ↦ ∫ ϕ in (0 : ℝ)..u, g_φ ϕ) (g_φ (p.1 3 + 0))
        (p.1 3 + 0) := by
      simpa only [add_zero] using hint
    have hftc : HasDerivAt (fun τ : ℝ ↦ ∫ ϕ in (0 : ℝ)..p.1 3 + τ, g_φ ϕ) (g_φ (p.1 3)) 0 := by
      simpa only [Function.comp_def, mul_one, add_zero] using hint'.comp (0 : ℝ) hlin
    have heq : (fun τ ↦ B_fn (p.1 + τ • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))) =
        fun τ ↦ (∫ ϕ in (0 : ℝ)..p.1 3 + τ, g_φ ϕ) + Btilde (cVec2 (β_fn p.1) (p.1 1)) := by
      funext τ
      simp [B_fn, β_fn, cMetricB0Fun, cMetricB0Core, g_φ, cVec3, cVec2,
        PiLp.toLp_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    simpa [g_φ, A_fn] using (hasDerivAt_coord_add hBd 3).unique
      ((hftc.add_const (Btilde (cVec2 (β_fn p.1) (p.1 1)))).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ congrFun heq τ))
  have hF01 : ∀ q : U, F.1 q ![coordVec U 0 q, coordVec U 1 q] =
      -(B_fn q.1 / (A ^ 3 * Real.sqrt (cMetricG A M (q.1 1)))) := fun q ↦ by
    rw [cMetricFieldForm_apply]
    simp [U, coordVec_apply, cMetricB0, B_fn, β_fn, cMetricBeta, cMetricBetaI, cVec3]; ring
  have hF02 : ∀ q : U, F.1 q ![coordVec U 0 q, coordVec U 2 q] = 0 := fun q ↦ by
    rw [cMetricFieldForm_apply]; simp [U, coordVec_apply]
  have hF03 : ∀ q : U, F.1 q ![coordVec U 0 q, coordVec U 3 q] =
      A_fn q.1 * Real.sqrt (cMetricG A M (q.1 1)) / A ^ 3 := fun q ↦ by
    rw [cMetricFieldForm_apply]
    simp [U, coordVec_apply, cMetricA0, A_fn, β_fn, cMetricBeta, cMetricBetaI, cVec3]; ring
  have hF12 : ∀ q : U, F.1 q ![coordVec U 1 q, coordVec U 2 q] =
      -(B_fn q.1 / (A ^ 3 * Real.sqrt (cMetricG A M (q.1 1)) * cMetricH A M (q.1 2))) :=
    fun q ↦ by
      rw [cMetricFieldForm_apply]
      simp [U, coordVec_apply, cMetricB0, B_fn, β_fn, cMetricBeta, cMetricBetaI, cVec3]; ring
  have hF13 : ∀ q : U, F.1 q ![coordVec U 1 q, coordVec U 3 q] = 0 := fun q ↦ by
    rw [cMetricFieldForm_apply]; simp [U, coordVec_apply]
  have hF23 : ∀ q : U, F.1 q ![coordVec U 2 q, coordVec U 3 q] =
      -(A_fn q.1 * Real.sqrt (cMetricG A M (q.1 1)) / (A ^ 3 * cMetricH A M (q.1 2))) :=
    fun q ↦ by
      rw [cMetricFieldForm_apply]
      simp [U, coordVec_apply, cMetricA0, A_fn, β_fn, cMetricBeta, cMetricBetaI, cVec3]; ring
  have hF01_d : DifferentiableAt ℝ
      (fun q ↦ -(B_fn q / (A ^ 3 * Real.sqrt (cMetricG A M (q 1))))) p.1 :=
    (differentiableAt_fun_div hBd ((differentiableAt_const (A ^ 3)).fun_mul hsqG_at)
      (mul_ne_zero (pow_ne_zero 3 hA) hsG_ne)).fun_neg
  have hF03_d : DifferentiableAt ℝ
      (fun q ↦ A_fn q * Real.sqrt (cMetricG A M (q 1)) / A ^ 3) p.1 :=
    differentiableAt_fun_div (hAd.fun_mul hsqG_at) (differentiableAt_const (A ^ 3))
      (pow_ne_zero 3 hA)
  have hF12_d : DifferentiableAt ℝ (fun q ↦
      -(B_fn q / (A ^ 3 * Real.sqrt (cMetricG A M (q 1)) * cMetricH A M (q 2)))) p.1 :=
    (differentiableAt_fun_div hBd
      (((differentiableAt_const (A ^ 3)).fun_mul hsqG_at).fun_mul hH_at)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hA) hsG_ne) hHy.ne')).fun_neg
  have hF23_d : DifferentiableAt ℝ (fun q ↦
      -(A_fn q * Real.sqrt (cMetricG A M (q 1)) / (A ^ 3 * cMetricH A M (q 2)))) p.1 :=
    (differentiableAt_fun_div (hAd.fun_mul hsqG_at)
      ((differentiableAt_const (A ^ 3)).fun_mul hH_at)
      (mul_ne_zero (pow_ne_zero 3 hA) hHy.ne')).fun_neg
  have hsq_x : HasDerivAt (fun τ : ℝ ↦ Real.sqrt (cMetricG A M (p.1 1 + τ)))
      ((-p.1 1 - 3 * A * M * p.1 1 ^ 2) / Real.sqrt (cMetricG A M (p.1 1))) 0 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ p.1 1 + τ) 1 0 :=
      ((hasDerivAt_const (0 : ℝ) (p.1 1)).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
    have hGx0 := (hasDerivAt_cMetricG A M (p.1 1)).comp_of_eq (0 : ℝ) h1 (add_zero _).symm
    have hGx : HasDerivAt (fun τ : ℝ ↦ cMetricG A M (p.1 1 + τ))
        (-2 * p.1 1 - 6 * A * M * p.1 1 ^ 2) 0 := by
      convert hGx0.congr_deriv (mul_one _); rfl
    exact (hGx.sqrt (by simpa only [add_zero] using hG.ne')).congr_deriv
      (by simp only [add_zero]; field_simp [hsG_ne]; ring)
  have hAx_d : HasDerivAt (fun τ : ℝ ↦ A_fn (p.1 + τ • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)))
      (fderiv ℝ A_fn p.1 (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))) 0 :=
    hasDerivAt_coord_add hAd 1
  have hB0_const (i : Fin 4) (hi : i ≠ 1) :
      fderiv ℝ (fun q ↦ -(B_fn q / (A ^ 3 * Real.sqrt (cMetricG A M (q 1))))) p.1
        (EuclideanSpace.single i 1) =
        -(fderiv ℝ B_fn p.1 (EuclideanSpace.single i 1) /
          (A ^ 3 * Real.sqrt (cMetricG A M (p.1 1)))) :=
    (hasDerivAt_coord_add hF01_d i).unique
      ((((hasDerivAt_coord_add hBd i).div_const
        (A ^ 3 * Real.sqrt (cMetricG A M (p.1 1)))).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by simp [B_fn, β_fn, Ne.symm hi]))
  have hB12_const (i : Fin 4) (hi : i = 0 ∨ i = 3) :
      fderiv ℝ (fun q ↦
        -(B_fn q / (A ^ 3 * Real.sqrt (cMetricG A M (q 1)) * cMetricH A M (q 2)))) p.1
        (EuclideanSpace.single i 1) =
        -(fderiv ℝ B_fn p.1 (EuclideanSpace.single i 1) /
          (A ^ 3 * Real.sqrt (cMetricG A M (p.1 1)) * cMetricH A M (p.1 2))) :=
    (hasDerivAt_coord_add hF12_d i).unique
      ((((hasDerivAt_coord_add hBd i).div_const _).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by rcases hi with rfl | rfl <;> simp [B_fn, β_fn]))
  have hA03_y : fderiv ℝ (fun q ↦ A_fn q * Real.sqrt (cMetricG A M (q 1)) / A ^ 3) p.1
      (EuclideanSpace.single 2 1) =
      fderiv ℝ A_fn p.1 (EuclideanSpace.single 2 1) *
        Real.sqrt (cMetricG A M (p.1 1)) / A ^ 3 :=
    (hasDerivAt_coord_add hF03_d 2).unique
      ((((hasDerivAt_coord_add hAd 2).mul_const _).div_const _).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by simp [A_fn, β_fn]))
  have hA23_t : fderiv ℝ (fun q ↦
      -(A_fn q * Real.sqrt (cMetricG A M (q 1)) / (A ^ 3 * cMetricH A M (q 2)))) p.1
      (EuclideanSpace.single 0 1) =
      -(fderiv ℝ A_fn p.1 (EuclideanSpace.single 0 1) * Real.sqrt (cMetricG A M (p.1 1)) /
        (A ^ 3 * cMetricH A M (p.1 2))) :=
    (hasDerivAt_coord_add hF23_d 0).unique
      (((((hasDerivAt_coord_add hAd 0).mul_const _).div_const _).neg).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by simp [A_fn, β_fn]))
  have hA03_x : fderiv ℝ (fun q ↦ A_fn q * Real.sqrt (cMetricG A M (q 1)) / A ^ 3) p.1
      (EuclideanSpace.single 1 1) =
      (cMetricG A M (p.1 1) * fderiv ℝ A_fn p.1 (EuclideanSpace.single 1 1) -
        (3 * A * M * p.1 1 ^ 2 + p.1 1) * A_fn p.1) /
        (A ^ 3 * Real.sqrt (cMetricG A M (p.1 1))) := by
    have h1 : HasDerivAt (fun τ : ℝ ↦
        A_fn (p.1 + τ • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) *
          Real.sqrt (cMetricG A M ((p.1 + τ • EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) 1)) /
            A ^ 3) _ 0 :=
      ((hAx_d.mul hsq_x).div_const (A ^ 3)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ : ℝ ↦ by simp)
    rw [(hasDerivAt_coord_add hF03_d 1).unique h1]
    simp only [zero_smul, add_zero]
    generalize Real.sqrt (cMetricG A M (p.1 1)) = sG at hsG_ne hsq ⊢
    rw [← hsq]; field_simp [hA, hsG_ne]; ring
  have hA23_x : fderiv ℝ (fun q ↦
      -(A_fn q * Real.sqrt (cMetricG A M (q 1)) / (A ^ 3 * cMetricH A M (q 2)))) p.1
      (EuclideanSpace.single 1 1) =
      -((cMetricG A M (p.1 1) * fderiv ℝ A_fn p.1 (EuclideanSpace.single 1 1) -
          (3 * A * M * p.1 1 ^ 2 + p.1 1) * A_fn p.1) /
        (A ^ 3 * Real.sqrt (cMetricG A M (p.1 1)) * cMetricH A M (p.1 2))) := by
    have h1 := ((hasDerivAt_coord_add hF03_d 1).div_const (cMetricH A M (p.1 2))).neg
    rw [(hasDerivAt_coord_add hF23_d 1).unique
        (h1.congr_of_eventuallyEq (Eventually.of_forall fun τ : ℝ ↦ by simp [div_div])),
      hA03_x, div_div]
  have hsG' : Real.sqrt (1 - p.1 1 ^ 2 - 2 * A * M * p.1 1 ^ 3) ≠ 0 := by
    rw [← cMetricG_def]; exact hsG_ne
  refine mextDeriv_eq_zero_of_coordVec_sorted U F p ?_ ?_ ?_ ?_
  · rw [mextDeriv_apply_coordVec U F p 0 1 2 hF12 hF02 hF01 hF12_d (differentiableAt_const _)
      hF01_d, hB12_const 0 (Or.inl rfl), hB0_const 2 (by decide), fderiv_const_apply,
      zero_apply]
    have hBt' : fderiv ℝ B_fn p.1 (EuclideanSpace.single 0 1) +
        cMetricH A M (p.1 2) * fderiv ℝ B_fn p.1 (EuclideanSpace.single 2 1) = 0 := by
      dsimp only [B_fn, β_fn]; exact hBtHy
    field_simp [hA, hsG_ne, hHy.ne']; linear_combination -hBt'
  · rw [mextDeriv_apply_coordVec U F p 0 1 3 hF13 hF03 hF01 (differentiableAt_const _) hF03_d
      hF01_d, hA03_x, hB0_const 3 (by decide), hBφ, hAx, fderiv_const_apply,
      zero_apply, cMetricG_def]
    field_simp [hA, hsG']; ring
  · rw [mextDeriv_apply_coordVec U F p 0 2 3 hF23 hF03 hF02 hF23_d hF03_d
      (differentiableAt_const _), hA23_t, hA03_y, fderiv_const_apply, zero_apply]
    have hAt' : fderiv ℝ A_fn p.1 (EuclideanSpace.single 0 1) +
        cMetricH A M (p.1 2) * fderiv ℝ A_fn p.1 (EuclideanSpace.single 2 1) = 0 := by
      dsimp only [A_fn, β_fn]; exact hAtHy
    field_simp [hA, hsG_ne, hHy.ne']
    linear_combination -Real.sqrt (cMetricG A M (p.1 1)) * hAt'
  · rw [mextDeriv_apply_coordVec U F p 1 2 3 hF23 hF13 hF12 hF23_d (differentiableAt_const _)
      hF12_d, hA23_x, hB12_const 3 (Or.inr rfl), hBφ, hAx, fderiv_const_apply,
      zero_apply, cMetricG_def]
    field_simp [hA, hsG', hHy.ne']; ring

/-- `cMetricFieldForm` is everywhere algebraically null on `cMetricSubdomain A M y₁ y₂`. -/
theorem cMetricFieldForm_isNull (A M : ℝ) (hA : A ≠ 0) (y₁ y₂ : ℝ)
    (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η)
    (A₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (hA₀ : ContDiff ℝ ∞ A₀)
    (Btilde : EuclideanSpace ℝ (Fin 2) → ℝ) (hBt : ContDiff ℝ ∞ Btilde)
    (p : cMetricSubdomain A M y₁ y₂) :
    IsNullEMFieldAt (cMetricOn (cMetricSubdomain A M y₁ y₂) A M hA
      (cMetricSubdomain_subset A M y₁ y₂))
      (cMetricFieldForm A M hA y₁ y₂ hH A₀ hA₀ Btilde hBt) p := by
  let U := cMetricSubdomain A M y₁ y₂
  let hsub := cMetricSubdomain_subset A M y₁ y₂
  let g := cMetricOn U A M hA hsub
  let W : Cₛ^∞⟮I4; ℝ4, fun q : U ↦ TangentSpace I4 q⟯ :=
    ⟨fun q ↦ (-(q.1 1 + q.1 2) * cMetricA0 A M y₁ y₂ A₀ q) • cMetricAlphaOn U A M hsub q +
      (-(q.1 1 + q.1 2) * cMetricB0 A M y₁ y₂ A₀ Btilde q) • cMetricSOn U A M hsub q,
      cMetric_section_lincomb_contMDiff
        (cMetric_neg_xy_mul_contMDiff A M y₁ y₂ (cMetricA0_contMDiff hH hA₀))
        (cMetric_neg_xy_mul_contMDiff A M y₁ y₂ (cMetricB0_contMDiff hH hA₀ hBt))
        (cMetricAlphaOn U A M hsub) (cMetricSOn U A M hsub)⟩
  have htet := (isNullTetrad_iff _ _ _ _ _).mp (cMetricOn_isNullTetrad U A M hA hsub)
  refine isNullEMFieldAt_of_smul_wedge_flat g W (cMetricLOn U A M hsub)
    (cMetricFieldForm A M hA y₁ y₂ hH A₀ hA₀ Btilde hBt) (fun _ ↦ 1) (fun q ↦ ?_)
    (htet p).2.2.2.1 ?_
  · ext w; have hw : w = ![w 0, w 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hw, one_smul]
    dsimp only [W, g]
    rw [cMetricFieldForm_apply]
    obtain ⟨hr, hG⟩ := cMetricDomain_nondeg hA (cMetricSubdomain_subset A M y₁ y₂ q.2)
    have hHy : cMetricH A M (q.1 2) ≠ 0 := (hH _ q.2.2).ne'
    have hsG : Real.sqrt (cMetricG A M (q.1 1)) ≠ 0 := Real.sqrt_ne_zero'.mpr hG
    have hsq : Real.sqrt (cMetricG A M (q.1 1)) ^ 2 = cMetricG A M (q.1 1) := Real.sq_sqrt hG.le
    simp only [SmoothForm.wedge_apply_one_one, flatForm_apply, ContMDiffSection.coeFn_mk,
      map_add, map_smul, add_apply, smul_apply, smul_eq_mul, cMetricOn_diag_apply,
      cMetricAlphaOn_coord_apply, cMetricSOn_coord_apply, cMetricLOn_coord_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, zero_add]
    generalize Real.sqrt (cMetricG A M (q.1 1)) = sG at hsG hsq ⊢
    rw [← hsq]; field_simp [hA, hr, hsG, hHy]; ring
  · dsimp only [W]
    have hgsl :
        g.toContMDiffSection p (cMetricSOn U A M hsub p) (cMetricLOn U A M hsub p) = 0 :=
      (htet p).2.2.2.2.2.1
    simp only [ContMDiffSection.coeFn_mk, map_add, add_apply, map_smul, smul_apply, smul_eq_mul,
      (g.apply_comm p _ _).trans (htet p).2.2.2.2.2.2.2.2.1, hgsl]
    ring

private theorem cMetric_mvfderiv_neg_xy_mul_l {A M y₁ y₂ : ℝ}
    (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η)
    {F₃ : EuclideanSpace ℝ (Fin 3) → ℝ} (hF₃ : ContDiff ℝ ∞ F₃)
    (p : cMetricSubdomain A M y₁ y₂)
    {ψ : cMetricSubdomain A M y₁ y₂ → ℝ}
    (hψ : ∀ q : cMetricSubdomain A M y₁ y₂, ψ q = -(q.1 1 + q.1 2) *
      F₃ (cVec3 (q.1 0 - cMetricBetaI A M y₁ y₂ (q.1 2)) (q.1 1) (q.1 3))) :
    mvfderiv I4 ψ p (cMetricLOn (cMetricSubdomain A M y₁ y₂) A M
      (cMetricSubdomain_subset A M y₁ y₂) p) =
      -(p.1 1 + p.1 2) ^ 2 * F₃ (cVec3 (cMetricBeta A M y₁ y₂ p) (p.1 1) (p.1 3)) := by
  let U := cMetricSubdomain A M y₁ y₂
  let G₀ : ℝ4 → ℝ := fun q ↦ -(q 1 + q 2) *
    F₃ (cVec3 (q 0 - cMetricBetaI A M y₁ y₂ (q 2)) (q 1) (q 3))
  obtain ⟨hF₀d, hFtHy⟩ := cMetric_wave3_t_add_H_y hH hF₃ p
  let F₀ : ℝ4 → ℝ := fun q ↦ F₃ (cVec3 (q 0 - cMetricBetaI A M y₁ y₂ (q 2)) (q 1) (q 3))
  have hr_d : DifferentiableAt ℝ (fun q : ℝ4 ↦ -(q 1 + q 2)) p.1 :=
    ((EuclideanSpace.proj 1 : ℝ4 →L[ℝ] ℝ).differentiableAt.add
      (EuclideanSpace.proj 2 : ℝ4 →L[ℝ] ℝ).differentiableAt).neg
  have hG₀d : DifferentiableAt ℝ G₀ p.1 := hr_d.mul hF₀d
  have h0 : fderiv ℝ G₀ p.1 (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) =
      -(p.1 1 + p.1 2) * fderiv ℝ F₀ p.1 (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) := by
    have h1 := (hasDerivAt_const (0 : ℝ) (-(p.1 1 + p.1 2))).mul (hasDerivAt_coord_add hF₀d 0)
    exact (hasDerivAt_coord_add hG₀d 0).unique
      ((h1.congr_deriv
        (by dsimp only [F₀]; simp only [zero_mul, zero_add])).congr_of_eventuallyEq
        (Eventually.of_forall fun τ : ℝ ↦ by simp [G₀]))
  have h2 : fderiv ℝ G₀ p.1 (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) =
      -F₀ p.1 - (p.1 1 + p.1 2) *
        fderiv ℝ F₀ p.1 (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) := by
    have hr2 : HasDerivAt (fun τ : ℝ ↦ -(p.1 1 + (p.1 2 + τ))) (-1) 0 :=
      ((hasDerivAt_const (0 : ℝ) (p.1 1)).add ((hasDerivAt_const (0 : ℝ) (p.1 2)).add
        (hasDerivAt_id (0 : ℝ)))).neg.congr_deriv (by ring)
    have h1 := hr2.mul (hasDerivAt_coord_add hF₀d 2)
    exact (hasDerivAt_coord_add hG₀d 2).unique
      ((h1.congr_deriv (by simp only [zero_smul, add_zero]; ring)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ : ℝ ↦ by simp [G₀]))
  rw [mvfderiv_coord_eq_sum_partial U hψ hG₀d (fun i ↦ hasDerivAt_coord_add hG₀d i)
    (cMetricLOn U A M (cMetricSubdomain_subset A M y₁ y₂) p)]
  simp only [Fin.sum_univ_four, cMetricLOn_coord_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, zero_mul, add_zero, h0, h2]
  have hHp : cMetricH A M (p.1 2) ≠ 0 := (hH _ p.2.2).ne'
  have hFt' : fderiv ℝ F₀ p.1 (EuclideanSpace.single 0 1) +
      cMetricH A M (p.1 2) * fderiv ℝ F₀ p.1 (EuclideanSpace.single 2 1) = 0 := hFtHy
  change _ = -(p.1 1 + p.1 2) ^ 2 * F₀ p.1
  field_simp [hHp]; linear_combination -(p.1 1 + p.1 2) ^ 3 * hFt'

/-- The Maxwell current vector $j^\sharp$ of `cMetricFieldForm` lies everywhere in
$\mathrm{span}\{l\}$. -/
theorem cMetricFieldForm_current_mem_span (A M : ℝ) (hA : A ≠ 0) (y₁ y₂ : ℝ)
    (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η)
    (A₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (hA₀ : ContDiff ℝ ∞ A₀)
    (Btilde : EuclideanSpace ℝ (Fin 2) → ℝ) (hBt : ContDiff ℝ ∞ Btilde)
    (p : cMetricSubdomain A M y₁ y₂) :
    let U := cMetricSubdomain A M y₁ y₂
    emCurrentVec (cMetricOn U A M hA (cMetricSubdomain_subset A M y₁ y₂))
        (cMetricOrientationOn U) finrank_euclideanSpace_fin
        (cMetricFieldForm A M hA y₁ y₂ hH A₀ hA₀ Btilde hBt) p ∈
      Submodule.span ℝ {cMetricLOn U A M (cMetricSubdomain_subset A M y₁ y₂) p} := by
  intro U
  let hsub := cMetricSubdomain_subset A M y₁ y₂
  let g := cMetricOn U A M hA hsub
  let o := cMetricOrientationOn U
  let l := cMetricLOn U A M hsub
  let s := cMetricSOn U A M hsub
  let α := cMetricAlphaOn U A M hsub
  let ψ₁ : U → ℝ := fun q ↦ -(q.1 1 + q.1 2) * cMetricA0 A M y₁ y₂ A₀ q
  let ψ₂ : U → ℝ := fun q ↦ -(q.1 1 + q.1 2) * cMetricB0 A M y₁ y₂ A₀ Btilde q
  have hψ₁ : ContMDiff I4 𝓘(ℝ, ℝ) ∞ ψ₁ :=
    cMetric_neg_xy_mul_contMDiff A M y₁ y₂ (cMetricA0_contMDiff hH hA₀)
  have hψ₂ : ContMDiff I4 𝓘(ℝ, ℝ) ∞ ψ₂ :=
    cMetric_neg_xy_mul_contMDiff A M y₁ y₂ (cMetricB0_contMDiff hH hA₀ hBt)
  let ψ₁_sm : C^∞⟮I4, U; ℝ⟯ := ⟨ψ₁, hψ₁⟩
  let ψ₂_sm : C^∞⟮I4, U; ℝ⟯ := ⟨ψ₂, hψ₂⟩
  let F₁ := SmoothForm.funSMulₗ ψ₁_sm (SmoothForm.wedge (flatForm g α) (flatForm g l))
  let F₂ := SmoothForm.funSMulₗ ψ₂_sm (SmoothForm.wedge (flatForm g s) (flatForm g l))
  let F := cMetricFieldForm A M hA y₁ y₂ hH A₀ hA₀ Btilde hBt
  have hF_eq : F = F₁ + F₂ := by
    apply Subtype.ext; funext q; ext w
    have hw : w = ![w 0, w 1] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hw]
    change F.1 q ![w 0, w 1] = F₁.1 q ![w 0, w 1] + F₂.1 q ![w 0, w 1]
    dsimp only [F, F₁, F₂, g, l, s, α]
    rw [cMetricFieldForm_apply]
    erw [SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ]
    obtain ⟨hr, hG⟩ := cMetricDomain_nondeg hA (cMetricSubdomain_subset A M y₁ y₂ q.2)
    have hHy : cMetricH A M (q.1 2) ≠ 0 := (hH _ q.2.2).ne'
    have hsG : Real.sqrt (cMetricG A M (q.1 1)) ≠ 0 := Real.sqrt_ne_zero'.mpr hG
    have hsq : Real.sqrt (cMetricG A M (q.1 1)) ^ 2 = cMetricG A M (q.1 1) := Real.sq_sqrt hG.le
    dsimp only [ψ₁_sm, ψ₂_sm]
    simp only [ψ₁, ψ₂, ContMDiffMap.coeFn_mk, ContinuousAlternatingMap.smul_apply,
      SmoothForm.wedge_apply_one_one, flatForm_apply, cMetricOn_diag_apply,
      cMetricLOn_coord_apply, cMetricAlphaOn_coord_apply, cMetricSOn_coord_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, mul_zero, zero_mul, add_zero, zero_add]
    generalize Real.sqrt (cMetricG A M (q.1 1)) = sG at hsG hsq ⊢
    rw [← hsq]; field_simp [hA, hr, hsG, hHy]; ring
  have htet := cMetricOn_isNullTetrad U A M hA hsub
  have hgeod := cMetricOn_isNullGeodesicField U A M hA hsub
  have hj := emCurrentForm_wedge_flat_tetrad_two g o finrank_euclideanSpace_fin htet hgeod
    ψ₁ ψ₂ hψ₁ hψ₂ F₁ F₂ F (fun q ↦ rough_funSMulₗ ψ₁_sm _ q)
    (fun q ↦ rough_funSMulₗ ψ₂_sm _ q) hF_eq p
  have hl_ψ1 := cMetric_mvfderiv_neg_xy_mul_l hH hA₀ p (ψ := ψ₁) fun q ↦ by
    simp [ψ₁, cMetricA0, cMetricBeta, cMetricBetaI, cVec3]
  have hl_ψ2 := cMetric_mvfderiv_neg_xy_mul_l hH (contDiff_cMetricB0Fun A M hA₀ hBt) p
    (ψ := ψ₂) fun q ↦ by
      simp [ψ₂, cMetricB0, cMetricBeta, cMetricBetaI, cVec3]
  have hcov := cMetricOn_g_nabla_l U A M hA hsub p
  have hjl : g p (emCurrentVec g o finrank_euclideanSpace_fin F p) (l p) = 0 := by
    rw [g_emCurrentVec_eq, hj.1]
  have hjα : g p (emCurrentVec g o finrank_euclideanSpace_fin F p) (α p) = 0 := by
    rw [g_emCurrentVec_eq, hj.2.1, hl_ψ1, hcov.1, hcov.2.2.1, hcov.2.2.2.2.2, add_zero,
      mul_zero, sub_zero]
    simp [ψ₁, cMetricA0, cVec3]; ring
  have hjs : g p (emCurrentVec g o finrank_euclideanSpace_fin F p) (s p) = 0 := by
    rw [g_emCurrentVec_eq, hj.2.2, hl_ψ2, hcov.2.1, hcov.2.2.2.1, hcov.2.2.2.2.1, add_zero,
      mul_zero, sub_zero]
    simp [ψ₂, cMetricB0, cVec3]; ring
  have hexp := tetrad_expand g finrank_euclideanSpace_fin htet p
    (emCurrentVec g o finrank_euclideanSpace_fin F p)
  rw [hjs, hjα, hjl] at hexp
  simp only [zero_smul, add_zero, sub_zero, zero_sub, ← neg_smul] at hexp
  rw [hexp]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- `cMetricFieldForm` is everywhere force-free on `cMetricSubdomain A M y₁ y₂`. -/
theorem cMetricFieldForm_isForceFree (A M : ℝ) (hA : A ≠ 0) (y₁ y₂ : ℝ)
    (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η)
    (A₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (hA₀ : ContDiff ℝ ∞ A₀)
    (Btilde : EuclideanSpace ℝ (Fin 2) → ℝ) (hBt : ContDiff ℝ ∞ Btilde) :
    IsForceFreeEMField (cMetricOn (cMetricSubdomain A M y₁ y₂) A M hA
      (cMetricSubdomain_subset A M y₁ y₂))
      (cMetricOrientationOn (cMetricSubdomain A M y₁ y₂)) finrank_euclideanSpace_fin
      (cMetricFieldForm A M hA y₁ y₂ hH A₀ hA₀ Btilde hBt) := by
  rw [isForceFreeEMField_iff]; intro p; rw [isForceFreeEMFieldAt_iff]; intro v
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (cMetricFieldForm_current_mem_span A M hA y₁ y₂ hH A₀ hA₀ Btilde hBt p)
  rw [← hc, cMetricFieldForm_apply]
  have hHy : cMetricH A M (p.1 2) ≠ 0 := (hH _ p.2.2).ne'
  have hsG : Real.sqrt (cMetricG A M (p.1 1)) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (cMetricDomain_nondeg hA (cMetricSubdomain_subset A M y₁ y₂ p.2)).2
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul, cMetricLOn_coord_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp [hA, hHy, hsG]; ring

private theorem cMetric_ker_finrank_eq_two {U : Opens ℝ4}
    (g : ContMDiffNondegenerateMetric (I := I4) (E := ℝ4) (M := U)) (F : SmoothForm I4 U ℝ 2)
    (p : U) (s_p l_p α_p n_p : TangentSpace I4 p)
    (htet : g p s_p s_p = 1 ∧ g p α_p α_p = 1 ∧ g p n_p l_p = -1 ∧ g p l_p l_p = 0 ∧
      g p n_p n_p = 0 ∧ g p s_p l_p = 0 ∧ g p s_p α_p = 0 ∧ g p s_p n_p = 0 ∧
      g p l_p α_p = 0 ∧ g p α_p n_p = 0)
    (w_xy a b : ℝ) (hw : w_xy ≠ 0) (hab : a ≠ 0 ∨ b ≠ 0)
    (hF : ∀ u v : TangentSpace I4 p, F.1 p ![u, v] =
      (w_xy * a) * (g p l_p u * g p α_p v - g p l_p v * g p α_p u) +
      (w_xy * b) * (g p l_p u * g p s_p v - g p l_p v * g p s_p u)) :
    Module.finrank ℝ (LinearMap.ker (F.bilinFormAt p)) = 2 := by
  let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hr2_pos : 0 < a ^ 2 + b ^ 2 := by rcases hab with ha | hb <;> positivity
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hr2_pos).ne'
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hr2_pos.le
  let sh_p : TangentSpace I4 p := (a / r) • s_p + -(b / r) • α_p
  let ah_p : TangentSpace I4 p := - -(b / r) • s_p + (a / r) • α_p
  have hunit : (a / r) ^ 2 + (-(b / r)) ^ 2 = 1 := by field_simp [hr_ne]; simp [hr_sq]
  have hrot := isNullTetradAt_orthoRotation g s_p l_p α_p n_p htet hunit
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ :
      g p sh_p sh_p = 1 ∧ g p ah_p ah_p = 1 ∧ g p n_p l_p = -1 ∧
      g p l_p l_p = 0 ∧ g p n_p n_p = 0 ∧ g p sh_p l_p = 0 ∧
      g p sh_p ah_p = 0 ∧ g p sh_p n_p = 0 ∧ g p l_p ah_p = 0 ∧
      g p ah_p n_p = 0 := hrot
  have k3' : g p l_p n_p = -1 := (g.apply_comm p l_p n_p).trans k3
  have k6' : g p l_p sh_p = 0 := (g.apply_comm p l_p sh_p).trans k6
  have k7' : g p ah_p sh_p = 0 := (g.apply_comm p ah_p sh_p).trans k7
  have k8' : g p n_p sh_p = 0 := (g.apply_comm p n_p sh_p).trans k8
  have k9' : g p ah_p l_p = 0 := (g.apply_comm p ah_p l_p).trans k9
  have k10' : g p n_p ah_p = 0 := (g.apply_comm p n_p ah_p).trans k10
  have hF_p : ∀ u v : TangentSpace I4 p, F.1 p ![u, v] =
      -w_xy * r * (g p ah_p u * g p l_p v - g p l_p u * g p ah_p v) := by
    intro u v
    rw [hF u v]
    simp only [ah_p, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, neg_neg]
    field_simp [hr_ne]; ring
  have hL : ∀ w, F.1 p ![l_p, w] = 0 := fun w ↦ by rw [hF_p, k9', k4]; ring
  have hS : ∀ w, F.1 p ![sh_p, w] = 0 := fun w ↦ by rw [hF_p, k7', k6']; ring
  have hker : LinearMap.ker (F.bilinFormAt p) = Submodule.span ℝ {l_p, sh_p} := by
    ext v
    rw [← fieldKernelSubmodule_def, mem_fieldKernelSubmodule_iff]
    constructor
    · intro hv
      have hα := hv ah_p
      have hn := hv n_p
      rw [hF_p, k2, k9] at hα
      rw [hF_p, k3', k10] at hn
      have hnrm_ne : -w_xy * r ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hw) hr_ne
      have hα' : (-w_xy * r) * g p v l_p = 0 := by
        rw [g.apply_comm p v l_p]; linear_combination -hα
      have hn' : (-w_xy * r) * g p v ah_p = 0 := by
        rw [g.apply_comm p v ah_p]; linear_combination -hn
      have hvl : g p v l_p = 0 := (mul_eq_zero.mp hα').resolve_left hnrm_ne
      have hvα : g p v ah_p = 0 := (mul_eq_zero.mp hn').resolve_left hnrm_ne
      have hbasis : v = g p v sh_p • sh_p - g p v n_p • l_p + g p v ah_p • ah_p -
          g p v l_p • n_p := by
        have hb := tetrad_linearIndependent (g p).toBilinForm sh_p l_p ah_p n_p
          k1 k2 k3 k3' k4 k5 k6 k6' k7 k7' k8 k8' k9 k9' k10 k10'
        let bas := basisOfLinearIndependentOfCardEqFinrank hb.2
          (by rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]; simp)
        have hv' : v = bas.repr v 0 • sh_p + bas.repr v 1 • l_p + bas.repr v 2 • ah_p +
            bas.repr v 3 • n_p := by
          simpa [bas, Fin.sum_univ_four, add_assoc] using (bas.sum_repr v).symm
        rw [hv']
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
          k1, k2, k3, k3', k4, k5, k6, k6', k7, k7', k8, k8', k9, k9', k10, k10']
        module
      rw [hvl, hvα, zero_smul, zero_smul, add_zero, sub_zero, sub_eq_add_neg, ← neg_smul,
        add_comm] at hbasis
      exact hbasis ▸ Submodule.mem_span_pair.mpr ⟨-g p v n_p, g p v sh_p, rfl⟩
    · intro hv w
      obtain ⟨c₁, c₂, rfl⟩ := Submodule.mem_span_pair.mp hv
      have hbil : F.1 p ![c₁ • l_p + c₂ • sh_p, w] =
          c₁ * F.1 p ![l_p, w] + c₂ * F.1 p ![sh_p, w] := by
        simpa [Matrix.cons_val_zero] using (F.bilinFormAt_apply p (c₁ • l_p + c₂ • sh_p) w).symm
      rw [hbil, hL w, hS w, mul_zero, mul_zero, add_zero]
  have hli : LinearIndependent ℝ ![l_p, sh_p] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
    have hn0 : g p n_p (c 0 • l_p + c 1 • sh_p) = 0 := by
      simpa [Fin.sum_univ_two] using congrArg (g p n_p) hc
    have hs0 : g p sh_p (c 0 • l_p + c 1 • sh_p) = 0 := by
      simpa [Fin.sum_univ_two] using congrArg (g p sh_p) hc
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, k3, k8',
      mul_neg, mul_one, mul_zero, add_zero] at hn0
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, k6, k1,
      mul_zero, mul_one, zero_add] at hs0
    exact Fin.forall_fin_two.mpr ⟨neg_eq_zero.mp hn0, hs0⟩
  have hr : Set.range ![l_p, sh_p] = {l_p, sh_p} := by
    ext w; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  change Module.finrank ℝ (LinearMap.ker (F.bilinFormAt p)) = 2
  rw [hker, ← hr, finrank_span_eq_card hli, Fintype.card_fin]

/-- Whenever $A_0^2 + B_0^2 \neq 0$ pointwise on `cMetricSubdomain A M y₁ y₂`, `cMetricFieldForm`
is a concrete `IsNullForceFreeSolution` (with constant 2-dimensional kernel). -/
theorem cMetricFieldForm_isNullForceFreeSolution_of_ne_zero (A M : ℝ) (hA : A ≠ 0) (y₁ y₂ : ℝ)
    (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η)
    (A₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (hA₀ : ContDiff ℝ ∞ A₀)
    (Btilde : EuclideanSpace ℝ (Fin 2) → ℝ) (hBt : ContDiff ℝ ∞ Btilde)
    (hne : ∀ p : cMetricSubdomain A M y₁ y₂,
      cMetricA0 A M y₁ y₂ A₀ p ≠ 0 ∨ cMetricB0 A M y₁ y₂ A₀ Btilde p ≠ 0) :
    let U := cMetricSubdomain A M y₁ y₂
    IsNullForceFreeSolution (cMetricOn U A M hA (cMetricSubdomain_subset A M y₁ y₂))
      (cMetricOrientationOn U) finrank_euclideanSpace_fin
      (cMetricFieldForm A M hA y₁ y₂ hH A₀ hA₀ Btilde hBt) := by
  intro U
  refine (isNullForceFreeSolution_iff _ _ _ _).mpr
    ⟨cMetricFieldForm_isClosed A M hA y₁ y₂ hH A₀ hA₀ Btilde hBt,
     cMetricFieldForm_isNull A M hA y₁ y₂ hH A₀ hA₀ Btilde hBt,
     cMetricFieldForm_isForceFree A M hA y₁ y₂ hH A₀ hA₀ Btilde hBt, fun p ↦ ?_⟩
  let hsub := cMetricSubdomain_subset A M y₁ y₂
  let g := cMetricOn U A M hA hsub
  let l := cMetricLOn U A M hsub
  let s := cMetricSOn U A M hsub
  let α := cMetricAlphaOn U A M hsub
  let n := cMetricNOn U A M
  let F := cMetricFieldForm A M hA y₁ y₂ hH A₀ hA₀ Btilde hBt
  have htet := (isNullTetrad_iff _ _ _ _ _).mp (cMetricOn_isNullTetrad U A M hA hsub) p
  refine cMetric_ker_finrank_eq_two g F p (s p) (l p) (α p) (n p) htet (p.1 1 + p.1 2)
    (cMetricA0 A M y₁ y₂ A₀ p) (cMetricB0 A M y₁ y₂ A₀ Btilde p)
    (cMetricDomain_nondeg hA (hsub p.2)).1 (hne p) fun u v ↦ ?_
  dsimp only [F, cMetricFieldForm, cMetricFieldFormOf]
  erw [SmoothForm.add_toRoughForm]
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply]
  erw [SmoothForm.coe_funSMulₗ, SmoothForm.coe_funSMulₗ]
  simp only [ContinuousAlternatingMap.smul_apply, SmoothForm.wedge_apply_one_one,
    flatForm_apply, ContMDiffMap.coeFn_mk, Matrix.cons_val_zero, smul_eq_mul]
  rfl

/-- Concrete explicit C-metric `IsNullForceFreeSolution` instance on $y \in (3/2, 5/2)$ with
$A = 1$, $M = 1/10$, $A_0 \equiv 1$, and $\tilde{B} \equiv 0$. -/
theorem cMetricFieldForm_isNullForceFreeSolution :
    let U := cMetricSubdomain 1 (1 / 10) (3 / 2) (5 / 2)
    have hH : ∀ η ∈ Set.Ioo (3 / 2 : ℝ) (5 / 2), 0 < cMetricH 1 (1 / 10) η := fun η hη ↦ by
      rw [cMetricH_def]
      have hy2 : (9 / 4 : ℝ) < η ^ 2 := by nlinarith [hη.1]
      have h5 : (1 / 2 : ℝ) < 1 - η / 5 := by linarith [hη.2]
      nlinarith [hy2, h5]
    IsNullForceFreeSolution (cMetricOn U 1 (1 / 10) one_ne_zero (cMetricSubdomain_subset _ _ _ _))
      (cMetricOrientationOn U) finrank_euclideanSpace_fin
      (cMetricFieldForm 1 (1 / 10) one_ne_zero (3 / 2) (5 / 2) hH
        (fun _ ↦ 1) contDiff_const (fun _ ↦ 0) contDiff_const) := by
  intro U hH
  exact cMetricFieldForm_isNullForceFreeSolution_of_ne_zero 1 (1 / 10) one_ne_zero
    (3 / 2) (5 / 2) hH (fun _ ↦ 1) contDiff_const (fun _ ↦ 0) contDiff_const
    fun _ ↦ Or.inl one_ne_zero

end CMetricOpticalAndFFE

/-! ### 2. Counterexample for the Printed C-Metric Formula -/

section CMetricErrata

private def cMetricB0PrintedFun (A M : ℝ) (A₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (Btilde : EuclideanSpace ℝ (Fin 2) → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  cMetricB0Core A M 2 A₀ Btilde q

private theorem contDiff_cMetricB0PrintedFun (A M : ℝ) {A₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hA₀ : ContDiff ℝ ∞ A₀) {Btilde : EuclideanSpace ℝ (Fin 2) → ℝ} (hBt : ContDiff ℝ ∞ Btilde) :
    ContDiff ℝ ∞ (cMetricB0PrintedFun A M A₀ Btilde) :=
  contDiff_cMetricB0Core A M 2 hA₀ hBt

/-- Printed C-metric 2-form from `Arxiv_macro.tex` lines 825--829 using $\partial_\varphi A_0$
in the integrand for $B(\beta, x, \varphi)$. -/
def cMetricFieldFormPrinted (A M : ℝ) (hA : A ≠ 0) (y₁ y₂ : ℝ)
    (hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η)
    (A₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (hA₀ : ContDiff ℝ ∞ A₀)
    (Btilde : EuclideanSpace ℝ (Fin 2) → ℝ) (hBt : ContDiff ℝ ∞ Btilde) :
    SmoothForm I4 (cMetricSubdomain A M y₁ y₂) ℝ 2 :=
  cMetricFieldFormOf A M hA y₁ y₂ hH A₀ hA₀ (cMetricB0PrintedFun A M A₀ Btilde)
    (contDiff_cMetricB0PrintedFun A M hA₀ hBt)

/-- Counterexample for `Arxiv_macro.tex` line 827 (Appendix 5.2): at $A = 1$,
$M = 1/10$, $A_0(\beta, x, \varphi) = x$, $\tilde{B} = 0$, and $p_0 = (0, 0, 2, 0)$, the printed
formula gives $dF(\partial_t, \partial_x, \partial_\varphi) = -1 \ne 0$, so $F$ is not closed. -/
theorem errata_cMetric_printed_not_closed :
    let A : ℝ := 1
    let M : ℝ := 1 / 10
    let y₁ : ℝ := 3 / 2
    let y₂ : ℝ := 5 / 2
    have hH : ∀ η ∈ Set.Ioo y₁ y₂, 0 < cMetricH A M η := fun η hη ↦ by
      rw [cMetricH_def]; dsimp only [A, M, y₁, y₂] at hη ⊢
      have hy2 : (9 / 4 : ℝ) < η ^ 2 := by nlinarith [hη.1]
      have h5 : (1 / 2 : ℝ) < 1 - η / 5 := by linarith [hη.2]
      nlinarith [hy2, h5]
    let A₀ : EuclideanSpace ℝ (Fin 3) → ℝ := fun q ↦ q 1
    have hA₀ : ContDiff ℝ ∞ A₀ :=
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
    let F := cMetricFieldFormPrinted A M one_ne_zero y₁ y₂ hH A₀ hA₀
      (fun _ ↦ 0) contDiff_const
    let p₀ : cMetricSubdomain A M y₁ y₂ := ⟨WithLp.toLp 2 ![0, 0, 2, 0], by
      refine ⟨cMetricDomain_mem_witness A M (by norm_num [A, M]), ?_⟩
      simp only [Set.mem_Ioo, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, y₁, y₂]
      norm_num⟩
    mextDeriv F.1 p₀ ![coordVec _ 0 p₀, coordVec _ 1 p₀, coordVec _ 3 p₀] = -1 ∧
      ¬ F.IsClosed := by
  intro A M y₁ y₂ hH A₀ hA₀ F p₀
  let U := cMetricSubdomain A M y₁ y₂
  have hm0 : cMetricB0PrintedFun A M A₀ (fun _ ↦ 0) =
      fun q ↦ (3 * A * M * q 1 ^ 2 + q 1) * q 1 * q 2 := by
    funext q
    have h0 : ∀ ϕ : ℝ, fderiv ℝ A₀ (WithLp.toLp 2 ![q 0, q 1, ϕ])
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := fun ϕ ↦ by
      have hA0_eq : A₀ =
          (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := rfl
      rw [hA0_eq, ContinuousLinearMap.fderiv]; simp
    simp only [cMetricB0PrintedFun, cMetricB0Core, h0, mul_zero, zero_add, add_zero, A₀,
      PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have hF01 : ∀ q : U, F.1 q ![coordVec U 0 q, coordVec U 1 q] =
      -((3 * A * M * q.1 1 ^ 2 + q.1 1) * q.1 1 * q.1 3 /
        Real.sqrt (cMetricG A M (q.1 1))) := fun q ↦ by
    dsimp only [F, cMetricFieldFormPrinted]
    rw [cMetricFieldFormOf_apply, hm0]
    simp [U, coordVec_apply, cVec3, PiLp.toLp_apply, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, A]
  have hF03 : ∀ q : U, F.1 q ![coordVec U 0 q, coordVec U 3 q] =
      q.1 1 * Real.sqrt (cMetricG A M (q.1 1)) := fun q ↦ by
    dsimp only [F, cMetricFieldFormPrinted]
    rw [cMetricFieldFormOf_apply]
    simp [U, coordVec_apply, cMetricA0, A₀, PiLp.toLp_apply, A]
  have hF13 : ∀ q : U, F.1 q ![coordVec U 1 q, coordVec U 3 q] = 0 := fun q ↦ by
    dsimp only [F, cMetricFieldFormPrinted]
    rw [cMetricFieldFormOf_apply]; simp [U, coordVec_apply]
  have hp1 : DifferentiableAt ℝ (fun q : ℝ4 ↦ q 1) p₀.1 :=
    (EuclideanSpace.proj 1 : ℝ4 →L[ℝ] ℝ).differentiableAt
  have hG_pos : 0 < cMetricG A M (p₀.1 1) := by rw [cMetricG_def]; simp [p₀]
  have hs : Real.sqrt (cMetricG A M (p₀.1 1)) ≠ 0 := Real.sqrt_ne_zero'.mpr hG_pos
  have hsqG_d : DifferentiableAt ℝ (fun q : ℝ4 ↦ Real.sqrt (cMetricG A M (q 1))) p₀.1 :=
    (Real.contDiffAt_sqrt (n := ∞) hG_pos.ne').differentiableAt (by simp) |>.comp p₀.1
      ((hasDerivAt_cMetricG A M (p₀.1 1)).differentiableAt.comp p₀.1 hp1)
  have hd03 : DifferentiableAt ℝ (fun q : ℝ4 ↦ q 1 * Real.sqrt (cMetricG A M (q 1))) p₀.1 :=
    hp1.fun_mul hsqG_d
  have hd01 : DifferentiableAt ℝ (fun q : ℝ4 ↦
      -((3 * A * M * q 1 ^ 2 + q 1) * q 1 * q 3 / Real.sqrt (cMetricG A M (q 1)))) p₀.1 :=
    (differentiableAt_fun_div
      (((((differentiableAt_const (3 * A * M)).fun_mul (hp1.fun_pow 2)).fun_add hp1).fun_mul
        hp1).fun_mul (EuclideanSpace.proj 3 : ℝ4 →L[ℝ] ℝ).differentiableAt)
      hsqG_d hs).fun_neg
  have hm_val : mextDeriv F.1 p₀ ![coordVec U 0 p₀, coordVec U 1 p₀, coordVec U 3 p₀] = -1 := by
    have h1 : HasDerivAt (fun τ : ℝ ↦ p₀.1 1 + τ) 1 0 :=
      ((hasDerivAt_const (0 : ℝ) (p₀.1 1)).add (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
    have hGx0 := (hasDerivAt_cMetricG A M (p₀.1 1)).comp_of_eq (0 : ℝ) h1 (add_zero _).symm
    have hGx : HasDerivAt (fun τ : ℝ ↦ cMetricG A M (p₀.1 1 + τ))
        (-2 * p₀.1 1 - 6 * A * M * p₀.1 1 ^ 2) 0 := by
      convert hGx0.congr_deriv (mul_one _); rfl
    have h2 : HasDerivAt (fun τ : ℝ ↦ Real.sqrt (cMetricG A M (p₀.1 1 + τ))) 0 0 :=
      (hGx.sqrt (by simpa only [add_zero] using hG_pos.ne')).congr_deriv
        (by simp [cMetricG_def, p₀])
    have hp : HasDerivAt (fun τ : ℝ ↦
        (p₀.1 1 + τ) * Real.sqrt (cMetricG A M (p₀.1 1 + τ))) 1 0 :=
      (h1.fun_mul h2).congr_deriv (by simp [cMetricG_def, p₀])
    have d03 := (hasDerivAt_coord_add hd03 1).unique
      (hp.congr_of_eventuallyEq (Eventually.of_forall fun τ : ℝ ↦ by simp))
    have d01 := (hasDerivAt_coord_add hd01 3).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ : ℝ ↦ by simp [p₀]))
    rw [mextDeriv_apply_coordVec U F p₀ 0 1 3 hF13 hF03 hF01 (differentiableAt_const _)
      hd03 hd01, fderiv_const_apply, zero_apply, d03, d01]
    norm_num
  refine ⟨hm_val, fun hcl ↦ ?_⟩
  rw [SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero] at hcl
  have h0 : mextDeriv F.1 p₀ ![coordVec U 0 p₀, coordVec U 1 p₀, coordVec U 3 p₀] = 0 := by
    simp [hcl p₀]
  linarith [hm_val, h0]

end CMetricErrata

end Papers.arxiv_2603_14046
end
