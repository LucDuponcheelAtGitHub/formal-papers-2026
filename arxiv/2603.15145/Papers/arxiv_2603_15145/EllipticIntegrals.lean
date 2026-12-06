module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sander G. Huisman, "The moment of inertia
   tensor of an oloid", arXiv:2603.15145, https://arxiv.org/abs/2603.15145. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complete Elliptic Integrals for the Oloid Volume and Moment of Inertia

This module bridges the parameter convention $K(m), E(m)$ ($m = k^2 = 3/4$) used by Huisman to
TauCeti's elliptic modulus convention $k = \sqrt{3}/2$, constructs the elliptic amplitude
substitution $\varphi(t) = \arcsin\left(\frac{2}{\sqrt{3}}\sin(t/2)\right)$ on
$[-2\pi/3, 2\pi/3]$, differentiates $F(\varphi(t), \sqrt{3}/2)$ and $E(\varphi(t), \sqrt{3}/2)$,
and evaluates all five definite trigonometric integrals on $[-2\pi/3, 2\pi/3]$ appearing in the
volume and the volume- and surface-parameterized derivations of $I_{xx}$ and $I_{yy} = I_{zz}$.

## Main declarations

* `Papers.arxiv_2603_15145.legendreK_sqrt_three_div_two_eq`,
  `Papers.arxiv_2603_15145.legendreEc_sqrt_three_div_two_eq`: parameter-to-modulus bridge
  identities at $m = k^2 = 3/4$.
* `Papers.arxiv_2603_15145.oloidEllipticPhi`: the elliptic amplitude substitution
  $\varphi(t) = \arcsin\left(\frac{2}{\sqrt{3}}\sin(t/2)\right)$.
* `Papers.arxiv_2603_15145.hasDerivAt_legendreF_oloidEllipticPhi`,
  `Papers.arxiv_2603_15145.hasDerivAt_legendreE_oloidEllipticPhi`: derivatives of the incomplete
  elliptic integrals composed with `oloidEllipticPhi`.
* `Papers.arxiv_2603_15145.integral_oloid_volume_t`,
  `Papers.arxiv_2603_15145.integral_oloid_volume_ixx_t`,
  `Papers.arxiv_2603_15145.integral_oloid_volume_iyy_t`,
  `Papers.arxiv_2603_15145.integral_oloid_surface_ixx_t`,
  `Papers.arxiv_2603_15145.integral_oloid_surface_iyy_t`: exact closed-form evaluations of the
  five definite trigonometric integrals on $[-2\pi/3, 2\pi/3]$ in terms of $K(\sqrt{3}/2)$ and
  $E(\sqrt{3}/2)$.

## Source correspondence

* `paper.tex`:
  - Section 1 (Eqs. 51, 55--56, lines 50--57): `legendreK_sqrt_three_div_two_eq`,
    `legendreEc_sqrt_three_div_two_eq`, and `integral_oloid_volume_t`.
  - Section 1 (Eqs. 121--122, 127--128, lines 118--129): `integral_oloid_surface_ixx_t`,
    `integral_oloid_surface_iyy_t`, and the corresponding volume-parameterized $t$-integrals
    `integral_oloid_volume_ixx_t` and `integral_oloid_volume_iyy_t`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_15145

private theorem sqrt_three_div_two_sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linarith [show (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 by ring]

private theorem sqrt_three_div_two_sq_lt_one : (Real.sqrt 3 / 2) ^ 2 < 1 := by
  rw [sqrt_three_div_two_sq]
  norm_num

/-! ### Parameter-convention bridge lemmas -/

/-- Complete elliptic integral of the first kind at modulus $k = \sqrt{3}/2$ expressed in the
parameter convention $m = k^2 = 3/4$. -/
theorem legendreK_sqrt_three_div_two_eq :
    TauCeti.Real.legendreK (Real.sqrt 3 / 2) =
      ∫ θ in (0 : ℝ)..Real.pi / 2, (1 - (3 / 4) * Real.sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
  rw [TauCeti.Real.legendreK_def, TauCeti.Real.legendreF_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [sqrt_three_div_two_sq]

/-- Complete elliptic integral of the second kind at modulus $k = \sqrt{3}/2$ expressed in the
parameter convention $m = k^2 = 3/4$. -/
theorem legendreEc_sqrt_three_div_two_eq :
    TauCeti.Real.legendreEc (Real.sqrt 3 / 2) =
      ∫ θ in (0 : ℝ)..Real.pi / 2, (1 - (3 / 4) * Real.sin θ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [TauCeti.Real.legendreEc_def, TauCeti.Real.legendreE_def]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [sqrt_three_div_two_sq]

/-- Complete elliptic integral of the first kind at modulus $k = \sqrt{3}/2$ written directly
with $1 / \sqrt{1 - (3/4)\sin^2\theta}$. -/
theorem legendreK_sqrt_three_div_two_eq_inv_sqrt :
    TauCeti.Real.legendreK (Real.sqrt 3 / 2) =
      ∫ θ in (0 : ℝ)..Real.pi / 2, 1 / Real.sqrt (1 - (3 / 4) * Real.sin θ ^ 2) := by
  rw [legendreK_sqrt_three_div_two_eq]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by nlinarith [Real.sin_sq_le_one θ]),
    ← Real.sqrt_eq_rpow, one_div]

/-- Complete elliptic integral of the second kind at modulus $k = \sqrt{3}/2$ written directly
with $\sqrt{1 - (3/4)\sin^2\theta}$. -/
theorem legendreEc_sqrt_three_div_two_eq_sqrt :
    TauCeti.Real.legendreEc (Real.sqrt 3 / 2) =
      ∫ θ in (0 : ℝ)..Real.pi / 2, Real.sqrt (1 - (3 / 4) * Real.sin θ ^ 2) := by
  rw [legendreEc_sqrt_three_div_two_eq]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [← Real.sqrt_eq_rpow]

/-! ### Elliptic amplitude substitution on `[-2 * π / 3, 2 * π / 3]` -/

/-- Elliptic amplitude substitution $\varphi(t) = \arcsin\left(\frac{2}{\sqrt{3}}\sin(t/2)\right)$
mapping $[-2\pi/3, 2\pi/3]$ bijectively onto $[-\pi/2, \pi/2]$. -/
noncomputable def oloidEllipticPhi (t : ℝ) : ℝ :=
  Real.arcsin (2 / Real.sqrt 3 * Real.sin (t / 2))

/-- Definitional unfolding of `oloidEllipticPhi`. -/
theorem oloidEllipticPhi_def (t : ℝ) :
    oloidEllipticPhi t = Real.arcsin (2 / Real.sqrt 3 * Real.sin (t / 2)) := by
  unfold oloidEllipticPhi; rfl

/-- Pointwise evaluation of `oloidEllipticPhi`. -/
@[simp]
theorem oloidEllipticPhi_apply (t : ℝ) :
    oloidEllipticPhi t = Real.arcsin (2 / Real.sqrt 3 * Real.sin (t / 2)) := by
  unfold oloidEllipticPhi; rfl

/-- `oloidEllipticPhi` is globally continuous. -/
theorem continuous_oloidEllipticPhi : Continuous oloidEllipticPhi := by
  change Continuous (fun t ↦ Real.arcsin (2 / Real.sqrt 3 * Real.sin (t / 2)))
  exact Real.continuous_arcsin.comp
    (continuous_const.mul (Real.continuous_sin.comp (continuous_id.div_const 2)))

/-- Upper endpoint value $\varphi(2\pi/3) = \pi/2$. -/
theorem oloidEllipticPhi_two_pi_div_three :
    oloidEllipticPhi (2 * Real.pi / 3) = Real.pi / 2 := by
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  have harg : (2 * Real.pi / 3) / 2 = Real.pi / 3 := by ring
  rw [oloidEllipticPhi_apply, harg, Real.sin_pi_div_three]
  have h1 : 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 := by
    field_simp
  rw [h1, Real.arcsin_one]

/-- Lower endpoint value $\varphi(-2\pi/3) = -\pi/2$. -/
theorem oloidEllipticPhi_neg_two_pi_div_three :
    oloidEllipticPhi (-2 * Real.pi / 3) = -Real.pi / 2 := by
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  have harg : (-2 * Real.pi / 3) / 2 = -(Real.pi / 3) := by ring
  rw [oloidEllipticPhi_apply, harg, Real.sin_neg, Real.sin_pi_div_three]
  have h1 : 2 / Real.sqrt 3 * -(Real.sqrt 3 / 2) = -1 := by
    field_simp
  rw [h1, Real.arcsin_neg_one]
  ring

private theorem two_cos_add_one_eq_sub_sin_half_sq (t : ℝ) :
    2 * Real.cos t + 1 = 3 - 4 * Real.sin (t / 2) ^ 2 := by
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    simpa [two_mul] using Real.cos_two_mul_eq_one_sub (t / 2)
  linarith

private theorem cos_add_one_eq_two_cos_half_sq (t : ℝ) :
    Real.cos t + 1 = 2 * Real.cos (t / 2) ^ 2 := by
  have hcos : Real.cos t = 2 * Real.cos (t / 2) ^ 2 - 1 := by
    simpa [two_mul] using Real.cos_two_mul (t / 2)
  linarith

private theorem sin_half_abs_lt_of_mem_Ioo {t : ℝ}
    (ht : t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    |Real.sin (t / 2)| < Real.sqrt 3 / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht1 : -(Real.pi / 2) ≤ -(Real.pi / 3) := by linarith
  have ht2 : -(Real.pi / 3) < t / 2 := by linarith [ht.1]
  have ht3 : t / 2 < Real.pi / 3 := by linarith [ht.2]
  have ht4 : Real.pi / 3 ≤ Real.pi / 2 := by linarith
  have hlow : -(Real.sqrt 3 / 2) < Real.sin (t / 2) := by
    have h := Real.strictMonoOn_sin ⟨ht1, by linarith⟩ ⟨by linarith, by linarith⟩ ht2
    simpa [Real.sin_neg, Real.sin_pi_div_three] using h
  have hhigh : Real.sin (t / 2) < Real.sqrt 3 / 2 := by
    have h := Real.strictMonoOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, ht4⟩ ht3
    simpa [Real.sin_pi_div_three] using h
  exact abs_lt.mpr ⟨hlow, hhigh⟩

private theorem sin_half_abs_le_of_mem_Icc {t : ℝ}
    (ht : t ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    |Real.sin (t / 2)| ≤ Real.sqrt 3 / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have ht1 : -(Real.pi / 2) ≤ -(Real.pi / 3) := by linarith
  have ht2 : -(Real.pi / 3) ≤ t / 2 := by linarith [ht.1]
  have ht3 : t / 2 ≤ Real.pi / 3 := by linarith [ht.2]
  have ht4 : Real.pi / 3 ≤ Real.pi / 2 := by linarith
  have hmono := Real.strictMonoOn_sin.monotoneOn
  have hlow : -(Real.sqrt 3 / 2) ≤ Real.sin (t / 2) := by
    have h := hmono ⟨ht1, by linarith⟩ ⟨by linarith, by linarith⟩ ht2
    simpa [Real.sin_neg, Real.sin_pi_div_three] using h
  have hhigh : Real.sin (t / 2) ≤ Real.sqrt 3 / 2 := by
    have h := hmono ⟨by linarith, by linarith⟩ ⟨by linarith, ht4⟩ ht3
    simpa [Real.sin_pi_div_three] using h
  exact abs_le.mpr ⟨hlow, hhigh⟩

private theorem two_cos_add_one_pos_of_mem_Ioo {t : ℝ}
    (ht : t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    0 < 2 * Real.cos t + 1 := by
  have habs := sin_half_abs_lt_of_mem_Ioo ht
  have hsq : Real.sin (t / 2) ^ 2 < 3 / 4 := by
    have h1 : |Real.sin (t / 2)| ^ 2 < (Real.sqrt 3 / 2) ^ 2 := by gcongr
    rw [sq_abs, sqrt_three_div_two_sq] at h1
    exact h1
  rw [two_cos_add_one_eq_sub_sin_half_sq]
  linarith

private theorem two_cos_add_one_nonneg_of_mem_Icc {t : ℝ}
    (ht : t ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    0 ≤ 2 * Real.cos t + 1 := by
  have habs := sin_half_abs_le_of_mem_Icc ht
  have hsq : Real.sin (t / 2) ^ 2 ≤ 3 / 4 := by
    have h1 : |Real.sin (t / 2)| ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by gcongr
    rw [sq_abs, sqrt_three_div_two_sq] at h1
    exact h1
  rw [two_cos_add_one_eq_sub_sin_half_sq]
  linarith

private theorem cos_add_one_pos_of_mem_Icc {t : ℝ}
    (ht : t ∈ Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    0 < Real.cos t + 1 := by
  have h2 := two_cos_add_one_nonneg_of_mem_Icc ht
  linarith

private theorem cos_le_one_of_real (t : ℝ) : Real.cos t ≤ 1 :=
  Real.cos_le_one t

private theorem two_cos_two_pi_div_three_add_one :
    2 * Real.cos (2 * Real.pi / 3) + 1 = 0 := by
  rw [two_cos_add_one_eq_sub_sin_half_sq]
  have harg : (2 * Real.pi / 3) / 2 = Real.pi / 3 := by ring
  rw [harg, Real.sin_pi_div_three, sqrt_three_div_two_sq]
  ring

private theorem two_cos_neg_two_pi_div_three_add_one :
    2 * Real.cos (-2 * Real.pi / 3) + 1 = 0 := by
  have hneg : -2 * Real.pi / 3 = -(2 * Real.pi / 3) := by ring
  rw [hneg, Real.cos_neg]
  exact two_cos_two_pi_div_three_add_one

private theorem oloidEllipticPhi_arg_mem_Ioo {t : ℝ}
    (ht : t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    2 / Real.sqrt 3 * Real.sin (t / 2) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hsqrt : 0 < Real.sqrt 3 := by positivity
  have habs := sin_half_abs_lt_of_mem_Ioo ht
  rw [Set.mem_Ioo, ← abs_lt, abs_mul, abs_of_pos (div_pos two_pos hsqrt)]
  calc
    2 / Real.sqrt 3 * |Real.sin (t / 2)| < 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) := by
      gcongr
    _ = 1 := by field_simp

private theorem one_sub_k_sq_sin_phi_sq_eq {t : ℝ}
    (ht : t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    1 - (Real.sqrt 3 / 2) ^ 2 * Real.sin (oloidEllipticPhi t) ^ 2 = Real.cos (t / 2) ^ 2 := by
  have hu := Set.Ioo_subset_Icc_self (oloidEllipticPhi_arg_mem_Ioo ht)
  rw [oloidEllipticPhi_apply, Real.sin_arcsin hu.1 hu.2, sqrt_three_div_two_sq]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsimp : 3 / 4 * (2 / Real.sqrt 3 * Real.sin (t / 2)) ^ 2 = Real.sin (t / 2) ^ 2 := by
    have hs : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
    rw [h3]
    ring
  have hsq : Real.sin (t / 2) ^ 2 + Real.cos (t / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (t / 2)
  linarith

private theorem cos_half_pos_of_mem_Ioo {t : ℝ}
    (ht : t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    0 < Real.cos (t / 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩

private theorem hasDerivAt_oloidEllipticPhi {t : ℝ}
    (ht : t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    HasDerivAt oloidEllipticPhi (Real.cos (t / 2) / Real.sqrt (2 * Real.cos t + 1)) t := by
  have hu := oloidEllipticPhi_arg_mem_Ioo ht
  have h2c : 0 < 2 * Real.cos t + 1 := two_cos_add_one_pos_of_mem_Ioo ht
  have hsqrt3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hinner : HasDerivAt (fun s ↦ 2 / Real.sqrt 3 * Real.sin (s / 2))
      (2 / Real.sqrt 3 * (Real.cos (t / 2) * (1 / 2))) t := by
    have hsin : HasDerivAt (fun s ↦ Real.sin (s / 2)) (Real.cos (t / 2) * (1 / 2)) t := by
      change HasDerivAt (Real.sin ∘ (fun s : ℝ ↦ s / 2)) _ t
      exact (Real.hasDerivAt_sin (t / 2)).comp t ((hasDerivAt_id t).div_const 2)
    exact hsin.const_mul (2 / Real.sqrt 3)
  have harcsin := (Real.hasDerivAt_arcsin (ne_of_gt hu.1) (ne_of_lt hu.2)).comp t hinner
  have h1u : 1 - (2 / Real.sqrt 3 * Real.sin (t / 2)) ^ 2 = (2 * Real.cos t + 1) / 3 := by
    rw [two_cos_add_one_eq_sub_sin_half_sq]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs : Real.sqrt 3 ≠ 0 := ne_of_gt hsqrt3
    field_simp
    rw [h3]
    ring
  have hsqrt_eq : Real.sqrt (1 - (2 / Real.sqrt 3 * Real.sin (t / 2)) ^ 2) =
      Real.sqrt (2 * Real.cos t + 1) / Real.sqrt 3 := by
    rw [h1u, Real.sqrt_div (le_of_lt h2c)]
  refine harcsin.congr_deriv ?_
  rw [hsqrt_eq]
  have hne1 : Real.sqrt 3 ≠ 0 := ne_of_gt hsqrt3
  have hne2 : Real.sqrt (2 * Real.cos t + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2c)
  field_simp

/-- Derivative of $t \mapsto F(\varphi(t), \sqrt{3}/2)$ on $(-2\pi/3, 2\pi/3)$. -/
theorem hasDerivAt_legendreF_oloidEllipticPhi {t : ℝ}
    (ht : t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    HasDerivAt (fun s ↦ TauCeti.Real.legendreF (oloidEllipticPhi s) (Real.sqrt 3 / 2))
      (1 / Real.sqrt (2 * Real.cos t + 1)) t := by
  have hF := (TauCeti.Real.hasDerivAt_legendreF sqrt_three_div_two_sq_lt_one
    (oloidEllipticPhi t)).comp t (hasDerivAt_oloidEllipticPhi ht)
  have hcos : 0 < Real.cos (t / 2) := cos_half_pos_of_mem_Ioo ht
  have h2c : 0 < 2 * Real.cos t + 1 := two_cos_add_one_pos_of_mem_Ioo ht
  refine hF.congr_deriv ?_
  rw [TauCeti.Real.legendreF_integrand_eq_inv_sqrt, one_sub_k_sq_sin_phi_sq_eq ht,
    Real.sqrt_sq (le_of_lt hcos)]
  have hne1 : Real.cos (t / 2) ≠ 0 := ne_of_gt hcos
  have hne2 : Real.sqrt (2 * Real.cos t + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2c)
  field_simp

/-- Integrability of $t \mapsto (2 \cos t + 1)^{-1/2}$ on $(-2\pi/3, 2\pi/3]$. -/
theorem integrableOn_inv_sqrt_two_cos_add_one :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ 1 / Real.sqrt (2 * Real.cos t + 1))
      (Set.Ioc (-2 * Real.pi / 3) (2 * Real.pi / 3)) := by
  have hF : ContinuousOn
      (fun s ↦ TauCeti.Real.legendreF (oloidEllipticPhi s) (Real.sqrt 3 / 2))
      (Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) :=
    ((TauCeti.Real.continuous_legendreF sqrt_three_div_two_sq_lt_one).comp
      continuous_oloidEllipticPhi).continuousOn
  exact intervalIntegral.integrableOn_deriv_of_nonneg hF
    (fun _ ht ↦ hasDerivAt_legendreF_oloidEllipticPhi ht)
    (fun _ _ ↦ div_nonneg zero_le_one (Real.sqrt_nonneg _))

/-- Derivative of $t \mapsto E(\varphi(t), \sqrt{3}/2)$ on $(-2\pi/3, 2\pi/3)$. -/
theorem hasDerivAt_legendreE_oloidEllipticPhi {t : ℝ}
    (ht : t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3)) :
    HasDerivAt (fun s ↦ TauCeti.Real.legendreE (oloidEllipticPhi s) (Real.sqrt 3 / 2))
      ((Real.cos t + 1) / (2 * Real.sqrt (2 * Real.cos t + 1))) t := by
  have hE := (TauCeti.Real.hasDerivAt_legendreE (Real.sqrt 3 / 2)
    (oloidEllipticPhi t)).comp t (hasDerivAt_oloidEllipticPhi ht)
  have hcos : 0 < Real.cos (t / 2) := cos_half_pos_of_mem_Ioo ht
  have h2c : 0 < 2 * Real.cos t + 1 := two_cos_add_one_pos_of_mem_Ioo ht
  refine hE.congr_deriv ?_
  have hrpow : (1 - (Real.sqrt 3 / 2) ^ 2 * Real.sin (oloidEllipticPhi t) ^ 2) ^ (1 / 2 : ℝ) =
      Real.cos (t / 2) := by
    rw [one_sub_k_sq_sin_phi_sq_eq ht, ← Real.sqrt_eq_rpow, Real.sqrt_sq (le_of_lt hcos)]
  rw [hrpow, cos_add_one_eq_two_cos_half_sq]
  have hne : Real.sqrt (2 * Real.cos t + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2c)
  field_simp

/-! ### General antiderivative machinery and definite integral evaluations -/

private theorem hasDerivAt_ratTrigSqrt {P P' : ℝ → ℝ} (hP : ∀ c, HasDerivAt P (P' c) c)
    (n : ℕ) {t : ℝ} (h2c : 0 < 2 * Real.cos t + 1) (hc1 : Real.cos t + 1 ≠ 0) :
    HasDerivAt (fun s ↦ P (Real.cos s) * Real.sin s * Real.sqrt (2 * Real.cos s + 1) /
      (Real.cos s + 1) ^ n)
      (((1 - Real.cos t ^ 2) * (-P' (Real.cos t) * (2 * Real.cos t + 1) * (Real.cos t + 1) -
          P (Real.cos t) * (Real.cos t + 1) + (n : ℝ) * P (Real.cos t) * (2 * Real.cos t + 1)) +
        P (Real.cos t) * Real.cos t * (2 * Real.cos t + 1) * (Real.cos t + 1)) /
        ((Real.cos t + 1) ^ (n + 1) * Real.sqrt (2 * Real.cos t + 1))) t := by
  have hcos : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
  have hsin : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
  have hPc : HasDerivAt (fun s ↦ P (Real.cos s)) (P' (Real.cos t) * (-Real.sin t)) t :=
    (hP (Real.cos t)).comp t hcos
  have h2cd : HasDerivAt (fun s ↦ 2 * Real.cos s + 1) (2 * (-Real.sin t)) t :=
    (hcos.const_mul 2).add_const 1
  have hsqrt : HasDerivAt (fun s ↦ Real.sqrt (2 * Real.cos s + 1))
      (2 * (-Real.sin t) / (2 * Real.sqrt (2 * Real.cos t + 1))) t :=
    h2cd.sqrt (ne_of_gt h2c)
  have hnum : HasDerivAt (fun s ↦ P (Real.cos s) * Real.sin s * Real.sqrt (2 * Real.cos s + 1))
      ((P' (Real.cos t) * (-Real.sin t) * Real.sin t + P (Real.cos t) * Real.cos t) *
        Real.sqrt (2 * Real.cos t + 1) +
        P (Real.cos t) * Real.sin t *
          (2 * (-Real.sin t) / (2 * Real.sqrt (2 * Real.cos t + 1)))) t :=
    (hPc.mul hsin).mul hsqrt
  have hden : HasDerivAt (fun s ↦ (Real.cos s + 1) ^ n)
      ((n : ℝ) * (Real.cos t + 1) ^ (n - 1) * (-Real.sin t)) t :=
    (hcos.add_const 1).pow n
  have hdiv := hnum.div hden (pow_ne_zero n hc1)
  refine hdiv.congr_deriv ?_
  have hsq : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 :=
    Real.sq_sqrt (le_of_lt h2c)
  have hsin2 : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := Real.sin_sq t
  have hne_s : Real.sqrt (2 * Real.cos t + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2c)
  rcases n with _ | m
  · simp only [Nat.cast_zero, zero_mul, pow_zero, zero_add, pow_one, mul_one]
    field_simp
    have hsq' : Real.sqrt (Real.cos t * 2 + 1) ^ 2 = Real.cos t * 2 + 1 := by
      simpa [mul_comm] using hsq
    rw [hsq', hsin2]
    ring
  · have hpow_succ : (Real.cos t + 1) ^ (m + 1) = (Real.cos t + 1) ^ m * (Real.cos t + 1) :=
      pow_succ (Real.cos t + 1) m
    have hpow_succ2 : (Real.cos t + 1) ^ (m + 1 + 1) =
        (Real.cos t + 1) ^ (m + 1) * (Real.cos t + 1) :=
      pow_succ (Real.cos t + 1) (m + 1)
    simp only [Nat.add_sub_cancel]
    have hden1 : (Real.cos t + 1) ^ (m + 1) ≠ 0 := pow_ne_zero _ hc1
    have hden2 : (Real.cos t + 1) ^ (m + 1 + 1) ≠ 0 := pow_ne_zero _ hc1
    have hdenm : (Real.cos t + 1) ^ m ≠ 0 := pow_ne_zero m hc1
    rw [hpow_succ2, hpow_succ]
    field_simp
    have hsq' : Real.sqrt (Real.cos t * 2 + 1) ^ 2 = Real.cos t * 2 + 1 := by
      simpa [mul_comm] using hsq
    rw [hsq', hsin2]
    ring

private theorem integral_eq_elliptic_of_ratTrig {f P P' : ℝ → ℝ} (n : ℕ) (α β : ℝ)
    (hP_cont : Continuous P)
    (hP_deriv : ∀ c, HasDerivAt P (P' c) c)
    (hf_nonneg : ∀ t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3), 0 ≤ f t)
    (hderiv_id : ∀ t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3),
      (((1 - Real.cos t ^ 2) * (-P' (Real.cos t) * (2 * Real.cos t + 1) * (Real.cos t + 1) -
          P (Real.cos t) * (Real.cos t + 1) + (n : ℝ) * P (Real.cos t) * (2 * Real.cos t + 1)) +
        P (Real.cos t) * Real.cos t * (2 * Real.cos t + 1) * (Real.cos t + 1)) +
        (α + β * (Real.cos t + 1) / 2) * (Real.cos t + 1) ^ (n + 1)) /
        ((Real.cos t + 1) ^ (n + 1) * Real.sqrt (2 * Real.cos t + 1)) = f t) :
    ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3), f t =
      2 * α * TauCeti.Real.legendreK (Real.sqrt 3 / 2) +
        2 * β * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) := by
  let k := Real.sqrt 3 / 2
  let F : ℝ → ℝ := fun t ↦
    α * TauCeti.Real.legendreF (oloidEllipticPhi t) k +
      β * TauCeti.Real.legendreE (oloidEllipticPhi t) k +
      P (Real.cos t) * Real.sin t * Real.sqrt (2 * Real.cos t + 1) / (Real.cos t + 1) ^ n
  have hab : -2 * Real.pi / 3 ≤ 2 * Real.pi / 3 := by linarith [Real.pi_pos]
  have hF_cont : ContinuousOn F (Set.Icc (-2 * Real.pi / 3) (2 * Real.pi / 3)) := by
    have hF1 : Continuous (fun t ↦ α * TauCeti.Real.legendreF (oloidEllipticPhi t) k) :=
      continuous_const.mul
        ((TauCeti.Real.continuous_legendreF sqrt_three_div_two_sq_lt_one).comp
          continuous_oloidEllipticPhi)
    have hF2 : Continuous (fun t ↦ β * TauCeti.Real.legendreE (oloidEllipticPhi t) k) :=
      continuous_const.mul
        ((TauCeti.Real.continuous_legendreE k).comp continuous_oloidEllipticPhi)
    refine (hF1.add hF2).continuousOn.add ?_
    refine ContinuousOn.div ?_ ?_ ?_
    · exact ((hP_cont.comp Real.continuous_cos).mul Real.continuous_sin |>.mul
        (Real.continuous_sqrt.comp ((continuous_const.mul Real.continuous_cos).add
          continuous_const))).continuousOn
    · exact ((Real.continuous_cos.add continuous_const).pow n).continuousOn
    · intro t ht
      exact pow_ne_zero n (ne_of_gt (cos_add_one_pos_of_mem_Icc ht))
  have hF_deriv : ∀ t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3), HasDerivAt F (f t) t := by
    intro t ht
    have h2c : 0 < 2 * Real.cos t + 1 := two_cos_add_one_pos_of_mem_Ioo ht
    have hc1 : Real.cos t + 1 ≠ 0 :=
      ne_of_gt (cos_add_one_pos_of_mem_Icc (Set.Ioo_subset_Icc_self ht))
    have hd := (((hasDerivAt_legendreF_oloidEllipticPhi ht).const_mul α).add
      ((hasDerivAt_legendreE_oloidEllipticPhi ht).const_mul β)).add
      (hasDerivAt_ratTrigSqrt hP_deriv n h2c hc1)
    refine hd.congr_deriv ?_
    rw [← hderiv_id t ht]
    have hne_s : Real.sqrt (2 * Real.cos t + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2c)
    have hne_c : (Real.cos t + 1) ^ (n + 1) ≠ 0 := pow_ne_zero _ hc1
    field_simp
    ring
  rw [TauCeti.intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le_of_nonneg hab hF_cont hF_deriv
    hf_nonneg]
  simp only [F, oloidEllipticPhi_two_pi_div_three, oloidEllipticPhi_neg_two_pi_div_three,
    two_cos_two_pi_div_three_add_one, two_cos_neg_two_pi_div_three_add_one,
    Real.sqrt_zero, mul_zero, zero_div, add_zero,
    ← TauCeti.Real.legendreK_def, ← TauCeti.Real.legendreEc_def]
  have hk_neg : TauCeti.Real.legendreF (-Real.pi / 2) k = -TauCeti.Real.legendreK k := by
    rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, TauCeti.Real.legendreF_neg,
      TauCeti.Real.legendreK_def]
  have he_neg : TauCeti.Real.legendreE (-Real.pi / 2) k = -TauCeti.Real.legendreEc k := by
    rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, TauCeti.Real.legendreE_neg,
      TauCeti.Real.legendreEc_def]
  rw [hk_neg, he_neg]
  ring

private theorem ratTrig_identity_check {n : ℕ} {α β : ℝ} {P P' f : ℝ → ℝ}
    (t : ℝ) (ht : t ∈ Set.Ioo (-2 * Real.pi / 3) (2 * Real.pi / 3))
    (hstep : 0 < 2 * Real.cos t + 1 → Real.cos t + 1 ≠ 0 →
      Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 →
      Real.sqrt (2 * Real.cos t + 1) ≠ 0 →
      (((1 - Real.cos t ^ 2) * (-P' (Real.cos t) * (2 * Real.cos t + 1) * (Real.cos t + 1) -
          P (Real.cos t) * (Real.cos t + 1) + (n : ℝ) * P (Real.cos t) * (2 * Real.cos t + 1)) +
        P (Real.cos t) * Real.cos t * (2 * Real.cos t + 1) * (Real.cos t + 1)) +
        (α + β * (Real.cos t + 1) / 2) * (Real.cos t + 1) ^ (n + 1)) /
        ((Real.cos t + 1) ^ (n + 1) * Real.sqrt (2 * Real.cos t + 1)) = f t) :
    (((1 - Real.cos t ^ 2) * (-P' (Real.cos t) * (2 * Real.cos t + 1) * (Real.cos t + 1) -
        P (Real.cos t) * (Real.cos t + 1) + (n : ℝ) * P (Real.cos t) * (2 * Real.cos t + 1)) +
      P (Real.cos t) * Real.cos t * (2 * Real.cos t + 1) * (Real.cos t + 1)) +
      (α + β * (Real.cos t + 1) / 2) * (Real.cos t + 1) ^ (n + 1)) /
      ((Real.cos t + 1) ^ (n + 1) * Real.sqrt (2 * Real.cos t + 1)) = f t := by
  have h2c : 0 < 2 * Real.cos t + 1 := two_cos_add_one_pos_of_mem_Ioo ht
  have hc1 : Real.cos t + 1 ≠ 0 :=
    ne_of_gt (cos_add_one_pos_of_mem_Icc (Set.Ioo_subset_Icc_self ht))
  have hsq : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 := Real.sq_sqrt h2c.le
  have hne_s : Real.sqrt (2 * Real.cos t + 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2c)
  exact hstep h2c hc1 hsq hne_s

/-- Volume $t$-integral on $[-2\pi/3, 2\pi/3]$. -/
theorem integral_oloid_volume_t :
    ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
      Real.sqrt (2 * Real.cos t + 1) / (Real.cos t + 1) ^ 2 =
    (2 / 3) * TauCeti.Real.legendreK (Real.sqrt 3 / 2) +
      (4 / 3) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) := by
  let P : ℝ → ℝ := fun c ↦ -c / 3
  let P' : ℝ → ℝ := fun _ ↦ -1 / 3
  let f : ℝ → ℝ := fun t ↦ Real.sqrt (2 * Real.cos t + 1) / (Real.cos t + 1) ^ 2
  have heval := integral_eq_elliptic_of_ratTrig (f := f) (n := 2) (α := 1 / 3) (β := 2 / 3)
    (P := P) (P' := P')
    (by dsimp [P]; fun_prop)
    (fun c ↦ by dsimp [P, P']; simpa using ((hasDerivAt_id c).neg.div_const 3))
    (fun t _ ↦ by dsimp [f]; exact div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    (fun t ht ↦ ratTrig_identity_check t ht fun h2c hc1 _ hne_s ↦ by
      dsimp [f, P, P']
      have hc1_2 : (Real.cos t + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hc1
      have hc1_3 : (Real.cos t + 1) ^ (2 + 1) ≠ 0 := pow_ne_zero 3 hc1
      have hpoly :
          (((1 - Real.cos t ^ 2) * (-(-1 / 3) * (2 * Real.cos t + 1) * (Real.cos t + 1) -
              (-Real.cos t / 3) * (Real.cos t + 1) +
              (2 : ℝ) * (-Real.cos t / 3) * (2 * Real.cos t + 1)) +
            (-Real.cos t / 3) * Real.cos t * (2 * Real.cos t + 1) * (Real.cos t + 1)) +
            (1 / 3 + (2 / 3) * (Real.cos t + 1) / 2) * (Real.cos t + 1) ^ (2 + 1)) =
            (2 * Real.cos t + 1) * (Real.cos t + 1) := by ring
      rw [hpoly]
      have hrt : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 := Real.sq_sqrt h2c.le
      calc
        ((2 * Real.cos t + 1) * (Real.cos t + 1)) /
            ((Real.cos t + 1) ^ (2 + 1) * Real.sqrt (2 * Real.cos t + 1))
          = (Real.sqrt (2 * Real.cos t + 1) ^ 2 * (Real.cos t + 1)) /
              ((Real.cos t + 1) ^ 3 * Real.sqrt (2 * Real.cos t + 1)) := by
            rw [hrt]
        _ = Real.sqrt (2 * Real.cos t + 1) / (Real.cos t + 1) ^ 2 := by
            field_simp)
  dsimp [f] at heval
  linarith

private theorem poly_vol_ixx_nonneg {c : ℝ} (h2c : 0 ≤ 2 * c + 1) (hc : c ≤ 1) :
    0 ≤ -(4 * c ^ 5 + 13 * c ^ 4 + 10 * c ^ 3 - 4 * c ^ 2 - 22 * c - 10) := by
  set u := 2 * c + 1
  set v := 2 * (1 - c)
  have hu : 0 ≤ u := h2c
  have hv : 0 ≤ v := by linarith
  have hid : -(4 * c ^ 5 + 13 * c ^ 4 + 10 * c ^ 3 - 4 * c ^ 2 - 22 * c - 10) =
      (1 / 432) * v ^ 5 + (47 / 432) * u * v ^ 4 + (49 / 108) * u ^ 2 * v ^ 3 +
        (22 / 27) * u ^ 3 * v ^ 2 + (17 / 27) * u ^ 4 * v + (1 / 27) * u ^ 5 := by
    simp only [u, v]
    ring
  rw [hid]
  positivity

/-- Volume-parameterized $I_{xx}$ $t$-integral on $[-2\pi/3, 2\pi/3]$. -/
theorem integral_oloid_volume_ixx_t :
    ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
      -(Real.sqrt (2 * Real.cos t + 1) *
        (4 * Real.cos t ^ 5 + 13 * Real.cos t ^ 4 + 10 * Real.cos t ^ 3 -
          4 * Real.cos t ^ 2 - 22 * Real.cos t - 10)) / (30 * (Real.cos t + 1) ^ 4) =
    (32 / 45) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) -
      (2 / 45) * TauCeti.Real.legendreK (Real.sqrt 3 / 2) := by
  let P : ℝ → ℝ := fun c ↦
    -4 / 45 * c ^ 4 - 17 / 45 * c ^ 3 - 11 / 18 * c ^ 2 - 31 / 90 * c - 1 / 18
  let P' : ℝ → ℝ := fun c ↦
    -16 / 45 * c ^ 3 - 17 / 15 * c ^ 2 - 11 / 9 * c - 31 / 90
  let f : ℝ → ℝ := fun t ↦
    -(Real.sqrt (2 * Real.cos t + 1) *
      (4 * Real.cos t ^ 5 + 13 * Real.cos t ^ 4 + 10 * Real.cos t ^ 3 -
        4 * Real.cos t ^ 2 - 22 * Real.cos t - 10)) / (30 * (Real.cos t + 1) ^ 4)
  have heval := integral_eq_elliptic_of_ratTrig (f := f) (n := 4) (α := -1 / 45) (β := 16 / 45)
    (P := P) (P' := P')
    (by dsimp [P]; fun_prop)
    (fun c ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦
          (-4 / 45) * x ^ 4 - (17 / 45) * x ^ 3 - (11 / 18) * x ^ 2 -
            (31 / 90) * x - 1 / 18)
          ((-4 / 45) * ((4 : ℕ) * c ^ (4 - 1)) - (17 / 45) * ((3 : ℕ) * c ^ (3 - 1)) -
            (11 / 18) * ((2 : ℕ) * c ^ (2 - 1)) - (31 / 90) * 1) c :=
        ((((((hasDerivAt_pow 4 c).const_mul (-4 / 45)).sub
          ((hasDerivAt_pow 3 c).const_mul (17 / 45))).sub
          ((hasDerivAt_pow 2 c).const_mul (11 / 18))).sub
          ((hasDerivAt_id c).const_mul (31 / 90))).sub_const (1 / 18))
      refine hd.congr_deriv ?_
      dsimp [P']
      norm_num
      ring)
    (fun t ht ↦ by
      dsimp [f]
      have hpoly := poly_vol_ixx_nonneg
        (two_cos_add_one_nonneg_of_mem_Icc (Set.Ioo_subset_Icc_self ht)) (cos_le_one_of_real t)
      have hnum : 0 ≤ -(Real.sqrt (2 * Real.cos t + 1) *
          (4 * Real.cos t ^ 5 + 13 * Real.cos t ^ 4 + 10 * Real.cos t ^ 3 -
            4 * Real.cos t ^ 2 - 22 * Real.cos t - 10)) := by
        nlinarith [Real.sqrt_nonneg (2 * Real.cos t + 1)]
      exact div_nonneg hnum (by positivity))
    (fun t ht ↦ ratTrig_identity_check t ht fun h2c hc1 _ hne_s ↦ by
      dsimp [f, P, P']
      have hc1_4 : (Real.cos t + 1) ^ 4 ≠ 0 := pow_ne_zero 4 hc1
      have hc1_5 : (Real.cos t + 1) ^ (4 + 1) ≠ 0 := pow_ne_zero 5 hc1
      have hpoly :
          (((1 - Real.cos t ^ 2) *
              (-(-16 / 45 * Real.cos t ^ 3 - 17 / 15 * Real.cos t ^ 2 -
                  11 / 9 * Real.cos t - 31 / 90) *
                (2 * Real.cos t + 1) * (Real.cos t + 1) -
              (-4 / 45 * Real.cos t ^ 4 - 17 / 45 * Real.cos t ^ 3 -
                  11 / 18 * Real.cos t ^ 2 - 31 / 90 * Real.cos t - 1 / 18) *
                (Real.cos t + 1) +
              (4 : ℝ) * (-4 / 45 * Real.cos t ^ 4 - 17 / 45 * Real.cos t ^ 3 -
                  11 / 18 * Real.cos t ^ 2 - 31 / 90 * Real.cos t - 1 / 18) *
                (2 * Real.cos t + 1)) +
            (-4 / 45 * Real.cos t ^ 4 - 17 / 45 * Real.cos t ^ 3 -
                11 / 18 * Real.cos t ^ 2 - 31 / 90 * Real.cos t - 1 / 18) *
              Real.cos t * (2 * Real.cos t + 1) * (Real.cos t + 1)) +
            (-1 / 45 + (16 / 45) * (Real.cos t + 1) / 2) * (Real.cos t + 1) ^ (4 + 1)) =
            -(2 * Real.cos t + 1) * (Real.cos t + 1) *
              (4 * Real.cos t ^ 5 + 13 * Real.cos t ^ 4 + 10 * Real.cos t ^ 3 -
                4 * Real.cos t ^ 2 - 22 * Real.cos t - 10) / 30 := by
        ring
      rw [hpoly]
      have hrt : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 := Real.sq_sqrt h2c.le
      calc
        (-(2 * Real.cos t + 1) * (Real.cos t + 1) *
            (4 * Real.cos t ^ 5 + 13 * Real.cos t ^ 4 + 10 * Real.cos t ^ 3 -
              4 * Real.cos t ^ 2 - 22 * Real.cos t - 10) / 30) /
            ((Real.cos t + 1) ^ (4 + 1) * Real.sqrt (2 * Real.cos t + 1))
          = (-(Real.sqrt (2 * Real.cos t + 1) ^ 2) * (Real.cos t + 1) *
              (4 * Real.cos t ^ 5 + 13 * Real.cos t ^ 4 + 10 * Real.cos t ^ 3 -
                4 * Real.cos t ^ 2 - 22 * Real.cos t - 10) / 30) /
              ((Real.cos t + 1) ^ 5 * Real.sqrt (2 * Real.cos t + 1)) := by
            rw [hrt]
        _ = -(Real.sqrt (2 * Real.cos t + 1) *
              (4 * Real.cos t ^ 5 + 13 * Real.cos t ^ 4 + 10 * Real.cos t ^ 3 -
                4 * Real.cos t ^ 2 - 22 * Real.cos t - 10)) / (30 * (Real.cos t + 1) ^ 4) := by
            field_simp)
  dsimp [f] at heval
  linarith

private theorem poly_vol_iyy_nonneg {c : ℝ} (h2c : 0 ≤ 2 * c + 1) :
    0 ≤ 8 * c ^ 5 + 36 * c ^ 4 + 64 * c ^ 3 + 53 * c ^ 2 + 4 * c + 15 := by
  set u := 2 * c + 1
  have hu : 0 ≤ u := h2c
  have hid3 : 8 * c ^ 5 + 36 * c ^ 4 + 64 * c ^ 3 + 53 * c ^ 2 + 4 * c + 15 =
      (1 / 4) * u ^ 5 + u ^ 4 + (3 / 2) * u * (u - 1) ^ 2 +
        (13 / 4) * (u - 3 / 2) ^ 2 + 207 / 16 := by
    simp only [u]; ring
  rw [hid3]
  positivity

/-- Volume-parameterized $I_{yy}$ $t$-integral on $[-2\pi/3, 2\pi/3]$. -/
theorem integral_oloid_volume_iyy_t :
    ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
      (Real.sqrt (2 * Real.cos t + 1) *
        (8 * Real.cos t ^ 5 + 36 * Real.cos t ^ 4 + 64 * Real.cos t ^ 3 +
          53 * Real.cos t ^ 2 + 4 * Real.cos t + 15)) / (60 * (Real.cos t + 1) ^ 4) =
    (71 / 45) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) -
      (19 / 90) * TauCeti.Real.legendreK (Real.sqrt 3 / 2) := by
  let Q : ℝ → ℝ := fun c ↦
    4 / 45 * c ^ 4 + 5 / 36 * c ^ 3 - 1 / 5 * c ^ 2 - 89 / 180 * c - 8 / 45
  let Q' : ℝ → ℝ := fun c ↦
    16 / 45 * c ^ 3 + 5 / 12 * c ^ 2 - 2 / 5 * c - 89 / 180
  let f : ℝ → ℝ := fun t ↦
    (Real.sqrt (2 * Real.cos t + 1) *
      (8 * Real.cos t ^ 5 + 36 * Real.cos t ^ 4 + 64 * Real.cos t ^ 3 +
        53 * Real.cos t ^ 2 + 4 * Real.cos t + 15)) / (60 * (Real.cos t + 1) ^ 4)
  have heval := integral_eq_elliptic_of_ratTrig (f := f) (n := 4) (α := -19 / 180) (β := 71 / 90)
    (P := Q) (P' := Q')
    (by dsimp [Q]; fun_prop)
    (fun c ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦
          (4 / 45) * x ^ 4 + (5 / 36) * x ^ 3 - (1 / 5) * x ^ 2 -
            (89 / 180) * x - 8 / 45)
          ((4 / 45) * ((4 : ℕ) * c ^ (4 - 1)) + (5 / 36) * ((3 : ℕ) * c ^ (3 - 1)) -
            (1 / 5) * ((2 : ℕ) * c ^ (2 - 1)) - (89 / 180) * 1) c :=
        ((((((hasDerivAt_pow 4 c).const_mul (4 / 45)).add
          ((hasDerivAt_pow 3 c).const_mul (5 / 36))).sub
          ((hasDerivAt_pow 2 c).const_mul (1 / 5))).sub
          ((hasDerivAt_id c).const_mul (89 / 180))).sub_const (8 / 45))
      refine hd.congr_deriv ?_
      dsimp [Q']
      norm_num
      ring)
    (fun t ht ↦ by
      dsimp [f]
      have hpoly := poly_vol_iyy_nonneg
        (two_cos_add_one_nonneg_of_mem_Icc (Set.Ioo_subset_Icc_self ht))
      exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hpoly) (by positivity))
    (fun t ht ↦ ratTrig_identity_check t ht fun h2c hc1 _ hne_s ↦ by
      dsimp [f, Q, Q']
      have hc1_4 : (Real.cos t + 1) ^ 4 ≠ 0 := pow_ne_zero 4 hc1
      have hc1_5 : (Real.cos t + 1) ^ (4 + 1) ≠ 0 := pow_ne_zero 5 hc1
      have hpoly :
          (((1 - Real.cos t ^ 2) *
              (-(16 / 45 * Real.cos t ^ 3 + 5 / 12 * Real.cos t ^ 2 -
                  2 / 5 * Real.cos t - 89 / 180) *
                (2 * Real.cos t + 1) * (Real.cos t + 1) -
              (4 / 45 * Real.cos t ^ 4 + 5 / 36 * Real.cos t ^ 3 -
                  1 / 5 * Real.cos t ^ 2 - 89 / 180 * Real.cos t - 8 / 45) *
                (Real.cos t + 1) +
              (4 : ℝ) * (4 / 45 * Real.cos t ^ 4 + 5 / 36 * Real.cos t ^ 3 -
                  1 / 5 * Real.cos t ^ 2 - 89 / 180 * Real.cos t - 8 / 45) *
                (2 * Real.cos t + 1)) +
            (4 / 45 * Real.cos t ^ 4 + 5 / 36 * Real.cos t ^ 3 -
                1 / 5 * Real.cos t ^ 2 - 89 / 180 * Real.cos t - 8 / 45) *
              Real.cos t * (2 * Real.cos t + 1) * (Real.cos t + 1)) +
            (-19 / 180 + (71 / 90) * (Real.cos t + 1) / 2) * (Real.cos t + 1) ^ (4 + 1)) =
            (2 * Real.cos t + 1) * (Real.cos t + 1) *
              (8 * Real.cos t ^ 5 + 36 * Real.cos t ^ 4 + 64 * Real.cos t ^ 3 +
                53 * Real.cos t ^ 2 + 4 * Real.cos t + 15) / 60 := by
        ring
      rw [hpoly]
      have hrt : Real.sqrt (2 * Real.cos t + 1) ^ 2 = 2 * Real.cos t + 1 := Real.sq_sqrt h2c.le
      calc
        ((2 * Real.cos t + 1) * (Real.cos t + 1) *
            (8 * Real.cos t ^ 5 + 36 * Real.cos t ^ 4 + 64 * Real.cos t ^ 3 +
              53 * Real.cos t ^ 2 + 4 * Real.cos t + 15) / 60) /
            ((Real.cos t + 1) ^ (4 + 1) * Real.sqrt (2 * Real.cos t + 1))
          = (Real.sqrt (2 * Real.cos t + 1) ^ 2 * (Real.cos t + 1) *
              (8 * Real.cos t ^ 5 + 36 * Real.cos t ^ 4 + 64 * Real.cos t ^ 3 +
                53 * Real.cos t ^ 2 + 4 * Real.cos t + 15) / 60) /
              ((Real.cos t + 1) ^ 5 * Real.sqrt (2 * Real.cos t + 1)) := by
            rw [hrt]
        _ = (Real.sqrt (2 * Real.cos t + 1) *
              (8 * Real.cos t ^ 5 + 36 * Real.cos t ^ 4 + 64 * Real.cos t ^ 3 +
                53 * Real.cos t ^ 2 + 4 * Real.cos t + 15)) / (60 * (Real.cos t + 1) ^ 4) := by
            field_simp)
  dsimp [f] at heval
  linarith

private theorem cos_four_mul_eq (t : ℝ) :
    Real.cos (4 * t) = 8 * Real.cos t ^ 4 - 8 * Real.cos t ^ 2 + 1 := by
  have h1 : 4 * t = 2 * (2 * t) := by ring
  rw [h1, Real.cos_two_mul, Real.cos_two_mul]
  ring

private theorem cos_five_mul_eq (t : ℝ) :
    Real.cos (5 * t) = 16 * Real.cos t ^ 5 - 20 * Real.cos t ^ 3 + 5 * Real.cos t := by
  have h1 : 5 * t = 3 * t + 2 * t := by ring
  have h2 : 3 * t - 2 * t = t := by ring
  have hsum : Real.cos (3 * t + 2 * t) + Real.cos (3 * t - 2 * t) =
      2 * Real.cos (3 * t) * Real.cos (2 * t) := by
    rw [Real.cos_add, Real.cos_sub]
    ring
  rw [← h1, h2] at hsum
  rw [Real.cos_three_mul, Real.cos_two_mul] at hsum
  linarith [show 2 * (4 * Real.cos t ^ 3 - 3 * Real.cos t) * (2 * Real.cos t ^ 2 - 1) - Real.cos t =
    16 * Real.cos t ^ 5 - 20 * Real.cos t ^ 3 + 5 * Real.cos t by ring]

private theorem cos_six_mul_eq (t : ℝ) :
    Real.cos (6 * t) = 32 * Real.cos t ^ 6 - 48 * Real.cos t ^ 4 + 18 * Real.cos t ^ 2 - 1 := by
  have h1 : 6 * t = 2 * (3 * t) := by ring
  rw [h1, Real.cos_two_mul, Real.cos_three_mul]
  ring

private theorem surface_ixx_trig_reduce (t : ℝ) (hc1 : Real.cos t + 1 ≠ 0) :
    -(Real.cos t ^ 2 *
      (-2510 * Real.cos t + 547 * Real.cos (2 * t) + 1129 * Real.cos (3 * t) +
        648 * Real.cos (4 * t) + 181 * Real.cos (5 * t) +
        21 * Real.cos (6 * t) - 1744)) /
      (15360 * Real.cos (t / 2) ^ 8 * Real.sqrt (2 * Real.cos t + 1)) =
    (Real.cos t ^ 2 *
      (-(42 * Real.cos t ^ 6 + 181 * Real.cos t ^ 5 + 261 * Real.cos t ^ 4 +
        56 * Real.cos t ^ 3 - 232 * Real.cos t ^ 2 - 312 * Real.cos t - 104))) /
      (60 * (Real.cos t + 1) ^ 4 * Real.sqrt (2 * Real.cos t + 1)) := by
  have hcos8 : Real.cos (t / 2) ^ 8 = (Real.cos t + 1) ^ 4 / 16 := by
    have h2 : Real.cos (t / 2) ^ 2 = (Real.cos t + 1) / 2 := by
      linarith [cos_add_one_eq_two_cos_half_sq t]
    calc
      Real.cos (t / 2) ^ 8 = (Real.cos (t / 2) ^ 2) ^ 4 := by ring
      _ = ((Real.cos t + 1) / 2) ^ 4 := by rw [h2]
      _ = (Real.cos t + 1) ^ 4 / 16 := by ring
  rw [hcos8, Real.cos_two_mul, Real.cos_three_mul, cos_four_mul_eq, cos_five_mul_eq, cos_six_mul_eq]
  have hpow : (Real.cos t + 1) ^ 4 ≠ 0 := pow_ne_zero 4 hc1
  by_cases hs : Real.sqrt (2 * Real.cos t + 1) = 0
  · simp [hs]
  · field_simp
    ring

private theorem poly_surf_ixx_nonneg {c : ℝ} (h2c : 0 ≤ 2 * c + 1) (hc : c ≤ 1) :
    0 ≤ -(42 * c ^ 6 + 181 * c ^ 5 + 261 * c ^ 4 + 56 * c ^ 3 -
      232 * c ^ 2 - 312 * c - 104) := by
  set u := 2 * c + 1
  set v := 2 * (1 - c)
  have hu : 0 ≤ u := h2c
  have hv : 0 ≤ v := by linarith
  have hid : -(42 * c ^ 6 + 181 * c ^ 5 + 261 * c ^ 4 + 56 * c ^ 3 -
      232 * c ^ 2 - 312 * c - 104) =
      (1 / 432) * v ^ 6 + (25 / 96) * u * v ^ 5 + (29 / 18) * u ^ 2 * v ^ 4 +
        (479 / 108) * u ^ 3 * v ^ 3 + (58 / 9) * u ^ 4 * v ^ 2 +
        (25 / 6) * u ^ 5 * v + (4 / 27) * u ^ 6 := by
    simp only [u, v]
    ring
  rw [hid]
  positivity

/-- Surface-parameterized $I_{xx}$ $t$-integral on $[-2\pi/3, 2\pi/3]$. -/
theorem integral_oloid_surface_ixx_t :
    ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
      -(Real.cos t ^ 2 *
        (-2510 * Real.cos t + 547 * Real.cos (2 * t) + 1129 * Real.cos (3 * t) +
          648 * Real.cos (4 * t) + 181 * Real.cos (5 * t) +
          21 * Real.cos (6 * t) - 1744)) /
        (15360 * Real.cos (t / 2) ^ 8 * Real.sqrt (2 * Real.cos t + 1)) =
    (32 / 45) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) -
      (2 / 45) * TauCeti.Real.legendreK (Real.sqrt 3 / 2) := by
  let P : ℝ → ℝ := fun c ↦
    -c ^ 6 / 10 - 23 * c ^ 5 / 60 - 17 * c ^ 4 / 36 - 13 * c ^ 3 / 90 +
      11 * c ^ 2 / 90 - c / 9 - 4 / 45
  let P' : ℝ → ℝ := fun c ↦
    -3 / 5 * c ^ 5 - 23 / 12 * c ^ 4 - 17 / 9 * c ^ 3 - 13 / 30 * c ^ 2 + 11 / 45 * c - 1 / 9
  let f : ℝ → ℝ := fun t ↦
    -(Real.cos t ^ 2 *
      (-2510 * Real.cos t + 547 * Real.cos (2 * t) + 1129 * Real.cos (3 * t) +
        648 * Real.cos (4 * t) + 181 * Real.cos (5 * t) +
        21 * Real.cos (6 * t) - 1744)) /
      (15360 * Real.cos (t / 2) ^ 8 * Real.sqrt (2 * Real.cos t + 1))
  have heval := integral_eq_elliptic_of_ratTrig (f := f) (n := 4) (α := -1 / 45) (β := 16 / 45)
    (P := P) (P' := P')
    (by dsimp [P]; fun_prop)
    (fun c ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦
          -x ^ 6 / 10 - 23 * x ^ 5 / 60 - 17 * x ^ 4 / 36 - 13 * x ^ 3 / 90 +
            11 * x ^ 2 / 90 - x / 9 - 4 / 45)
          (-((6 : ℕ) * c ^ (6 - 1)) / 10 - 23 * ((5 : ℕ) * c ^ (5 - 1)) / 60 -
            17 * ((4 : ℕ) * c ^ (4 - 1)) / 36 - 13 * ((3 : ℕ) * c ^ (3 - 1)) / 90 +
            11 * ((2 : ℕ) * c ^ (2 - 1)) / 90 - 1 / 9) c :=
        ((((((hasDerivAt_pow 6 c).neg.div_const 10).sub
          (((hasDerivAt_pow 5 c).const_mul 23).div_const 60)).sub
          (((hasDerivAt_pow 4 c).const_mul 17).div_const 36)).sub
          (((hasDerivAt_pow 3 c).const_mul 13).div_const 90)).add
          (((hasDerivAt_pow 2 c).const_mul 11).div_const 90)).sub
          ((hasDerivAt_id c).div_const 9) |>.sub_const (4 / 45)
      refine hd.congr_deriv ?_
      dsimp [P']
      norm_num
      ring)
    (fun t ht ↦ by
      dsimp [f]
      have hc1 : Real.cos t + 1 ≠ 0 :=
        ne_of_gt (cos_add_one_pos_of_mem_Icc (Set.Ioo_subset_Icc_self ht))
      rw [surface_ixx_trig_reduce t hc1]
      have hpoly := poly_surf_ixx_nonneg
        (two_cos_add_one_nonneg_of_mem_Icc (Set.Ioo_subset_Icc_self ht)) (cos_le_one_of_real t)
      exact div_nonneg (mul_nonneg (sq_nonneg _) hpoly) (by positivity))
    (fun t ht ↦ ratTrig_identity_check t ht fun _ hc1 _ hne_s ↦ by
      dsimp [f, P, P']
      rw [surface_ixx_trig_reduce t hc1]
      have hc1_4 : (Real.cos t + 1) ^ 4 ≠ 0 := pow_ne_zero 4 hc1
      have hc1_5 : (Real.cos t + 1) ^ (4 + 1) ≠ 0 := pow_ne_zero 5 hc1
      have hpoly :
          (((1 - Real.cos t ^ 2) *
              (-(-3 / 5 * Real.cos t ^ 5 - 23 / 12 * Real.cos t ^ 4 - 17 / 9 * Real.cos t ^ 3 -
                  13 / 30 * Real.cos t ^ 2 + 11 / 45 * Real.cos t - 1 / 9) *
                (2 * Real.cos t + 1) * (Real.cos t + 1) -
              (-Real.cos t ^ 6 / 10 - 23 * Real.cos t ^ 5 / 60 - 17 * Real.cos t ^ 4 / 36 -
                  13 * Real.cos t ^ 3 / 90 + 11 * Real.cos t ^ 2 / 90 - Real.cos t / 9 - 4 / 45) *
                (Real.cos t + 1) +
              (4 : ℝ) *
                (-Real.cos t ^ 6 / 10 - 23 * Real.cos t ^ 5 / 60 - 17 * Real.cos t ^ 4 / 36 -
                  13 * Real.cos t ^ 3 / 90 + 11 * Real.cos t ^ 2 / 90 - Real.cos t / 9 - 4 / 45) *
                (2 * Real.cos t + 1)) +
            (-Real.cos t ^ 6 / 10 - 23 * Real.cos t ^ 5 / 60 - 17 * Real.cos t ^ 4 / 36 -
                13 * Real.cos t ^ 3 / 90 + 11 * Real.cos t ^ 2 / 90 - Real.cos t / 9 - 4 / 45) *
              Real.cos t * (2 * Real.cos t + 1) * (Real.cos t + 1)) +
            (-1 / 45 + (16 / 45) * (Real.cos t + 1) / 2) * (Real.cos t + 1) ^ (4 + 1)) =
            (Real.cos t + 1) *
              (Real.cos t ^ 2 *
                (-(42 * Real.cos t ^ 6 + 181 * Real.cos t ^ 5 + 261 * Real.cos t ^ 4 +
                  56 * Real.cos t ^ 3 - 232 * Real.cos t ^ 2 - 312 * Real.cos t - 104))) / 60 := by
        ring
      rw [hpoly]
      have hpow5 : (Real.cos t + 1) ^ (4 + 1) = (Real.cos t + 1) ^ 4 * (Real.cos t + 1) :=
        pow_succ (Real.cos t + 1) 4
      rw [hpow5]
      field_simp)
  dsimp [f] at heval
  linarith

private theorem surface_iyy_trig_reduce (t : ℝ) (hc1 : Real.cos t + 1 ≠ 0) :
    ((542 * Real.cos t + 322 * Real.cos (2 * t) + 122 * Real.cos (3 * t) +
        21 * Real.cos (4 * t) + 361) * Real.tan (t / 2) ^ 2) /
      (240 * Real.sqrt (2 * Real.cos t + 1)) =
    ((42 * Real.cos t ^ 4 + 122 * Real.cos t ^ 3 + 119 * Real.cos t ^ 2 +
        44 * Real.cos t + 15) * (1 - Real.cos t)) /
      (60 * (Real.cos t + 1) * Real.sqrt (2 * Real.cos t + 1)) := by
  have hcos2 : Real.cos (t / 2) ^ 2 = (Real.cos t + 1) / 2 := by
    linarith [cos_add_one_eq_two_cos_half_sq t]
  have hsin2 : Real.sin (t / 2) ^ 2 = (1 - Real.cos t) / 2 := by
    linarith [Real.sin_sq_add_cos_sq (t / 2), hcos2]
  have htan2 : Real.tan (t / 2) ^ 2 = (1 - Real.cos t) / (Real.cos t + 1) := by
    rw [Real.tan_eq_sin_div_cos, div_pow, hsin2, hcos2]
    field_simp
  rw [htan2, Real.cos_two_mul, Real.cos_three_mul, cos_four_mul_eq]
  by_cases hs : Real.sqrt (2 * Real.cos t + 1) = 0
  · simp [hs]
  · field_simp
    ring

private theorem poly_surf_iyy_nonneg {c : ℝ} (h2c : 0 ≤ 2 * c + 1) :
    0 ≤ 42 * c ^ 4 + 122 * c ^ 3 + 119 * c ^ 2 + 44 * c + 15 := by
  set u := 2 * c + 1
  have hu : 0 ≤ u := h2c
  have hid : 42 * c ^ 4 + 122 * c ^ 3 + 119 * c ^ 2 + 44 * c + 15 =
      (21 / 8) * u ^ 4 + (19 / 4) * u * (u - 1) ^ 2 +
        (1 / 148) * (37 * u - 14) ^ 2 + 2605 / 296 := by
    simp only [u]
    ring
  rw [hid]
  positivity

/-- Surface-parameterized $I_{yy}$ $t$-integral on $[-2\pi/3, 2\pi/3]$. -/
theorem integral_oloid_surface_iyy_t :
    ∫ t in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
      ((542 * Real.cos t + 322 * Real.cos (2 * t) + 122 * Real.cos (3 * t) +
          21 * Real.cos (4 * t) + 361) * Real.tan (t / 2) ^ 2) /
        (240 * Real.sqrt (2 * Real.cos t + 1)) =
    (71 / 45) * TauCeti.Real.legendreEc (Real.sqrt 3 / 2) -
      (19 / 90) * TauCeti.Real.legendreK (Real.sqrt 3 / 2) := by
  let P : ℝ → ℝ := fun c ↦ -(18 * c ^ 3 + 30 * c ^ 2 - 7 * c + 41) / 180
  let P' : ℝ → ℝ := fun c ↦ -(54 * c ^ 2 + 60 * c - 7) / 180
  let f : ℝ → ℝ := fun t ↦
    ((542 * Real.cos t + 322 * Real.cos (2 * t) + 122 * Real.cos (3 * t) +
        21 * Real.cos (4 * t) + 361) * Real.tan (t / 2) ^ 2) /
      (240 * Real.sqrt (2 * Real.cos t + 1))
  have heval := integral_eq_elliptic_of_ratTrig (f := f) (n := 1) (α := -19 / 180) (β := 71 / 90)
    (P := P) (P' := P')
    (by dsimp [P]; fun_prop)
    (fun c ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ -(18 * x ^ 3 + 30 * x ^ 2 - 7 * x + 41) / 180)
          (-(18 * ((3 : ℕ) * c ^ (3 - 1)) + 30 * ((2 : ℕ) * c ^ (2 - 1)) - 7 * 1) / 180) c :=
        (((((hasDerivAt_pow 3 c).const_mul 18).add
          ((hasDerivAt_pow 2 c).const_mul 30)).sub
          ((hasDerivAt_id c).const_mul 7)).add_const 41).neg.div_const 180
      refine hd.congr_deriv ?_
      dsimp [P']
      norm_num
      ring)
    (fun t ht ↦ by
      dsimp [f]
      have hc1 : Real.cos t + 1 ≠ 0 :=
        ne_of_gt (cos_add_one_pos_of_mem_Icc (Set.Ioo_subset_Icc_self ht))
      rw [surface_iyy_trig_reduce t hc1]
      have hpoly := poly_surf_iyy_nonneg
        (two_cos_add_one_nonneg_of_mem_Icc (Set.Ioo_subset_Icc_self ht))
      have h1c : 0 ≤ 1 - Real.cos t := sub_nonneg.mpr (cos_le_one_of_real t)
      have hc1_pos : 0 < Real.cos t + 1 := cos_add_one_pos_of_mem_Icc (Set.Ioo_subset_Icc_self ht)
      exact div_nonneg (mul_nonneg hpoly h1c) (by positivity))
    (fun t ht ↦ ratTrig_identity_check t ht fun _ hc1 _ hne_s ↦ by
      dsimp [f, P, P']
      rw [surface_iyy_trig_reduce t hc1]
      have hc1_2 : (Real.cos t + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hc1
      have hpoly :
          (((1 - Real.cos t ^ 2) *
              (-(-(54 * Real.cos t ^ 2 + 60 * Real.cos t - 7) / 180) *
                (2 * Real.cos t + 1) * (Real.cos t + 1) -
              (-(18 * Real.cos t ^ 3 + 30 * Real.cos t ^ 2 - 7 * Real.cos t + 41) / 180) *
                (Real.cos t + 1) +
              ((1 : ℕ) : ℝ) *
                (-(18 * Real.cos t ^ 3 + 30 * Real.cos t ^ 2 - 7 * Real.cos t + 41) / 180) *
                (2 * Real.cos t + 1)) +
            (-(18 * Real.cos t ^ 3 + 30 * Real.cos t ^ 2 - 7 * Real.cos t + 41) / 180) *
              Real.cos t * (2 * Real.cos t + 1) * (Real.cos t + 1)) +
            (-19 / 180 + (71 / 90) * (Real.cos t + 1) / 2) * (Real.cos t + 1) ^ 2) =
            (Real.cos t + 1) *
              ((42 * Real.cos t ^ 4 + 122 * Real.cos t ^ 3 + 119 * Real.cos t ^ 2 +
                44 * Real.cos t + 15) * (1 - Real.cos t)) / 60 := by
        ring
      have hpow2 : (Real.cos t + 1) ^ (1 + 1) = (Real.cos t + 1) ^ 2 := by ring
      rw [hpow2, hpoly, show (Real.cos t + 1) ^ 2 = (Real.cos t + 1) * (Real.cos t + 1) by ring]
      field_simp)
  dsimp [f] at heval
  linarith

end Papers.arxiv_2603_15145
