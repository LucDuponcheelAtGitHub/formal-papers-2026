module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, "A number field
   extension of Ramanujan's identity and its integral representation via the generalized Riemann
   Xi-function", arXiv:2610.21800, https://arxiv.org/abs/2610.21800v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21800.ContourShift

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.Complex.VerticalStrip.Growth

/-!
# Functional Equations and Uniform Vertical-Strip Bounds

This module proves the functional equations and vertical-strip growth/decay estimates from
Sections 1 and 3 of Bansal (`arXiv:2610.21800`) under standard Lean axioms:
1. Normalization bridges relating `NumberField.Hecke.completedDedekindZeta`,
   `completedDedekindZetaOmega`, `entireXi`, and `generalizedRiemannXi`, together with the
   asymmetric functional equation for $\zeta_K(s)$ (Lemma 3.1).
2. Uniform vertical-strip bounds for $\sin(\pi s)^{-d}$, $\zeta_K(s)$, $\Omega_K(s)^k y^s$, the
   $\lambda_K$-integrand, and the $G_K$-integrand, yielding vertical integrability and contour
   abscissa independence of `numberFieldLambda`.

## Source correspondence

* `Number_field_extension_of_Ramanujan_id._Bansal.tex` (`arXiv:2610.21800v2`):
  - Eqs. (1.6), (1.9), (1.10) (`...:174–195`):
    `completedDedekindZetaOmega_one_sub`, `entireXi_eq_mul_omega`, `generalizedRiemannXi_eq_formula`
  - Lemma 3.1 (`...:381–387`), Eq. (3.3) (`...:383`): `dedekindZetaCont_asymm_funcEq`
  - Eq. (1.21) (`...:269`) convergence and contour independence:
    `exists_norm_lambdaIntegrand_le_strip`, `integrable_lambdaIntegrand`,
    `numberFieldLambda_indep_delta`
-/

public section

noncomputable section

open Complex Filter MeasureTheory NumberField NumberField.Hecke NumberField.InfinitePlace Set
  TauCeti.Contour Topology
open scoped BigOperators Nat Real

namespace Papers.arxiv_2610_21800

/-! ### Part 1: Normalization Bridges and Functional Equations -/

/-- The degree of a number field equals $r_1 + 2 r_2$. -/
theorem finrank_eq_nrRealPlaces_add_two_mul_nrComplexPlaces
    (K : Type*) [Field K] [NumberField K] :
    Module.finrank ℚ K = nrRealPlaces K + 2 * nrComplexPlaces K :=
  (NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K).symm

private lemma ofReal_mul_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    ((a * b : ℝ) : ℂ) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ z := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos ha hb).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'), ← Complex.exp_add,
    ← Complex.ofReal_log (mul_pos ha hb).le, ← Complex.ofReal_log ha.le,
    ← Complex.ofReal_log hb.le, Real.log_mul ha.ne' hb.ne']
  push_cast; ring_nf

private lemma ofReal_div_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    ((a / b : ℝ) : ℂ) ^ z = (a : ℂ) ^ z / (b : ℂ) ^ z := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos ha hb).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'), ← Complex.exp_sub,
    ← Complex.ofReal_log (div_pos ha hb).le, ← Complex.ofReal_log ha.le,
    ← Complex.ofReal_log hb.le, Real.log_div ha.ne' hb.ne']
  push_cast; ring_nf

private lemma ofReal_pow_cpow {a : ℝ} (ha : 0 < a) (n : ℕ) (z : ℂ) :
    ((a ^ n : ℝ) : ℂ) ^ z = ((a : ℂ) ^ z) ^ n := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_pos ha n).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'), ← Complex.exp_nat_mul,
    ← Complex.ofReal_log (pow_pos ha n).le, ← Complex.ofReal_log ha.le, Real.log_pow]
  push_cast; ring_nf

private lemma Gammaℝ_ne_zero_of_ne_neg_nat {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    Complex.Gammaℝ s ≠ 0 := by
  rw [ne_eq, Complex.Gammaℝ_eq_zero_iff]
  rintro ⟨n, hn⟩; exact hs (2 * n) (by push_cast; exact hn)

private lemma Gammaℂ_ne_zero_of_ne_neg_nat {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    Complex.Gammaℂ s ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero h2pi]; exact exp_ne_zero _
  exact mul_ne_zero (mul_ne_zero two_ne_zero hpow) (Complex.Gamma_ne_zero hs)

private lemma completedDedekindZeta_eq_mul_dedekindZetaCont (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    NumberField.Hecke.completedDedekindZeta K s =
      (absDiscr K : ℂ) ^ (s / 2) * Complex.Gammaℝ s ^ nrRealPlaces K *
        Complex.Gammaℂ s ^ nrComplexPlaces K * dedekindZetaCont K s := by
  have hGR := Gammaℝ_ne_zero_of_ne_neg_nat hs
  have hGC := Gammaℂ_ne_zero_of_ne_neg_nat hs
  have hD : (absDiscr K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (absDiscr_pos K).ne'
  rw [dedekindZetaCont_def, ← absDiscr_def]
  have hDpow : (absDiscr K : ℂ) ^ (s / 2) * (absDiscr K : ℂ) ^ (-s / 2) = 1 := by
    rw [← Complex.cpow_add _ _ hD, show s / 2 + -s / 2 = 0 by ring, Complex.cpow_zero]
  have hR : Complex.Gammaℝ s ^ nrRealPlaces K * (Complex.Gammaℝ s)⁻¹ ^ nrRealPlaces K = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hGR, one_pow]
  have hC : Complex.Gammaℂ s ^ nrComplexPlaces K * (Complex.Gammaℂ s)⁻¹ ^ nrComplexPlaces K =
      1 := by rw [← mul_pow, mul_inv_cancel₀ hGC, one_pow]
  calc NumberField.Hecke.completedDedekindZeta K s
      = 1 * 1 * 1 * NumberField.Hecke.completedDedekindZeta K s := by ring
    _ = ((absDiscr K : ℂ) ^ (s / 2) * (absDiscr K : ℂ) ^ (-s / 2)) *
          (Complex.Gammaℝ s ^ nrRealPlaces K * (Complex.Gammaℝ s)⁻¹ ^ nrRealPlaces K) *
          (Complex.Gammaℂ s ^ nrComplexPlaces K * (Complex.Gammaℂ s)⁻¹ ^ nrComplexPlaces K) *
          NumberField.Hecke.completedDedekindZeta K s := by rw [hDpow, hR, hC]
    _ = _ := by ring

/-- Normalization bridge between `NumberField.Hecke.completedDedekindZeta` and
`completedDedekindZetaOmega`: $\Lambda_K(s) = 2^{r_2} \Omega_K(s)$ off $-\mathbb{N}$. -/
theorem completedDedekindZeta_eq_mul_omega (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    NumberField.Hecke.completedDedekindZeta K s =
      (2 : ℂ) ^ nrComplexPlaces K * completedDedekindZetaOmega K s := by
  rw [completedDedekindZeta_eq_mul_dedekindZetaCont K hs, completedDedekindZetaOmega_def]
  have hpi := Real.pi_pos
  have hd := finrank_eq_nrRealPlaces_add_two_mul_nrComplexPlaces K
  rw [Complex.Gammaℝ_def, Complex.Gammaℂ_def, mul_pow, mul_pow, mul_pow,
    ofReal_div_cpow (absDiscr_pos K) (by positivity),
    ofReal_mul_cpow (by positivity) (by positivity),
    ofReal_pow_cpow (by norm_num : (0 : ℝ) < 4), ofReal_pow_cpow hpi]
  have h4 : ((4 : ℝ) : ℂ) ^ (s / 2) = (2 : ℂ) ^ s := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ofReal_pow_cpow (by norm_num), pow_two,
      show ((2 : ℝ) : ℂ) = 2 by norm_num,
      ← Complex.cpow_add _ _ (two_ne_zero : (2 : ℂ) ≠ 0), show s / 2 + s / 2 = s by ring]
  have hpi2 : ((Real.pi : ℂ) ^ (s / 2)) ^ 2 = (Real.pi : ℂ) ^ s := by
    rw [pow_two, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpi.ne'),
      show s / 2 + s / 2 = s by ring]
  have h2pi_pow : (2 * (Real.pi : ℂ)) ^ (-s) =
      (((4 : ℝ) : ℂ) ^ (s / 2))⁻¹ * (((Real.pi : ℂ) ^ (s / 2)) ^ 2)⁻¹ := by
    rw [h4, hpi2, show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ofReal_mul_cpow (by norm_num) hpi, Complex.cpow_neg, Complex.cpow_neg]; push_cast; rfl
  rw [h2pi_pow, neg_div, Complex.cpow_neg, hd, pow_add, pow_mul, mul_pow, inv_pow, inv_pow,
    inv_pow]
  have h4ne : (((4 : ℝ) : ℂ) ^ (s / 2)) ^ nrComplexPlaces K ≠ 0 :=
    pow_ne_zero _ (by rw [Complex.cpow_def_of_ne_zero (by norm_num)]; exact exp_ne_zero _)
  have hpine : ((Real.pi : ℂ) ^ (s / 2)) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpi.ne')]; exact exp_ne_zero _
  field_simp [h4ne, pow_ne_zero (nrRealPlaces K) hpine,
    pow_ne_zero (nrComplexPlaces K) (pow_ne_zero 2 hpine)]

/-- Functional equation Eq. (1.6) (`Number_field_extension_of_Ramanujan_id._Bansal.tex:174`):
$\Omega_K(1 - s) = \Omega_K(s)$ off $\mathbb{Z}$. -/
theorem completedDedekindZetaOmega_one_sub (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    completedDedekindZetaOmega K (1 - s) = completedDedekindZetaOmega K s := by
  have hs_neg : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n ↦ by simpa using hs (-(n : ℤ))
  have h1s_neg : ∀ n : ℕ, 1 - s ≠ -(n : ℂ) := fun n h ↦
    hs ((n : ℤ) + 1) (by push_cast; linear_combination -h)
  apply mul_left_cancel₀ (pow_ne_zero (nrComplexPlaces K) (two_ne_zero : (2 : ℂ) ≠ 0))
  rw [← completedDedekindZeta_eq_mul_omega K h1s_neg, ← completedDedekindZeta_eq_mul_omega K hs_neg,
    completedDedekindZeta_one_sub]

/-- Relation Eq. (1.9) (`Number_field_extension_of_Ramanujan_id._Bansal.tex:189`):
$\xi_K(s) = \frac{1}{2} s(s - 1)\Omega_K(s)$ off $-\mathbb{N} \cup \{1\}$. -/
theorem entireXi_eq_mul_omega (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs0 : ∀ n : ℕ, s ≠ -(n : ℂ)) (hs1 : s ≠ 1) :
    entireXi K s = (1 / 2 : ℂ) * s * (s - 1) * completedDedekindZetaOmega K s := by
  rw [entireXi_def, NumberField.dedekindXi_eq_mul_completedDedekindZeta (by simpa using hs0 0) hs1,
    completedDedekindZeta_eq_mul_omega K hs0]
  field_simp [pow_ne_zero (nrComplexPlaces K) (two_ne_zero : (2 : ℂ) ≠ 0)]

/-- $\xi_K(s)$ is entire. -/
theorem entireXi_differentiable (K : Type*) [Field K] [NumberField K] :
    Differentiable ℂ (entireXi K) := by
  rw [show entireXi K = fun s ↦ ((2 : ℂ) ^ nrComplexPlaces K)⁻¹ * NumberField.dedekindXi K s from
    funext (entireXi_def K)]
  exact (differentiable_const _).mul NumberField.differentiable_dedekindXi

/-- Functional equation $\xi_K(1 - s) = \xi_K(s)$. -/
theorem entireXi_one_sub (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    entireXi K (1 - s) = entireXi K s := by
  rw [entireXi_def, entireXi_def, NumberField.dedekindXi_one_sub]

/-- Schwarz reflection $\xi_K(\bar{s}) = \overline{\xi_K(s)}$. -/
theorem entireXi_conj (K : Type*) [Field K] [NumberField K] (s : ℂ) :
    entireXi K (starRingEnd ℂ s) = starRingEnd ℂ (entireXi K s) := by
  rw [entireXi_def, entireXi_def, NumberField.dedekindXi_conj, map_mul, map_inv₀, map_pow,
    map_ofNat]

/-- Evenness of the generalized Riemann $\Xi$-function: $\Xi_K(-t) = \Xi_K(t)$. -/
theorem generalizedRiemannXi_neg (K : Type*) [Field K] [NumberField K] (t : ℂ) :
    generalizedRiemannXi K (-t) = generalizedRiemannXi K t := by
  rw [generalizedRiemannXi_def, generalizedRiemannXi_def,
    ← entireXi_one_sub K ((1 / 2 : ℂ) + t * I)]
  congr 1; ring

/-- Reality of $\Xi_K(t)$ on the real axis. -/
theorem generalizedRiemannXi_im_eq_zero (K : Type*) [Field K] [NumberField K] (t : ℝ) :
    (generalizedRiemannXi K (t : ℂ)).im = 0 := by
  rw [generalizedRiemannXi_def, entireXi_def,
    show ((2 : ℂ) ^ nrComplexPlaces K)⁻¹ = ((((2 : ℝ) ^ nrComplexPlaces K)⁻¹ : ℝ) : ℂ) by
      push_cast; rfl,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    NumberField.dedekindXi_criticalLine_im_eq_zero t]
  ring

/-- Explicit formula Eq. (1.10) (`Number_field_extension_of_Ramanujan_id._Bansal.tex:193`) for the
generalized Riemann $\Xi$-function on $\mathbb{R}$. -/
theorem generalizedRiemannXi_eq_formula (K : Type*) [Field K] [NumberField K] (t : ℝ) :
    generalizedRiemannXi K (t : ℂ) =
      (-(1 / 8 : ℂ) - (t : ℂ) ^ 2 / 2) *
        ((absDiscr K / ((4 : ℝ) ^ nrComplexPlaces K * Real.pi ^ Module.finrank ℚ K) : ℝ) : ℂ) ^
          ((1 / 4 : ℂ) + (t : ℂ) * I / 2) *
        Complex.Gamma ((1 / 4 : ℂ) + (t : ℂ) * I / 2) ^ nrRealPlaces K *
        Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * I) ^ nrComplexPlaces K *
        dedekindZetaCont K ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hs0 : ∀ n : ℕ, s ≠ -(n : ℂ) := fun n h ↦ by
    have := congrArg Complex.re h; simp [s] at this; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this
  rw [generalizedRiemannXi_def, entireXi_eq_mul_omega K hs0 hs1, completedDedekindZetaOmega_def,
    show (1 / 2 : ℂ) * s * (s - 1) = -(1 / 8 : ℂ) - (t : ℂ) ^ 2 / 2 by
      calc (1 / 2 : ℂ) * s * (s - 1)
          = (1 / 2 : ℂ) * ((t : ℂ) ^ 2 * (I * I) - 1 / 4) := by dsimp [s]; ring
        _ = _ := by rw [Complex.I_mul_I]; ring,
    show s / 2 = (1 / 4 : ℂ) + (t : ℂ) * I / 2 by dsimp [s]; ring]
  ring

private lemma inv_Gamma_eq_Gamma_one_sub_mul_sin {z : ℂ} (hz : ∀ m : ℕ, 1 - z ≠ -(m : ℂ)) :
    (Complex.Gamma z)⁻¹ =
      Complex.Gamma (1 - z) * Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ) := by
  by_cases hneg : ∃ m : ℕ, z = -(m : ℂ)
  · obtain ⟨m, rfl⟩ := hneg
    rw [Complex.Gamma_neg_nat_eq_zero, inv_zero,
      show (Real.pi : ℂ) * -(m : ℂ) = -((m : ℂ) * (Real.pi : ℂ)) by ring,
      Complex.sin_neg, Complex.sin_nat_mul_pi, neg_zero, mul_zero, zero_div]
  · push Not at hneg
    have hGz := Complex.Gamma_ne_zero hneg
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hsin : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := fun h0 ↦ by
      obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
      have hzk : z = (k : ℂ) := mul_left_cancel₀ hpi (by rw [hk]; ring)
      rcases le_or_gt k 0 with hk0 | hk0
      · refine hneg (-k).toNat ?_; rw [hzk]
        have : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
        exact_mod_cast (by omega : k = -((-k).toNat : ℤ))
      · refine hz (k - 1).toNat ?_; rw [hzk]
        have : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast (by omega : (1 : ℤ) - k = -((k - 1).toNat : ℤ))
    apply mul_left_cancel₀ hGz
    rw [mul_inv_cancel₀ hGz, mul_div_assoc', ← mul_assoc, Complex.Gamma_mul_Gamma_one_sub,
      div_mul_cancel₀ _ hsin, div_self hpi]

/-- **Lemma 3.1** (`Number_field_extension_of_Ramanujan_id._Bansal.tex:381–387`, Eq. (3.3)):
asymmetric functional equation for $\zeta_K(s)$, valid for
$s \in \mathbb{C} \setminus (\{0\} \cup \mathbb{Z}_{\ge 1})$. -/
theorem dedekindZetaCont_asymm_funcEq (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : ∀ n : ℕ, s ≠ (n : ℂ)) :
    dedekindZetaCont K s =
      ((Real.sqrt (absDiscr K) /
          ((2 : ℝ) ^ nrComplexPlaces K * Real.pi ^ Module.finrank ℚ K) : ℝ) : ℂ) *
        (((2 * Real.pi) ^ Module.finrank ℚ K / absDiscr K : ℝ) : ℂ) ^ s *
        Complex.Gamma (1 - s) ^ Module.finrank ℚ K *
        Complex.sin ((Real.pi : ℂ) * s / 2) ^ nrRealPlaces K *
        Complex.sin ((Real.pi : ℂ) * s) ^ nrComplexPlaces K *
        dedekindZetaCont K (1 - s) := by
  have hD := absDiscr_pos K; have hpi := Real.pi_pos
  have hD0 : (absDiscr K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
  have h2pi0 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hd := finrank_eq_nrRealPlaces_add_two_mul_nrComplexPlaces K
  have h1s_neg : ∀ m : ℕ, 1 - s ≠ -(m : ℂ) := fun m h ↦
    hs (m + 1) (by push_cast; linear_combination -h)
  have h1s_half_neg : ∀ m : ℕ, 1 - s / 2 ≠ -(m : ℂ) := fun m h ↦
    hs (2 * m + 2) (by push_cast; linear_combination -2 * h)
  have hcomp : NumberField.Hecke.completedDedekindZeta K s =
      (absDiscr K : ℂ) ^ ((1 - s) / 2) * Complex.Gammaℝ (1 - s) ^ nrRealPlaces K *
        Complex.Gammaℂ (1 - s) ^ nrComplexPlaces K * dedekindZetaCont K (1 - s) := by
    rw [← completedDedekindZeta_one_sub (K := K) s,
      completedDedekindZeta_eq_mul_dedekindZetaCont K h1s_neg]
  have hreal_fac : (Complex.Gammaℝ s)⁻¹ * Complex.Gammaℝ (1 - s) =
      (Real.pi : ℂ)⁻¹ * ((2 * Real.pi : ℝ) : ℂ) ^ s * Complex.Gamma (1 - s) *
        Complex.sin ((Real.pi : ℂ) * s / 2) := by
    rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, mul_inv,
      inv_Gamma_eq_Gamma_one_sub_mul_sin h1s_half_neg]
    have hdup := Complex.Gamma_mul_Gamma_add_half ((1 - s) / 2)
    rw [show (1 - s) / 2 + 1 / 2 = 1 - s / 2 by ring,
      show 2 * ((1 - s) / 2) = 1 - s by ring, show 1 - (1 - s) = s by ring] at hdup
    have hpi_inv : ((Real.pi : ℂ) ^ (-s / 2))⁻¹ = (Real.pi : ℂ) ^ (s / 2) := by
      rw [← Complex.cpow_neg]; congr 1; ring
    have hpi_comb : (Real.pi : ℂ) ^ (s / 2) * (Real.pi : ℂ) ^ (-(1 - s) / 2) *
        ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) ^ s := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hpi.le,
        show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl,
        ← Complex.cpow_add _ _ hpi0, ← Complex.cpow_add _ _ hpi0]; congr 1; ring
    rw [hpi_inv, show ((2 * Real.pi : ℝ) : ℂ) ^ s = (2 : ℂ) ^ s * (Real.pi : ℂ) ^ s by
      simpa using ofReal_mul_cpow (by norm_num : (0 : ℝ) < 2) hpi s, ← hpi_comb,
      show (Real.pi : ℂ) * (s / 2) = (Real.pi : ℂ) * s / 2 by ring]
    calc (Real.pi : ℂ) ^ (s / 2) *
          (Complex.Gamma (1 - s / 2) * Complex.sin ((Real.pi : ℂ) * s / 2) / (Real.pi : ℂ)) *
          ((Real.pi : ℂ) ^ (-(1 - s) / 2) * Complex.Gamma ((1 - s) / 2))
        = (Real.pi : ℂ)⁻¹ * (Real.pi : ℂ) ^ (s / 2) * (Real.pi : ℂ) ^ (-(1 - s) / 2) *
            (Complex.Gamma ((1 - s) / 2) * Complex.Gamma (1 - s / 2)) *
            Complex.sin ((Real.pi : ℂ) * s / 2) := by ring
      _ = _ := by rw [hdup]; ring
  have hcmplx_fac : (Complex.Gammaℂ s)⁻¹ * Complex.Gammaℂ (1 - s) =
      ((2 : ℂ) * (Real.pi : ℂ) ^ 2)⁻¹ * (((2 * Real.pi : ℝ) : ℂ) ^ s) ^ 2 *
        Complex.Gamma (1 - s) ^ 2 * Complex.sin ((Real.pi : ℂ) * s) := by
    rw [Complex.Gammaℂ_def, Complex.Gammaℂ_def, mul_inv, mul_inv,
      inv_Gamma_eq_Gamma_one_sub_mul_sin h1s_neg,
      show (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.cpow_neg, neg_neg, show -(1 - s) = (-1 : ℂ) + s by ring,
      Complex.cpow_add _ _ h2pi0, Complex.cpow_neg_one]
    push_cast; field_simp [two_ne_zero, hpi0]
  have hD_fac : (absDiscr K : ℂ) ^ (-s / 2) * (absDiscr K : ℂ) ^ ((1 - s) / 2) =
      (Real.sqrt (absDiscr K) : ℂ) * ((absDiscr K : ℂ) ^ s)⁻¹ := by
    rw [← Complex.cpow_add _ _ hD0, show -s / 2 + (1 - s) / 2 = (1 / 2 : ℂ) + (-s) by ring,
      Complex.cpow_add _ _ hD0, Complex.cpow_neg, Real.sqrt_eq_rpow, Complex.ofReal_cpow hD.le]
    push_cast; rfl
  rw [dedekindZetaCont_def, ← absDiscr_def, hcomp,
    show (absDiscr K : ℂ) ^ (-s / 2) * (Complex.Gammaℝ s)⁻¹ ^ nrRealPlaces K *
        (Complex.Gammaℂ s)⁻¹ ^ nrComplexPlaces K *
        ((absDiscr K : ℂ) ^ ((1 - s) / 2) * Complex.Gammaℝ (1 - s) ^ nrRealPlaces K *
          Complex.Gammaℂ (1 - s) ^ nrComplexPlaces K * dedekindZetaCont K (1 - s)) =
      ((absDiscr K : ℂ) ^ (-s / 2) * (absDiscr K : ℂ) ^ ((1 - s) / 2)) *
        ((Complex.Gammaℝ s)⁻¹ * Complex.Gammaℝ (1 - s)) ^ nrRealPlaces K *
        ((Complex.Gammaℂ s)⁻¹ * Complex.Gammaℂ (1 - s)) ^ nrComplexPlaces K *
        dedekindZetaCont K (1 - s) by rw [mul_pow, mul_pow]; ring,
    hD_fac, hreal_fac, hcmplx_fac, ofReal_div_cpow (by positivity) hD,
    ofReal_pow_cpow (by positivity : (0 : ℝ) < 2 * Real.pi), hd]
  push_cast; simp only [mul_pow, inv_pow, pow_add, pow_mul]
  have hDpow0 : (absDiscr K : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hD0]; exact exp_ne_zero _
  field_simp [hDpow0, pow_ne_zero (nrComplexPlaces K) (two_ne_zero : (2 : ℂ) ≠ 0),
    pow_ne_zero (nrRealPlaces K) hpi0, pow_ne_zero (nrComplexPlaces K) (pow_ne_zero 2 hpi0)]

/-! ### Part 2: Vertical Strip Bounds -/

/-- Exponential lower bound on $|\sin(\pi(\sigma + it))|$ for $|t| \ge 1$. -/
theorem norm_sin_pi_ge_exp {σ t : ℝ} (ht : 1 ≤ |t|) :
    (1 / 4 : ℝ) * Real.exp (Real.pi * |t|) ≤
      ‖Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I))‖ := by
  have harg : (Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I) =
      ((Real.pi * σ : ℝ) : ℂ) + ((Real.pi * t : ℝ) : ℂ) * I := by push_cast; ring
  have hsinh_le : |Real.sinh (Real.pi * t)| ≤
      ‖Complex.sin (((Real.pi * σ : ℝ) : ℂ) + ((Real.pi * t : ℝ) : ℂ) * I)‖ := by
    rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
      ← Complex.ofReal_sinh]
    have hsq : Real.sinh (Real.pi * t) ^ 2 ≤
        ‖(Real.sin (Real.pi * σ) * Real.cosh (Real.pi * t) : ℝ) +
          ((Real.cos (Real.pi * σ) * Real.sinh (Real.pi * t) : ℝ) : ℂ) * I‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero, add_im, mul_im, zero_add]
      have hch : Real.cosh (Real.pi * t) ^ 2 = Real.sinh (Real.pi * t) ^ 2 + 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * t)]
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * σ)
      nlinarith [sq_nonneg (Real.sin (Real.pi * σ)), sq_nonneg (Real.sinh (Real.pi * t))]
    have hrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at hrt; exact_mod_cast hrt
  have hsinh_abs : |Real.sinh (Real.pi * t)| = Real.sinh (Real.pi * |t|) := by
    rw [Real.sinh_eq, Real.sinh_eq]
    rcases le_or_gt 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0, abs_of_nonneg]; linarith [Real.exp_le_exp.mpr
        (show -(Real.pi * t) ≤ Real.pi * t by linarith [mul_nonneg Real.pi_pos.le ht0])]
    · rw [abs_of_neg ht0, abs_of_nonpos]
      · rw [mul_neg, neg_neg]; ring
      · linarith [Real.exp_le_exp.mpr
          (show Real.pi * t ≤ -(Real.pi * t) by nlinarith [Real.pi_pos])]
  have hsinh_ge : (1 / 4 : ℝ) * Real.exp (Real.pi * |t|) ≤ Real.sinh (Real.pi * |t|) := by
    rw [Real.sinh_eq]
    have h2 : (2 : ℝ) ≤ Real.exp (Real.pi * |t|) * Real.exp (Real.pi * |t|) := by
      rw [← Real.exp_add]
      exact (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)]).trans
        (Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three]))
    have hinv : Real.exp (-(Real.pi * |t|)) ≤ (1 / 2 : ℝ) * Real.exp (Real.pi * |t|) := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]; linarith
    linarith
  rw [harg]; exact hsinh_ge.trans (hsinh_abs ▸ hsinh_le)

private lemma norm_sin_pi_pow_ge {σ t : ℝ} (ht : 1 ≤ |t|) (d : ℕ) :
    (1 / 4 : ℝ) ^ d * Real.exp ((d : ℝ) * Real.pi * |t|) ≤
      ‖Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I))‖ ^ d := by
  calc (1 / 4 : ℝ) ^ d * Real.exp ((d : ℝ) * Real.pi * |t|)
      = ((1 / 4 : ℝ) * Real.exp (Real.pi * |t|)) ^ d := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (norm_sin_pi_ge_exp ht) d

private lemma norm_ofReal_cpow_le_strip {x a b σ t : ℝ} (hx : 0 < x) (hσ : σ ∈ Icc a b) :
    ‖(x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ max (x ^ a) (x ^ b) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, show ((σ : ℂ) + (t : ℂ) * I).re = σ by simp]
  rcases le_or_gt 1 x with h1 | h1
  · exact (Real.rpow_le_rpow_of_exponent_le h1 hσ.2).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hx h1.le hσ.1).trans (le_max_left _ _)

/-- Polynomial times exponential decay is dominated by $B / (1 + t^2)$ for $|t| \ge 1$. -/
lemma exists_poly_mul_exp_le_inv_one_add_sq {c : ℝ} (hc : 0 < c) (C A : ℝ) (hC : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 1 ≤ |t| →
      C * (1 + |t|) ^ A * Real.exp (-c * |t|) ≤ B / (1 + t ^ 2) := by
  set N : ℕ := ⌈A⌉₊ + 2
  have hAN : A + 2 ≤ (N : ℝ) := by have := Nat.le_ceil A; push_cast [N]; linarith
  refine ⟨C * 2 ^ N * (N.factorial : ℝ) / c ^ N, by positivity, fun t ht ↦ ?_⟩
  have h1t : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  have hsq : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  have hpow : (1 + |t|) ^ A * (1 + t ^ 2) ≤ 2 ^ N * |t| ^ N :=
    calc (1 + |t|) ^ A * (1 + t ^ 2) ≤ (1 + |t|) ^ A * (1 + |t|) ^ 2 := by gcongr
      _ = (1 + |t|) ^ (A + 2) := by rw [Real.rpow_add (by linarith), Real.rpow_two]
      _ ≤ (1 + |t|) ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le h1t hAN
      _ = (1 + |t|) ^ N := Real.rpow_natCast _ _
      _ ≤ (2 * |t|) ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ = 2 ^ N * |t| ^ N := mul_pow _ _ _
  have hexp := Real.pow_div_factorial_le_exp (x := c * |t|) (by positivity) N
  have htN : |t| ^ N * Real.exp (-c * |t|) ≤ (N.factorial : ℝ) / c ^ N := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hc N)]
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))] at hexp; linarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + t ^ 2)]
  calc C * (1 + |t|) ^ A * Real.exp (-c * |t|) * (1 + t ^ 2)
      = C * ((1 + |t|) ^ A * (1 + t ^ 2)) * Real.exp (-c * |t|) := by ring
    _ ≤ C * (2 ^ N * |t| ^ N) * Real.exp (-c * |t|) := by gcongr
    _ = C * 2 ^ N * (|t| ^ N * Real.exp (-c * |t|)) := by ring
    _ ≤ C * 2 ^ N * ((N.factorial : ℝ) / c ^ N) := by gcongr
    _ = _ := by ring

/-- The bilateral exponential $t \mapsto e^{-c |t|}$ is integrable on $\mathbb{R}$ for $c > 0$. -/
lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ ↦ Real.exp (-c * |t|)) := by
  obtain ⟨B, _, hpoly⟩ := exists_poly_mul_exp_le_inv_one_add_sq hc 1 0 one_pos
  refine (integrable_inv_one_add_sq.const_mul (max B 2)).mono'
    (continuous_const.mul continuous_abs).rexp.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases ht : 1 ≤ |t|
  · have hp := hpoly t ht; simp only [one_mul, Real.rpow_zero, mul_one] at hp
    exact hp.trans (by rw [div_eq_mul_inv]; gcongr; exact le_max_left _ _)
  · push Not at ht
    have hsq : 1 + t ^ 2 ≤ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
    calc Real.exp (-c * |t|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg t])
      _ ≤ 2 * (1 + t ^ 2)⁻¹ := by rw [← div_eq_mul_inv, one_le_div (by positivity)]; exact hsq
      _ ≤ max B 2 * (1 + t ^ 2)⁻¹ := by gcongr; exact le_max_right _ _

private lemma exists_norm_Gamma_scaled_strip (a b : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ σ t : ℝ, σ ∈ Icc a b → 1 / r ≤ |t| →
      ‖Complex.Gamma (((r * σ : ℝ) : ℂ) + ((r * t : ℝ) : ℂ) * I)‖ ≤
        c * (1 + |t|) ^ A * Real.exp (-(r * Real.pi / 2) * |t|) := by
  obtain ⟨_, c, _, hc, hG⟩ := Complex.exists_vertical_strip_Gamma_bounds (r * a) (r * b)
  set A : ℝ := max 0 (r * b - 1 / 2)
  refine ⟨c, hc, A, le_max_left _ _, fun σ t hσ ht ↦ ?_⟩
  have hrt : 1 ≤ |r * t| := by rw [abs_mul, abs_of_pos hr]; rwa [div_le_iff₀ hr, mul_comm] at ht
  have hb := (hG (r * σ) ⟨by nlinarith [hσ.1], by nlinarith [hσ.2]⟩ (r * t) hrt).2
  have hle1 : |r * t| ^ (r * σ - 1 / 2) ≤ |r * t| ^ A :=
    Real.rpow_le_rpow_of_exponent_le hrt
      ((by nlinarith [hσ.2] : r * σ - 1 / 2 ≤ r * b - 1 / 2).trans (le_max_right _ _))
  have hle2 : |r * t| ^ A ≤ (1 + |t|) ^ A :=
    Real.rpow_le_rpow (by positivity)
      (by rw [abs_mul, abs_of_pos hr]; nlinarith [abs_nonneg t]) (le_max_left _ _)
  rw [show Real.exp (-Real.pi * |r * t| / 2) = Real.exp (-(r * Real.pi / 2) * |t|) by
    rw [abs_mul, abs_of_pos hr]; congr 1; ring] at hb
  exact hb.trans (by gcongr; exact hle1.trans hle2)

/-- Polynomial vertical-strip bound for $\zeta_K(\sigma + it)$ on $\sigma \in [a, b]$, $|t| \ge 1$.
-/
theorem exists_norm_dedekindZetaCont_le_strip (K : Type*) [Field K] [NumberField K] (a b : ℝ) :
    ∃ C > 0, ∃ A : ℝ, 0 ≤ A ∧ ∀ σ t : ℝ, σ ∈ Icc a b → 1 ≤ |t| →
      ‖dedekindZetaCont K ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ A := by
  by_cases hab : a ≤ b
  · obtain ⟨C, hC, A, hA, T₀, _, hbound⟩ :=
      (NumberField.IdelicZeta.hasVerticalStripGrowth_dedekindZetaCont K).exists_bound hab
    set T₁ : ℝ := max T₀ 1
    let S : Set ℂ := (Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc 1 T₁)) ∪
        (Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc (-T₁) (-1)))
    have hS_compact : IsCompact S :=
      ((isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous).union
        ((isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous)
    have hS_im : ∀ s ∈ S, s.im ≠ 0 := by
      rintro s (⟨⟨x, y⟩, ⟨_, h1, _⟩, rfl⟩ | ⟨⟨x, y⟩, ⟨_, _, h2⟩, rfl⟩)
      · have hy : (Complex.equivRealProdCLM.symm (x, y)).im = y := rfl
        linarith
      · have hy : (Complex.equivRealProdCLM.symm (x, y)).im = y := rfl
        linarith
    have hS_cont : ContinuousOn (dedekindZetaCont K) S := by
      have hdiv : ContinuousOn
          (fun s : ℂ ↦ NumberField.IdelicZeta.dedekindZetaCleared K s / (s * (s - 1))) S :=
        (NumberField.IdelicZeta.differentiable_dedekindZetaCleared K).continuous.continuousOn.div
          (continuous_id.mul (continuous_id.sub continuous_const)).continuousOn fun s hs ↦
            mul_ne_zero (fun h ↦ hS_im s hs (by simp [h]))
              (fun h ↦ hS_im s hs (by have := congrArg Complex.im h; simpa using this))
      refine hdiv.congr fun s hs ↦ ?_
      have hs0 : s ≠ 0 := fun h ↦ hS_im s hs (by simp [h])
      have hs1 : s ≠ 1 := fun h ↦ hS_im s hs (by simp [h])
      dsimp only
      rw [NumberField.IdelicZeta.dedekindZetaCleared_eq_mul_dedekindZetaCont K hs0 hs1,
        mul_div_cancel_left₀ _ (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))]
    obtain ⟨M, hM⟩ := hS_compact.exists_bound_of_continuousOn hS_cont
    refine ⟨max C (max M 1), lt_of_lt_of_le hC (le_max_left _ _), A, hA, fun σ t hσ ht ↦ ?_⟩
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    by_cases hbig : T₁ ≤ |t|
    · have hb := hbound s (by simpa [s] using hσ)
        (by simpa [s] using (le_max_left T₀ 1).trans hbig)
      simpa [s] using hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hbig
      have hsS : s ∈ S := by
        rcases le_or_gt 0 t with ht0 | ht0
        · left; refine ⟨(σ, t), ⟨hσ, by rwa [abs_of_nonneg ht0] at ht,
            by rw [abs_of_nonneg ht0] at hbig; exact hbig.le⟩, by apply Complex.ext <;> simp [s]⟩
        · right; refine ⟨(σ, t), ⟨hσ, by rw [abs_of_neg ht0] at hbig; linarith,
            by rw [abs_of_neg ht0] at ht; linarith⟩, by apply Complex.ext <;> simp [s]⟩
      have h1pow : (1 : ℝ) ≤ (1 + |t|) ^ A := Real.one_le_rpow (by linarith [abs_nonneg t]) hA
      calc ‖dedekindZetaCont K s‖ ≤ M := hM s hsS
        _ ≤ max C (max M 1) * 1 := by rw [mul_one]; exact (le_max_left M 1).trans (le_max_right _ _)
        _ ≤ max C (max M 1) * (1 + |t|) ^ A :=
            mul_le_mul_of_nonneg_left h1pow (lt_of_lt_of_le hC (le_max_left _ _)).le
  · exact ⟨1, one_pos, 0, le_rfl, fun _ _ hσ _ ↦ (hab (hσ.1.trans hσ.2)).elim⟩

/-- Vertical-strip $O(1 / (1 + t^2))$ decay of $\Omega_K(\sigma + it)^k y^{\sigma + it}$ for
$k \ge 1$ and $y > 0$. -/
theorem exists_norm_completedDedekindZetaOmega_le_strip (K : Type*) [Field K] [NumberField K]
    (a b : ℝ) (k : ℕ) (hk : 1 ≤ k) {y : ℝ} (hy : 0 < y) :
    ∃ B T₀ : ℝ, 0 < B ∧ 1 ≤ T₀ ∧ ∀ σ t : ℝ, σ ∈ Icc a b → T₀ ≤ |t| →
      ‖completedDedekindZetaOmega K ((σ : ℂ) + (t : ℂ) * I) ^ k *
        (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ B / (1 + t ^ 2) := by
  set r₁ := nrRealPlaces K; set r₂ := nrComplexPlaces K; set d := Module.finrank ℚ K
  have hd := finrank_eq_nrRealPlaces_add_two_mul_nrComplexPlaces K
  have hk0 : 0 < k := hk
  have hd0 : 0 < d := Module.finrank_pos
  set α : ℝ := absDiscr K / ((4 : ℝ) ^ r₂ * Real.pi ^ d)
  have hα : 0 < α := div_pos (absDiscr_pos K) (by positivity)
  obtain ⟨c₁, hc₁, A₁, hA₁, hG1⟩ :=
    exists_norm_Gamma_scaled_strip a b (r := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨c₂, hc₂, A₂, hA₂, hG2⟩ := exists_norm_Gamma_scaled_strip a b (r := 1) one_pos le_rfl
  obtain ⟨Cζ, hCζ, Aζ, hAζ, hζ⟩ := exists_norm_dedekindZetaCont_le_strip K a b
  set Mα : ℝ := max (α ^ (a / 2)) (α ^ (b / 2))
  set My : ℝ := max (y ^ a) (y ^ b)
  have hMα : 0 < Mα := lt_of_lt_of_le (Real.rpow_pos_of_pos hα _) (le_max_left _ _)
  have hMy : 0 < My := lt_of_lt_of_le (Real.rpow_pos_of_pos hy _) (le_max_left _ _)
  set C₀ : ℝ := (Mα * c₁ ^ r₁ * c₂ ^ r₂ * Cζ) ^ k * My
  set A₀ : ℝ := (k : ℝ) * ((r₁ : ℝ) * A₁ + (r₂ : ℝ) * A₂ + Aζ)
  set decay : ℝ := (k : ℝ) * (d : ℝ) * Real.pi / 4
  obtain ⟨B, hB, hpoly⟩ :=
    exists_poly_mul_exp_le_inv_one_add_sq (c := decay) (by positivity) C₀ A₀ (by positivity)
  refine ⟨B, 2, hB, by norm_num, fun σ t hσ ht ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have ht1 : 1 ≤ |t| := by linarith
  have hα_bd : ‖(α : ℂ) ^ (s / 2)‖ ≤ Mα := by
    rw [show s / 2 = ((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I by simp [s]; ring]
    exact norm_ofReal_cpow_le_strip hα ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hG1_bd : ‖Complex.Gamma (s / 2)‖ ^ r₁ ≤
      c₁ ^ r₁ * (1 + |t|) ^ ((r₁ : ℝ) * A₁) * Real.exp (-((r₁ : ℝ) * Real.pi / 4) * |t|) := by
    have h1 := hG1 σ t hσ (by norm_num; exact ht)
    rw [show (((1 / 2 : ℝ) * σ : ℝ) : ℂ) + (((1 / 2 : ℝ) * t : ℝ) : ℂ) * I = s / 2 by
      simp [s]; ring] at h1
    calc ‖Complex.Gamma (s / 2)‖ ^ r₁
        ≤ (c₁ * (1 + |t|) ^ A₁ * Real.exp (-(1 / 2 * Real.pi / 2) * |t|)) ^ r₁ :=
          pow_le_pow_left₀ (norm_nonneg _) h1 r₁
      _ = _ := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((1 + |t|) ^ A₁),
            ← Real.rpow_mul (by positivity), ← Real.exp_nat_mul,
            show A₁ * (r₁ : ℝ) = (r₁ : ℝ) * A₁ by ring,
            show (r₁ : ℝ) * (-(1 / 2 * Real.pi / 2) * |t|) =
              -((r₁ : ℝ) * Real.pi / 4) * |t| by ring]
  have hG2_bd : ‖Complex.Gamma s‖ ^ r₂ ≤
      c₂ ^ r₂ * (1 + |t|) ^ ((r₂ : ℝ) * A₂) * Real.exp (-((r₂ : ℝ) * Real.pi / 2) * |t|) := by
    have h2 := hG2 σ t hσ (by norm_num; exact ht1)
    simp only [one_mul] at h2
    calc ‖Complex.Gamma s‖ ^ r₂
        ≤ (c₂ * (1 + |t|) ^ A₂ * Real.exp (-(Real.pi / 2) * |t|)) ^ r₂ :=
          pow_le_pow_left₀ (norm_nonneg _) h2 r₂
      _ = _ := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((1 + |t|) ^ A₂),
            ← Real.rpow_mul (by positivity), ← Real.exp_nat_mul,
            show A₂ * (r₂ : ℝ) = (r₂ : ℝ) * A₂ by ring,
            show (r₂ : ℝ) * (-(Real.pi / 2) * |t|) =
              -((r₂ : ℝ) * Real.pi / 2) * |t| by ring]
  have hω_bd : ‖completedDedekindZetaOmega K s‖ ≤
      (Mα * c₁ ^ r₁ * c₂ ^ r₂ * Cζ) * (1 + |t|) ^ ((r₁ : ℝ) * A₁ + (r₂ : ℝ) * A₂ + Aζ) *
        Real.exp (-((d : ℝ) * Real.pi / 4) * |t|) := by
    rw [completedDedekindZetaOmega_def, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    calc ‖(α : ℂ) ^ (s / 2)‖ * ‖Complex.Gamma (s / 2)‖ ^ r₁ * ‖Complex.Gamma s‖ ^ r₂ *
          ‖dedekindZetaCont K s‖
        ≤ Mα * (c₁ ^ r₁ * (1 + |t|) ^ ((r₁ : ℝ) * A₁) *
            Real.exp (-((r₁ : ℝ) * Real.pi / 4) * |t|)) *
          (c₂ ^ r₂ * (1 + |t|) ^ ((r₂ : ℝ) * A₂) *
            Real.exp (-((r₂ : ℝ) * Real.pi / 2) * |t|)) * (Cζ * (1 + |t|) ^ Aζ) := by
          gcongr; exact hζ σ t hσ ht1
      _ = _ := by
          rw [Real.rpow_add (by positivity), Real.rpow_add (by positivity),
            show -((d : ℝ) * Real.pi / 4) * |t| =
              -((r₁ : ℝ) * Real.pi / 4) * |t| + -((r₂ : ℝ) * Real.pi / 2) * |t| by
              dsimp only [d, r₁, r₂]; rw [hd]; push_cast; ring,
            Real.exp_add]
          ring
  have hωk : ‖completedDedekindZetaOmega K s ^ k * (y : ℂ) ^ s‖ ≤
      C₀ * (1 + |t|) ^ A₀ * Real.exp (-decay * |t|) := by
    rw [norm_mul, norm_pow]
    calc ‖completedDedekindZetaOmega K s‖ ^ k * ‖(y : ℂ) ^ s‖
        ≤ ((Mα * c₁ ^ r₁ * c₂ ^ r₂ * Cζ) *
            (1 + |t|) ^ ((r₁ : ℝ) * A₁ + (r₂ : ℝ) * A₂ + Aζ) *
            Real.exp (-((d : ℝ) * Real.pi / 4) * |t|)) ^ k * My := by
          gcongr; exact norm_ofReal_cpow_le_strip hy hσ
      _ = C₀ * (1 + |t|) ^ A₀ * Real.exp (-decay * |t|) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast ((1 + |t|) ^ _),
            ← Real.rpow_mul (by positivity), ← Real.exp_nat_mul]
          dsimp only [C₀, A₀, decay]
          rw [show ((r₁ : ℝ) * A₁ + (r₂ : ℝ) * A₂ + Aζ) * (k : ℝ) =
              (k : ℝ) * ((r₁ : ℝ) * A₁ + (r₂ : ℝ) * A₂ + Aζ) by ring,
            show (k : ℝ) * (-((d : ℝ) * Real.pi / 4) * |t|) =
              -((k : ℝ) * (d : ℝ) * Real.pi / 4) * |t| by ring]
          ring
  exact hωk.trans (hpoly t ht1)

private lemma norm_cpow_neg_le_strip {y : ℂ} (hy : 0 < y.re) {a b σ t : ℝ} (hσ : σ ∈ Icc a b) :
    ‖y ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤
      max (‖y‖ ^ (-a)) (‖y‖ ^ (-b)) * Real.exp (|y.arg| * |t|) := by
  have hy0 : y ≠ 0 := fun h ↦ hy.ne' (by simp [h])
  rw [Complex.norm_cpow_of_ne_zero hy0, show (-((σ : ℂ) + (t : ℂ) * I)).re = -σ by simp,
    show (-((σ : ℂ) + (t : ℂ) * I)).im = -t by simp, mul_neg, Real.exp_neg, div_inv_eq_mul]
  have h1 : ‖y‖ ^ (-σ) ≤ max (‖y‖ ^ (-a)) (‖y‖ ^ (-b)) := by
    rcases le_or_gt 1 ‖y‖ with hle | hlt
    · exact (Real.rpow_le_rpow_of_exponent_le hle (by linarith [hσ.1])).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr hy0) hlt.le
        (by linarith [hσ.2])).trans (le_max_right _ _)
  exact mul_le_mul h1 (Real.exp_le_exp.mpr (by rw [← abs_mul]; exact le_abs_self _))
    (Real.exp_pos _).le (by positivity)

/-- Vertical-strip $O(1 / (1 + t^2))$ decay of the $\lambda_K$-integrand for
$\mathrm{Re}(y) > 0$. -/
theorem exists_norm_lambdaIntegrand_le_strip (K : Type*) [Field K] [NumberField K]
    (a b : ℝ) {y : ℂ} (hy : 0 < y.re) :
    ∃ B T₀ : ℝ, 0 < B ∧ 1 ≤ T₀ ∧ ∀ σ t : ℝ, σ ∈ Icc a b → T₀ ≤ |t| →
      ‖dedekindZetaCont K (1 - ((σ : ℂ) + (t : ℂ) * I)) /
        Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) ^ Module.finrank ℚ K *
        y ^ (-((σ : ℂ) + (t : ℂ) * I))‖ ≤ B / (1 + t ^ 2) := by
  set d := Module.finrank ℚ K
  have hy0 : y ≠ 0 := fun h ↦ hy.ne' (by simp [h])
  have harg : |y.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hy)
  set c : ℝ := (d : ℝ) * Real.pi - |y.arg|
  have hc : 0 < c := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Module.finrank_pos : 0 < d)
    nlinarith [Real.pi_pos]
  obtain ⟨Cζ, hCζ, Aζ, hAζ, hζ⟩ := exists_norm_dedekindZetaCont_le_strip K (1 - b) (1 - a)
  set My : ℝ := max (‖y‖ ^ (-a)) (‖y‖ ^ (-b))
  have hMy : 0 < My :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy0) _) (le_max_left _ _)
  obtain ⟨B, hB, hpoly⟩ :=
    exists_poly_mul_exp_le_inv_one_add_sq hc (Cζ * 4 ^ d * My) Aζ (by positivity)
  refine ⟨B, 1, hB, le_rfl, fun σ t hσ ht ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hζ_bd : ‖dedekindZetaCont K (1 - s)‖ ≤ Cζ * (1 + |t|) ^ Aζ := by
    rw [show 1 - s = ((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I by simp [s]; ring]
    simpa [abs_neg] using hζ (1 - σ) (-t)
      ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ (by simpa using ht)
  rw [norm_mul, norm_div, norm_pow]
  have hden_pos : 0 < (1 / 4 : ℝ) ^ d * Real.exp ((d : ℝ) * Real.pi * |t|) := by positivity
  calc ‖dedekindZetaCont K (1 - s)‖ / ‖Complex.sin ((Real.pi : ℂ) * s)‖ ^ d * ‖y ^ (-s)‖
      ≤ (Cζ * (1 + |t|) ^ Aζ) / ((1 / 4 : ℝ) ^ d * Real.exp ((d : ℝ) * Real.pi * |t|)) *
          (My * Real.exp (|y.arg| * |t|)) := by
        gcongr; exacts [norm_sin_pi_pow_ge ht d, norm_cpow_neg_le_strip hy hσ]
    _ = Cζ * 4 ^ d * My * (1 + |t|) ^ Aζ * Real.exp (-c * |t|) := by
        rw [show (1 / 4 : ℝ) ^ d = (4 ^ d : ℝ)⁻¹ by rw [one_div, inv_pow],
          div_mul_eq_div_div, div_inv_eq_mul, div_eq_mul_inv, ← Real.exp_neg]
        have hex : Real.exp (-((d : ℝ) * Real.pi * |t|)) * Real.exp (|y.arg| * |t|) =
            Real.exp (-c * |t|) := by rw [← Real.exp_add]; congr 1; dsimp [c]; ring
        rw [← hex]; ring
    _ ≤ B / (1 + t ^ 2) := hpoly t ht

/-- Vertical-strip $O(1 / (1 + t^2))$ decay of the $G_K$-integrand for $y > 0$. -/
theorem exists_norm_integrandG_le_strip (K : Type*) [Field K] [NumberField K]
    (a b : ℝ) {y : ℝ} (hy : 0 < y) :
    ∃ B T₀ : ℝ, 0 < B ∧ 1 ≤ T₀ ∧ ∀ σ t : ℝ, σ ∈ Icc a b → T₀ ≤ |t| →
      ‖dedekindZetaCont K ((σ : ℂ) + (t : ℂ) * I) *
        dedekindZetaCont K (1 - ((σ : ℂ) + (t : ℂ) * I)) /
        Complex.sin ((Real.pi : ℂ) * ((σ : ℂ) + (t : ℂ) * I)) ^ Module.finrank ℚ K *
        (y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)‖ ≤ B / (1 + t ^ 2) := by
  set d := Module.finrank ℚ K
  have hd_pos : 0 < d := Module.finrank_pos
  obtain ⟨C₁, hC₁, A₁, hA₁, hζ₁⟩ := exists_norm_dedekindZetaCont_le_strip K a b
  obtain ⟨C₂, hC₂, A₂, hA₂, hζ₂⟩ := exists_norm_dedekindZetaCont_le_strip K (1 - b) (1 - a)
  set My : ℝ := max (y ^ a) (y ^ b)
  have hMy : 0 < My := lt_of_lt_of_le (Real.rpow_pos_of_pos hy _) (le_max_left _ _)
  obtain ⟨B, hB, hpoly⟩ := exists_poly_mul_exp_le_inv_one_add_sq (c := (d : ℝ) * Real.pi)
    (by positivity) (C₁ * C₂ * 4 ^ d * My) (A₁ + A₂) (by positivity)
  refine ⟨B, 1, hB, le_rfl, fun σ t hσ ht ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hbd2 : ‖dedekindZetaCont K (1 - s)‖ ≤ C₂ * (1 + |t|) ^ A₂ := by
    rw [show 1 - s = ((1 - σ : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I by simp [s]; ring]
    simpa [abs_neg] using hζ₂ (1 - σ) (-t)
      ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ (by simpa using ht)
  rw [norm_mul, norm_div, norm_mul, norm_pow]
  have hden_pos : 0 < (1 / 4 : ℝ) ^ d * Real.exp ((d : ℝ) * Real.pi * |t|) := by positivity
  calc ‖dedekindZetaCont K s‖ * ‖dedekindZetaCont K (1 - s)‖ /
          ‖Complex.sin ((Real.pi : ℂ) * s)‖ ^ d * ‖(y : ℂ) ^ s‖
      ≤ (C₁ * (1 + |t|) ^ A₁) * (C₂ * (1 + |t|) ^ A₂) /
          ((1 / 4 : ℝ) ^ d * Real.exp ((d : ℝ) * Real.pi * |t|)) * My := by
        gcongr; exacts [hζ₁ σ t hσ ht, norm_sin_pi_pow_ge ht d, norm_ofReal_cpow_le_strip hy hσ]
    _ = C₁ * C₂ * 4 ^ d * My * (1 + |t|) ^ (A₁ + A₂) *
          Real.exp (-((d : ℝ) * Real.pi) * |t|) := by
        rw [Real.rpow_add (by positivity),
          show (1 / 4 : ℝ) ^ d = (4 ^ d : ℝ)⁻¹ by rw [one_div, inv_pow],
          div_mul_eq_div_div, div_inv_eq_mul, div_eq_mul_inv, ← Real.exp_neg]; ring_nf
    _ ≤ B / (1 + t ^ 2) := hpoly t ht

/-- The function $s \mapsto y^{-s}$ is entire for $y \ne 0$. -/
lemma differentiable_cpow_neg {y : ℂ} (hy : y ≠ 0) :
    Differentiable ℂ (fun s : ℂ ↦ y ^ (-s)) := by
  rw [show (fun s : ℂ ↦ y ^ (-s)) = fun s : ℂ ↦ Complex.exp (Complex.log y * (-s)) from
    funext fun s ↦ Complex.cpow_def_of_ne_zero hy (-s)]
  exact ((differentiable_const _).mul differentiable_id.neg).cexp

/-- The open vertical strip $\{s \in \mathbb{C} : a < \mathrm{Re}(s) < b\}$ is open. -/
lemma isOpen_re_strip (a b : ℝ) : IsOpen {s : ℂ | a < s.re ∧ s.re < b} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

private lemma differentiableAt_lambdaKernel (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : ∀ k : ℤ, s ≠ (k : ℂ)) :
    DifferentiableAt ℂ (fun w ↦ dedekindZetaCont K (1 - w) /
      Complex.sin ((Real.pi : ℂ) * w) ^ Module.finrank ℚ K) s := by
  have h1s0 : 1 - s ≠ 0 := fun h ↦ hs 1 (by push_cast; linear_combination -h)
  have h1s1 : 1 - s ≠ 1 := fun h ↦ hs 0 (by push_cast; linear_combination -h)
  have hsin : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := fun h0 ↦ by
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.mp h0
    exact hs k (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by rw [hk]; ring))
  have hζ_diff : DifferentiableAt ℂ (fun w ↦ dedekindZetaCont K (1 - w)) s := by
    have h1 : DifferentiableAt ℂ (fun w ↦ (1 : ℂ) - w) s :=
      (differentiableAt_const _).sub differentiableAt_id
    have hcl : DifferentiableAt ℂ (fun w ↦ NumberField.IdelicZeta.dedekindZetaCleared K (1 - w) /
        ((1 - w) * ((1 - w) - 1))) s :=
      ((NumberField.IdelicZeta.differentiable_dedekindZetaCleared K (1 - s)).comp s h1).div
        (h1.mul (h1.sub (differentiableAt_const _))) (mul_ne_zero h1s0 (sub_ne_zero.mpr h1s1))
    refine hcl.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_const.sub continuous_id).continuousAt.eventually_ne h1s0,
      (continuous_const.sub continuous_id).continuousAt.eventually_ne h1s1] with w hw0 hw1
    change 1 - w ≠ 0 at hw0
    change 1 - w ≠ 1 at hw1
    rw [NumberField.IdelicZeta.dedekindZetaCleared_eq_mul_dedekindZetaCont K hw0 hw1,
      mul_div_cancel_left₀ _ (mul_ne_zero hw0 (sub_ne_zero.mpr hw1))]
  exact hζ_diff.div
    ((Complex.differentiableAt_sin.comp s
      ((differentiableAt_const _).mul differentiableAt_id)).pow _)
    (pow_ne_zero _ hsin)

/-- Continuity of the $\lambda_K$-integrand along any non-integer vertical line. -/
lemma continuous_lambdaIntegrand_line (K : Type*) [Field K] [NumberField K]
    {c : ℝ} (hc : ∀ k : ℤ, c ≠ (k : ℝ)) {y : ℂ} (hy : y ≠ 0) :
    Continuous (fun t : ℝ ↦
      dedekindZetaCont K (1 - ((c : ℂ) + (t : ℂ) * I)) /
        Complex.sin ((Real.pi : ℂ) * ((c : ℂ) + (t : ℂ) * I)) ^ Module.finrank ℚ K *
        y ^ (-((c : ℂ) + (t : ℂ) * I))) := by
  rw [continuous_iff_continuousAt]; intro t
  have hne : ∀ k : ℤ, ((c : ℂ) + (t : ℂ) * I) ≠ (k : ℂ) := fun k h ↦
    hc k (by simpa using congrArg Complex.re h)
  have hline : ContinuousAt (fun u : ℝ ↦ (c : ℂ) + (u : ℂ) * I) t :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
  exact ((differentiableAt_lambdaKernel K hne).mul
    (differentiable_cpow_neg hy _)).continuousAt.comp (x := t) hline

/-- Integrability of the $\lambda_K$-integrand along any non-integer vertical line $\Re(s) = c$. -/
theorem integrable_lambdaIntegrand (K : Type*) [Field K] [NumberField K]
    {c : ℝ} (hc : ∀ k : ℤ, c ≠ (k : ℝ)) {y : ℂ} (hy : 0 < y.re) :
    Integrable (fun t : ℝ ↦
      dedekindZetaCont K (1 - ((c : ℂ) + (t : ℂ) * I)) /
        Complex.sin ((Real.pi : ℂ) * ((c : ℂ) + (t : ℂ) * I)) ^ Module.finrank ℚ K *
        y ^ (-((c : ℂ) + (t : ℂ) * I))) := by
  have hy0 : y ≠ 0 := fun h ↦ hy.ne' (by simp [h])
  obtain ⟨B, T₀, _, _, hdec⟩ := exists_norm_lambdaIntegrand_le_strip K c c hy
  have hcont := continuous_lambdaIntegrand_line K hc hy0
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := -T₀) (b := T₀)).exists_bound_of_continuousOn hcont.continuousOn
  set C : ℝ := max B (max M 0 * (1 + T₀ ^ 2))
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : T₀ ≤ |t|
  · exact (hdec c t ⟨le_rfl, le_rfl⟩ ht).trans
      (by rw [div_eq_mul_inv]; gcongr; exact le_max_left _ _)
  · push Not at ht
    have hsq : 1 + t ^ 2 ≤ 1 + T₀ ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
    calc ‖dedekindZetaCont K (1 - ((c : ℂ) + (t : ℂ) * I)) /
          Complex.sin ((Real.pi : ℂ) * ((c : ℂ) + (t : ℂ) * I)) ^ Module.finrank ℚ K *
          y ^ (-((c : ℂ) + (t : ℂ) * I))‖ ≤ max M 0 :=
          (hM t (abs_le.mp ht.le)).trans (le_max_left _ _)
      _ ≤ max M 0 * (1 + T₀ ^ 2) * (1 + t ^ 2)⁻¹ := by
          rw [mul_assoc, ← div_eq_mul_inv]
          exact le_mul_of_one_le_right (le_max_right _ _) ((one_le_div (by positivity)).mpr hsq)
      _ ≤ C * (1 + t ^ 2)⁻¹ := by gcongr; exact le_max_right _ _

/-- Contour independence of `numberFieldLambda K y δ` for $0 < \delta_1, \delta_2 < 1$ and
$\mathrm{Re}(y) > 0$. -/
theorem numberFieldLambda_indep_delta (K : Type*) [Field K] [NumberField K]
    {y : ℂ} (hy : 0 < y.re) {δ₁ δ₂ : ℝ}
    (hδ₁0 : 0 < δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 < δ₂) (hδ₂1 : δ₂ < 1) :
    numberFieldLambda K y δ₁ = numberFieldLambda K y δ₂ := by
  have hshift_lt : ∀ {a b : ℝ}, 0 < a → a < b → b < 1 →
      numberFieldLambda K y b = numberFieldLambda K y a := by
    intro a b ha hab hb
    have hy0 : y ≠ 0 := fun h ↦ hy.ne' (by simp [h])
    set ε : ℝ := min a (1 - b) / 2
    have hε : 0 < ε := by positivity
    have hεa : ε ≤ a / 2 := div_le_div_of_nonneg_right (min_le_left a (1 - b)) (by norm_num)
    have hεb : ε ≤ (1 - b) / 2 :=
      div_le_div_of_nonneg_right (min_le_right a (1 - b)) (by norm_num)
    have hdiff : DifferentiableOn ℂ (fun s ↦ dedekindZetaCont K (1 - s) /
        Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ K * y ^ (-s))
        {s : ℂ | (1 + a) - ε < s.re ∧ s.re < (1 + b) + ε} := fun s hs ↦ by
      have hlo : (1 : ℝ) < s.re := by linarith [hs.1, hεa]
      have hhi : s.re < 2 := by linarith [hs.2, hεb]
      refine ((differentiableAt_lambdaKernel K fun k hk ↦ ?_).mul
        (differentiable_cpow_neg hy0 _)).differentiableWithinAt
      have hre : s.re = (k : ℝ) := by simpa using congrArg Complex.re hk
      have h1 : (1 : ℤ) < k := by exact_mod_cast (hre ▸ hlo)
      have h2 : k < (2 : ℤ) := by exact_mod_cast (hre ▸ hhi)
      omega
    rw [numberFieldLambda_def, numberFieldLambda_def]
    exact (vertical_contour_shift_holomorphic hε (by linarith) hdiff
      (exists_norm_lambdaIntegrand_le_strip K (1 + a) (1 + b) hy)).2.2
  rcases lt_trichotomy δ₁ δ₂ with h | rfl | h
  · exact (hshift_lt hδ₁0 h hδ₂1).symm
  · rfl
  · exact hshift_lt hδ₂0 h hδ₁1


end Papers.arxiv_2610_21800
