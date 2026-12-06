module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, Alexandru Zaharescu, Dirk
   Zeindler, "On the exponential sum over squarefree integers", arXiv:2609.03961,
   https://arxiv.org/abs/2609.03961. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03961.BruedernPerelliGaussianPlancherel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dyadic Arctan-Phase Kernel Bounds on $[0, U]$

This module proves the dyadic $[V, 2V]$ and half-line $[0, U]$ $L^2$ kernel estimates for
integrals against $e^{-t \arctan u} e^{-i t \frac{1}{2}\log(1+u^2)}$ under Stirling-type
exponential decay, re-exporting `BruedernPerelliGaussianPlancherel`.

## Main declarations

- `Papers.arxiv_2609_03961.half_line_fourier_arctan_le`

## Source correspondence

Section 6 (`sec:three`, dyadic Plancherel kernel step for `\eqref{eq:BP-lemma4}`) of
`arXiv:2609.03961`.

## Formalization Notes

None.
-/

public section

open Complex Filter MeasureTheory Set
open scoped BigOperators Real Topology

namespace Papers.arxiv_2609_03961

private lemma dyadic_block_fourier_arctan_le {δ η : ℝ} (hδ0 : 0 < δ)
    {C₀ C₂ : ℝ} (_hC₀ : 0 < C₀) (_hC₂ : 0 < C₂)
    (hb₀ : ∀ {V : ℝ}, 1 ≤ V →
      Integrable (fun t : ℝ ↦ |t| ^ 0 * (|t| + 8) ^ (4 * η) * Real.exp (-2 * |t| / (3 * V))) ∧
        ∫ t : ℝ, |t| ^ 0 * (|t| + 8) ^ (4 * η) * Real.exp (-2 * |t| / (3 * V)) ≤
          C₀ * V ^ ((0 : ℕ) + 1 + 4 * η))
    (hb₂ : ∀ {V : ℝ}, 1 ≤ V →
      Integrable (fun t : ℝ ↦ |t| ^ 2 * (|t| + 8) ^ (4 * η) * Real.exp (-2 * |t| / (3 * V))) ∧
        ∫ t : ℝ, |t| ^ 2 * (|t| + 8) ^ (4 * η) * Real.exp (-2 * |t| / (3 * V)) ≤
          C₂ * V ^ (((2 : ℕ) : ℝ) + 1 + 4 * η))
    (hη : 0 < η) {G : ℝ → ℂ} (hG_cont : Continuous G) {M : ℝ} (hM : 0 ≤ M)
    (hG_bd : ∀ t : ℝ, ‖G t‖ ≤ M * (|t| + 8) ^ (2 * η) * Real.exp (-Real.pi * |t| / 2))
    {V : ℝ} (hV : 1 ≤ V) :
    ∫ u in Set.Icc V (2 * V),
        (1 + u ^ 2) ^ (-(1 / 4 + δ)) *
          ‖∫ t : ℝ, G t * (Real.exp (-t * Real.arctan u) : ℂ) *
              Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))‖ ^ 2 ≤
      (20 * Real.pi * Real.exp 1 * (C₀ + C₂)) * M ^ 2 * V ^ (3 / 2 - 2 * δ + 4 * η) := by
  have hV_pos : 0 < V := zero_lt_one.trans_le hV
  set σ : ℝ := 1 / 4 + δ; have hσ_pos : 0 < σ := by dsimp [σ]; linarith
  obtain ⟨hg0_int, hg0_bd⟩ := hb₀ hV; obtain ⟨hg2_int, hg2_bd⟩ := hb₂ hV
  let h₀ (t : ℝ) : ℂ := G t * (Real.exp (-t * Real.arctan V) : ℂ)
  let h₁ (v t : ℝ) : ℂ := -(t : ℂ) * G t * (Real.exp (-t * Real.arctan v) : ℂ)
  let F₀ (y : ℝ) : ℂ := ∫ t : ℝ, h₀ t * Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ))
  let F₁ (v y : ℝ) : ℂ := ∫ t : ℝ, h₁ v t * Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ))
  let dom0 (t : ℝ) : ℝ := M * ((|t| + 8) ^ (2 * η) * Real.exp (-(1 / (3 * V)) * |t|))
  let dom1 (t : ℝ) : ℝ := M * ((|t| + 8) ^ (2 * η + 1) * Real.exp (-(1 / (3 * V)) * |t|))
  have hdom0_int : Integrable dom0 :=
    (integrable_abs_pow_mul_exp_neg (by positivity) (by positivity)).const_mul M
  have hdom1_int : Integrable dom1 :=
    (integrable_abs_pow_mul_exp_neg (by positivity) (by positivity)).const_mul M
  have hv_exp_bd : ∀ {v : ℝ}, v ∈ Set.Icc V (2 * V) → ∀ t : ℝ,
      ‖G t * (Real.exp (-t * Real.arctan v) : ℂ)‖ ≤ dom0 t := fun {v} hv t ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; dsimp [dom0]
    calc ‖G t‖ * Real.exp (-t * Real.arctan v)
        ≤ M * (|t| + 8) ^ (2 * η) *
            (Real.exp (-t * Real.arctan v) * Real.exp (-Real.pi * |t| / 2)) := by
          linarith [mul_le_mul_of_nonneg_right (hG_bd t) (Real.exp_pos (-t * Real.arctan v)).le]
      _ ≤ M * ((|t| + 8) ^ (2 * η) * Real.exp (-(1 / (3 * V)) * |t|)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((exp_arctan_stirling_le hV hv t).trans_eq (by congr 1; ring)) (by positivity)) hM
  have hh₀_bd : ∀ t : ℝ, ‖h₀ t‖ ≤ dom0 t := hv_exp_bd ⟨le_rfl, by linarith⟩
  have hh₁_bd : ∀ {v : ℝ}, v ∈ Set.Icc V (2 * V) → ∀ t : ℝ, ‖h₁ v t‖ ≤ dom1 t := fun {v} hv t ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hv_exp_bd hv t) (abs_nonneg t)
    dsimp [h₁, dom0, dom1] at h1 ⊢
    rw [show -(t : ℂ) * G t * (Real.exp (-t * Real.arctan v) : ℂ) =
      -(t : ℂ) * (G t * (Real.exp (-t * Real.arctan v) : ℂ)) by ring,
      norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    refine h1.trans ?_
    have ht_pow : |t| * (|t| + 8) ^ (2 * η) ≤ (|t| + 8) ^ (2 * η + 1) := by
      calc |t| * (|t| + 8) ^ (2 * η) ≤ (|t| + 8) ^ (1 : ℝ) * (|t| + 8) ^ (2 * η) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (|t| + 8) ^ (2 * η + 1) := by
            rw [← Real.rpow_add (by linarith [abs_nonneg t])]; congr 1; ring
    calc |t| * (M * ((|t| + 8) ^ (2 * η) * Real.exp (-(1 / (3 * V)) * |t|)))
        = M * ((|t| * (|t| + 8) ^ (2 * η)) * Real.exp (-(1 / (3 * V)) * |t|)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_pow (Real.exp_pos _).le) hM
  have hh₀_int : Integrable h₀ := hdom0_int.mono'
    (Continuous.aestronglyMeasurable (by dsimp [h₀]; fun_prop)) (Eventually.of_forall hh₀_bd)
  have hh₁_int : ∀ {v : ℝ}, v ∈ Set.Icc V (2 * V) → Integrable (h₁ v) := fun hv ↦
    hdom1_int.mono' (Continuous.aestronglyMeasurable (by dsimp [h₁]; fun_prop))
      (Eventually.of_forall (hh₁_bd hv))
  have hdom0_sq : ∀ t : ℝ, (dom0 t) ^ 2 =
      M ^ 2 * (|t| ^ 0 * (|t| + 8) ^ (4 * η) * Real.exp (-2 * |t| / (3 * V))) := fun t ↦ by
    dsimp [dom0]; rw [pow_zero, one_mul, mul_pow, mul_pow,
      ← Real.rpow_natCast ((|t| + 8) ^ (2 * η)) 2,
      ← Real.rpow_mul (by linarith [abs_nonneg t]), ← Real.exp_nat_mul]
    congr 1; congr 1 <;> [congr 1; congr 1] <;> ring
  have hh₀_sq : Integrable (fun t : ℝ ↦ ‖h₀ t‖ ^ 2) ∧
      ∫ t : ℝ, ‖h₀ t‖ ^ 2 ≤ C₀ * M ^ 2 * V ^ (1 + 4 * η) := by
    have hpt : ∀ t : ℝ, ‖h₀ t‖ ^ 2 ≤
        M ^ 2 * (|t| ^ 0 * (|t| + 8) ^ (4 * η) * Real.exp (-2 * |t| / (3 * V))) := fun t ↦
      (pow_le_pow_left₀ (norm_nonneg _) (hh₀_bd t) 2).trans_eq (hdom0_sq t)
    have hi : Integrable fun t : ℝ ↦ ‖h₀ t‖ ^ 2 := (hg0_int.const_mul (M ^ 2)).mono'
      (Continuous.aestronglyMeasurable (by dsimp [h₀]; fun_prop))
      (Eventually.of_forall fun t ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpt t))
    refine ⟨hi, (integral_mono hi (hg0_int.const_mul (M ^ 2)) hpt).trans ?_⟩
    rw [integral_const_mul]; simp only [Nat.cast_zero, zero_add] at hg0_bd
    exact (mul_le_mul_of_nonneg_left hg0_bd (sq_nonneg M)).trans_eq (by ring)
  have hh₁_sq : ∀ {v : ℝ}, v ∈ Set.Icc V (2 * V) →
      Integrable (fun t : ℝ ↦ ‖h₁ v t‖ ^ 2) ∧
        ∫ t : ℝ, ‖h₁ v t‖ ^ 2 ≤ C₂ * M ^ 2 * V ^ (3 + 4 * η) := fun {v} hv ↦ by
    have hpt : ∀ t : ℝ, ‖h₁ v t‖ ^ 2 ≤
        M ^ 2 * (|t| ^ 2 * (|t| + 8) ^ (4 * η) * Real.exp (-2 * |t| / (3 * V))) := fun t ↦ by
      have h1 : ‖h₁ v t‖ ≤ |t| * dom0 t := by
        dsimp [h₁]; rw [show -(t : ℂ) * G t * (Real.exp (-t * Real.arctan v) : ℂ) =
          -(t : ℂ) * (G t * (Real.exp (-t * Real.arctan v) : ℂ)) by ring,
          norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hv_exp_bd hv t) (abs_nonneg t)
      calc ‖h₁ v t‖ ^ 2 ≤ (|t| * dom0 t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = |t| ^ 2 * (dom0 t) ^ 2 := mul_pow _ _ 2
        _ = _ := by rw [hdom0_sq t, pow_zero, one_mul]; ring
    have hi : Integrable fun t : ℝ ↦ ‖h₁ v t‖ ^ 2 := (hg2_int.const_mul (M ^ 2)).mono'
      (Continuous.aestronglyMeasurable (by dsimp [h₁]; fun_prop))
      (Eventually.of_forall fun t ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpt t))
    refine ⟨hi, (integral_mono hi (hg2_int.const_mul (M ^ 2)) hpt).trans ?_⟩
    rw [integral_const_mul]
    have hb2' : ∫ t : ℝ, |t| ^ 2 * (|t| + 8) ^ (4 * η) * Real.exp (-2 * |t| / (3 * V)) ≤
        C₂ * V ^ (3 + 4 * η) := hg2_bd.trans_eq (by congr 2; push_cast; ring)
    exact (mul_le_mul_of_nonneg_left hb2' (sq_nonneg M)).trans_eq (by ring)
  have hF₁_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F₁ p.1 p.2) (Set.Icc V (2 * V) ×ˢ Set.univ) := by
    refine MeasureTheory.continuousOn_of_dominated
      (fun _ _ ↦ Continuous.aestronglyMeasurable (by dsimp [h₁]; fun_prop))
      (fun p hp ↦ Eventually.of_forall fun t ↦ ?_) hdom1_int
      (Eventually.of_forall fun _ ↦ Continuous.continuousOn (by dsimp [h₁]; fun_prop))
    have hre : (-Complex.I * (t : ℂ) * (p.2 : ℂ)).re = 0 := by simp [mul_assoc]
    change ‖h₁ p.1 t * Complex.exp (-Complex.I * (t : ℂ) * (p.2 : ℂ))‖ ≤ dom1 t
    rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one]; exact hh₁_bd hp.1 t
  have hpt_u : ∀ u ∈ Set.Icc V (2 * V),
      (1 + u ^ 2) ^ (-σ) *
        ‖∫ t : ℝ, G t * (Real.exp (-t * Real.arctan u) : ℂ) *
            Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))‖ ^ 2 ≤
        2 * V ^ (-2 * σ) * ‖F₀ (logPhase u)‖ ^ 2 +
          2 * V ^ (-2 * σ - 3) * ∫ v in Set.Icc V (2 * V), ‖F₁ v (logPhase u)‖ ^ 2 := fun u hu ↦ by
    have hftc : ∀ t : ℝ, G t * (Real.exp (-t * Real.arctan u) : ℂ) *
          Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ)) =
        h₀ t * Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ)) +
          ∫ v in Set.Ioc V u, (h₁ v t * Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))) /
            ((1 + v ^ 2 : ℝ) : ℂ) := fun t ↦ by
      have hd : ∀ v ∈ Set.uIcc V u,
          HasDerivAt (fun x : ℝ ↦ (Real.exp (-t * Real.arctan x) : ℂ))
            ((-(t : ℂ) * (Real.exp (-t * Real.arctan v) : ℂ)) / ((1 + v ^ 2 : ℝ) : ℂ)) v :=
        fun v _ ↦ ((((Real.hasDerivAt_arctan v).const_mul (-t)).exp).ofReal_comp).congr_deriv <|
          by
          have hv1 : (1 : ℂ) + (v : ℂ) ^ 2 ≠ 0 :=
            by exact_mod_cast (ne_of_gt (by positivity) : (1 : ℝ) + v ^ 2 ≠ 0)
          push_cast; field_simp [hv1]
      have hint_v : IntervalIntegrable
          (fun v : ℝ ↦ (-(t : ℂ) * (Real.exp (-t * Real.arctan v) : ℂ)) / ((1 + v ^ 2 : ℝ) : ℂ))
          volume V u := ContinuousOn.intervalIntegrable
        (Continuous.continuousOn <| Continuous.div (by fun_prop) (by fun_prop) fun v ↦ by
          exact_mod_cast (ne_of_gt (by positivity) : (1 : ℝ) + v ^ 2 ≠ 0))
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_v
      rw [intervalIntegral.integral_of_le hu.1] at heq
      have hu_add : (Real.exp (-t * Real.arctan u) : ℂ) =
          (Real.exp (-t * Real.arctan V) : ℂ) +
            ∫ v in Set.Ioc V u,
              (-(t : ℂ) * (Real.exp (-t * Real.arctan v) : ℂ)) / ((1 + v ^ 2 : ℝ) : ℂ) := by
        linear_combination -heq
      have hpull : G t * (∫ v in Set.Ioc V u,
            (-(t : ℂ) * (Real.exp (-t * Real.arctan v) : ℂ)) / ((1 + v ^ 2 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ)) =
          ∫ v in Set.Ioc V u, (h₁ v t * Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))) /
            ((1 + v ^ 2 : ℝ) : ℂ) := by
        rw [show G t * (∫ v in Set.Ioc V u,
              (-(t : ℂ) * (Real.exp (-t * Real.arctan v) : ℂ)) / ((1 + v ^ 2 : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ)) =
          (G t * Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))) *
            ∫ v in Set.Ioc V u,
              (-(t : ℂ) * (Real.exp (-t * Real.arctan v) : ℂ)) / ((1 + v ^ 2 : ℝ) : ℂ) by ring,
          ← MeasureTheory.integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ by dsimp [h₁]; ring
      rw [hu_add]; dsimp [h₀]; linear_combination hpull
    have hprod_tv : Integrable (Function.uncurry fun (t : ℝ) (v : ℝ) ↦
          (h₁ v t * Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))) / ((1 + v ^ 2 : ℝ) : ℂ))
        (volume.prod (volume.restrict (Set.Ioc V u))) := by
      have hcont_tv : Continuous fun p : ℝ × ℝ ↦
          (h₁ p.2 p.1 * Complex.exp (-Complex.I * (p.1 : ℂ) * (logPhase u : ℂ))) /
            ((1 + p.2 ^ 2 : ℝ) : ℂ) :=
        Continuous.div (by dsimp [h₁]; fun_prop) (by fun_prop) fun p ↦ by
          exact_mod_cast (ne_of_gt (by positivity) : (1 : ℝ) + p.2 ^ 2 ≠ 0)
      refine (hdom1_int.mul_prod (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne))
        ).mono' hcont_tv.aestronglyMeasurable ?_
      filter_upwards [MeasureTheory.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        (ae_restrict_mem measurableSet_Ioc)] with p hp
      dsimp [Function.uncurry]
      have hre : (-Complex.I * (p.1 : ℂ) * (logPhase u : ℂ)).re = 0 := by simp [mul_assoc]
      rw [norm_div, norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), mul_one]
      exact (div_le_self (norm_nonneg _) (by nlinarith)).trans
        (hh₁_bd ⟨hp.1.le, hp.2.trans hu.2⟩ p.1)
    have hint_h0_exp : Integrable fun t : ℝ ↦
        h₀ t * Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ)) :=
      hh₀_int.norm.mono' (hh₀_int.aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by fun_prop))) (Eventually.of_forall fun t ↦ by
          have hre : (-Complex.I * (t : ℂ) * (logPhase u : ℂ)).re = 0 := by simp [mul_assoc]
          change ‖h₀ t * Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))‖ ≤ ‖h₀ t‖
          rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one])
    have hsplit_u : (∫ t : ℝ, G t * (Real.exp (-t * Real.arctan u) : ℂ) *
          Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))) =
        F₀ (logPhase u) + ∫ v in Set.Ioc V u, F₁ v (logPhase u) / ((1 + v ^ 2 : ℝ) : ℂ) := by
      rw [integral_congr_ae (Eventually.of_forall hftc),
        integral_add (f := fun t ↦ h₀ t * Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ)))
          (g := fun t ↦ ∫ v in Set.Ioc V u,
            (h₁ v t * Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))) /
              ((1 + v ^ 2 : ℝ) : ℂ))
          hint_h0_exp hprod_tv.integral_prod_left]
      congr 1
      exact (MeasureTheory.integral_integral_swap hprod_tv).trans
        (setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ integral_div _ _)
    have hB_norm : ‖∫ v in Set.Ioc V u, F₁ v (logPhase u) / ((1 + v ^ 2 : ℝ) : ℂ)‖ ^ 2 ≤
        V ^ (-3 : ℝ) * ∫ v in Set.Icc V (2 * V), ‖F₁ v (logPhase u)‖ ^ 2 := by
      have hF1_v_cont : ContinuousOn (fun v : ℝ ↦ ‖F₁ v (logPhase u)‖) (Set.Icc V (2 * V)) :=
        (hF₁_cont.comp (ContinuousOn.prodMk continuousOn_id continuousOn_const)
          fun v hv ↦ ⟨hv, trivial⟩).norm
      have hdiv_cont : ContinuousOn
          (fun v : ℝ ↦ ‖F₁ v (logPhase u) / ((1 + v ^ 2 : ℝ) : ℂ)‖) (Set.Icc V (2 * V)) := by
        refine (ContinuousOn.div hF1_v_cont
          (by fun_prop : Continuous fun x : ℝ ↦ 1 + x ^ 2).continuousOn
          fun v _ ↦ ne_of_gt (by positivity)).congr fun v _ ↦ ?_
        change ‖F₁ v (logPhase u) / ((1 + v ^ 2 : ℝ) : ℂ)‖ = ‖F₁ v (logPhase u)‖ / (1 + v ^ 2)
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hsub_set : Set.Ioc V u ⊆ Set.Icc V (2 * V) :=
        Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hu.2)
      have h1 : ‖∫ v in Set.Ioc V u, F₁ v (logPhase u) / ((1 + v ^ 2 : ℝ) : ℂ)‖ ≤
          (1 / V ^ 2) * ∫ v in Set.Icc V (2 * V), ‖F₁ v (logPhase u)‖ :=
        (norm_integral_le_integral_norm _).trans <|
          (setIntegral_mono_set hdiv_cont.integrableOn_Icc
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (Eventually.of_forall hsub_set)).trans <|
          (setIntegral_mono_on hdiv_cont.integrableOn_Icc (hF1_v_cont.const_mul _).integrableOn_Icc
            measurableSet_Icc fun v hv ↦ by
              rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
              exact mul_le_mul_of_nonneg_right
                (by rw [one_div]; exact inv_anti₀ (by positivity) (by nlinarith [hv.1]))
                (norm_nonneg _)).trans_eq (MeasureTheory.integral_const_mul _ _)
      have hcs := setIntegral_Icc_sq_le (by linarith : V ≤ 2 * V) hF1_v_cont
      calc ‖∫ v in Set.Ioc V u, F₁ v (logPhase u) / ((1 + v ^ 2 : ℝ) : ℂ)‖ ^ 2
          ≤ ((1 / V ^ 2) * ∫ v in Set.Icc V (2 * V), ‖F₁ v (logPhase u)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (1 / V ^ 2) ^ 2 * (∫ v in Set.Icc V (2 * V), ‖F₁ v (logPhase u)‖) ^ 2 := mul_pow _ _ 2
        _ ≤ (1 / V ^ 2) ^ 2 * ((2 * V - V) * ∫ v in Set.Icc V (2 * V), ‖F₁ v (logPhase u)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = V ^ (-3 : ℝ) * ∫ v in Set.Icc V (2 * V), ‖F₁ v (logPhase u)‖ ^ 2 := by
            rw [Real.rpow_neg hV_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
              Real.rpow_natCast]; field_simp [hV_pos.ne']; ring
    have h2ab : ‖F₀ (logPhase u) +
          ∫ v in Set.Ioc V u, F₁ v (logPhase u) / ((1 + v ^ 2 : ℝ) : ℂ)‖ ^ 2 ≤
        2 * ‖F₀ (logPhase u)‖ ^ 2 +
          2 * ‖∫ v in Set.Ioc V u, F₁ v (logPhase u) / ((1 + v ^ 2 : ℝ) : ℂ)‖ ^ 2 := by
      have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (F₀ (logPhase u))
        (∫ v in Set.Ioc V u, F₁ v (logPhase u) / ((1 + v ^ 2 : ℝ) : ℂ))) 2
      linarith [htri, sq_nonneg (‖F₀ (logPhase u)‖ -
        ‖∫ v in Set.Ioc V u, F₁ v (logPhase u) / ((1 + v ^ 2 : ℝ) : ℂ)‖)]
    have hu_pow : (1 + u ^ 2) ^ (-σ) ≤ V ^ (-2 * σ) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity)
        (by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith [hu.1] :
          V ^ (2 : ℝ) ≤ 1 + u ^ 2) (neg_nonpos.mpr hσ_pos.le)).trans_eq
        (by rw [← Real.rpow_mul hV_pos.le]; congr 1; ring)
    rw [hsplit_u]
    calc (1 + u ^ 2) ^ (-σ) *
          ‖F₀ (logPhase u) + ∫ v in Set.Ioc V u, F₁ v (logPhase u) / ((1 + v ^ 2 : ℝ) : ℂ)‖ ^ 2
        ≤ V ^ (-2 * σ) * (2 * ‖F₀ (logPhase u)‖ ^ 2 +
            2 * (V ^ (-3 : ℝ) * ∫ v in Set.Icc V (2 * V), ‖F₁ v (logPhase u)‖ ^ 2)) :=
          mul_le_mul hu_pow (h2ab.trans (by gcongr)) (sq_nonneg _) (by positivity)
      _ = 2 * V ^ (-2 * σ) * ‖F₀ (logPhase u)‖ ^ 2 + 2 * (V ^ (-2 * σ) * V ^ (-3 : ℝ)) *
            ∫ v in Set.Icc V (2 * V), ‖F₁ v (logPhase u)‖ ^ 2 := by ring
      _ = _ := by rw [← Real.rpow_add hV_pos (-2 * σ) (-3), ← sub_eq_add_neg]
  have hG_int_lhs : IntegrableOn (fun u : ℝ ↦ (1 + u ^ 2) ^ (-σ) *
      ‖∫ t : ℝ, G t * (Real.exp (-t * Real.arctan u) : ℂ) *
          Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))‖ ^ 2) (Set.Icc V (2 * V)) := by
    have hcont_lhs : ContinuousOn (fun u : ℝ ↦ ∫ t : ℝ, G t * (Real.exp (-t * Real.arctan u) : ℂ) *
        Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))) (Set.Icc V (2 * V)) := by
      refine MeasureTheory.continuousOn_of_dominated
        (fun _ _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
        (fun u hu ↦ Eventually.of_forall fun t ↦ ?_) hdom0_int
        (Eventually.of_forall fun t ↦ Continuous.continuousOn <|
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp (continuous_const.mul Real.continuous_arctan)))).mul
            (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp continuous_logPhase))))
      have hre : (-Complex.I * (t : ℂ) * (logPhase u : ℂ)).re = 0 := by simp [mul_assoc]
      change ‖G t * (Real.exp (-t * Real.arctan u) : ℂ) *
        Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))‖ ≤ dom0 t
      rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one]; exact hv_exp_bd hu t
    exact ((continuous_one_add_sq_rpow (-σ)).continuousOn.mul
      (hcont_lhs.norm.pow 2)).integrableOn_Icc
  have hF0_u_int : IntegrableOn (fun u : ℝ ↦ ‖F₀ (logPhase u)‖ ^ 2) (Set.Icc V (2 * V)) :=
    (Continuous.pow ((continuous_fourierTransform_raw hh₀_int).comp continuous_logPhase).norm 2
      ).continuousOn.integrableOn_Icc
  have hF1_prod_int : Integrable (Function.uncurry fun u v : ℝ ↦ ‖F₁ v (logPhase u)‖ ^ 2)
      ((volume.restrict (Set.Icc V (2 * V))).prod (volume.restrict (Set.Icc V (2 * V)))) := by
    have hmap_uv : Set.MapsTo (fun p : ℝ × ℝ ↦ (p.2, logPhase p.1))
        (Set.Icc V (2 * V) ×ˢ Set.Icc V (2 * V)) (Set.Icc V (2 * V) ×ˢ Set.univ) :=
      fun _ hp ↦ ⟨hp.2, trivial⟩
    have hcont_uv : ContinuousOn (fun p : ℝ × ℝ ↦ ‖F₁ p.2 (logPhase p.1)‖ ^ 2)
        (Set.Icc V (2 * V) ×ˢ Set.Icc V (2 * V)) :=
      ((hF₁_cont.comp (continuous_snd.prodMk (continuous_logPhase.comp continuous_fst)).continuousOn
        hmap_uv).norm.pow 2)
    have hi_prod := hcont_uv.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)
    rwa [IntegrableOn, Measure.volume_eq_prod ℝ ℝ,
      ← Measure.prod_restrict (Set.Icc V (2 * V)) (Set.Icc V (2 * V))] at hi_prod
  have hF1_u_int : IntegrableOn (fun u : ℝ ↦ ∫ v in Set.Icc V (2 * V), ‖F₁ v (logPhase u)‖ ^ 2)
      (Set.Icc V (2 * V)) := hF1_prod_int.integral_prod_left
  have hterm0 : 2 * V ^ (-2 * σ) * (∫ u in Set.Icc V (2 * V), ‖F₀ (logPhase u)‖ ^ 2) ≤
      (20 * Real.pi * Real.exp 1 * C₀) * M ^ 2 * V ^ (3 / 2 - 2 * δ + 4 * η) := by
    have hV_exp : V ^ (-2 * σ) * (V * V ^ (1 + 4 * η)) = V ^ (3 / 2 - 2 * δ + 4 * η) := by
      conv_lhs =>
        rw [show V * V ^ (1 + 4 * η) = V ^ (1 : ℝ) * V ^ (1 + 4 * η) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hV_pos, ← Real.rpow_add hV_pos]; congr 1; dsimp [σ]; ring
    calc 2 * V ^ (-2 * σ) * (∫ u in Set.Icc V (2 * V), ‖F₀ (logPhase u)‖ ^ 2)
        ≤ 2 * V ^ (-2 * σ) *
            (10 * Real.pi * Real.exp 1 * V * (C₀ * M ^ 2 * V ^ (1 + 4 * η))) :=
          mul_le_mul_of_nonneg_left ((setIntegral_Icc_fourier_logPhase_le hV hh₀_int hh₀_sq.1).trans
            (mul_le_mul_of_nonneg_left hh₀_sq.2 (by positivity))) (by positivity)
      _ = (20 * Real.pi * Real.exp 1 * C₀) * M ^ 2 * (V ^ (-2 * σ) * (V * V ^ (1 + 4 * η))) := by
          ring
      _ = _ := by rw [hV_exp]
  have hterm1 : 2 * V ^ (-2 * σ - 3) *
      (∫ u in Set.Icc V (2 * V), ∫ v in Set.Icc V (2 * V), ‖F₁ v (logPhase u)‖ ^ 2) ≤
      (20 * Real.pi * Real.exp 1 * C₂) * M ^ 2 * V ^ (3 / 2 - 2 * δ + 4 * η) := by
    rw [MeasureTheory.integral_integral_swap hF1_prod_int]
    have hv_bd : ∀ v ∈ Set.Icc V (2 * V), ∫ u in Set.Icc V (2 * V), ‖F₁ v (logPhase u)‖ ^ 2 ≤
        (10 * Real.pi * Real.exp 1 * C₂) * M ^ 2 * V ^ (4 + 4 * η) := fun v hv ↦ by
      have hvv : V * V ^ (3 + 4 * η) = V ^ (4 + 4 * η) := by
        conv_lhs =>
          rw [show V * V ^ (3 + 4 * η) = V ^ (1 : ℝ) * V ^ (3 + 4 * η) by rw [Real.rpow_one]]
        rw [← Real.rpow_add hV_pos]; congr 1; ring
      calc ∫ u in Set.Icc V (2 * V), ‖F₁ v (logPhase u)‖ ^ 2
          ≤ 10 * Real.pi * Real.exp 1 * V * (C₂ * M ^ 2 * V ^ (3 + 4 * η)) :=
            (setIntegral_Icc_fourier_logPhase_le hV (hh₁_int hv) (hh₁_sq hv).1).trans
              (mul_le_mul_of_nonneg_left (hh₁_sq hv).2 (by positivity))
        _ = (10 * Real.pi * Real.exp 1 * C₂) * M ^ 2 * (V * V ^ (3 + 4 * η)) := by ring
        _ = _ := by rw [hvv]
    have hint_v : ∫ v in Set.Icc V (2 * V), (∫ u in Set.Icc V (2 * V), ‖F₁ v (logPhase u)‖ ^ 2) ≤
        V * ((10 * Real.pi * Real.exp 1 * C₂) * M ^ 2 * V ^ (4 + 4 * η)) :=
      (setIntegral_mono_on hF1_prod_int.swap.integral_prod_left
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hv_bd).trans_eq
        (by rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring)
    have hV_exp1 : V ^ (-2 * σ - 3) * (V * V ^ (4 + 4 * η)) = V ^ (3 / 2 - 2 * δ + 4 * η) := by
      conv_lhs =>
        rw [show V * V ^ (4 + 4 * η) = V ^ (1 : ℝ) * V ^ (4 + 4 * η) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hV_pos, ← Real.rpow_add hV_pos]; congr 1; dsimp [σ]; ring
    calc 2 * V ^ (-2 * σ - 3) *
          ∫ v in Set.Icc V (2 * V), ∫ u in Set.Icc V (2 * V), ‖F₁ v (logPhase u)‖ ^ 2
        ≤ 2 * V ^ (-2 * σ - 3) *
            (V * ((10 * Real.pi * Real.exp 1 * C₂) * M ^ 2 * V ^ (4 + 4 * η))) :=
          mul_le_mul_of_nonneg_left hint_v (by positivity)
      _ = (20 * Real.pi * Real.exp 1 * C₂) * M ^ 2 *
            (V ^ (-2 * σ - 3) * (V * V ^ (4 + 4 * η))) := by ring
      _ = _ := by rw [hV_exp1]
  refine (setIntegral_mono_on hG_int_lhs ((hF0_u_int.const_mul _).add (hF1_u_int.const_mul _))
    measurableSet_Icc hpt_u).trans ?_
  change ∫ u in Set.Icc V (2 * V), (2 * V ^ (-2 * σ) * ‖F₀ (logPhase u)‖ ^ 2 +
    2 * V ^ (-2 * σ - 3) * ∫ v in Set.Icc V (2 * V), ‖F₁ v (logPhase u)‖ ^ 2) ≤ _
  rw [MeasureTheory.integral_add (f := fun u ↦ 2 * V ^ (-2 * σ) * ‖F₀ (logPhase u)‖ ^ 2)
      (g := fun u ↦ 2 * V ^ (-2 * σ - 3) * ∫ v in Set.Icc V (2 * V), ‖F₁ v (logPhase u)‖ ^ 2)
      (hF0_u_int.const_mul _) (hF1_u_int.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  linarith

/-- Half-line $L^2$ estimate on $[0, U]$ for the shifted Cahen–Mellin kernel under Stirling-type
exponential decay $\|G(t)\| \le M (|t| + 8)^{2\eta} e^{-\pi |t| / 2}$. -/
theorem half_line_fourier_arctan_le {δ η : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (hη : 0 < η) :
    ∃ C_half : ℝ, 0 < C_half ∧
      ∀ {G : ℝ → ℂ}, Continuous G → ∀ {M : ℝ}, 0 ≤ M →
        (∀ t : ℝ, ‖G t‖ ≤ M * (|t| + 8) ^ (2 * η) * Real.exp (-Real.pi * |t| / 2)) →
        ∀ {U : ℝ}, 0 < U →
          (ContinuousOn (fun u : ℝ ↦ (1 + u ^ 2) ^ (-(1 / 4 + δ)) *
            ‖∫ t : ℝ, G t * (Real.exp (-t * Real.arctan u) : ℂ) *
                Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))‖ ^ 2) (Set.Icc 0 U)) ∧
          ∫ u in (0 : ℝ)..U, (1 + u ^ 2) ^ (-(1 / 4 + δ)) *
            ‖∫ t : ℝ, G t * (Real.exp (-t * Real.arctan u) : ℂ) *
                Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))‖ ^ 2 ≤
            C_half * M ^ 2 * (1 + U) ^ (3 / 2 - 2 * δ + 4 * η) := by
  obtain ⟨C₀, hC₀, hb₀⟩ := integral_pow_mul_abs_rpow_exp_le hη 0
  obtain ⟨C₂, hC₂, hb₂⟩ := integral_pow_mul_abs_rpow_exp_le hη 2
  have hsmall_dom : Integrable fun t : ℝ ↦ (|t| + 8) ^ (2 * η) * Real.exp (-(Real.pi / 4) * |t|) :=
    integrable_abs_pow_mul_exp_neg (by positivity) (by positivity)
  set I₀ : ℝ := max 1 (∫ t : ℝ, (|t| + 8) ^ (2 * η) * Real.exp (-(Real.pi / 4) * |t|))
  set C_dy : ℝ := 20 * Real.pi * Real.exp 1 * (C₀ + C₂)
  refine ⟨I₀ ^ 2 + 2 * C_dy, by positivity, fun {G} hG_cont {M} hM hG_bd {U} hU ↦ ?_⟩
  set α : ℝ := 3 / 2 - 2 * δ + 4 * η; have hα_ge1 : 1 ≤ α := by dsimp [α]; linarith
  let J (u : ℝ) : ℝ := (1 + u ^ 2) ^ (-(1 / 4 + δ)) *
    ‖∫ t : ℝ, G t * (Real.exp (-t * Real.arctan u) : ℂ) *
        Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))‖ ^ 2
  have hJ_nn : ∀ u, 0 ≤ J u := fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
  have hJ_cont_on : ∀ b : ℝ, 0 ≤ b → ContinuousOn J (Set.Icc 0 b) := fun b _ ↦ by
    set B_m : ℝ := max 1 b
    have hcont_in : ContinuousOn (fun u : ℝ ↦ ∫ t : ℝ, G t * (Real.exp (-t * Real.arctan u) : ℂ) *
        Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))) (Set.Icc 0 b) := by
      refine MeasureTheory.continuousOn_of_dominated
        (fun _ _ ↦ Continuous.aestronglyMeasurable (by fun_prop))
        (fun u hu ↦ Eventually.of_forall fun t ↦ ?_)
        ((integrable_abs_pow_mul_exp_neg (a := 2 * η) (b := 1 / (3 * B_m))
          (by positivity) (by positivity)).const_mul M)
        (Eventually.of_forall fun _ ↦ Continuous.continuousOn <|
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp (continuous_const.mul Real.continuous_arctan)))).mul
            (Complex.continuous_exp.comp
              (continuous_const.mul (Complex.continuous_ofReal.comp continuous_logPhase))))
      have hre : (-Complex.I * (t : ℂ) * (logPhase u : ℂ)).re = 0 := by simp [mul_assoc]
      change ‖G t * (Real.exp (-t * Real.arctan u) : ℂ) *
          Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))‖ ≤
        M * ((|t| + 8) ^ (2 * η) * Real.exp (-(1 / (3 * B_m)) * |t|))
      rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hexp_b : Real.exp (-t * Real.arctan u) * Real.exp (-Real.pi * |t| / 2) ≤
          Real.exp (-(1 / (3 * B_m)) * |t|) := by
        by_cases ht : 0 ≤ t
        · rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; rw [abs_of_nonneg ht]
          have hc : 1 / (3 * B_m) ≤ Real.pi / 2 :=
            ((div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 3)
              (by linarith [le_max_left 1 b]))).trans (by linarith [Real.two_le_pi])
          nlinarith [mul_le_mul_of_nonneg_right hc ht,
            mul_nonneg ht (Real.arctan_nonneg.mpr hu.1)]
        · push Not at ht
          have h1 : Real.exp (-t * Real.arctan u) ≤ Real.exp (-t * Real.arctan B_m) :=
            Real.exp_le_exp.mpr
              (by nlinarith [Real.arctan_mono (hu.2.trans (le_max_right 1 b))])
          exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans
            ((exp_arctan_stirling_le (le_max_left 1 b) ⟨le_rfl, by linarith [le_max_left 1 b]⟩ t
              ).trans_eq (by congr 1; ring))
      calc ‖G t‖ * Real.exp (-t * Real.arctan u)
          ≤ M * (|t| + 8) ^ (2 * η) *
              (Real.exp (-t * Real.arctan u) * Real.exp (-Real.pi * |t| / 2)) := by
            linarith [mul_le_mul_of_nonneg_right (hG_bd t) (Real.exp_pos (-t * Real.arctan u)).le]
        _ ≤ _ := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_b (by positivity)) hM
    exact (continuous_one_add_sq_rpow _).continuousOn.mul (hcont_in.norm.pow 2)
  refine ⟨hJ_cont_on U hU.le, ?_⟩
  have h01 : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∫ u in (0 : ℝ)..b, J u ≤ I₀ ^ 2 * M ^ 2 * (1 + U) ^ α :=
    fun b hb0 hb1 ↦ by
      have hpt01 : ∀ u ∈ Set.Icc 0 b, J u ≤ (M * I₀) ^ 2 := fun u hu ↦ by
        have harc : |Real.arctan u| ≤ Real.pi / 4 := by
          rw [abs_of_nonneg (Real.arctan_nonneg.mpr hu.1), ← Real.arctan_one]
          exact Real.arctan_mono (hu.2.trans hb1)
        have hint_bd : ‖∫ t : ℝ, G t * (Real.exp (-t * Real.arctan u) : ℂ) *
            Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))‖ ≤ M * I₀ := by
          have hpt_t : ∀ t : ℝ, ‖G t * (Real.exp (-t * Real.arctan u) : ℂ) *
              Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))‖ ≤
              M * ((|t| + 8) ^ (2 * η) * Real.exp (-(Real.pi / 4) * |t|)) := fun t ↦ by
            have hre : (-Complex.I * (t : ℂ) * (logPhase u : ℂ)).re = 0 := by simp [mul_assoc]
            rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
            have hexp : Real.exp (-t * Real.arctan u) * Real.exp (-Real.pi * |t| / 2) ≤
                Real.exp (-(Real.pi / 4) * |t|) := by
              rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
              have habs : -t * Real.arctan u ≤ |t| * |Real.arctan u| := by
                simpa [abs_mul] using le_abs_self (-t * Real.arctan u)
              nlinarith [mul_le_mul_of_nonneg_left harc (abs_nonneg t)]
            calc ‖G t‖ * Real.exp (-t * Real.arctan u)
                ≤ M * (|t| + 8) ^ (2 * η) *
                    (Real.exp (-t * Real.arctan u) * Real.exp (-Real.pi * |t| / 2)) := by
                  linarith [mul_le_mul_of_nonneg_right (hG_bd t)
                    (Real.exp_pos (-t * Real.arctan u)).le]
              _ ≤ _ := by
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hexp (by positivity)) hM
          have hi_t : Integrable fun t : ℝ ↦ ‖G t * (Real.exp (-t * Real.arctan u) : ℂ) *
              Complex.exp (-Complex.I * (t : ℂ) * (logPhase u : ℂ))‖ :=
            (hsmall_dom.const_mul M).mono' (Continuous.aestronglyMeasurable (by fun_prop))
              (Eventually.of_forall fun t ↦
                (Real.norm_of_nonneg (norm_nonneg _)).trans_le (hpt_t t))
          exact (norm_integral_le_integral_norm _).trans ((integral_mono hi_t
            (hsmall_dom.const_mul M) hpt_t).trans ((integral_const_mul _ _).trans_le
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hM)))
        exact (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith))
          (pow_le_pow_left₀ (norm_nonneg _) hint_bd 2) (sq_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      rw [intervalIntegral.integral_of_le hb0]
      have h1 : ∫ u in Set.Ioc 0 b, J u ≤ b * (M * I₀) ^ 2 :=
        (setIntegral_mono_set (hJ_cont_on b hb0).integrableOn_Icc (Eventually.of_forall hJ_nn)
          (Eventually.of_forall Set.Ioc_subset_Icc_self)).trans <|
          (setIntegral_mono_on (hJ_cont_on b hb0).integrableOn_Icc
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt01).trans_eq <|
          by rw [setIntegral_const, Real.volume_real_Icc_of_le hb0, sub_zero, smul_eq_mul]
      calc ∫ u in Set.Ioc 0 b, J u ≤ 1 * (M * I₀) ^ 2 :=
            h1.trans (mul_le_mul_of_nonneg_right hb1 (sq_nonneg _))
        _ ≤ (1 + U) ^ α * (M * I₀) ^ 2 := mul_le_mul_of_nonneg_right
            (Real.one_le_rpow (by linarith) (by linarith)) (sq_nonneg _)
        _ = I₀ ^ 2 * M ^ 2 * (1 + U) ^ α := by ring
  by_cases hU1 : U ≤ 1
  · exact (h01 U hU.le hU1).trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
  · push Not at hU1
    set m : ℕ := Nat.log 2 ⌊U⌋₊
    have hm_lo : (2 : ℝ) ^ m ≤ U :=
      (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hU1.le).ne' :
        ((2 : ℝ) ^ m) ≤ (⌊U⌋₊ : ℝ)).trans (Nat.floor_le hU.le)
    have hm_hi : U ≤ (2 : ℝ) ^ (m + 1) :=
      (Nat.lt_floor_add_one U).le.trans
        (by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two ⌊U⌋₊)
    have hint_top : ContinuousOn J (Set.Icc 0 ((2 : ℝ) ^ (m + 1))) := hJ_cont_on _ (by positivity)
    have hadj : ∀ k < m + 1,
        IntervalIntegrable J volume ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) := fun k hk ↦
      (hint_top.mono <| by
        rw [Set.uIcc_of_le (pow_le_pow_right₀ one_le_two (Nat.le_succ k))]
        exact Set.Icc_subset_Icc (by positivity)
          (pow_le_pow_right₀ one_le_two hk)).intervalIntegrable
    have hsplit_top : ∫ u in (0 : ℝ)..((2 : ℝ) ^ (m + 1)), J u =
        (∫ u in (0 : ℝ)..1, J u) +
          ∑ k ∈ Finset.range (m + 1), ∫ u in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), J u := by
      have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (2 : ℝ) ^ k)
        (n := m + 1) hadj
      simp only [pow_zero] at hsum; rw [hsum]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((hJ_cont_on 1 zero_le_one).intervalIntegrable_of_Icc zero_le_one)
        ((hint_top.mono <| by
          rw [Set.uIcc_of_le (one_le_pow₀ one_le_two)]
          exact Set.Icc_subset_Icc zero_le_one le_rfl).intervalIntegrable)).symm
    have hmono_U : ∫ u in (0 : ℝ)..U, J u ≤ ∫ u in (0 : ℝ)..((2 : ℝ) ^ (m + 1)), J u :=
      intervalIntegral.integral_mono_interval le_rfl hU.le hm_hi
        (Eventually.of_forall hJ_nn) (hint_top.intervalIntegrable_of_Icc (by positivity))
    have hdy_sum : ∑ k ∈ Finset.range (m + 1), ∫ u in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), J u ≤
        2 * C_dy * M ^ 2 * (1 + U) ^ α := by
      have hk_bd : ∀ k ∈ Finset.range (m + 1),
          ∫ u in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), J u ≤
            C_dy * M ^ 2 * ((2 : ℝ) ^ m) ^ α * ((1 / 2 : ℝ)) ^ (m - k) := fun k hk ↦ by
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hVk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ one_le_two
        have hIoc_le : ∫ u in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), J u ≤
            ∫ u in Set.Icc ((2 : ℝ) ^ k) (2 * (2 : ℝ) ^ k), J u := by
          rw [pow_succ', intervalIntegral.integral_of_le (by linarith)]
          exact setIntegral_mono_set
            ((hint_top.mono (Set.Icc_subset_Icc (by positivity)
              ((by ring : 2 * (2 : ℝ) ^ k = (2 : ℝ) ^ (k + 1)).trans_le
                (pow_le_pow_right₀ one_le_two (Finset.mem_range.mp hk))))).integrableOn_Icc)
            (Eventually.of_forall hJ_nn) (Eventually.of_forall Set.Ioc_subset_Icc_self)
        have hblk := dyadic_block_fourier_arctan_le hδ0 hC₀ hC₂ hb₀ hb₂ hη hG_cont hM hG_bd hVk
        have hpow_ratio : (((2 : ℝ) ^ k) ^ α) ≤ ((2 : ℝ) ^ m) ^ α * (1 / 2 : ℝ) ^ (m - k) := by
          have h1 : (2 : ℝ) ^ k = (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ (m - k) := by
            rw [one_div, inv_pow, eq_mul_inv_iff_mul_eq₀ (by positivity), ← pow_add,
              Nat.add_sub_of_le hk_le]
          rw [h1, Real.mul_rpow (by positivity) (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Real.rpow_le_rpow_of_exponent_ge (by positivity)
            (pow_le_one₀ (by positivity) (by norm_num)) hα_ge1).trans_eq (Real.rpow_one _)
        exact (hIoc_le.trans hblk).trans
          ((mul_le_mul_of_nonneg_left hpow_ratio (by positivity)).trans_eq (by ring))
      have hgeom : ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (m - k) ≤ 2 := by
        have href := Finset.sum_range_reflect (fun j ↦ (1 / 2 : ℝ) ^ j) (m + 1)
        simp only [Nat.add_sub_cancel] at href; rw [href]
        exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
          (fun _ _ ↦ by positivity)).trans_eq
          (by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
      calc ∑ k ∈ Finset.range (m + 1), ∫ u in ((2 : ℝ) ^ k)..((2 : ℝ) ^ (k + 1)), J u
          ≤ ∑ k ∈ Finset.range (m + 1),
              C_dy * M ^ 2 * ((2 : ℝ) ^ m) ^ α * (1 / 2 : ℝ) ^ (m - k) :=
            Finset.sum_le_sum hk_bd
        _ = C_dy * M ^ 2 * ((2 : ℝ) ^ m) ^ α *
              ∑ k ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ (m - k) := (Finset.mul_sum _ _ _).symm
        _ ≤ C_dy * M ^ 2 * (1 + U) ^ α * 2 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (hm_lo.trans (by linarith)) (by positivity))
              (by positivity)) hgeom (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
        _ = 2 * C_dy * M ^ 2 * (1 + U) ^ α := by ring
    have h01' := h01 1 zero_le_one le_rfl
    linarith [hmono_U, hsplit_top]

end Papers.arxiv_2609_03961
