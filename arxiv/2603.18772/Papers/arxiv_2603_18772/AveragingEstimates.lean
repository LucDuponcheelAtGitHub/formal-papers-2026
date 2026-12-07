module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Komech, E. A. Kopylova, "On
   single-frequency asymptotics for the Maxwell-Bloch equations: mixed states",
   arXiv:2603.18772v5, https://arxiv.org/abs/2603.18772v5. Original paper copyright (c) 2026
   A. I. Komech, E. A. Kopylova, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.ODE.AveragingExt
public import Papers.arxiv_2603_18772.Interaction

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Averaging and KBM Vector Field Estimates for the Interaction System

Formalization of Section 4 (`\label{saver}`, `\eqref{perNa}`–`\eqref{aveq}`) and Section 8.1
(`\eqref{KBM}`–`\eqref{KBM2}`) of Komech and Kopylova, *On single-frequency asymptotics for the
Maxwell--Bloch equations: mixed states* (`arXiv:2603.18772`), together with the KBM averaging
bound comparing `IsInteractionODESol` to `IsAveragedODESol` on `[0, L / p]`.

## Main declarations

- `trigProdBound`, `abs_integral_cos_mul_cos_mul_le`, `abs_integral_sin_mul_sin_mul_le`,
  `abs_integral_sin_mul_cos_mul_le'`, `abs_integral_cos_mul_sin_mul_le`: oscillatory integral
  bounds for products of distinct-magnitude frequencies.
- `pumpingAvgBoundConst`, `norm_integral_two_eval_exp_sub_le`, `hasTimeAverage_pumping_exp`,
  `pumping_average_counterexample_of_neg_freq`: resonant pumping averages (`\eqref{Apav}`) and the
  counterexample at $\Omega_1 = -\Omega$.
- `avgMaxwellField`, `avgBlochField`, `avgField`, `avgMaxwellFieldNonRes`,
  `IsAveragedODESol`: averaged vector fields and ODEs (`\eqref{avrnr}`, `\eqref{avr}`,
  `\eqref{avrnr2}`, `\eqref{aveq}`).
- `norm_integral_interactionMaxwellField_sub_nonres_le`,
  `hasTimeAverage_interactionMaxwellField_nonres`,
  `hasTimeAverage_interactionMaxwellField_nonres_prod`, `nonres_avgMaxwell_decay`: non-resonance
  averaging and exponential Maxwell decay (`\eqref{avrnr2}`).
- `interactionBoundConst`, `interactionLipConst`, `interactionResidualConst`,
  `interactionOrderSqrtConst`, `continuousOn_interactionField`,
  `norm_interactionField_le_on_closedBall`, `lipschitzOnWith_interactionField`,
  `lipschitzOnWith_avgField`, `hasAveragingResidualBound_interactionField`,
  `hasTimeAverage_interactionField`, `norm_interaction_sub_avg_le_order_sqrt`: uniform KBM
  estimates on bounded sets (`\eqref{KBM}`, `\eqref{KBM2}`) and `O(\sqrt{p})` averaging error
  estimate on `[0, L / p]`.

## Source correspondence

- §4 (`\label{saver}`, `\eqref{perNa}`–`\eqref{aveq}`): `hasTimeAverage_pumping_exp`,
  `avgField`, `avgMaxwellFieldNonRes`, `hasTimeAverage_interactionMaxwellField_nonres`,
  `nonres_avgMaxwell_decay`, `IsAveragedODESol`.
- §8.1 (`\eqref{KBM}`–`\eqref{KBM2}`): `lipschitzOnWith_interactionField`,
  `lipschitzOnWith_avgField`, `hasAveragingResidualBound_interactionField`,
  `hasTimeAverage_interactionField`, `norm_interaction_sub_avg_le_order_sqrt`.

## Formalization Notes

- §4 (`\eqref{Apav}`): `pumping_average_counterexample_of_neg_freq` records that `\eqref{qpp}`
  ($\Omega_k \neq \Omega$) is insufficient when $\Omega_k = -\Omega$, requiring `IsNonResonant`
  ($|\Omega_k| \neq \Omega$).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ComplexOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2603_18772

private lemma continuous_fin_sum {n : ℕ} (f : Fin n → ℝ → ℝ) (hf : ∀ k, Continuous (f k)) :
    Continuous fun s ↦ ∑ k : Fin n, f k s := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert k s hk ih =>
    refine ((hf k).add ih).congr fun t ↦ ?_
    change f k t + ∑ x ∈ s, f x t = ∑ x ∈ insert k s, f x t
    rw [Finset.sum_insert hk]

private lemma complex_norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [Complex.sq_norm, Complex.normSq_apply, add_sq, sq_abs, sq_abs, sq, sq]
  nlinarith [abs_nonneg z.re, abs_nonneg z.im]

private lemma euclid3_norm_le_sum_abs (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ← sq_abs (v 0), ← sq_abs (v 1),
    ← sq_abs (v 2)]
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2)]

private lemma euclid3_norm_sub_le_sum_abs (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖u - v‖ ≤ |u 0 - v 0| + |u 1 - v 1| + |u 2 - v 2| :=
  euclid3_norm_le_sum_abs (u - v)

private lemma norm_integral_complex_le {F : ℝ → ℂ} {a b C₁ C₂ : ℝ} (hF : Continuous F)
    (hre : |∫ s in a..b, (F s).re| ≤ C₁) (him : |∫ s in a..b, (F s).im| ≤ C₂) :
    ‖∫ s in a..b, F s‖ ≤ C₁ + C₂ := by
  have hint : IntervalIntegrable F volume a b := hF.intervalIntegrable a b
  have h1 : (∫ s in a..b, F s).re = ∫ s in a..b, (F s).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  have h2 : (∫ s in a..b, F s).im = ∫ s in a..b, (F s).im :=
    (Complex.imCLM.intervalIntegral_comp_comm hint).symm
  exact (complex_norm_le_abs_re_add_abs_im _).trans (by rw [h1, h2]; exact add_le_add hre him)

private lemma norm_integral_euclid3_le {G : ℝ → EuclideanSpace ℝ (Fin 3)} {a b C₀ C₁ C₂ : ℝ}
    (hG : Continuous G) (h0 : |∫ s in a..b, G s 0| ≤ C₀)
    (h1 : |∫ s in a..b, G s 1| ≤ C₁) (h2 : |∫ s in a..b, G s 2| ≤ C₂) :
    ‖∫ s in a..b, G s‖ ≤ C₀ + C₁ + C₂ := by
  have hint : IntervalIntegrable G volume a b := hG.intervalIntegrable a b
  have hp (k : Fin 3) : (∫ s in a..b, G s) k = ∫ s in a..b, G s k :=
    ((EuclideanSpace.proj (𝕜 := ℝ) k).intervalIntegral_comp_comm hint).symm
  exact (euclid3_norm_le_sum_abs _).trans
    (by rw [hp 0, hp 1, hp 2]; exact add_le_add (add_le_add h0 h1) h2)

private lemma exp_pos_I_mul_ofReal (w t : ℝ) :
    Complex.exp (Complex.I * (w : ℂ) * (t : ℂ)) =
      (Real.cos (w * t) : ℂ) + Complex.I * (Real.sin (w * t) : ℂ) := by
  rw [show Complex.I * (w : ℂ) * (t : ℂ) = ((w * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I]
  push_cast; ring

private lemma abs_mul_trig_le {a x Ra : ℝ} (ha : |a| ≤ Ra) (hx : |x| ≤ 1) (hRa : 0 ≤ Ra) :
    |a * x| ≤ Ra := by
  rw [abs_mul]; exact (mul_le_mul ha hx (abs_nonneg _) hRa).trans_eq (mul_one _)

private lemma abs_mul_trig_add_le {a b x y Ra Rb : ℝ} (ha : |a| ≤ Ra) (hb : |b| ≤ Rb)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hRa : 0 ≤ Ra) (hRb : 0 ≤ Rb) :
    |a * x + b * y| ≤ Ra + Rb :=
  (abs_add_le _ _).trans (add_le_add (abs_mul_trig_le ha hx hRa) (abs_mul_trig_le hb hy hRb))

private lemma abs_mul_trig_sub_le {a b x y Ra Rb : ℝ} (ha : |a| ≤ Ra) (hb : |b| ≤ Rb)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hRa : 0 ≤ Ra) (hRb : 0 ≤ Rb) :
    |a * x - b * y| ≤ Ra + Rb :=
  (abs_sub _ _).trans (add_le_add (abs_mul_trig_le ha hx hRa) (abs_mul_trig_le hb hy hRb))

/-! ### 1. Oscillatory Trigonometric Product Bounds and Pumping Averages (Section 4) -/

section Averaging

/-- Residual bound constant `(1 / |w₁ - w₂| + 1 / |w₁ + w₂|)` for non-equal-magnitude
trigonometric product integrals. -/
noncomputable def trigProdBound (w₁ w₂ : ℝ) : ℝ := 1 / |w₁ - w₂| + 1 / |w₁ + w₂|
lemma trigProdBound_def (w₁ w₂ : ℝ) : trigProdBound w₁ w₂ = 1 / |w₁ - w₂| + 1 / |w₁ + w₂| := rfl
lemma trigProdBound_nonneg (w₁ w₂ : ℝ) : 0 ≤ trigProdBound w₁ w₂ := by
  rw [trigProdBound_def]; positivity
private lemma trigProdBound_comm (w₁ w₂ : ℝ) : trigProdBound w₁ w₂ = trigProdBound w₂ w₁ := by
  simp only [trigProdBound_def, abs_sub_comm, add_comm]

private lemma abs_integral_half_comb_le {f₁ f₂ : ℝ → ℝ} {w₁ w₂ a b : ℝ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hb₁ : |∫ s in a..b, f₁ s| ≤ 2 / |w₁ - w₂|) (hb₂ : |∫ s in a..b, f₂ s| ≤ 2 / |w₁ + w₂|) :
    |∫ s in a..b, (1 / 2 : ℝ) * (f₁ s + f₂ s)| ≤ trigProdBound w₁ w₂ := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hf₁.intervalIntegrable a b) (hf₂.intervalIntegrable a b),
    abs_mul, abs_of_pos (by positivity)]
  have hb := (abs_add_le _ _).trans (add_le_add hb₁ hb₂)
  calc (1 / 2 : ℝ) * |(∫ s in a..b, f₁ s) + ∫ s in a..b, f₂ s|
      ≤ (1 / 2 : ℝ) * (2 / |w₁ - w₂| + 2 / |w₁ + w₂|) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = trigProdBound w₁ w₂ := by rw [trigProdBound_def]; ring

lemma abs_integral_cos_mul_cos_mul_le {w₁ w₂ : ℝ} (h : |w₁| ≠ |w₂|) (a b : ℝ) :
    |∫ s in a..b, Real.cos (w₁ * s) * Real.cos (w₂ * s)| ≤ trigProdBound w₁ w₂ := by
  have h1 : w₁ - w₂ ≠ 0 := fun heq ↦ h (by rw [sub_eq_zero.mp heq])
  have h2 : w₁ + w₂ ≠ 0 := fun heq ↦ h (by rw [eq_neg_of_add_eq_zero_left heq, abs_neg])
  have heq : (fun s ↦ Real.cos (w₁ * s) * Real.cos (w₂ * s)) =
      fun s ↦ (1 / 2 : ℝ) * (Real.cos ((w₁ - w₂) * s) + Real.cos ((w₁ + w₂) * s)) :=
    funext fun s ↦ by rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  rw [heq]
  exact abs_integral_half_comb_le (by fun_prop) (by fun_prop)
    (ODE.abs_integral_cos_mul_le h1 a b) (ODE.abs_integral_cos_mul_le h2 a b)

lemma abs_integral_sin_mul_sin_mul_le {w₁ w₂ : ℝ} (h : |w₁| ≠ |w₂|) (a b : ℝ) :
    |∫ s in a..b, Real.sin (w₁ * s) * Real.sin (w₂ * s)| ≤ trigProdBound w₁ w₂ := by
  have h1 : w₁ - w₂ ≠ 0 := fun heq ↦ h (by rw [sub_eq_zero.mp heq])
  have h2 : w₁ + w₂ ≠ 0 := fun heq ↦ h (by rw [eq_neg_of_add_eq_zero_left heq, abs_neg])
  have heq : (fun s ↦ Real.sin (w₁ * s) * Real.sin (w₂ * s)) =
      fun s ↦ (1 / 2 : ℝ) * (Real.cos ((w₁ - w₂) * s) + (-Real.cos ((w₁ + w₂) * s))) :=
    funext fun s ↦ by rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
  rw [heq]
  refine abs_integral_half_comb_le (by fun_prop) (by fun_prop)
    (ODE.abs_integral_cos_mul_le h1 a b) ?_
  rw [intervalIntegral.integral_neg, abs_neg]
  exact ODE.abs_integral_cos_mul_le h2 a b

lemma abs_integral_sin_mul_cos_mul_le' {w₁ w₂ : ℝ} (h : |w₁| ≠ |w₂|) (a b : ℝ) :
    |∫ s in a..b, Real.sin (w₁ * s) * Real.cos (w₂ * s)| ≤ trigProdBound w₁ w₂ := by
  have h1 : w₁ - w₂ ≠ 0 := fun heq ↦ h (by rw [sub_eq_zero.mp heq])
  have h2 : w₁ + w₂ ≠ 0 := fun heq ↦ h (by rw [eq_neg_of_add_eq_zero_left heq, abs_neg])
  have heq : (fun s ↦ Real.sin (w₁ * s) * Real.cos (w₂ * s)) =
      fun s ↦ (1 / 2 : ℝ) * (Real.sin ((w₁ - w₂) * s) + Real.sin ((w₁ + w₂) * s)) :=
    funext fun s ↦ by rw [sub_mul, add_mul, Real.sin_sub, Real.sin_add]; ring
  rw [heq]
  exact abs_integral_half_comb_le (by fun_prop) (by fun_prop)
    (ODE.abs_integral_sin_mul_le h1 a b) (ODE.abs_integral_sin_mul_le h2 a b)

lemma abs_integral_cos_mul_sin_mul_le {w₁ w₂ : ℝ} (h : |w₁| ≠ |w₂|) (a b : ℝ) :
    |∫ s in a..b, Real.cos (w₁ * s) * Real.sin (w₂ * s)| ≤ trigProdBound w₁ w₂ := by
  rw [trigProdBound_comm]
  simpa only [mul_comm (Real.cos _)] using abs_integral_sin_mul_cos_mul_le' h.symm a b

private lemma abs_integral_quad_trig_comb_le {Omega c1 c2 c3 : ℝ} (hO : 0 < Omega) (a b : ℝ) :
    |∫ s in a..b, (c1 * (Real.cos (Omega * s) ^ 2 - 1 / 2) +
        c2 * (Real.sin (Omega * s) ^ 2 - 1 / 2) +
        c3 * (Real.sin (Omega * s) * Real.cos (Omega * s)))| ≤
      (|c1| + |c2|) / (2 * Omega) + |c3| / Omega := by
  let g1 : ℝ → ℝ := fun s ↦ c1 * (Real.cos (Omega * s) ^ 2 - 1 / 2)
  let g2 : ℝ → ℝ := fun s ↦ c2 * (Real.sin (Omega * s) ^ 2 - 1 / 2)
  let g3 : ℝ → ℝ := fun s ↦ c3 * (Real.sin (Omega * s) * Real.cos (Omega * s))
  have f1 : Continuous g1 := by dsimp only [g1]; fun_prop
  have f2 : Continuous g2 := by dsimp only [g2]; fun_prop
  have f3 : Continuous g3 := by dsimp only [g3]; fun_prop
  have f12 : Continuous fun s ↦ g1 s + g2 s := f1.add f2
  change |∫ s in a..b, ((g1 s + g2 s) + g3 s)| ≤ _
  rw [intervalIntegral.integral_add (f12.intervalIntegrable a b) (f3.intervalIntegrable a b),
    intervalIntegral.integral_add (f1.intervalIntegrable a b) (f2.intervalIntegrable a b)]
  simp only [g1, g2, g3, intervalIntegral.integral_const_mul]
  have b1 : |c1 * ∫ s in a..b, (Real.cos (Omega * s) ^ 2 - 1 / 2)| ≤ |c1| / (2 * Omega) := by
    rw [abs_mul]
    calc |c1| * |∫ s in a..b, (Real.cos (Omega * s) ^ 2 - 1 / 2)|
        ≤ |c1| * (1 / (2 * |Omega|)) :=
          mul_le_mul_of_nonneg_left (ODE.abs_integral_cos_mul_sq_sub_le hO.ne' a b) (abs_nonneg _)
      _ = |c1| / (2 * Omega) := by rw [abs_of_pos hO, mul_one_div]
  have b2 : |c2 * ∫ s in a..b, (Real.sin (Omega * s) ^ 2 - 1 / 2)| ≤ |c2| / (2 * Omega) := by
    rw [abs_mul]
    calc |c2| * |∫ s in a..b, (Real.sin (Omega * s) ^ 2 - 1 / 2)|
        ≤ |c2| * (1 / (2 * |Omega|)) :=
          mul_le_mul_of_nonneg_left (ODE.abs_integral_sin_mul_sq_sub_le hO.ne' a b) (abs_nonneg _)
      _ = |c2| / (2 * Omega) := by rw [abs_of_pos hO, mul_one_div]
  have b3 : |c3 * ∫ s in a..b, Real.sin (Omega * s) * Real.cos (Omega * s)| ≤ |c3| / Omega := by
    rw [abs_mul]
    calc |c3| * |∫ s in a..b, Real.sin (Omega * s) * Real.cos (Omega * s)|
        ≤ |c3| * (1 / |Omega|) :=
          mul_le_mul_of_nonneg_left (ODE.abs_integral_sin_mul_cos_mul_le hO.ne' a b) (abs_nonneg _)
      _ = |c3| / Omega := by rw [abs_of_pos hO, mul_one_div]
  have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3)
  linarith [htri, show |c1| / (2 * Omega) + |c2| / (2 * Omega) = (|c1| + |c2|) / (2 * Omega) by
    ring]

private lemma abs_integral_nonres_sum_mul_le (Ae : QuasiperiodicPumping) {Omega : ℝ}
    (hAe : Ae.IsNonResonant Omega) {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ)
    (hc : ∀ w : ℝ, |w| ≠ Omega → |∫ s in a..b, Real.cos (w * s) * f s| ≤ trigProdBound w Omega)
    (hs : ∀ w : ℝ, |w| ≠ Omega → |∫ s in a..b, Real.sin (w * s) * f s| ≤ trigProdBound w Omega) :
    |∫ s in a..b, ∑ k : Fin Ae.N,
        ((Ae.Ak k).re * (Real.cos (Ae.Omegak k * s) * f s) +
          (Ae.Ak k).im * (Real.sin (Ae.Omegak k * s) * f s))| ≤
      ∑ k : Fin Ae.N, (|(Ae.Ak k).re| + |(Ae.Ak k).im|) * trigProdBound (Ae.Omegak k) Omega := by
  have hk (k : Fin Ae.N) : Continuous fun s ↦
      (Ae.Ak k).re * (Real.cos (Ae.Omegak k * s) * f s) +
        (Ae.Ak k).im * (Real.sin (Ae.Omegak k * s) * f s) := by fun_prop
  rw [intervalIntegral.integral_finsetSum fun k _ ↦ (hk k).intervalIntegrable a b]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have hca : Continuous fun s ↦ (Ae.Ak k).re * (Real.cos (Ae.Omegak k * s) * f s) := by fun_prop
  have hsa : Continuous fun s ↦ (Ae.Ak k).im * (Real.sin (Ae.Omegak k * s) * f s) := by fun_prop
  rw [intervalIntegral.integral_add (hca.intervalIntegrable a b) (hsa.intervalIntegrable a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 := mul_le_mul_of_nonneg_left (hc (Ae.Omegak k) (hAe k)) (abs_nonneg (Ae.Ak k).re)
  have h2 := mul_le_mul_of_nonneg_left (hs (Ae.Omegak k) (hAe k)) (abs_nonneg (Ae.Ak k).im)
  linarith

private lemma abs_integral_nonres_proj_le (Ae : QuasiperiodicPumping) {Omega : ℝ}
    (hO : 0 < Omega) (hAe : Ae.IsNonResonant Omega) (c1 c2 c3 coeff : ℝ) {f : ℝ → ℝ}
    (hf : Continuous f) (a b : ℝ)
    (hc : ∀ w : ℝ, |w| ≠ Omega → |∫ s in a..b, Real.cos (w * s) * f s| ≤ trigProdBound w Omega)
    (hs : ∀ w : ℝ, |w| ≠ Omega → |∫ s in a..b, Real.sin (w * s) * f s| ≤ trigProdBound w Omega) :
    |∫ s in a..b, ((c1 * (Real.cos (Omega * s) ^ 2 - 1 / 2) +
        c2 * (Real.sin (Omega * s) ^ 2 - 1 / 2) +
        c3 * (Real.sin (Omega * s) * Real.cos (Omega * s))) +
        coeff * ∑ k : Fin Ae.N, ((Ae.Ak k).re * (Real.cos (Ae.Omegak k * s) * f s) +
          (Ae.Ak k).im * (Real.sin (Ae.Omegak k * s) * f s)))| ≤
      (|c1| + |c2|) / (2 * Omega) + |c3| / Omega +
        |coeff| * ∑ k : Fin Ae.N,
          (|(Ae.Ak k).re| + |(Ae.Ak k).im|) * trigProdBound (Ae.Omegak k) Omega := by
  let Ssum : ℝ → ℝ := fun s ↦ ∑ k : Fin Ae.N,
    ((Ae.Ak k).re * (Real.cos (Ae.Omegak k * s) * f s) +
      (Ae.Ak k).im * (Real.sin (Ae.Omegak k * s) * f s))
  have hc1 : Continuous fun s ↦ c1 * (Real.cos (Omega * s) ^ 2 - 1 / 2) +
      c2 * (Real.sin (Omega * s) ^ 2 - 1 / 2) +
      c3 * (Real.sin (Omega * s) * Real.cos (Omega * s)) := by fun_prop
  have hc2 : Continuous Ssum := continuous_fin_sum _ fun _ ↦ by fun_prop
  change |∫ s in a..b, ((c1 * (Real.cos (Omega * s) ^ 2 - 1 / 2) +
      c2 * (Real.sin (Omega * s) ^ 2 - 1 / 2) +
      c3 * (Real.sin (Omega * s) * Real.cos (Omega * s))) + coeff * Ssum s)| ≤ _
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable a b)
      ((hc2.const_mul coeff).intervalIntegrable a b),
    intervalIntegral.integral_const_mul]
  refine (abs_add_le _ _).trans (add_le_add (abs_integral_quad_trig_comb_le hO a b) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_integral_nonres_sum_mul_le Ae hAe hf a b hc hs)
    (abs_nonneg coeff)

/-- Residual bound constant for pumping projection integrals
`∫₀ᵗ (2 A^e(s) e^{iΩs} - A^e₀)`. -/
noncomputable def pumpingAvgBoundConst (Ae : QuasiperiodicPumping) (Omega : ℝ) : ℝ :=
  (3 * |Ae.A0.re| + 3 * |Ae.A0.im|) / Omega +
    ∑ k : Fin Ae.N, 4 * (|(Ae.Ak k).re| + |(Ae.Ak k).im|) * trigProdBound (Ae.Omegak k) Omega

lemma pumpingAvgBoundConst_def (Ae : QuasiperiodicPumping) (Omega : ℝ) :
    pumpingAvgBoundConst Ae Omega =
      (3 * |Ae.A0.re| + 3 * |Ae.A0.im|) / Omega +
        ∑ k : Fin Ae.N,
          4 * (|(Ae.Ak k).re| + |(Ae.Ak k).im|) * trigProdBound (Ae.Omegak k) Omega := rfl

lemma pumpingAvgBoundConst_nonneg {Ae : QuasiperiodicPumping} {Omega : ℝ} (hO : 0 < Omega) :
    0 ≤ pumpingAvgBoundConst Ae Omega := by
  rw [pumpingAvgBoundConst_def]
  exact add_nonneg (by positivity)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (by positivity) (trigProdBound_nonneg _ _))

private lemma abs_integral_pumping_cos_sub_le (Ae : QuasiperiodicPumping) {Omega : ℝ}
    (hO : 0 < Omega) (hAe : Ae.IsNonResonant Omega) (a b : ℝ) :
    |∫ s in a..b, (2 * Ae.eval Omega s * Real.cos (Omega * s) - Ae.A0.re)| ≤
      (2 * |Ae.A0.im| + |Ae.A0.re|) / Omega +
        ∑ k : Fin Ae.N, 2 * (|(Ae.Ak k).re| + |(Ae.Ak k).im|) *
          trigProdBound (Ae.Omegak k) Omega := by
  have heq : (fun s ↦ 2 * Ae.eval Omega s * Real.cos (Omega * s) - Ae.A0.re) =
      fun s ↦ ((2 * Ae.A0.re) * (Real.cos (Omega * s) ^ 2 - 1 / 2) +
          (0 : ℝ) * (Real.sin (Omega * s) ^ 2 - 1 / 2) +
          (2 * Ae.A0.im) * (Real.sin (Omega * s) * Real.cos (Omega * s))) +
          2 * ∑ k : Fin Ae.N,
            ((Ae.Ak k).re * (Real.cos (Ae.Omegak k * s) * Real.cos (Omega * s)) +
              (Ae.Ak k).im * (Real.sin (Ae.Omegak k * s) * Real.cos (Omega * s))) := by
    funext s
    have hsum : 2 * (∑ k : Fin Ae.N, ((Ae.Ak k).re * Real.cos (Ae.Omegak k * s) +
        (Ae.Ak k).im * Real.sin (Ae.Omegak k * s))) * Real.cos (Omega * s) =
        2 * ∑ k : Fin Ae.N,
          ((Ae.Ak k).re * (Real.cos (Ae.Omegak k * s) * Real.cos (Omega * s)) +
            (Ae.Ak k).im * (Real.sin (Ae.Omegak k * s) * Real.cos (Omega * s))) := by
      rw [mul_assoc, Finset.sum_mul]; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Ae.eval_eq_cos_sin]; linarith [hsum]
  rw [heq]
  have hb := abs_integral_nonres_proj_le Ae hO hAe (2 * Ae.A0.re) 0 (2 * Ae.A0.im) 2
    (f := fun s ↦ Real.cos (Omega * s)) (by fun_prop) a b
    (fun w _ ↦ abs_integral_cos_mul_cos_mul_le (by rwa [abs_of_pos hO]) a b)
    (fun w _ ↦ abs_integral_sin_mul_cos_mul_le' (by rwa [abs_of_pos hO]) a b)
  refine hb.trans_eq ?_
  simp only [abs_zero, add_zero, abs_mul, abs_two, Finset.mul_sum]
  congr 1
  · field_simp; ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma abs_integral_pumping_sin_sub_le (Ae : QuasiperiodicPumping) {Omega : ℝ}
    (hO : 0 < Omega) (hAe : Ae.IsNonResonant Omega) (a b : ℝ) :
    |∫ s in a..b, (2 * Ae.eval Omega s * Real.sin (Omega * s) - Ae.A0.im)| ≤
      (2 * |Ae.A0.re| + |Ae.A0.im|) / Omega +
        ∑ k : Fin Ae.N, 2 * (|(Ae.Ak k).re| + |(Ae.Ak k).im|) *
          trigProdBound (Ae.Omegak k) Omega := by
  have heq : (fun s ↦ 2 * Ae.eval Omega s * Real.sin (Omega * s) - Ae.A0.im) =
      fun s ↦ ((0 : ℝ) * (Real.cos (Omega * s) ^ 2 - 1 / 2) +
          (2 * Ae.A0.im) * (Real.sin (Omega * s) ^ 2 - 1 / 2) +
          (2 * Ae.A0.re) * (Real.sin (Omega * s) * Real.cos (Omega * s))) +
          2 * ∑ k : Fin Ae.N,
            ((Ae.Ak k).re * (Real.cos (Ae.Omegak k * s) * Real.sin (Omega * s)) +
              (Ae.Ak k).im * (Real.sin (Ae.Omegak k * s) * Real.sin (Omega * s))) := by
    funext s
    have hsum : 2 * (∑ k : Fin Ae.N, ((Ae.Ak k).re * Real.cos (Ae.Omegak k * s) +
        (Ae.Ak k).im * Real.sin (Ae.Omegak k * s))) * Real.sin (Omega * s) =
        2 * ∑ k : Fin Ae.N,
          ((Ae.Ak k).re * (Real.cos (Ae.Omegak k * s) * Real.sin (Omega * s)) +
            (Ae.Ak k).im * (Real.sin (Ae.Omegak k * s) * Real.sin (Omega * s))) := by
      rw [mul_assoc, Finset.sum_mul]; simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Ae.eval_eq_cos_sin]; linarith [hsum]
  rw [heq]
  have hb := abs_integral_nonres_proj_le Ae hO hAe 0 (2 * Ae.A0.im) (2 * Ae.A0.re) 2
    (f := fun s ↦ Real.sin (Omega * s)) (by fun_prop) a b
    (fun w _ ↦ abs_integral_cos_mul_sin_mul_le (by rwa [abs_of_pos hO]) a b)
    (fun w _ ↦ abs_integral_sin_mul_sin_mul_le (by rwa [abs_of_pos hO]) a b)
  refine hb.trans_eq ?_
  simp only [abs_zero, zero_add, abs_mul, abs_two, Finset.mul_sum]
  congr 1
  · field_simp; ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Uniform finite-horizon bound for the pumping average `\eqref{Apav}` under `IsNonResonant`. -/
theorem norm_integral_two_eval_exp_sub_le (Ae : QuasiperiodicPumping) {Omega : ℝ}
    (hO : 0 < Omega) (hAe : Ae.IsNonResonant Omega) (a b : ℝ) :
    ‖∫ s in a..b, (((2 * Ae.eval Omega s : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Omega : ℂ) * (s : ℂ)) - Ae.A0)‖ ≤
      pumpingAvgBoundConst Ae Omega := by
  have hcont : Continuous fun s : ℝ ↦
      ((2 * Ae.eval Omega s : ℝ) : ℂ) * Complex.exp (Complex.I * (Omega : ℂ) * (s : ℂ)) - Ae.A0 :=
    ((Complex.continuous_ofReal.comp (continuous_const.mul (Ae.continuous_eval Omega))).mul
      (by fun_prop)).sub continuous_const
  have hre : (fun s : ℝ ↦ (((2 * Ae.eval Omega s : ℝ) : ℂ) *
      Complex.exp (Complex.I * (Omega : ℂ) * (s : ℂ)) - Ae.A0).re) =
      fun s ↦ 2 * Ae.eval Omega s * Real.cos (Omega * s) - Ae.A0.re := funext fun s ↦ by
    rw [exp_pos_I_mul_ofReal]
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have him : (fun s : ℝ ↦ (((2 * Ae.eval Omega s : ℝ) : ℂ) *
      Complex.exp (Complex.I * (Omega : ℂ) * (s : ℂ)) - Ae.A0).im) =
      fun s ↦ 2 * Ae.eval Omega s * Real.sin (Omega * s) - Ae.A0.im := funext fun s ↦ by
    rw [exp_pos_I_mul_ofReal]
    simp only [Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hb1 := hre ▸ abs_integral_pumping_cos_sub_le Ae hO hAe a b
  have hb2 := him ▸ abs_integral_pumping_sin_sub_le Ae hO hAe a b
  refine (norm_integral_complex_le hcont hb1 hb2).trans_eq ?_
  rw [pumpingAvgBoundConst_def]
  have hsum_eq : (∑ k : Fin Ae.N, 2 * (|(Ae.Ak k).re| + |(Ae.Ak k).im|) *
        trigProdBound (Ae.Omegak k) Omega) +
      (∑ k : Fin Ae.N, 2 * (|(Ae.Ak k).re| + |(Ae.Ak k).im|) *
        trigProdBound (Ae.Omegak k) Omega) =
      ∑ k : Fin Ae.N, 4 * (|(Ae.Ak k).re| + |(Ae.Ak k).im|) *
        trigProdBound (Ae.Omegak k) Omega := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [hsum_eq, show (2 * |Ae.A0.im| + |Ae.A0.re|) / Omega +
      (2 * |Ae.A0.re| + |Ae.A0.im|) / Omega = (3 * |Ae.A0.re| + 3 * |Ae.A0.im|) / Omega by ring]

/-- Exact complex pumping time average `\eqref{Apav}`:
$2\langle A^e(t) e^{i\Omega t} \rangle = \mathbf{A}^e$ under `Ae.IsNonResonant Omega`. -/
theorem hasTimeAverage_pumping_exp (Ae : QuasiperiodicPumping) {Omega : ℝ}
    (hO : 0 < Omega) (hAe : Ae.IsNonResonant Omega) (D : Set ℂ) :
    ODE.HasTimeAverage
      (fun t _ ↦ ((2 * Ae.eval Omega t : ℝ) : ℂ) * Complex.exp (Complex.I * (Omega : ℂ) * (t : ℂ)))
      (fun _ ↦ Ae.A0) D :=
  ODE.HasTimeAverage.of_residualBound_const (R := pumpingAvgBoundConst Ae Omega) fun _ _ _ _ t _ ↦
    norm_integral_two_eval_exp_sub_le Ae hO hAe 0 t

/-- Counterexample showing `\eqref{qpp}` (`IsPaperQppCondition`) fails `\eqref{Apav}` when
$\Omega_1 = -\Omega$: `Ae.A0 = 0`, yet $2 \langle A^e(t) e^{i\Omega t} \rangle = 1$. -/
theorem pumping_average_counterexample_of_neg_freq {Omega : ℝ} (hO : 0 < Omega) :
    let Ae : QuasiperiodicPumping :=
      { N := 1, A0 := 0, Ak := fun _ ↦ 1, Omegak := fun _ ↦ -Omega }
    Ae.IsPaperQppCondition Omega ∧ ¬ Ae.IsNonResonant Omega ∧
      ODE.HasTimeAverage
        (fun t _ ↦ ((2 * Ae.eval Omega t : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Omega : ℂ) * (t : ℂ)))
        (fun _ ↦ (1 : ℂ)) Set.univ ∧
      (1 : ℂ) ≠ Ae.A0 := by
  intro Ae
  refine ⟨fun _ ↦ by linarith, fun h ↦ h 0 (by simp [Ae, abs_of_pos hO]), ?_, by simp [Ae]⟩
  let Ae' : QuasiperiodicPumping := { N := 0, A0 := (1 : ℂ), Ak := Fin.elim0, Omegak := Fin.elim0 }
  have hAe' : Ae'.IsNonResonant Omega := fun k ↦ Fin.elim0 k
  have heval : ∀ t : ℝ, Ae.eval Omega t = Ae'.eval Omega t := fun t ↦ by
    simp [Ae, Ae', QuasiperiodicPumping.eval_eq_cos_sin]
  simpa only [heval] using hasTimeAverage_pumping_exp Ae' hO hAe' Set.univ

/-! ### 2. Averaged Vector Fields and Non-Resonant Decay (Section 4) -/

/-- Averaged Maxwell vector field $\overline{f}_r(\mathbf{M}, \mathbf{S})$ in resonance
(`\eqref{avrnr}`). -/
noncomputable def avgMaxwellField (P : MBEParams) (M : ℂ) (S : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  -(P.gamma1 / 2 : ℂ) * M + (P.kappa1 / 2 : ℂ) * ((S 0 : ℂ) + Complex.I * (S 1 : ℂ))

lemma avgMaxwellField_def (P : MBEParams) (M : ℂ) (S : EuclideanSpace ℝ (Fin 3)) :
    avgMaxwellField P M S =
      -(P.gamma1 / 2 : ℂ) * M + (P.kappa1 / 2 : ℂ) * ((S 0 : ℂ) + Complex.I * (S 1 : ℂ)) := rfl

@[simp, grind =] lemma avgMaxwellField_re (P : MBEParams) (M : ℂ)
    (S : EuclideanSpace ℝ (Fin 3)) :
    (avgMaxwellField P M S).re = -(P.gamma1 / 2) * M.re + (P.kappa1 / 2) * S 0 := by
  rw [avgMaxwellField_def]; simp

@[simp, grind =] lemma avgMaxwellField_im (P : MBEParams) (M : ℂ)
    (S : EuclideanSpace ℝ (Fin 3)) :
    (avgMaxwellField P M S).im = -(P.gamma1 / 2) * M.im + (P.kappa1 / 2) * S 1 := by
  rw [avgMaxwellField_def]; simp

/-- Averaged Bloch vector field $\overline{g}_r(\mathbf{M}, \mathbf{S})$ (`\eqref{avr}`). -/
noncomputable def avgBlochField (P : MBEParams) (A0 M : ℂ)
    (S : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    -(P.bParam / 2) * (S 2 * (M.re + A0.re)),
    -(P.bParam / 2) * (S 2 * (M.im + A0.im)),
    (P.bParam / 2) * (S 0 * (M.re + A0.re) + S 1 * (M.im + A0.im))]

lemma avgBlochField_def (P : MBEParams) (A0 M : ℂ) (S : EuclideanSpace ℝ (Fin 3)) :
    avgBlochField P A0 M S = WithLp.toLp 2 ![
      -(P.bParam / 2) * (S 2 * (M.re + A0.re)),
      -(P.bParam / 2) * (S 2 * (M.im + A0.im)),
      (P.bParam / 2) * (S 0 * (M.re + A0.re) + S 1 * (M.im + A0.im))] := rfl

@[simp, grind =] lemma avgBlochField_apply_zero (P : MBEParams) (A0 M : ℂ)
    (S : EuclideanSpace ℝ (Fin 3)) :
    avgBlochField P A0 M S 0 = -(P.bParam / 2) * (S 2 * (M.re + A0.re)) := rfl

@[simp, grind =] lemma avgBlochField_apply_one (P : MBEParams) (A0 M : ℂ)
    (S : EuclideanSpace ℝ (Fin 3)) :
    avgBlochField P A0 M S 1 = -(P.bParam / 2) * (S 2 * (M.im + A0.im)) := rfl

@[simp, grind =] lemma avgBlochField_apply_two (P : MBEParams) (A0 M : ℂ)
    (S : EuclideanSpace ℝ (Fin 3)) :
    avgBlochField P A0 M S 2 =
      (P.bParam / 2) * (S 0 * (M.re + A0.re) + S 1 * (M.im + A0.im)) := rfl

/-- Full averaged vector field $\overline{v}_r = (\overline{f}_r, \overline{g}_r)$
(`\eqref{aveq}`). -/
noncomputable def avgField (P : MBEParams) (A0 : ℂ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) : ℂ × EuclideanSpace ℝ (Fin 3) :=
  (avgMaxwellField P X.1 X.2, avgBlochField P A0 X.1 X.2)

lemma avgField_def (P : MBEParams) (A0 : ℂ) (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    avgField P A0 X = (avgMaxwellField P X.1 X.2, avgBlochField P A0 X.1 X.2) := rfl

@[simp, grind =] lemma avgField_fst (P : MBEParams) (A0 : ℂ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    (avgField P A0 X).1 = avgMaxwellField P X.1 X.2 := rfl

@[simp, grind =] lemma avgField_snd (P : MBEParams) (A0 : ℂ)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    (avgField P A0 X).2 = avgBlochField P A0 X.1 X.2 := rfl

lemma avgField_congr_params {P₁ P₂ : MBEParams} (hg1 : P₁.gamma1 = P₂.gamma1)
    (hk1 : P₁.kappa1 = P₂.kappa1) (hb : P₁.bParam = P₂.bParam)
    (A0 : ℂ) (X : ℂ × EuclideanSpace ℝ (Fin 3)) :
    avgField P₁ A0 X = avgField P₂ A0 X := by
  ext <;> simp [avgField_def, avgMaxwellField_def, avgBlochField_def, hg1, hk1, hb]

@[simp] lemma inner_avgBlochField (P : MBEParams) (A0 M : ℂ) (S : EuclideanSpace ℝ (Fin 3)) :
    ⟪S, avgBlochField P A0 M S⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- Non-resonance averaged Maxwell field
$\overline{f}_r(\mathbf{M}) = -\frac{\gamma_1}{2}\mathbf{M}$ (`\eqref{avrnr2}`). -/
noncomputable def avgMaxwellFieldNonRes (P : MBEParams) (M : ℂ) : ℂ :=
  -(P.gamma1 / 2 : ℂ) * M

lemma avgMaxwellFieldNonRes_def (P : MBEParams) (M : ℂ) :
    avgMaxwellFieldNonRes P M = -(P.gamma1 / 2 : ℂ) * M := rfl

@[simp, grind =] lemma avgMaxwellFieldNonRes_re (P : MBEParams) (M : ℂ) :
    (avgMaxwellFieldNonRes P M).re = -(P.gamma1 / 2) * M.re := by
  rw [avgMaxwellFieldNonRes_def]; simp

@[simp, grind =] lemma avgMaxwellFieldNonRes_im (P : MBEParams) (M : ℂ) :
    (avgMaxwellFieldNonRes P M).im = -(P.gamma1 / 2) * M.im := by
  rw [avgMaxwellFieldNonRes_def]; simp

lemma eq_zero_of_avgMaxwellFieldNonRes_eq_zero {P : MBEParams} (hp : 0 < P.p) {M : ℂ}
    (h : avgMaxwellFieldNonRes P M = 0) : M = 0 := by
  have hg1 : ((P.gamma1 / 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero (P.gamma1_pos hp).ne' two_ne_zero)
  rw [Complex.ofReal_div, Complex.ofReal_ofNat] at hg1
  rw [avgMaxwellFieldNonRes_def] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hg1)

/-- Non-resonance exponential decay `\eqref{avrnr2}`:
$\mathbf{M}(t) = \mathbf{M}(0) e^{-\gamma t / 2}$. -/
theorem nonres_avgMaxwell_decay {P : MBEParams} (hp : P.p ≠ 0) {M : ℝ → ℂ}
    (hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt M (P.p • avgMaxwellFieldNonRes P (M t)) (Ici 0) t)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    M t = Complex.exp ((-(P.gamma / 2 * t) : ℝ) : ℂ) * M 0 := by
  let g : ℝ → ℂ := fun u ↦ Complex.exp (((P.gamma / 2 * u : ℝ) : ℂ)) * M u
  have hg0 : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) u := fun u hu ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ ((P.gamma / 2 * s : ℝ) : ℂ)) ((P.gamma / 2 : ℝ) : ℂ) u := by
      simpa using ((hasDerivAt_id u).const_mul (P.gamma / 2)).ofReal_comp
    refine (hlin.cexp.hasDerivWithinAt.mul (hderiv u hu)).congr_deriv ?_
    simp only [avgMaxwellFieldNonRes_def, Complex.real_smul, MBEParams.gamma1_def]
    push_cast; field_simp [hp]; ring
  have hgu : g t = g 0 := by
    have hle := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hg0
      (fun _ _ ↦ by simp) (le_rfl : (0 : ℝ) ∈ Ici 0) ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle; exact hle
  simp only [g, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul] at hgu
  calc M t = Complex.exp ((-(P.gamma / 2 * t) : ℝ) : ℂ) *
        (Complex.exp ((P.gamma / 2 * t : ℝ) : ℂ) * M t) := by
        rw [← mul_assoc, ← Complex.exp_add]
        have hz : ((-(P.gamma / 2 * t) : ℝ) : ℂ) + ((P.gamma / 2 * t : ℝ) : ℂ) = 0 := by
          push_cast; ring
        rw [hz, Complex.exp_zero, one_mul]
    _ = Complex.exp ((-(P.gamma / 2 * t) : ℝ) : ℂ) * M 0 := by rw [hgu]

private lemma abs_integral_nonres_maxwell_comb_le {Omega omega c1 c2 c3 d1 d2 G K : ℝ}
    (hO : 0 < Omega) (hG : 0 ≤ G) (hK : 0 ≤ K) (t : ℝ)
    {fcos fsin : ℝ → ℝ} (hc0 : c1 = 0 ∨ c2 = 0)
    (hc1 : |c1| ≤ G) (hc2 : |c2| ≤ G) (hc3 : |c3| ≤ G)
    (hd1 : |d1| ≤ K) (hd2 : |d2| ≤ K)
    (hfcos_c : Continuous fcos) (hfsin_c : Continuous fsin)
    (hbcos : |∫ s in (0 : ℝ)..t, fcos s| ≤ trigProdBound omega Omega)
    (hbsin : |∫ s in (0 : ℝ)..t, fsin s| ≤ trigProdBound omega Omega)
    (f : ℝ → ℝ)
    (hf_eq : ∀ s, f s = c1 * (Real.cos (Omega * s) ^ 2 - 1 / 2) +
        c2 * (Real.sin (Omega * s) ^ 2 - 1 / 2) +
        c3 * (Real.sin (Omega * s) * Real.cos (Omega * s)) +
        (d1 * fcos s + d2 * fsin s)) :
    |∫ s in (0 : ℝ)..t, f s| ≤
      (G + K) * (3 / (2 * Omega) + 2 * trigProdBound omega Omega) := by
  let q : ℝ → ℝ := fun s ↦ c1 * (Real.cos (Omega * s) ^ 2 - 1 / 2) +
    c2 * (Real.sin (Omega * s) ^ 2 - 1 / 2) +
    c3 * (Real.sin (Omega * s) * Real.cos (Omega * s))
  have hq_c : Continuous q := by fun_prop
  have hd_c : Continuous fun s ↦ d1 * fcos s + d2 * fsin s :=
    (hfcos_c.const_mul d1).add (hfsin_c.const_mul d2)
  rw [show f = fun s ↦ q s + (d1 * fcos s + d2 * fsin s) from funext hf_eq,
    intervalIntegral.integral_add (hq_c.intervalIntegrable 0 t) (hd_c.intervalIntegrable 0 t),
    intervalIntegral.integral_add ((hfcos_c.const_mul d1).intervalIntegrable 0 t)
      ((hfsin_c.const_mul d2).intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hqb : |∫ s in (0 : ℝ)..t, q s| ≤ G * (3 / (2 * Omega)) := by
    have h0 := abs_integral_quad_trig_comb_le (c1 := c1) (c2 := c2) (c3 := c3) hO 0 t
    have h12 : |c1| + |c2| ≤ G := by rcases hc0 with rfl | rfl <;> simp [hc1, hc2]
    have hq_div : (|c1| + |c2|) / (2 * Omega) + |c3| / Omega ≤ G / (2 * Omega) + G / Omega := by
      gcongr
    exact h0.trans (hq_div.trans_eq (by ring))
  have hb_cos : |d1 * ∫ s in (0 : ℝ)..t, fcos s| ≤ K * trigProdBound omega Omega := by
    rw [abs_mul]; exact mul_le_mul hd1 hbcos (abs_nonneg _) hK
  have hb_sin : |d2 * ∫ s in (0 : ℝ)..t, fsin s| ≤ K * trigProdBound omega Omega := by
    rw [abs_mul]; exact mul_le_mul hd2 hbsin (abs_nonneg _) hK
  have htri := (abs_add_le _ _).trans
    (add_le_add hqb ((abs_add_le _ _).trans (add_le_add hb_cos hb_sin)))
  have htri_nn : 0 ≤ trigProdBound omega Omega := trigProdBound_nonneg omega Omega
  have hO_nn : 0 ≤ 3 / (2 * Omega) := by positivity
  nlinarith

/-- Uniform non-resonance residual bound for `interactionMaxwellField` against
`avgMaxwellFieldNonRes` on bounded subsets of $\mathbb{C} \times \mathbb{R}^3$
(`\eqref{avrnr2}`). -/
theorem norm_integral_interactionMaxwellField_sub_nonres_le (P : MBEParams)
    (hneq : P.Omega ≠ P.omega) (R : ℝ) {X : ℂ × EuclideanSpace ℝ (Fin 3)}
    (hX : X ∈ Metric.closedBall 0 R) (t : ℝ) :
    ‖∫ s in (0 : ℝ)..t,
        (interactionMaxwellField P X.1 X.2 s - avgMaxwellFieldNonRes P X.1)‖ ≤
      (|P.gamma1| * (|R| + 1) + |P.kappa1| * (|R| + 1)) *
        (3 / P.Omega + 4 * trigProdBound P.omega P.Omega) := by
  have hO : P.Omega ≠ 0 := P.Omega_pos.ne'
  have hOm : |P.omega| ≠ |P.Omega| := by
    rw [abs_of_pos P.omega_pos, abs_of_pos P.Omega_pos]; exact hneq.symm
  have hRbd : max R 0 ≤ |R| + 1 := max_le ((le_abs_self R).trans (by linarith)) (by positivity)
  have hX1 : ‖X.1‖ ≤ |R| + 1 :=
    ((norm_fst_le X).trans (mem_closedBall_zero_iff.mp hX)).trans ((le_max_left R 0).trans hRbd)
  have hX2 : ‖X.2‖ ≤ |R| + 1 :=
    ((norm_snd_le X).trans (mem_closedBall_zero_iff.mp hX)).trans ((le_max_left R 0).trans hRbd)
  have hre1 : |X.1.re| ≤ |R| + 1 := (Complex.abs_re_le_norm _).trans hX1
  have him1 : |X.1.im| ≤ |R| + 1 := (Complex.abs_im_le_norm _).trans hX1
  have hS0 : |X.2 0| ≤ |R| + 1 := (PiLp.norm_apply_le X.2 0).trans hX2
  have hS1 : |X.2 1| ≤ |R| + 1 := (PiLp.norm_apply_le X.2 1).trans hX2
  let G : ℝ := |P.gamma1| * (|R| + 1)
  let K : ℝ := |P.kappa1| * (|R| + 1)
  have hG : 0 ≤ G := by positivity
  have hK : 0 ≤ K := by positivity
  let F : ℝ → ℂ := fun s ↦ interactionMaxwellField P X.1 X.2 s - avgMaxwellFieldNonRes P X.1
  have hFc : Continuous F := by dsimp only [F]; simp_rw [interactionMaxwellField_def]; fun_prop
  have hre_b : |∫ s in (0 : ℝ)..t, (F s).re| ≤
      (G + K) * (3 / (2 * P.Omega) + 2 * trigProdBound P.omega P.Omega) :=
    abs_integral_nonres_maxwell_comb_le P.Omega_pos hG hK t (Or.inl rfl) (by simp [hG])
      (by rw [abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_left hre1 (abs_nonneg _))
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left him1 (abs_nonneg _))
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hS0 (abs_nonneg _))
      (by rw [abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_left hS1 (abs_nonneg _))
      (by fun_prop) (by fun_prop)
      (abs_integral_sin_mul_sin_mul_le hOm 0 t) (abs_integral_cos_mul_sin_mul_le hOm 0 t)
      (fun s ↦ (F s).re) fun s ↦ by
        simp only [F, Complex.sub_re, interactionMaxwellField_re, avgMaxwellFieldNonRes_re]; ring
  have him_b : |∫ s in (0 : ℝ)..t, (F s).im| ≤
      (G + K) * (3 / (2 * P.Omega) + 2 * trigProdBound P.omega P.Omega) :=
    abs_integral_nonres_maxwell_comb_le P.Omega_pos hG hK t (Or.inr rfl)
      (by rw [abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_left him1 (abs_nonneg _)) (by simp [hG])
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hre1 (abs_nonneg _))
      (by rw [abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_left hS0 (abs_nonneg _))
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hS1 (abs_nonneg _))
      (by fun_prop) (by fun_prop)
      (abs_integral_sin_mul_cos_mul_le' hOm 0 t) (abs_integral_cos_mul_cos_mul_le hOm 0 t)
      (fun s ↦ (F s).im) fun s ↦ by
        simp only [F, Complex.sub_im, interactionMaxwellField_im, avgMaxwellFieldNonRes_im]; ring
  refine (norm_integral_complex_le hFc hre_b him_b).trans_eq ?_
  dsimp only [G, K]; ring

/-- Non-resonance Maxwell averaging (`P.Omega ≠ P.omega`): for fixed Bloch vector `S`,
`interactionMaxwellField P · S` has uniform time average `avgMaxwellFieldNonRes P` on bounded sets
(`\eqref{avrnr2}`). -/
theorem hasTimeAverage_interactionMaxwellField_nonres (P : MBEParams) (hneq : P.Omega ≠ P.omega)
    (S : EuclideanSpace ℝ (Fin 3)) (R : ℝ) :
    ODE.HasTimeAverage (fun t M ↦ interactionMaxwellField P M S t)
      (avgMaxwellFieldNonRes P) (Metric.closedBall 0 R) := by
  refine ODE.HasTimeAverage.of_residualBound_const
    (R := (|P.gamma1| * (|max R ‖S‖| + 1) + |P.kappa1| * (|max R ‖S‖| + 1)) *
      (3 / P.Omega + 4 * trigProdBound P.omega P.Omega)) fun _ _ M hM t _ ↦ ?_
  have hX : (M, S) ∈ Metric.closedBall (0 : ℂ × EuclideanSpace ℝ (Fin 3)) (max R ‖S‖) := by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le ((mem_closedBall_zero_iff.mp hM).trans (le_max_left _ _)) (le_max_right _ _)
  exact norm_integral_interactionMaxwellField_sub_nonres_le P hneq (max R ‖S‖) hX t

/-- Product-space version of `hasTimeAverage_interactionMaxwellField_nonres` uniformly over
`(M, S) ∈ Metric.closedBall 0 R` (`\eqref{avrnr2}`). -/
theorem hasTimeAverage_interactionMaxwellField_nonres_prod (P : MBEParams)
    (hneq : P.Omega ≠ P.omega) (R : ℝ) :
    ODE.HasTimeAverage
      (fun t (X : ℂ × EuclideanSpace ℝ (Fin 3)) ↦
        (interactionMaxwellField P X.1 X.2 t, (0 : EuclideanSpace ℝ (Fin 3))))
      (fun X ↦ (avgMaxwellFieldNonRes P X.1, (0 : EuclideanSpace ℝ (Fin 3))))
      (Metric.closedBall 0 R) := by
  refine ODE.HasTimeAverage.of_residualBound_const
    (R := (|P.gamma1| * (|R| + 1) + |P.kappa1| * (|R| + 1)) *
      (3 / P.Omega + 4 * trigProdBound P.omega P.Omega)) fun _ _ X hX t _ ↦ ?_
  have hcont : Continuous fun s : ℝ ↦
      (interactionMaxwellField P X.1 X.2 s - avgMaxwellFieldNonRes P X.1,
        (0 : EuclideanSpace ℝ (Fin 3))) := by
    refine Continuous.prodMk ?_ continuous_const
    simp_rw [interactionMaxwellField_def]; fun_prop
  have hint : IntervalIntegrable _ volume 0 t := hcont.intervalIntegrable 0 t
  have hfst : (∫ s in (0 : ℝ)..t,
      (interactionMaxwellField P X.1 X.2 s - avgMaxwellFieldNonRes P X.1,
        (0 : EuclideanSpace ℝ (Fin 3)))).1 =
      ∫ s in (0 : ℝ)..t, (interactionMaxwellField P X.1 X.2 s - avgMaxwellFieldNonRes P X.1) :=
    ((ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℝ (Fin 3))).intervalIntegral_comp_comm hint).symm
  have hsnd : (∫ s in (0 : ℝ)..t,
      (interactionMaxwellField P X.1 X.2 s - avgMaxwellFieldNonRes P X.1,
        (0 : EuclideanSpace ℝ (Fin 3)))).2 = 0 := by
    have h0 := ((ContinuousLinearMap.snd ℝ ℂ
      (EuclideanSpace ℝ (Fin 3))).intervalIntegral_comp_comm hint).symm
    simpa using h0
  rw [show (fun s ↦ (interactionMaxwellField P X.1 X.2 s, (0 : EuclideanSpace ℝ (Fin 3))) -
      (avgMaxwellFieldNonRes P X.1, (0 : EuclideanSpace ℝ (Fin 3)))) =
      fun s ↦ (interactionMaxwellField P X.1 X.2 s - avgMaxwellFieldNonRes P X.1,
        (0 : EuclideanSpace ℝ (Fin 3))) from funext fun s ↦ by simp,
    Prod.norm_def, hfst, hsnd, norm_zero, max_eq_left (norm_nonneg _)]
  exact norm_integral_interactionMaxwellField_sub_nonres_le P hneq R hX t

/-- Averaged ODE solution predicate (`\eqref{aveq}`):
$\dot{\mathbf{X}} = p\,\overline{v}_r(\mathbf{X})$ on $[0, \infty)$. -/
def IsAveragedODESol (P : MBEParams) (A0 : ℂ) (M : ℝ → ℂ)
    (S : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContinuousOn M (Ici 0) ∧ ContinuousOn S (Ici 0) ∧
    ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt M (P.p • avgMaxwellField P (M t) (S t)) (Ici 0) t ∧
      HasDerivWithinAt S (P.p • avgBlochField P A0 (M t) (S t)) (Ici 0) t

lemma isAveragedODESol_def (P : MBEParams) (A0 : ℂ) (M : ℝ → ℂ)
    (S : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsAveragedODESol P A0 M S =
      (ContinuousOn M (Ici 0) ∧ ContinuousOn S (Ici 0) ∧
        ∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt M (P.p • avgMaxwellField P (M t) (S t)) (Ici 0) t ∧
          HasDerivWithinAt S (P.p • avgBlochField P A0 (M t) (S t)) (Ici 0) t) := rfl

@[grind =] lemma isAveragedODESol_iff (P : MBEParams) (A0 : ℂ) (M : ℝ → ℂ)
    (S : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsAveragedODESol P A0 M S ↔ ContinuousOn M (Ici 0) ∧ ContinuousOn S (Ici 0) ∧
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun u ↦ (M u, S u)) (P.p • avgField P A0 (M t, S t)) (Ici 0) t :=
  ⟨fun ⟨hM, hS, hall⟩ ↦ ⟨hM, hS, fun t ht ↦ (hall t ht).1.prodMk (hall t ht).2⟩,
    fun ⟨hM, hS, hall⟩ ↦ ⟨hM, hS, fun t ht ↦ ⟨(hall t ht).fst, (hall t ht).snd⟩⟩⟩

lemma IsAveragedODESol.continuousOn_M {P : MBEParams} {A0 : ℂ} {M : ℝ → ℂ}
    {S : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsAveragedODESol P A0 M S) :
    ContinuousOn M (Ici 0) := h.1
lemma IsAveragedODESol.continuousOn_S {P : MBEParams} {A0 : ℂ} {M : ℝ → ℂ}
    {S : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsAveragedODESol P A0 M S) :
    ContinuousOn S (Ici 0) := h.2.1
lemma IsAveragedODESol.hasDerivWithinAt_M {P : MBEParams} {A0 : ℂ} {M : ℝ → ℂ}
    {S : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsAveragedODESol P A0 M S) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt M (P.p • avgMaxwellField P (M t) (S t)) (Ici 0) t :=
  (h.2.2 t ht).1
lemma IsAveragedODESol.hasDerivWithinAt_S {P : MBEParams} {A0 : ℂ} {M : ℝ → ℂ}
    {S : ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsAveragedODESol P A0 M S) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) : HasDerivWithinAt S (P.p • avgBlochField P A0 (M t) (S t)) (Ici 0) t :=
  (h.2.2 t ht).2

end Averaging

/-! ### 3. KBM Vector Field Estimates on Bounded Sets (Section 8.1) -/

section KBMEstimates

/-- Uniform spatial bound constant for `interactionField` and `avgField` on `closedBall 0 R`,
depending only on `(Omega, c, omega, hbar, r, Ae, R)` (independent of `p, gamma`). -/
noncomputable def interactionBoundConst (Omega c omega hbar r : ℝ)
    (Ae : QuasiperiodicPumping) (R : ℝ) : ℝ :=
  let gamma1 := 1 / |r|
  let kappa1 := c * omega / Omega
  let b := 2 * omega / (c * hbar)
  let R₀ := max R 0
  max (2 * (gamma1 * (2 * R₀) + kappa1 * (2 * R₀)))
    (3 * b * (2 * R₀ + Ae.ampBound) * (2 * R₀))

lemma interactionBoundConst_def (Omega c omega hbar r : ℝ) (Ae : QuasiperiodicPumping) (R : ℝ) :
    interactionBoundConst Omega c omega hbar r Ae R =
      max (2 * (1 / |r| * (2 * max R 0) + c * omega / Omega * (2 * max R 0)))
        (3 * (2 * omega / (c * hbar)) * (2 * max R 0 + Ae.ampBound) * (2 * max R 0)) := rfl

lemma interactionBoundConst_nonneg {Omega c omega : ℝ} (hO : 0 < Omega) (hc : 0 < c)
    (hom : 0 < omega) (hbar r : ℝ) (Ae : QuasiperiodicPumping) (R : ℝ) :
    0 ≤ interactionBoundConst Omega c omega hbar r Ae R := by
  rw [interactionBoundConst_def]; exact le_max_of_le_left (by positivity)

/-- Uniform Lipschitz constant for `interactionField` and `avgField` on `closedBall 0 R`,
depending only on `(Omega, c, omega, hbar, r, Ae, R)`. -/
noncomputable def interactionLipConst (Omega c omega hbar r : ℝ)
    (Ae : QuasiperiodicPumping) (R : ℝ) : ℝ≥0 :=
  let gamma1 := 1 / |r|
  let kappa1 := c * omega / Omega
  let b := 2 * omega / (c * hbar)
  let R₀ := max R 0
  (max (4 * (gamma1 + kappa1))
    (6 * b * (2 * R₀ + (2 * R₀ + Ae.ampBound)))).toNNReal

lemma interactionLipConst_def (Omega c omega hbar r : ℝ) (Ae : QuasiperiodicPumping) (R : ℝ) :
    interactionLipConst Omega c omega hbar r Ae R =
      (max (4 * (1 / |r| + c * omega / Omega))
        (6 * (2 * omega / (c * hbar)) * (2 * max R 0 + (2 * max R 0 + Ae.ampBound)))).toNNReal :=
  rfl

/-- Uniform residual bound constant `R_res` for `\eqref{KBM2}` (`HasAveragingResidualBound`),
depending only on `(Omega, c, omega, hbar, r, Ae, R)` (independent of `p`, `gamma`, and `T`). -/
noncomputable def interactionResidualConst (Omega c omega hbar r : ℝ)
    (Ae : QuasiperiodicPumping) (R : ℝ) : ℝ :=
  let gamma1 := 1 / |r|
  let kappa1 := c * omega / Omega
  let b := 2 * omega / (c * hbar)
  let R₀ := max R 0
  let sumTrig := ∑ k : Fin Ae.N, (|(Ae.Ak k).re| + |(Ae.Ak k).im|) *
    trigProdBound (Ae.Omegak k) Omega
  max ((gamma1 + kappa1) * R₀ * (4 / Omega))
    (2 * b * R₀ * ((3 * (2 * R₀ + |Ae.A0.re| + |Ae.A0.im|)) / (2 * Omega) + 2 * sumTrig))

lemma interactionResidualConst_def (Omega c omega hbar r : ℝ) (Ae : QuasiperiodicPumping)
    (R : ℝ) :
    interactionResidualConst Omega c omega hbar r Ae R =
      max ((1 / |r| + c * omega / Omega) * max R 0 * (4 / Omega))
        (2 * (2 * omega / (c * hbar)) * max R 0 *
          ((3 * (2 * max R 0 + |Ae.A0.re| + |Ae.A0.im|)) / (2 * Omega) +
            2 * ∑ k : Fin Ae.N, (|(Ae.Ak k).re| + |(Ae.Ak k).im|) *
              trigProdBound (Ae.Omegak k) Omega)) := rfl

lemma interactionResidualConst_nonneg {Omega c omega : ℝ} (hO : 0 < Omega) (hc : 0 < c)
    (hom : 0 < omega) (hbar r : ℝ) (Ae : QuasiperiodicPumping) (R : ℝ) :
    0 ≤ interactionResidualConst Omega c omega hbar r Ae R := by
  rw [interactionResidualConst_def]; exact le_max_of_le_left (by positivity)

/-- Uniform $O(\sqrt{p})$ averaging error constant from `ODE.norm_sub_le_of_averaging_order_sqrt`,
depending only on `(Omega, c, omega, hbar, r, Ae, R, p₀, L)`. -/
noncomputable def interactionOrderSqrtConst (Omega c omega hbar r : ℝ)
    (Ae : QuasiperiodicPumping) (R p₀ L : ℝ) : ℝ :=
  let K : ℝ≥0 := interactionLipConst Omega c omega hbar r Ae R
  let Mbd : ℝ := interactionBoundConst Omega c omega hbar r Ae R
  let Rres : ℝ := interactionResidualConst Omega c omega hbar r Ae R
  ((2 * (K : ℝ) * Mbd * L ^ 2 + 2) * Real.sqrt Rres + 2 * Real.sqrt p₀ * Rres) *
    Real.exp ((K : ℝ) * L)

lemma interactionOrderSqrtConst_def (Omega c omega hbar r : ℝ) (Ae : QuasiperiodicPumping)
    (R p₀ L : ℝ) :
    interactionOrderSqrtConst Omega c omega hbar r Ae R p₀ L =
      ((2 * (interactionLipConst Omega c omega hbar r Ae R : ℝ) *
          interactionBoundConst Omega c omega hbar r Ae R * L ^ 2 + 2) *
          Real.sqrt (interactionResidualConst Omega c omega hbar r Ae R) +
        2 * Real.sqrt p₀ * interactionResidualConst Omega c omega hbar r Ae R) *
        Real.exp ((interactionLipConst Omega c omega hbar r Ae R : ℝ) * L) := rfl

lemma interactionOrderSqrtConst_nonneg {Omega c omega : ℝ} (hO : 0 < Omega) (hc : 0 < c)
    (hom : 0 < omega) (hbar r : ℝ) (Ae : QuasiperiodicPumping) (R p₀ L : ℝ) :
    0 ≤ interactionOrderSqrtConst Omega c omega hbar r Ae R p₀ L := by
  rw [interactionOrderSqrtConst_def]
  have hM := interactionBoundConst_nonneg hO hc hom hbar r Ae R
  have hR := interactionResidualConst_nonneg hO hc hom hbar r Ae R
  positivity

lemma continuousOn_interactionField (P : MBEParams) (Ae : QuasiperiodicPumping)
    (X : ℂ × EuclideanSpace ℝ (Fin 3)) (I : Set ℝ) :
    ContinuousOn (fun t ↦ interactionField P (Ae.eval P.Omega) t X) I := by
  refine Continuous.continuousOn (Continuous.prodMk ?_ ?_)
  · change Continuous fun t ↦ interactionMaxwellField P X.1 X.2 t
    simp_rw [interactionMaxwellField_def]; fun_prop
  · refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    have hev := Ae.continuous_eval P.Omega
    fin_cases i
    · change Continuous fun t ↦ interactionBlochField P (Ae.eval P.Omega) X.1 X.2 t 0
      simp_rw [interactionBlochField_apply_zero]; fun_prop
    · change Continuous fun t ↦ interactionBlochField P (Ae.eval P.Omega) X.1 X.2 t 1
      simp_rw [interactionBlochField_apply_one]; fun_prop
    · change Continuous fun t ↦ interactionBlochField P (Ae.eval P.Omega) X.1 X.2 t 2
      simp_rw [interactionBlochField_apply_two]; fun_prop

private lemma norm_unit_circle_trig_le (w t : ℝ) :
    ‖-Complex.I * (Real.cos (w * t) : ℂ) + (Real.sin (w * t) : ℂ)‖ ≤ 2 := by
  calc ‖-Complex.I * (Real.cos (w * t) : ℂ) + (Real.sin (w * t) : ℂ)‖
      ≤ ‖-Complex.I * (Real.cos (w * t) : ℂ)‖ + ‖(Real.sin (w * t) : ℂ)‖ := norm_add_le _ _
    _ ≤ 1 + 1 := by
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
    _ = 2 := by norm_num

private lemma abs_gamma1_eq_inv_abs_ratio {P : MBEParams} (hp : P.p ≠ 0) :
    |P.gamma1| = 1 / |P.ratio| := by
  have hr : P.ratio ≠ 0 := div_ne_zero hp P.gamma_pos.ne'
  rw [eq_div_iff (abs_ne_zero.mpr hr), P.gamma1_def, P.ratio_def, abs_div, abs_div,
    div_mul_div_cancel₀ (abs_ne_zero.mpr hp), div_self (abs_ne_zero.mpr P.gamma_pos.ne')]

lemma norm_interactionField_le_on_closedBall {P : MBEParams} (hp : P.p ≠ 0)
    (Ae : QuasiperiodicPumping) {R : ℝ} {t : ℝ} {X : ℂ × EuclideanSpace ℝ (Fin 3)}
    (hX : X ∈ Metric.closedBall 0 R) :
    ‖interactionField P (Ae.eval P.Omega) t X‖ ≤
      interactionBoundConst P.Omega P.c P.omega P.hbar P.ratio Ae R := by
  have hX1 : ‖X.1‖ ≤ max R 0 :=
    (norm_fst_le X).trans ((mem_closedBall_zero_iff.mp hX).trans (le_max_left R 0))
  have hX2 : ‖X.2‖ ≤ max R 0 :=
    (norm_snd_le X).trans ((mem_closedBall_zero_iff.mp hX).trans (le_max_left R 0))
  have hR0 : 0 ≤ max R 0 := le_max_right R 0
  have hg1 : |P.gamma1| = 1 / |P.ratio| := abs_gamma1_eq_inv_abs_ratio hp
  have hm_re : |X.1.re| ≤ max R 0 := (Complex.abs_re_le_norm _).trans hX1
  have hm_im : |X.1.im| ≤ max R 0 := (Complex.abs_im_le_norm _).trans hX1
  have hs0 : |X.2 0| ≤ max R 0 := (PiLp.norm_apply_le X.2 0).trans hX2
  have hs1 : |X.2 1| ≤ max R 0 := (PiLp.norm_apply_le X.2 1).trans hX2
  have hs2 : |X.2 2| ≤ max R 0 := (PiLp.norm_apply_le X.2 2).trans hX2
  have hf_bound : ‖interactionMaxwellField P X.1 X.2 t‖ ≤
      2 * (1 / |P.ratio| * (2 * max R 0) + P.kappa1 * (2 * max R 0)) := by
    rw [interactionMaxwellField_def, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hterm1 : |P.gamma1 * (X.1.im * Real.cos (P.Omega * t) - X.1.re * Real.sin (P.Omega * t))| ≤
        1 / |P.ratio| * (2 * max R 0) := by
      rw [abs_mul, hg1]
      refine (mul_le_mul_of_nonneg_left
        (abs_mul_trig_sub_le hm_im hm_re (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) hR0 hR0)
        (by positivity)).trans_eq (by ring)
    have hterm2 : |P.kappa1 * (-X.2 0 * Real.sin (P.omega * t) + X.2 1 * Real.cos (P.omega * t))| ≤
        P.kappa1 * (2 * max R 0) := by
      rw [abs_mul, abs_of_pos P.kappa1_pos]
      refine (mul_le_mul_of_nonneg_left
        (abs_mul_trig_add_le (a := -X.2 0) (b := X.2 1) (by rw [abs_neg]; exact hs0) hs1
          (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) hR0 hR0)
        P.kappa1_pos.le).trans_eq (by ring)
    exact mul_le_mul (norm_unit_circle_trig_le P.Omega t)
      ((abs_sub _ _).trans (add_le_add hterm1 hterm2)) (abs_nonneg _) zero_le_two
  have hg_bound : ‖interactionBlochField P (Ae.eval P.Omega) X.1 X.2 t‖ ≤
      3 * P.bParam * (2 * max R 0 + Ae.ampBound) * (2 * max R 0) := by
    have hamp : |-P.bParam * (X.1.re * Real.cos (P.Omega * t) + X.1.im * Real.sin (P.Omega * t) +
        Ae.eval P.Omega t)| ≤ P.bParam * (2 * max R 0 + Ae.ampBound) := by
      rw [abs_mul, abs_neg, abs_of_pos P.bParam_pos]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add
        ((abs_mul_trig_add_le hm_re hm_im (Real.abs_cos_le_one _)
          (Real.abs_sin_le_one _) hR0 hR0).trans_eq (by ring))
        (Ae.abs_eval_le_ampBound P.Omega t))) P.bParam_pos.le
    have hamp_nn : 0 ≤ P.bParam * (2 * max R 0 + Ae.ampBound) :=
      mul_nonneg P.bParam_pos.le (add_nonneg (by positivity) Ae.ampBound_nonneg)
    have hmul_b : ∀ g : ℝ, |g| ≤ 2 * max R 0 →
        |(-P.bParam * (X.1.re * Real.cos (P.Omega * t) + X.1.im * Real.sin (P.Omega * t) +
            Ae.eval P.Omega t)) * g| ≤
          P.bParam * (2 * max R 0 + Ae.ampBound) * (2 * max R 0) := fun g hg ↦ by
      rw [abs_mul]; exact mul_le_mul hamp hg (abs_nonneg _) hamp_nn
    have hc0 : |interactionBlochField P (Ae.eval P.Omega) X.1 X.2 t 0| ≤
        P.bParam * (2 * max R 0 + Ae.ampBound) * (2 * max R 0) :=
      hmul_b _ ((abs_mul_trig_le hs2 (Real.abs_cos_le_one _) hR0).trans (by linarith))
    have hc1 : |interactionBlochField P (Ae.eval P.Omega) X.1 X.2 t 1| ≤
        P.bParam * (2 * max R 0 + Ae.ampBound) * (2 * max R 0) :=
      hmul_b _ ((abs_mul_trig_le hs2 (Real.abs_sin_le_one _) hR0).trans (by linarith))
    have hc2 : |interactionBlochField P (Ae.eval P.Omega) X.1 X.2 t 2| ≤
        P.bParam * (2 * max R 0 + Ae.ampBound) * (2 * max R 0) := by
      rw [interactionBlochField_apply_two]; refine hmul_b _ ?_; rw [abs_neg]
      exact (abs_mul_trig_add_le hs0 hs1 (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
        hR0 hR0).trans_eq (by ring)
    exact (euclid3_norm_le_sum_abs _).trans (by linarith)
  rw [Prod.norm_def, interactionField_fst, interactionField_snd, interactionBoundConst_def]
  simp only [MBEParams.kappa1_def, MBEParams.bParam_def] at hf_bound hg_bound ⊢
  exact max_le (hf_bound.trans (le_max_left _ _)) (hg_bound.trans (le_max_right _ _))

private lemma abs_bloch_prod_diff_le {b B₁ B₂ fX fY gX gY d : ℝ}
    (hb : 0 < b) (hB1 : 0 ≤ B₁) (hd : 0 ≤ d)
    (hfX : |fX| ≤ B₁) (hf_diff : |fX - fY| ≤ 2 * d)
    (hgY : |gY| ≤ B₂) (hg_diff : |gX - gY| ≤ 2 * d) :
    |-b * fX * gX - (-b * fY * gY)| ≤ 2 * b * (B₂ + B₁) * d := by
  rw [show -b * fX * gX - (-b * fY * gY) = -b * ((fX - fY) * gY + fX * (gX - gY)) by ring,
    abs_mul, abs_neg, abs_of_pos hb]
  have h1 : |(fX - fY) * gY| ≤ 2 * d * B₂ := by
    rw [abs_mul]; exact mul_le_mul hf_diff hgY (abs_nonneg _) (by positivity)
  have h2 : |fX * (gX - gY)| ≤ B₁ * (2 * d) := by
    rw [abs_mul]; exact mul_le_mul hfX hg_diff (abs_nonneg _) hB1
  have hsum : |(fX - fY) * gY + fX * (gX - gY)| ≤ 2 * (B₂ + B₁) * d :=
    (abs_add_le _ _).trans (by linarith)
  calc b * |(fX - fY) * gY + fX * (gX - gY)|
      ≤ b * (2 * (B₂ + B₁) * d) := mul_le_mul_of_nonneg_left hsum hb.le
    _ = 2 * b * (B₂ + B₁) * d := by ring

lemma lipschitzOnWith_interactionField {P : MBEParams} (hp : P.p ≠ 0)
    (Ae : QuasiperiodicPumping) (R t : ℝ) :
    LipschitzOnWith (interactionLipConst P.Omega P.c P.omega P.hbar P.ratio Ae R)
      (interactionField P (Ae.eval P.Omega) t) (Metric.closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun X hX Y hY ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hX1 : ‖X.1‖ ≤ max R 0 :=
    (norm_fst_le X).trans ((mem_closedBall_zero_iff.mp hX).trans (le_max_left R 0))
  have hY2 : ‖Y.2‖ ≤ max R 0 :=
    (norm_snd_le Y).trans ((mem_closedBall_zero_iff.mp hY).trans (le_max_left R 0))
  have hR0 : 0 ≤ max R 0 := le_max_right R 0
  have hDX1 : ‖X.1 - Y.1‖ ≤ ‖X - Y‖ := norm_fst_le (X - Y)
  have hDX2 : ‖X.2 - Y.2‖ ≤ ‖X - Y‖ := norm_snd_le (X - Y)
  have hg1 : |P.gamma1| = 1 / |P.ratio| := abs_gamma1_eq_inv_abs_ratio hp
  have hdf : ‖interactionMaxwellField P X.1 X.2 t - interactionMaxwellField P Y.1 Y.2 t‖ ≤
      4 * (1 / |P.ratio| + P.kappa1) * ‖X - Y‖ := by
    have heq : interactionMaxwellField P X.1 X.2 t - interactionMaxwellField P Y.1 Y.2 t =
        (-Complex.I * (Real.cos (P.Omega * t) : ℂ) + (Real.sin (P.Omega * t) : ℂ)) *
          ((P.gamma1 * ((X.1 - Y.1).im * Real.cos (P.Omega * t) -
              (X.1 - Y.1).re * Real.sin (P.Omega * t)) -
            P.kappa1 * (-(X.2 - Y.2) 0 * Real.sin (P.omega * t) +
              (X.2 - Y.2) 1 * Real.cos (P.omega * t)) : ℝ) : ℂ) := by
      simp only [interactionMaxwellField_def, Complex.sub_re, Complex.sub_im, PiLp.sub_apply]
      push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hm_re : |(X.1 - Y.1).re| ≤ ‖X - Y‖ := (Complex.abs_re_le_norm _).trans hDX1
    have hm_im : |(X.1 - Y.1).im| ≤ ‖X - Y‖ := (Complex.abs_im_le_norm _).trans hDX1
    have hs0 : |(X.2 - Y.2) 0| ≤ ‖X - Y‖ := (PiLp.norm_apply_le (X.2 - Y.2) 0).trans hDX2
    have hs1 : |(X.2 - Y.2) 1| ≤ ‖X - Y‖ := (PiLp.norm_apply_le (X.2 - Y.2) 1).trans hDX2
    have ht1 : |P.gamma1 * ((X.1 - Y.1).im * Real.cos (P.Omega * t) -
        (X.1 - Y.1).re * Real.sin (P.Omega * t))| ≤ 2 * (1 / |P.ratio|) * ‖X - Y‖ := by
      rw [abs_mul, hg1]
      refine (mul_le_mul_of_nonneg_left
        (abs_mul_trig_sub_le hm_im hm_re (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
          (norm_nonneg _) (norm_nonneg _))
        (by positivity)).trans_eq (by ring)
    have ht2 : |P.kappa1 * (-(X.2 - Y.2) 0 * Real.sin (P.omega * t) +
        (X.2 - Y.2) 1 * Real.cos (P.omega * t))| ≤ 2 * P.kappa1 * ‖X - Y‖ := by
      rw [abs_mul, abs_of_pos P.kappa1_pos]
      refine (mul_le_mul_of_nonneg_left
        (abs_mul_trig_add_le (a := -(X.2 - Y.2) 0) (b := (X.2 - Y.2) 1)
          (by rw [abs_neg]; exact hs0) hs1
          (Real.abs_sin_le_one _) (Real.abs_cos_le_one _) (norm_nonneg _) (norm_nonneg _))
        P.kappa1_pos.le).trans_eq (by ring)
    calc ‖-Complex.I * (Real.cos (P.Omega * t) : ℂ) + (Real.sin (P.Omega * t) : ℂ)‖ *
          |P.gamma1 * ((X.1 - Y.1).im * Real.cos (P.Omega * t) -
              (X.1 - Y.1).re * Real.sin (P.Omega * t)) -
            P.kappa1 * (-(X.2 - Y.2) 0 * Real.sin (P.omega * t) +
              (X.2 - Y.2) 1 * Real.cos (P.omega * t))|
        ≤ 2 * (2 * (1 / |P.ratio|) * ‖X - Y‖ + 2 * P.kappa1 * ‖X - Y‖) :=
          mul_le_mul (norm_unit_circle_trig_le P.Omega t) ((abs_sub _ _).trans (add_le_add ht1 ht2))
            (abs_nonneg _) zero_le_two
      _ = 4 * (1 / |P.ratio| + P.kappa1) * ‖X - Y‖ := by ring
  have hdg : ‖interactionBlochField P (Ae.eval P.Omega) X.1 X.2 t -
      interactionBlochField P (Ae.eval P.Omega) Y.1 Y.2 t‖ ≤
      6 * P.bParam * (2 * max R 0 + (2 * max R 0 + Ae.ampBound)) * ‖X - Y‖ := by
    let fX := X.1.re * Real.cos (P.Omega * t) + X.1.im * Real.sin (P.Omega * t) + Ae.eval P.Omega t
    let fY := Y.1.re * Real.cos (P.Omega * t) + Y.1.im * Real.sin (P.Omega * t) + Ae.eval P.Omega t
    have hfX_bound : |fX| ≤ 2 * max R 0 + Ae.ampBound :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_mul_trig_add_le ((Complex.abs_re_le_norm _).trans hX1)
          ((Complex.abs_im_le_norm _).trans hX1)
          (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) hR0 hR0).trans_eq (by ring))
        (Ae.abs_eval_le_ampBound P.Omega t))
    have hf_diff : |fX - fY| ≤ 2 * ‖X - Y‖ := by
      have hf_diff_eq : fX - fY = (X.1 - Y.1).re * Real.cos (P.Omega * t) +
          (X.1 - Y.1).im * Real.sin (P.Omega * t) := by
        simp only [fX, fY, Complex.sub_re, Complex.sub_im]; ring
      rw [hf_diff_eq]
      exact (abs_mul_trig_add_le ((Complex.abs_re_le_norm _).trans hDX1)
        ((Complex.abs_im_le_norm _).trans hDX1)
        (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
        (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
    have hcoord {gX gY : ℝ} (hgY : |gY| ≤ 2 * max R 0) (hg_diff : |gX - gY| ≤ 2 * ‖X - Y‖) :
        |-P.bParam * fX * gX - (-P.bParam * fY * gY)| ≤
          2 * P.bParam * (2 * max R 0 + (2 * max R 0 + Ae.ampBound)) * ‖X - Y‖ :=
      abs_bloch_prod_diff_le P.bParam_pos (add_nonneg (by positivity) Ae.ampBound_nonneg)
        (norm_nonneg _) hfX_bound hf_diff hgY hg_diff
    have hc0 : |interactionBlochField P (Ae.eval P.Omega) X.1 X.2 t 0 -
        interactionBlochField P (Ae.eval P.Omega) Y.1 Y.2 t 0| ≤
        2 * P.bParam * (2 * max R 0 + (2 * max R 0 + Ae.ampBound)) * ‖X - Y‖ := by
      rw [interactionBlochField_apply_zero, interactionBlochField_apply_zero]
      refine hcoord
        ((abs_mul_trig_le ((PiLp.norm_apply_le Y.2 2).trans hY2)
          (Real.abs_cos_le_one _) hR0).trans (by linarith)) ?_
      rw [← sub_mul]
      exact (abs_mul_trig_le (a := (X.2 - Y.2) 2)
        ((PiLp.norm_apply_le (X.2 - Y.2) 2).trans hDX2)
        (Real.abs_cos_le_one _) (norm_nonneg _)).trans (by linarith [norm_nonneg (X - Y)])
    have hc1 : |interactionBlochField P (Ae.eval P.Omega) X.1 X.2 t 1 -
        interactionBlochField P (Ae.eval P.Omega) Y.1 Y.2 t 1| ≤
        2 * P.bParam * (2 * max R 0 + (2 * max R 0 + Ae.ampBound)) * ‖X - Y‖ := by
      rw [interactionBlochField_apply_one, interactionBlochField_apply_one]
      refine hcoord
        ((abs_mul_trig_le ((PiLp.norm_apply_le Y.2 2).trans hY2)
          (Real.abs_sin_le_one _) hR0).trans (by linarith)) ?_
      rw [← sub_mul]
      exact (abs_mul_trig_le (a := (X.2 - Y.2) 2)
        ((PiLp.norm_apply_le (X.2 - Y.2) 2).trans hDX2)
        (Real.abs_sin_le_one _) (norm_nonneg _)).trans (by linarith [norm_nonneg (X - Y)])
    have hc2 : |interactionBlochField P (Ae.eval P.Omega) X.1 X.2 t 2 -
        interactionBlochField P (Ae.eval P.Omega) Y.1 Y.2 t 2| ≤
        2 * P.bParam * (2 * max R 0 + (2 * max R 0 + Ae.ampBound)) * ‖X - Y‖ := by
      rw [interactionBlochField_apply_two, interactionBlochField_apply_two]
      refine hcoord ?_ ?_
      · rw [abs_neg]
        exact (abs_mul_trig_add_le ((PiLp.norm_apply_le Y.2 0).trans hY2)
          ((PiLp.norm_apply_le Y.2 1).trans hY2)
          (Real.abs_cos_le_one _) (Real.abs_sin_le_one _) hR0 hR0).trans_eq (by ring)
      · rw [show -(X.2 0 * Real.cos (P.omega * t) + X.2 1 * Real.sin (P.omega * t)) -
            (-(Y.2 0 * Real.cos (P.omega * t) + Y.2 1 * Real.sin (P.omega * t))) =
            -((X.2 - Y.2) 0 * Real.cos (P.omega * t) + (X.2 - Y.2) 1 * Real.sin (P.omega * t))
          by simp; ring, abs_neg]
        exact (abs_mul_trig_add_le ((PiLp.norm_apply_le (X.2 - Y.2) 0).trans hDX2)
          ((PiLp.norm_apply_le (X.2 - Y.2) 1).trans hDX2)
          (Real.abs_cos_le_one _) (Real.abs_sin_le_one _)
          (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
    exact (euclid3_norm_sub_le_sum_abs _ _).trans (by linarith)
  have hmax : (max (4 * (1 / |P.ratio| + P.kappa1))
      (6 * P.bParam * (2 * max R 0 + (2 * max R 0 + Ae.ampBound))) : ℝ) ≤
      ((interactionLipConst P.Omega P.c P.omega P.hbar P.ratio Ae R : ℝ≥0) : ℝ) := by
    have hO := P.Omega_pos; have hc := P.c_pos; have hom := P.omega_pos
    rw [interactionLipConst_def, Real.coe_toNNReal _
      (le_max_of_le_left (by positivity : 0 ≤ 4 * (1 / |P.ratio| + P.c * P.omega / P.Omega)))]
    simp only [MBEParams.kappa1_def, MBEParams.bParam_def]
    exact le_rfl
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, interactionField_fst, interactionField_snd]
  exact max_le
    (hdf.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hmax) (norm_nonneg _)))
    (hdg.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hmax) (norm_nonneg _)))

lemma lipschitzOnWith_avgField {P : MBEParams} (hp : P.p ≠ 0)
    (Ae : QuasiperiodicPumping) (R : ℝ) :
    LipschitzOnWith (interactionLipConst P.Omega P.c P.omega P.hbar P.ratio Ae R)
      (avgField P Ae.A0) (Metric.closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun X hX Y hY ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hX1 : ‖X.1‖ ≤ max R 0 :=
    (norm_fst_le X).trans ((mem_closedBall_zero_iff.mp hX).trans (le_max_left R 0))
  have hY2 : ‖Y.2‖ ≤ max R 0 :=
    (norm_snd_le Y).trans ((mem_closedBall_zero_iff.mp hY).trans (le_max_left R 0))
  have hR0 : 0 ≤ max R 0 := le_max_right R 0
  have hDX1 : ‖X.1 - Y.1‖ ≤ ‖X - Y‖ := norm_fst_le (X - Y)
  have hDX2 : ‖X.2 - Y.2‖ ≤ ‖X - Y‖ := norm_snd_le (X - Y)
  have hg1 : |P.gamma1| = 1 / |P.ratio| := abs_gamma1_eq_inv_abs_ratio hp
  have hdf : ‖avgMaxwellField P X.1 X.2 - avgMaxwellField P Y.1 Y.2‖ ≤
      4 * (1 / |P.ratio| + P.kappa1) * ‖X - Y‖ := by
    have heq : avgMaxwellField P X.1 X.2 - avgMaxwellField P Y.1 Y.2 =
        -(P.gamma1 / 2 : ℂ) * (X.1 - Y.1) +
          (P.kappa1 / 2 : ℂ) * (((X.2 - Y.2) 0 : ℝ) + Complex.I * ((X.2 - Y.2) 1 : ℝ)) := by
      simp only [avgMaxwellField_def, PiLp.sub_apply]; push_cast; ring
    have h1 : ‖-(P.gamma1 / 2 : ℂ) * (X.1 - Y.1)‖ ≤ (1 / |P.ratio|) * ‖X - Y‖ := by
      rw [norm_mul, norm_neg, Complex.norm_div, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_ofNat, hg1]
      nlinarith [norm_nonneg (X - Y), show (0 : ℝ) ≤ 1 / |P.ratio| by positivity]
    have h2 : ‖(P.kappa1 / 2 : ℂ) * (((X.2 - Y.2) 0 : ℝ) + Complex.I * ((X.2 - Y.2) 1 : ℝ))‖ ≤
        P.kappa1 * ‖X - Y‖ := by
      rw [norm_mul, Complex.norm_div, Complex.norm_real, Real.norm_of_nonneg P.kappa1_pos.le,
        Complex.norm_ofNat]
      have hz : ‖(((X.2 - Y.2) 0 : ℝ) : ℂ) + Complex.I * ((X.2 - Y.2) 1 : ℝ)‖ ≤ 2 * ‖X - Y‖ := by
        have h := complex_norm_le_abs_re_add_abs_im
          ((((X.2 - Y.2) 0 : ℝ) : ℂ) + Complex.I * ((X.2 - Y.2) 1 : ℝ))
        have hre : ((((X.2 - Y.2) 0 : ℝ) : ℂ) + Complex.I * ((X.2 - Y.2) 1 : ℝ)).re =
            (X.2 - Y.2) 0 := by
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.ofReal_im]; ring
        have him : ((((X.2 - Y.2) 0 : ℝ) : ℂ) + Complex.I * ((X.2 - Y.2) 1 : ℝ)).im =
            (X.2 - Y.2) 1 := by
          simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re]; ring
        rw [hre, him] at h
        exact h.trans ((add_le_add ((PiLp.norm_apply_le (X.2 - Y.2) 0).trans hDX2)
          ((PiLp.norm_apply_le (X.2 - Y.2) 1).trans hDX2)).trans_eq (two_mul _).symm)
      have hkpos := P.kappa1_pos
      calc P.kappa1 / 2 * ‖(((X.2 - Y.2) 0 : ℝ) : ℂ) + Complex.I * ((X.2 - Y.2) 1 : ℝ)‖
          ≤ P.kappa1 / 2 * (2 * ‖X - Y‖) := mul_le_mul_of_nonneg_left hz (by positivity)
        _ = P.kappa1 * ‖X - Y‖ := by ring
    rw [heq]
    have hratio : (0 : ℝ) ≤ 1 / |P.ratio| := by positivity
    calc ‖-(P.gamma1 / 2 : ℂ) * (X.1 - Y.1) +
          (P.kappa1 / 2 : ℂ) * (((X.2 - Y.2) 0 : ℝ) + Complex.I * ((X.2 - Y.2) 1 : ℝ))‖
        ≤ (1 / |P.ratio|) * ‖X - Y‖ + P.kappa1 * ‖X - Y‖ :=
          (norm_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ 4 * (1 / |P.ratio| + P.kappa1) * ‖X - Y‖ := by
          nlinarith [norm_nonneg (X - Y), P.kappa1_pos, hratio]
  have hdg : ‖avgBlochField P Ae.A0 X.1 X.2 - avgBlochField P Ae.A0 Y.1 Y.2‖ ≤
      6 * P.bParam * (2 * max R 0 + (2 * max R 0 + Ae.ampBound)) * ‖X - Y‖ := by
    have h_ae1 : |Ae.A0.re| ≤ Ae.ampBound := (Complex.abs_re_le_norm _).trans
      (le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    have h_ae2 : |Ae.A0.im| ≤ Ae.ampBound := (Complex.abs_im_le_norm _).trans
      (le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    have hx_re : |X.1.re + Ae.A0.re| ≤ max R 0 + Ae.ampBound :=
      (abs_add_le _ _).trans (add_le_add ((Complex.abs_re_le_norm _).trans hX1) h_ae1)
    have hx_im : |X.1.im + Ae.A0.im| ≤ max R 0 + Ae.ampBound :=
      (abs_add_le _ _).trans (add_le_add ((Complex.abs_im_le_norm _).trans hX1) h_ae2)
    have hy0 : |Y.2 0| ≤ max R 0 := (PiLp.norm_apply_le Y.2 0).trans hY2
    have hy1 : |Y.2 1| ≤ max R 0 := (PiLp.norm_apply_le Y.2 1).trans hY2
    have hy2 : |Y.2 2| ≤ max R 0 := (PiLp.norm_apply_le Y.2 2).trans hY2
    have hd_re : |(X.1 - Y.1).re| ≤ ‖X - Y‖ := (Complex.abs_re_le_norm _).trans hDX1
    have hd_im : |(X.1 - Y.1).im| ≤ ‖X - Y‖ := (Complex.abs_im_le_norm _).trans hDX1
    have hd0 : |(X.2 - Y.2) 0| ≤ ‖X - Y‖ := (PiLp.norm_apply_le (X.2 - Y.2) 0).trans hDX2
    have hd1 : |(X.2 - Y.2) 1| ≤ ‖X - Y‖ := (PiLp.norm_apply_le (X.2 - Y.2) 1).trans hDX2
    have hd2 : |(X.2 - Y.2) 2| ≤ ‖X - Y‖ := (PiLp.norm_apply_le (X.2 - Y.2) 2).trans hDX2
    have hc_prod {sy ds mx dmx : ℝ} (hs_bd : |sy| ≤ max R 0) (hds : |ds| ≤ ‖X - Y‖)
        (hmx : |mx| ≤ max R 0 + Ae.ampBound) (hdmx : |dmx| ≤ ‖X - Y‖) :
        (P.bParam / 2) * |ds * mx + sy * dmx| ≤
          P.bParam * (2 * max R 0 + (2 * max R 0 + Ae.ampBound)) * ‖X - Y‖ := by
      have hb1 : |ds * mx| ≤ ‖X - Y‖ * (max R 0 + Ae.ampBound) := by
        rw [abs_mul]; exact mul_le_mul hds hmx (abs_nonneg _) (norm_nonneg _)
      have hb2 : |sy * dmx| ≤ max R 0 * ‖X - Y‖ := by
        rw [abs_mul]; exact mul_le_mul hs_bd hdmx (abs_nonneg _) hR0
      have hs : |ds * mx + sy * dmx| ≤ (2 * max R 0 + (2 * max R 0 + Ae.ampBound)) * ‖X - Y‖ :=
        (abs_add_le _ _).trans (by nlinarith [norm_nonneg (X - Y), hR0])
      exact (mul_le_mul (by linarith [P.bParam_pos]) hs (abs_nonneg _)
        P.bParam_pos.le).trans_eq (by ring)
    have hc0 : |avgBlochField P Ae.A0 X.1 X.2 0 - avgBlochField P Ae.A0 Y.1 Y.2 0| ≤
        P.bParam * (2 * max R 0 + (2 * max R 0 + Ae.ampBound)) * ‖X - Y‖ := by
      rw [avgBlochField_apply_zero, avgBlochField_apply_zero,
        show -(P.bParam / 2) * (X.2 2 * (X.1.re + Ae.A0.re)) -
            (-(P.bParam / 2) * (Y.2 2 * (Y.1.re + Ae.A0.re))) =
            -(P.bParam / 2) * ((X.2 - Y.2) 2 * (X.1.re + Ae.A0.re) + Y.2 2 * (X.1 - Y.1).re)
          by simp; ring, abs_mul, abs_neg, abs_of_pos (half_pos P.bParam_pos)]
      exact hc_prod hy2 hd2 hx_re hd_re
    have hc1 : |avgBlochField P Ae.A0 X.1 X.2 1 - avgBlochField P Ae.A0 Y.1 Y.2 1| ≤
        P.bParam * (2 * max R 0 + (2 * max R 0 + Ae.ampBound)) * ‖X - Y‖ := by
      rw [avgBlochField_apply_one, avgBlochField_apply_one,
        show -(P.bParam / 2) * (X.2 2 * (X.1.im + Ae.A0.im)) -
            (-(P.bParam / 2) * (Y.2 2 * (Y.1.im + Ae.A0.im))) =
            -(P.bParam / 2) * ((X.2 - Y.2) 2 * (X.1.im + Ae.A0.im) + Y.2 2 * (X.1 - Y.1).im)
          by simp; ring, abs_mul, abs_neg, abs_of_pos (half_pos P.bParam_pos)]
      exact hc_prod hy2 hd2 hx_im hd_im
    have hc2 : |avgBlochField P Ae.A0 X.1 X.2 2 - avgBlochField P Ae.A0 Y.1 Y.2 2| ≤
        2 * P.bParam * (2 * max R 0 + (2 * max R 0 + Ae.ampBound)) * ‖X - Y‖ := by
      rw [avgBlochField_apply_two, avgBlochField_apply_two,
        show (P.bParam / 2) * (X.2 0 * (X.1.re + Ae.A0.re) + X.2 1 * (X.1.im + Ae.A0.im)) -
            (P.bParam / 2) * (Y.2 0 * (Y.1.re + Ae.A0.re) + Y.2 1 * (Y.1.im + Ae.A0.im)) =
            (P.bParam / 2) * ((X.2 - Y.2) 0 * (X.1.re + Ae.A0.re) + Y.2 0 * (X.1 - Y.1).re) +
            (P.bParam / 2) * ((X.2 - Y.2) 1 * (X.1.im + Ae.A0.im) + Y.2 1 * (X.1 - Y.1).im)
          by simp; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (half_pos P.bParam_pos)]
      linarith [hc_prod hy0 hd0 hx_re hd_re, hc_prod hy1 hd1 hx_im hd_im]
    have hbnn : 0 ≤ P.bParam * (2 * max R 0 + (2 * max R 0 + Ae.ampBound)) * ‖X - Y‖ := by
      have := P.bParam_pos; have := Ae.ampBound_nonneg; positivity
    exact (euclid3_norm_sub_le_sum_abs _ _).trans
      ((add_le_add (add_le_add hc0 hc1) hc2).trans (by linarith))
  have hmax : (max (4 * (1 / |P.ratio| + P.kappa1))
      (6 * P.bParam * (2 * max R 0 + (2 * max R 0 + Ae.ampBound))) : ℝ) ≤
      ((interactionLipConst P.Omega P.c P.omega P.hbar P.ratio Ae R : ℝ≥0) : ℝ) := by
    have hO := P.Omega_pos; have hc := P.c_pos; have hom := P.omega_pos
    rw [interactionLipConst_def, Real.coe_toNNReal _
      (le_max_of_le_left (by positivity : 0 ≤ 4 * (1 / |P.ratio| + P.c * P.omega / P.Omega)))]
    simp only [MBEParams.kappa1_def, MBEParams.bParam_def]; exact le_rfl
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, avgField_fst, avgField_snd]
  exact max_le
    (hdf.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hmax) (norm_nonneg _)))
    (hdg.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hmax) (norm_nonneg _)))

/-- Uniform horizon-independent residual bound for `\eqref{KBM2}` in resonance `P.Omega = P.omega`
under `Ae.IsNonResonant P.Omega`. -/
theorem hasAveragingResidualBound_interactionField {P : MBEParams} (hp : P.p ≠ 0)
    (hres : P.Omega = P.omega) (Ae : QuasiperiodicPumping) (hAe : Ae.IsNonResonant P.Omega)
    (R T : ℝ) :
    ODE.HasAveragingResidualBound
      (fun t X ↦ interactionField P (Ae.eval P.Omega) t X)
      (avgField P Ae.A0) (Metric.closedBall 0 R) T
      (interactionResidualConst P.Omega P.c P.omega P.hbar P.ratio Ae R) := by
  intro X hX t ht
  have hO : P.Omega ≠ 0 := P.Omega_pos.ne'
  have hX1 : ‖X.1‖ ≤ max R 0 :=
    (norm_fst_le X).trans ((mem_closedBall_zero_iff.mp hX).trans (le_max_left R 0))
  have hX2 : ‖X.2‖ ≤ max R 0 :=
    (norm_snd_le X).trans ((mem_closedBall_zero_iff.mp hX).trans (le_max_left R 0))
  have hm_re : |X.1.re| ≤ max R 0 := (Complex.abs_re_le_norm _).trans hX1
  have hm_im : |X.1.im| ≤ max R 0 := (Complex.abs_im_le_norm _).trans hX1
  have hs0 : |X.2 0| ≤ max R 0 := (PiLp.norm_apply_le X.2 0).trans hX2
  have hs1 : |X.2 1| ≤ max R 0 := (PiLp.norm_apply_le X.2 1).trans hX2
  have hs2 : |X.2 2| ≤ max R 0 := (PiLp.norm_apply_le X.2 2).trans hX2
  have hg1 : |P.gamma1| = 1 / |P.ratio| := abs_gamma1_eq_inv_abs_ratio hp
  have hcont_full : ContinuousOn
      (fun s ↦ interactionField P (Ae.eval P.Omega) s X - avgField P Ae.A0 X) (Icc 0 t) :=
    (continuousOn_interactionField P Ae X _).sub continuousOn_const
  have hint_full : IntervalIntegrable
      (fun s ↦ interactionField P (Ae.eval P.Omega) s X - avgField P Ae.A0 X) volume 0 t := by
    rw [← uIcc_of_le ht.1] at hcont_full; exact hcont_full.intervalIntegrable
  have hfst : (∫ s in (0 : ℝ)..t,
      (interactionField P (Ae.eval P.Omega) s X - avgField P Ae.A0 X)).1 =
      ∫ s in (0 : ℝ)..t, (interactionMaxwellField P X.1 X.2 s - avgMaxwellField P X.1 X.2) :=
    ((ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℝ (Fin 3))).intervalIntegral_comp_comm
      hint_full).symm
  have hsnd : (∫ s in (0 : ℝ)..t,
      (interactionField P (Ae.eval P.Omega) s X - avgField P Ae.A0 X)).2 =
      ∫ s in (0 : ℝ)..t,
        (interactionBlochField P (Ae.eval P.Omega) X.1 X.2 s - avgBlochField P Ae.A0 X.1 X.2) :=
    ((ContinuousLinearMap.snd ℝ ℂ (EuclideanSpace ℝ (Fin 3))).intervalIntegral_comp_comm
      hint_full).symm
  have hR0 : 0 ≤ max R 0 := le_max_right R 0
  have hf_bound : ‖∫ s in (0 : ℝ)..t,
      (interactionMaxwellField P X.1 X.2 s - avgMaxwellField P X.1 X.2)‖ ≤
      (1 / |P.ratio| + P.kappa1) * max R 0 * (4 / P.Omega) := by
    let U := P.gamma1 * X.1.re - P.kappa1 * X.2 0
    let V := P.gamma1 * X.1.im - P.kappa1 * X.2 1
    have hUV : |U| + |V| ≤ 2 * (1 / |P.ratio| + P.kappa1) * max R 0 := by
      have hU : |U| ≤ (1 / |P.ratio| + P.kappa1) * max R 0 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, hg1, abs_of_pos P.kappa1_pos]
        linarith [mul_le_mul_of_nonneg_left hm_re (by positivity : 0 ≤ 1 / |P.ratio|),
          mul_le_mul_of_nonneg_left hs0 P.kappa1_pos.le]
      have hV : |V| ≤ (1 / |P.ratio| + P.kappa1) * max R 0 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, hg1, abs_of_pos P.kappa1_pos]
        linarith [mul_le_mul_of_nonneg_left hm_im (by positivity : 0 ≤ 1 / |P.ratio|),
          mul_le_mul_of_nonneg_left hs1 P.kappa1_pos.le]
      linarith
    have hre_eq : (fun s ↦ (interactionMaxwellField P X.1 X.2 s - avgMaxwellField P X.1 X.2).re) =
        fun s ↦ (0 : ℝ) * (Real.cos (P.Omega * s) ^ 2 - 1 / 2) +
          (-U) * (Real.sin (P.Omega * s) ^ 2 - 1 / 2) +
          V * (Real.sin (P.Omega * s) * Real.cos (P.Omega * s)) := funext fun s ↦ by
      simp only [Complex.sub_re, interactionMaxwellField_re, avgMaxwellField_re, ← hres, U, V]
      ring
    have him_eq : (fun s ↦ (interactionMaxwellField P X.1 X.2 s - avgMaxwellField P X.1 X.2).im) =
        fun s ↦ (-V) * (Real.cos (P.Omega * s) ^ 2 - 1 / 2) +
          (0 : ℝ) * (Real.sin (P.Omega * s) ^ 2 - 1 / 2) +
          U * (Real.sin (P.Omega * s) * Real.cos (P.Omega * s)) := funext fun s ↦ by
      simp only [Complex.sub_im, interactionMaxwellField_im, avgMaxwellField_im, ← hres, U, V]
      ring
    have hFc : Continuous fun s ↦ interactionMaxwellField P X.1 X.2 s - avgMaxwellField P X.1 X.2 :=
      by simp_rw [interactionMaxwellField_def]; fun_prop
    have hre_b : |∫ s in (0 : ℝ)..t,
        (interactionMaxwellField P X.1 X.2 s - avgMaxwellField P X.1 X.2).re| ≤
        |U| / (2 * P.Omega) + |V| / P.Omega := by
      rw [hre_eq]
      exact (abs_integral_quad_trig_comb_le P.Omega_pos 0 t).trans_eq
        (by rw [abs_zero, zero_add, abs_neg])
    have him_b : |∫ s in (0 : ℝ)..t,
        (interactionMaxwellField P X.1 X.2 s - avgMaxwellField P X.1 X.2).im| ≤
        |V| / (2 * P.Omega) + |U| / P.Omega := by
      rw [him_eq]
      exact (abs_integral_quad_trig_comb_le P.Omega_pos 0 t).trans_eq
        (by rw [abs_zero, add_zero, abs_neg])
    refine (norm_integral_complex_le hFc hre_b him_b).trans ?_
    have hOpos := P.Omega_pos; have hkpos := P.kappa1_pos
    calc (|U| / (2 * P.Omega) + |V| / P.Omega) + (|V| / (2 * P.Omega) + |U| / P.Omega)
        = (|U| + |V|) * (3 / (2 * P.Omega)) := by ring
      _ ≤ (2 * (1 / |P.ratio| + P.kappa1) * max R 0) * (4 / (2 * P.Omega)) :=
          mul_le_mul hUV (div_le_div_of_nonneg_right (by norm_num) (by positivity))
            (by positivity) (by positivity)
      _ = (1 / |P.ratio| + P.kappa1) * max R 0 * (4 / P.Omega) := by ring
  let sumTrig : ℝ := ∑ k : Fin Ae.N, (|(Ae.Ak k).re| + |(Ae.Ak k).im|) *
    trigProdBound (Ae.Omegak k) P.Omega
  have hsumTrig_nn : 0 ≤ sumTrig := Finset.sum_nonneg fun k _ ↦
    mul_nonneg (by positivity) (trigProdBound_nonneg _ _)
  let u₀ : ℝ := X.1.re + Ae.A0.re
  let u₁ : ℝ := X.1.im + Ae.A0.im
  let nonres : ℝ → ℝ := fun s ↦ ∑ k : Fin Ae.N,
    ((Ae.Ak k).re * Real.cos (Ae.Omegak k * s) + (Ae.Ak k).im * Real.sin (Ae.Omegak k * s))
  let Kc : ℝ → ℝ := fun s ↦ u₀ * (Real.cos (P.Omega * s) ^ 2 - 1 / 2) +
    u₁ * (Real.sin (P.Omega * s) * Real.cos (P.Omega * s)) + nonres s * Real.cos (P.Omega * s)
  let Ks : ℝ → ℝ := fun s ↦ u₀ * (Real.sin (P.Omega * s) * Real.cos (P.Omega * s)) +
    u₁ * (Real.sin (P.Omega * s) ^ 2 - 1 / 2) + nonres s * Real.sin (P.Omega * s)
  have hu : |u₀| ≤ max R 0 + |Ae.A0.re| := (abs_add_le _ _).trans (add_le_add hm_re le_rfl)
  have hu1 : |u₁| ≤ max R 0 + |Ae.A0.im| := (abs_add_le _ _).trans (add_le_add hm_im le_rfl)
  have hKc_int : |∫ s in (0 : ℝ)..t, Kc s| ≤ |u₀| / (2 * P.Omega) + |u₁| / P.Omega + sumTrig := by
    have hKc_eq : Kc = fun s ↦ (u₀ * (Real.cos (P.Omega * s) ^ 2 - 1 / 2) +
        (0 : ℝ) * (Real.sin (P.Omega * s) ^ 2 - 1 / 2) +
        u₁ * (Real.sin (P.Omega * s) * Real.cos (P.Omega * s))) +
        1 * ∑ k : Fin Ae.N, ((Ae.Ak k).re * (Real.cos (Ae.Omegak k * s) * Real.cos (P.Omega * s)) +
          (Ae.Ak k).im * (Real.sin (Ae.Omegak k * s) * Real.cos (P.Omega * s))) := funext fun s ↦ by
      simp only [Kc, nonres, one_mul, Finset.sum_mul]
      exact congr_arg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hKc_eq]
    refine (abs_integral_nonres_proj_le Ae P.Omega_pos hAe u₀ 0 u₁ 1
      (f := fun s ↦ Real.cos (P.Omega * s)) (by fun_prop) 0 t
      (fun w _ ↦ abs_integral_cos_mul_cos_mul_le (by rwa [abs_of_pos P.Omega_pos]) 0 t)
      (fun w _ ↦ abs_integral_sin_mul_cos_mul_le' (by rwa [abs_of_pos P.Omega_pos]) 0 t)).trans_eq
      (by simp only [abs_zero, add_zero, abs_one, one_mul, sumTrig])
  have hKs_int : |∫ s in (0 : ℝ)..t, Ks s| ≤ |u₀| / P.Omega + |u₁| / (2 * P.Omega) + sumTrig := by
    have hKs_eq : Ks = fun s ↦ ((0 : ℝ) * (Real.cos (P.Omega * s) ^ 2 - 1 / 2) +
        u₁ * (Real.sin (P.Omega * s) ^ 2 - 1 / 2) +
        u₀ * (Real.sin (P.Omega * s) * Real.cos (P.Omega * s))) +
        1 * ∑ k : Fin Ae.N, ((Ae.Ak k).re * (Real.cos (Ae.Omegak k * s) * Real.sin (P.Omega * s)) +
          (Ae.Ak k).im * (Real.sin (Ae.Omegak k * s) * Real.sin (P.Omega * s))) := funext fun s ↦ by
      simp only [Ks, nonres, one_mul, Finset.sum_mul]
      exact congr_arg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hKs_eq]
    refine (abs_integral_nonres_proj_le Ae P.Omega_pos hAe 0 u₁ u₀ 1
      (f := fun s ↦ Real.sin (P.Omega * s)) (by fun_prop) 0 t
      (fun w _ ↦ abs_integral_cos_mul_sin_mul_le (by rwa [abs_of_pos P.Omega_pos]) 0 t)
      (fun w _ ↦ abs_integral_sin_mul_sin_mul_le (by rwa [abs_of_pos P.Omega_pos]) 0 t)).trans_eq
      ?_
    simp only [abs_zero, zero_add, abs_one, one_mul, sumTrig]
    rw [add_comm (|u₁| / (2 * P.Omega))]
  have hg_bound : ‖∫ s in (0 : ℝ)..t,
      (interactionBlochField P (Ae.eval P.Omega) X.1 X.2 s - avgBlochField P Ae.A0 X.1 X.2)‖ ≤
      2 * P.bParam * max R 0 *
        ((3 * (2 * max R 0 + |Ae.A0.re| + |Ae.A0.im|)) / (2 * P.Omega) + 2 * sumTrig) := by
    let G : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
      interactionBlochField P (Ae.eval P.Omega) X.1 X.2 s - avgBlochField P Ae.A0 X.1 X.2
    have hnonres_c : Continuous nonres := continuous_fin_sum _ fun _ ↦ by fun_prop
    have hcKc : Continuous Kc := by dsimp only [Kc]; fun_prop
    have hcKs : Continuous Ks := by dsimp only [Ks]; fun_prop
    have h0_eq : (fun s ↦ G s 0) = fun s ↦ (-P.bParam * X.2 2) * Kc s := funext fun s ↦ by
      simp only [G, PiLp.sub_apply, interactionBlochField_apply_zero, avgBlochField_apply_zero,
        ← hres, Kc, nonres, u₀, u₁, Ae.eval_eq_cos_sin]; ring
    have h1_eq : (fun s ↦ G s 1) = fun s ↦ (-P.bParam * X.2 2) * Ks s := funext fun s ↦ by
      simp only [G, PiLp.sub_apply, interactionBlochField_apply_one, avgBlochField_apply_one,
        ← hres, Ks, nonres, u₀, u₁, Ae.eval_eq_cos_sin]; ring
    have h2_eq : (fun s ↦ G s 2) = fun s ↦
        (P.bParam * X.2 0) * Kc s + (P.bParam * X.2 1) * Ks s := funext fun s ↦ by
      simp only [G, PiLp.sub_apply, interactionBlochField_apply_two, avgBlochField_apply_two,
        ← hres, Kc, Ks, nonres, u₀, u₁, Ae.eval_eq_cos_sin]; ring
    have hG_cont : Continuous G := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · change Continuous fun s ↦ G s 0; rw [h0_eq]; exact continuous_const.mul hcKc
      · change Continuous fun s ↦ G s 1; rw [h1_eq]; exact continuous_const.mul hcKs
      · change Continuous fun s ↦ G s 2
        rw [h2_eq]; exact (continuous_const.mul hcKc).add (continuous_const.mul hcKs)
    have hb0 : |∫ s in (0 : ℝ)..t, G s 0| ≤ P.bParam * max R 0 * |∫ s in (0 : ℝ)..t, Kc s| := by
      rw [h0_eq, intervalIntegral.integral_const_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos P.bParam_pos]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs2 P.bParam_pos.le) (abs_nonneg _)
    have hb1 : |∫ s in (0 : ℝ)..t, G s 1| ≤ P.bParam * max R 0 * |∫ s in (0 : ℝ)..t, Ks s| := by
      rw [h1_eq, intervalIntegral.integral_const_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos P.bParam_pos]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs2 P.bParam_pos.le) (abs_nonneg _)
    have hb2 : |∫ s in (0 : ℝ)..t, G s 2| ≤ P.bParam * max R 0 *
        (|∫ s in (0 : ℝ)..t, Kc s| + |∫ s in (0 : ℝ)..t, Ks s|) := by
      rw [h2_eq, intervalIntegral.integral_add ((hcKc.const_mul _).intervalIntegrable 0 t)
          ((hcKs.const_mul _).intervalIntegrable 0 t),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos P.bParam_pos]
      have ba := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs0 P.bParam_pos.le)
        (abs_nonneg (∫ s in (0 : ℝ)..t, Kc s))
      have bb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 P.bParam_pos.le)
        (abs_nonneg (∫ s in (0 : ℝ)..t, Ks s))
      linarith
    refine (norm_integral_euclid3_le hG_cont hb0 hb1 hb2).trans ?_
    have hKsum : |∫ s in (0 : ℝ)..t, Kc s| + |∫ s in (0 : ℝ)..t, Ks s| ≤
        (3 * (2 * max R 0 + |Ae.A0.re| + |Ae.A0.im|)) / (2 * P.Omega) + 2 * sumTrig := by
      have hu_sum : (|u₀| / (2 * P.Omega) + |u₁| / P.Omega) +
          (|u₀| / P.Omega + |u₁| / (2 * P.Omega)) = (3 * (|u₀| + |u₁|)) / (2 * P.Omega) := by ring
      have hOpos := P.Omega_pos
      have h2 : (3 * (|u₀| + |u₁|)) / (2 * P.Omega) ≤
          (3 * (2 * max R 0 + |Ae.A0.re| + |Ae.A0.im|)) / (2 * P.Omega) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith [hKc_int, hKs_int]
    have hbpos := P.bParam_pos
    calc P.bParam * max R 0 * |∫ s in (0 : ℝ)..t, Kc s| +
          P.bParam * max R 0 * |∫ s in (0 : ℝ)..t, Ks s| +
          P.bParam * max R 0 * (|∫ s in (0 : ℝ)..t, Kc s| + |∫ s in (0 : ℝ)..t, Ks s|)
        = 2 * P.bParam * max R 0 * (|∫ s in (0 : ℝ)..t, Kc s| + |∫ s in (0 : ℝ)..t, Ks s|) := by
          ring
      _ ≤ 2 * P.bParam * max R 0 *
            ((3 * (2 * max R 0 + |Ae.A0.re| + |Ae.A0.im|)) / (2 * P.Omega) + 2 * sumTrig) :=
          mul_le_mul_of_nonneg_left hKsum (by positivity)
  rw [Prod.norm_def, hfst, hsnd, interactionResidualConst_def]
  simp only [MBEParams.kappa1_def, MBEParams.bParam_def] at hf_bound hg_bound ⊢
  exact max_le (hf_bound.trans (le_max_left _ _)) (hg_bound.trans (le_max_right _ _))

/-- Uniform KBM time-averaging property `\eqref{KBM}` on every bounded set `closedBall 0 R`. -/
theorem hasTimeAverage_interactionField {P : MBEParams} (hp : P.p ≠ 0) (hres : P.Omega = P.omega)
    (Ae : QuasiperiodicPumping) (hAe : Ae.IsNonResonant P.Omega) (R : ℝ) :
    ODE.HasTimeAverage
      (fun t X ↦ interactionField P (Ae.eval P.Omega) t X)
      (avgField P Ae.A0) (Metric.closedBall 0 R) :=
  ODE.HasTimeAverage.of_residualBound_const fun T _ ↦
    hasAveragingResidualBound_interactionField hp hres Ae hAe R T

/-- Uniform $O(\sqrt{p})$ KBM averaging estimate comparing any `IsInteractionODESol` to any
`IsAveragedODESol` starting from the same initial condition and remaining in `closedBall 0 R` on
`[0, L / P.p]`. -/
theorem norm_interaction_sub_avg_le_order_sqrt {P : MBEParams} (hp : 0 < P.p) {p₀ L R : ℝ}
    (hp_le : P.p ≤ p₀) (hL : 0 ≤ L) (hres : P.Omega = P.omega)
    (Ae : QuasiperiodicPumping) (hAe : Ae.IsNonResonant P.Omega)
    {Mint Mbar : ℝ → ℂ} {Sint Sbar : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hInt : IsInteractionODESol P (Ae.eval P.Omega) Mint Sint)
    (hAvg : IsAveragedODESol P Ae.A0 Mbar Sbar)
    (h0 : (Mint 0, Sint 0) = (Mbar 0, Sbar 0))
    (hInt_mem : ∀ t ∈ Icc (0 : ℝ) (L / P.p), (Mint t, Sint t) ∈ Metric.closedBall 0 R)
    (hAvg_mem : ∀ t ∈ Icc (0 : ℝ) (L / P.p), (Mbar t, Sbar t) ∈ Metric.closedBall 0 R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (L / P.p)) :
    ‖(Mint t, Sint t) - (Mbar t, Sbar t)‖ ≤
      interactionOrderSqrtConst P.Omega P.c P.omega P.hbar P.ratio Ae R p₀ L * Real.sqrt P.p := by
  have hInt_ode := (isInteractionODESol_iff P (Ae.eval P.Omega) Mint Sint).mp hInt
  have hAvg_ode := (isAveragedODESol_iff P Ae.A0 Mbar Sbar).mp hAvg
  have hx_cont : ContinuousOn (fun s ↦ (Mint s, Sint s)) (Icc 0 (L / P.p)) :=
    (hInt_ode.1.prodMk hInt_ode.2.1).mono Icc_subset_Ici_self
  have hy_cont : ContinuousOn (fun s ↦ (Mbar s, Sbar s)) (Icc 0 (L / P.p)) :=
    (hAvg_ode.1.prodMk hAvg_ode.2.1).mono Icc_subset_Ici_self
  have hx_deriv : ∀ s ∈ Ico 0 (L / P.p), HasDerivWithinAt (fun u ↦ (Mint u, Sint u))
      (P.p • interactionField P (Ae.eval P.Omega) s (Mint s, Sint s)) (Ici s) s := fun s hs ↦
    (hInt_ode.2.2 s hs.1).mono (Ici_subset_Ici.mpr hs.1)
  have hy_deriv : ∀ s ∈ Ico 0 (L / P.p), HasDerivWithinAt (fun u ↦ (Mbar u, Sbar u))
      (P.p • avgField P Ae.A0 (Mbar s, Sbar s)) (Ici s) s := fun s hs ↦
    (hAvg_ode.2.2 s hs.1).mono (Ici_subset_Ici.mpr hs.1)
  have hMbd_nn := interactionBoundConst_nonneg
    P.Omega_pos P.c_pos P.omega_pos P.hbar P.ratio Ae R
  have hR_nn := interactionResidualConst_nonneg
    P.Omega_pos P.c_pos P.omega_pos P.hbar P.ratio Ae R
  rw [interactionOrderSqrtConst_def]
  exact ODE.norm_sub_le_of_averaging_order_sqrt hp hp_le hL hMbd_nn hR_nn h0 hx_cont hInt_mem
    hx_deriv hy_cont hAvg_mem hy_deriv (fun u _ ↦ continuousOn_interactionField P Ae u _)
    (fun _ _ u hu ↦ norm_interactionField_le_on_closedBall hp.ne' Ae hu)
    (fun _ _ ↦ lipschitzOnWith_interactionField hp.ne' Ae R _)
    (lipschitzOnWith_avgField hp.ne' Ae R)
    (hasAveragingResidualBound_interactionField hp.ne' hres Ae hAe R (L / P.p)) t ht

end KBMEstimates

end Papers.arxiv_2603_18772
