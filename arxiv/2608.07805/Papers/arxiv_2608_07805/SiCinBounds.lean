module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupert L. Frank, Paata Ivanisvili, "A
   counterexample to the Kato conjecture for positive commutators", arXiv:2608.07805 (v1),
   https://arxiv.org/abs/2608.07805. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Sine and Cosine Integrals with Alternating Taylor Enclosures

This module formalizes the sine integral $\mathrm{Si}(x)$ and the complementary cosine integral
$\mathrm{Cin}(x)$, together with tight rational enclosures for $\mathrm{Si}(\pi)$,
$\mathrm{Si}(2\pi)$, and $\mathrm{Cin}(2\pi)$ obtained from their alternating Taylor series, as
used in Section 4 of Rupert L. Frank and Paata Ivanisvili, *A counterexample to the Kato
conjecture for positive commutators* (`arXiv:2608.07805v1`).

## Main declarations

* `Papers.«arxiv-2608.07805».sinIntegral`, `Papers.«arxiv-2608.07805».cosIntegralEin`: the
  sine integral $\mathrm{Si}(x) = \int_0^x \mathrm{sinc}\,t\,dt$ and the complementary cosine
  integral $\mathrm{Cin}(x) = \int_0^x \sin(t/2)\,\mathrm{sinc}(t/2)\,dt$.
* `Papers.«arxiv-2608.07805».sin_half_mul_sinc_half_of_ne_zero`: pointwise identity
  $\sin(t/2)\,\mathrm{sinc}(t/2) = (1 - \cos t)/t$ for $t \ne 0$.
* `Papers.«arxiv-2608.07805».sinIntegral_pi_bounds`,
  `Papers.«arxiv-2608.07805».sinIntegral_two_pi_bounds`,
  `Papers.«arxiv-2608.07805».cosIntegralEin_two_pi_bounds`: tight rational sandwich estimates for
  $\mathrm{Si}(\pi)$, $\mathrm{Si}(2\pi)$, and $\mathrm{Cin}(2\pi)$.

## Source correspondence

Corresponds to `main_v4.tex` (`arXiv:2608.07805v1`), Section 4
(lines 711--715, 811--832).

-/

public section

noncomputable section

open scoped Nat

namespace Papers.arxiv_2608_07805

/-! ### 1. Definitions of `sinIntegral` and `cosIntegralEin` -/

section Definitions

/-- The sine integral $\mathrm{Si}(x) = \int_0^x \mathrm{sinc}\,t\,dt$. -/
def sinIntegral (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Real.sinc t

/-- Definitional characterization of `sinIntegral`. -/
theorem sinIntegral_def (x : ℝ) :
    sinIntegral x = ∫ t in (0 : ℝ)..x, Real.sinc t := by
  rw [sinIntegral]

/-- The complementary cosine integral $\mathrm{Cin}(x) = \int_0^x \frac{1 - \cos t}{t}\,dt$,
represented smoothly on all of $\mathbb{R}$ as
$\int_0^x \sin(t/2)\,\mathrm{sinc}(t/2)\,dt$. -/
def cosIntegralEin (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Real.sin (t / 2) * Real.sinc (t / 2)

/-- Definitional characterization of `cosIntegralEin`. -/
theorem cosIntegralEin_def (x : ℝ) :
    cosIntegralEin x = ∫ t in (0 : ℝ)..x, Real.sin (t / 2) * Real.sinc (t / 2) := by
  rw [cosIntegralEin]

private lemma sin_half_mul_sinc_half (t : ℝ) :
    Real.sin (t / 2) * Real.sinc (t / 2) = if t = 0 then 0 else (1 - Real.cos t) / t := by
  by_cases ht : t = 0
  · simp [ht]
  · have ht2 : t / 2 ≠ 0 := div_ne_zero ht two_ne_zero
    simp only [ht, ↓reduceIte, Real.sinc_of_ne_zero ht2]
    have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
      have h := Real.cos_two_mul (t / 2)
      rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_sq'] at h
      linarith
    rw [hcos]
    field_simp [ht]

/-- On nonzero points, the integrand of `cosIntegralEin` equals $(1 - \cos t)/t$. -/
theorem sin_half_mul_sinc_half_of_ne_zero {t : ℝ} (ht : t ≠ 0) :
    Real.sin (t / 2) * Real.sinc (t / 2) = (1 - Real.cos t) / t := by
  rw [sin_half_mul_sinc_half]
  simp [ht]

end Definitions

/-! ### 2. Alternating Taylor polynomial enclosures for $\mathrm{Si}$ and $\mathrm{Cin}$ -/

section TrigTaylor

private def cosTaylorPoly (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k)! : ℝ)

private def sinTaylorPoly (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)

private def sincTaylorPoly (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k + 1)! : ℝ)

private def einIntegrandTaylorPoly (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 2)! : ℝ)

private def siPoly (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N,
    (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 1)! : ℝ))

private def cinPoly (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N,
    (-1 : ℝ) ^ k * x ^ (2 * k + 2) / (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 2)! : ℝ))

private def siPolyQ (N : ℕ) (x : ℚ) : ℚ :=
  ∑ k ∈ Finset.range N,
    (-1 : ℚ) ^ k * x ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℚ) * ((2 * k + 1)! : ℚ))

private def cinPolyQ (N : ℕ) (x : ℚ) : ℚ :=
  ∑ k ∈ Finset.range N,
    (-1 : ℚ) ^ k * x ^ (2 * k + 2) / (((2 * k + 2 : ℕ) : ℚ) * ((2 * k + 2)! : ℚ))

private lemma siPolyQ_cast (N : ℕ) (x : ℚ) : (siPolyQ N x : ℝ) = siPoly N (x : ℝ) := by
  simp only [siPolyQ, siPoly, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]

private lemma cinPolyQ_cast (N : ℕ) (x : ℚ) : (cinPolyQ N x : ℝ) = cinPoly N (x : ℝ) := by
  simp only [cinPolyQ, cinPoly, Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_neg, Rat.cast_one, Rat.cast_natCast]

private lemma t_mul_sincTaylorPoly (N : ℕ) (t : ℝ) :
    t * sincTaylorPoly N t = sinTaylorPoly N t := by
  simp only [sincTaylorPoly, sinTaylorPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1)! : ℝ) =
      t * ((-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k + 1)! : ℝ)) by rw [pow_succ]; ring]

private lemma t_mul_einIntegrandTaylorPoly (N : ℕ) (t : ℝ) :
    t * einIntegrandTaylorPoly N t = 1 - cosTaylorPoly (N + 1) t := by
  have hcos : 1 - cosTaylorPoly (N + 1) t =
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * t ^ (2 * k + 2) / ((2 * k + 2)! : ℝ) := by
    simp only [cosTaylorPoly, Finset.sum_range_succ', pow_zero, mul_zero, Nat.factorial_zero,
      Nat.cast_one, one_mul, div_one]
    rw [show 1 - (∑ x ∈ Finset.range N,
          (-1 : ℝ) ^ (x + 1) * t ^ (2 * (x + 1)) / ↑(2 * (x + 1))! + 1) =
        -∑ x ∈ Finset.range N, (-1 : ℝ) ^ (x + 1) * t ^ (2 * (x + 1)) / ↑(2 * (x + 1))! by ring,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ, show 2 * (k + 1) = 2 * k + 2 by ring]
    ring
  rw [hcos, einIntegrandTaylorPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (-1 : ℝ) ^ k * t ^ (2 * k + 2) / ((2 * k + 2)! : ℝ) =
      t * ((-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 2)! : ℝ)) by rw [pow_succ]; ring]

private lemma hasDerivAt_sinTaylorPoly (N : ℕ) (t : ℝ) :
    HasDerivAt (sinTaylorPoly N) (cosTaylorPoly N t) t := by
  induction N with
  | zero =>
      simp only [cosTaylorPoly, Finset.range_zero, Finset.sum_empty]
      exact hasDerivAt_const t 0
  | succ N ih =>
      have hsplit : (fun x : ℝ ↦ sinTaylorPoly (N + 1) x) = fun x : ℝ ↦
          sinTaylorPoly N x + (-1 : ℝ) ^ N * x ^ (2 * N + 1) / ((2 * N + 1)! : ℝ) := by
        funext x; simp [sinTaylorPoly, Finset.sum_range_succ]
      rw [show sinTaylorPoly (N + 1) = fun x ↦ sinTaylorPoly (N + 1) x from rfl, hsplit]
      have hsum : cosTaylorPoly (N + 1) t =
          cosTaylorPoly N t + (-1 : ℝ) ^ N * t ^ (2 * N) / ((2 * N)! : ℝ) := by
        simp [cosTaylorPoly, Finset.sum_range_succ]
      rw [hsum]
      refine ih.add ?_
      have hd : HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) ^ N * x ^ (2 * N + 1) / ((2 * N + 1)! : ℝ))
          ((-1 : ℝ) ^ N * (((2 * N + 1 : ℕ) : ℝ) * t ^ (2 * N)) / ((2 * N + 1)! : ℝ)) t := by
        simpa [Nat.add_sub_cancel] using
          ((hasDerivAt_pow (2 * N + 1) t).const_mul ((-1 : ℝ) ^ N)).div_const ((2 * N + 1)! : ℝ)
      refine hd.congr_deriv ?_
      have hfac : ((2 * N + 1)! : ℝ) = ((2 * N + 1 : ℕ) : ℝ) * ((2 * N)! : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hne : ((2 * N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
      rw [hfac]
      field_simp [hne]

private lemma hasDerivAt_cosTaylorPoly (N : ℕ) (t : ℝ) :
    HasDerivAt (cosTaylorPoly (N + 1)) (-sinTaylorPoly N t) t := by
  induction N with
  | zero =>
      have hconst : cosTaylorPoly 1 = fun _ : ℝ ↦ (1 : ℝ) := by
        funext x; simp [cosTaylorPoly]
      have h0 : -sinTaylorPoly 0 t = 0 := by simp [sinTaylorPoly]
      rw [hconst, h0]
      exact hasDerivAt_const t (1 : ℝ)
  | succ N ih =>
      have hsplit : (fun x : ℝ ↦ cosTaylorPoly (N + 1 + 1) x) = fun x : ℝ ↦
          cosTaylorPoly (N + 1) x +
            (-1 : ℝ) ^ (N + 1) * x ^ (2 * (N + 1)) / ((2 * (N + 1))! : ℝ) := by
        funext x; simp [cosTaylorPoly, Finset.sum_range_succ]
      rw [show cosTaylorPoly (N + 1 + 1) = fun x ↦ cosTaylorPoly (N + 1 + 1) x from rfl, hsplit]
      have hterm : HasDerivAt
          (fun x : ℝ ↦ (-1 : ℝ) ^ (N + 1) * x ^ (2 * (N + 1)) / ((2 * (N + 1))! : ℝ))
          (-((-1 : ℝ) ^ N * t ^ (2 * N + 1) / ((2 * N + 1)! : ℝ))) t := by
        have hd : HasDerivAt
            (fun x : ℝ ↦ (-1 : ℝ) ^ (N + 1) * x ^ (2 * N + 2) / ((2 * N + 2)! : ℝ))
            ((-1 : ℝ) ^ (N + 1) * (((2 * N + 2 : ℕ) : ℝ) * t ^ (2 * N + 1)) /
              ((2 * N + 2)! : ℝ)) t := by
          simpa using
            ((hasDerivAt_pow (2 * N + 2) t).const_mul ((-1 : ℝ) ^ (N + 1))).div_const
              ((2 * N + 2)! : ℝ)
        have hd' : HasDerivAt
            (fun x : ℝ ↦ (-1 : ℝ) ^ (N + 1) * x ^ (2 * (N + 1)) / ((2 * (N + 1))! : ℝ))
            ((-1 : ℝ) ^ (N + 1) * (((2 * N + 2 : ℕ) : ℝ) * t ^ (2 * N + 1)) /
              ((2 * N + 2)! : ℝ)) t := by
          simpa only [show 2 * (N + 1) = 2 * N + 2 by ring] using hd
        refine hd'.congr_deriv ?_
        have hfac : ((2 * N + 2)! : ℝ) = ((2 * N + 2 : ℕ) : ℝ) * ((2 * N + 1)! : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hne : ((2 * N + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
        rw [hfac, pow_succ]
        field_simp [hne]
      have hsum : -sinTaylorPoly (N + 1) t =
          -sinTaylorPoly N t + -((-1 : ℝ) ^ N * t ^ (2 * N + 1) / ((2 * N + 1)! : ℝ)) := by
        simp [sinTaylorPoly, Finset.sum_range_succ]; ring
      rw [hsum]
      exact ih.add hterm

private lemma continuous_cosTaylorPoly (N : ℕ) : Continuous (cosTaylorPoly N) := by
  unfold cosTaylorPoly; fun_prop

private lemma continuous_sinTaylorPoly (N : ℕ) : Continuous (sinTaylorPoly N) := by
  unfold sinTaylorPoly; fun_prop

private lemma monotone_nonneg_of_deriv {f : ℝ → ℝ} {f' : ℝ → ℝ}
    (hf_cont : Continuous f) (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf0 : f 0 = 0) (hf'_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont.continuousOn
      (fun u _ ↦ (hderiv u).differentiableAt.differentiableWithinAt) fun u hu ↦ ?_
    rw [(hderiv u).deriv]
    rw [interior_Ici] at hu
    exact hf'_nonneg u hu.le
  have h0_mem : (0 : ℝ) ∈ Set.Ici 0 := le_rfl
  exact hf0 ▸ hmono h0_mem hx hx

private lemma sin_taylor_le_step {M : ℕ}
    (hcos : ∀ x : ℝ, 0 ≤ x → cosTaylorPoly M x ≤ Real.cos x) (x : ℝ) (hx : 0 ≤ x) :
    sinTaylorPoly M x ≤ Real.sin x :=
  sub_nonneg.1 <| monotone_nonneg_of_deriv (Real.continuous_sin.sub (continuous_sinTaylorPoly M))
    (fun u ↦ (Real.hasDerivAt_sin u).sub (hasDerivAt_sinTaylorPoly M u))
    (by simp [sinTaylorPoly]) (fun u hu ↦ sub_nonneg.2 (hcos u hu)) x hx

private lemma le_sin_taylor_step {M : ℕ}
    (hcos : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ cosTaylorPoly M x) (x : ℝ) (hx : 0 ≤ x) :
    Real.sin x ≤ sinTaylorPoly M x :=
  sub_nonneg.1 <| monotone_nonneg_of_deriv ((continuous_sinTaylorPoly M).sub Real.continuous_sin)
    (fun u ↦ (hasDerivAt_sinTaylorPoly M u).sub (Real.hasDerivAt_sin u))
    (by simp [sinTaylorPoly]) (fun u hu ↦ sub_nonneg.2 (hcos u hu)) x hx

private lemma cos_taylor_le_step {M : ℕ}
    (hsin : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ sinTaylorPoly M x) (x : ℝ) (hx : 0 ≤ x) :
    cosTaylorPoly (M + 1) x ≤ Real.cos x :=
  sub_nonneg.1 <| monotone_nonneg_of_deriv
    (Real.continuous_cos.sub (continuous_cosTaylorPoly (M + 1)))
    (fun u ↦ (Real.hasDerivAt_cos u).sub (hasDerivAt_cosTaylorPoly M u))
    (by simp [cosTaylorPoly, Finset.sum_range_succ']) (fun u hu ↦ by linarith [hsin u hu]) x hx

private lemma le_cos_taylor_step {M : ℕ}
    (hsin : ∀ x : ℝ, 0 ≤ x → sinTaylorPoly M x ≤ Real.sin x) (x : ℝ) (hx : 0 ≤ x) :
    Real.cos x ≤ cosTaylorPoly (M + 1) x :=
  sub_nonneg.1 <| monotone_nonneg_of_deriv
    ((continuous_cosTaylorPoly (M + 1)).sub Real.continuous_cos)
    (fun u ↦ (hasDerivAt_cosTaylorPoly M u).sub (Real.hasDerivAt_cos u))
    (by simp [cosTaylorPoly, Finset.sum_range_succ']) (fun u hu ↦ by linarith [hsin u hu]) x hx

private lemma sin_cos_taylor_even (k : ℕ) :
    (∀ x : ℝ, 0 ≤ x → Real.cos x ≤ cosTaylorPoly (2 * k + 1) x) ∧
    (∀ x : ℝ, 0 ≤ x → Real.sin x ≤ sinTaylorPoly (2 * k + 1) x) ∧
    (∀ x : ℝ, 0 ≤ x → cosTaylorPoly (2 * k + 2) x ≤ Real.cos x) ∧
    (∀ x : ℝ, 0 ≤ x → sinTaylorPoly (2 * k + 2) x ≤ Real.sin x) := by
  induction k with
  | zero =>
      have h1 : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ cosTaylorPoly 1 x := fun x _ ↦ by
        simpa [cosTaylorPoly] using Real.cos_le_one x
      have h2 : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ sinTaylorPoly 1 x := le_sin_taylor_step h1
      have h3 : ∀ x : ℝ, 0 ≤ x → cosTaylorPoly 2 x ≤ Real.cos x := cos_taylor_le_step h2
      have h4 : ∀ x : ℝ, 0 ≤ x → sinTaylorPoly 2 x ≤ Real.sin x := sin_taylor_le_step h3
      exact ⟨h1, h2, h3, h4⟩
  | succ k ih =>
      rcases ih with ⟨_, _, _, ih4⟩
      have h1 : ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ cosTaylorPoly (2 * (k + 1) + 1) x := by
        simpa only [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring] using
          le_cos_taylor_step ih4
      have h2 : ∀ x : ℝ, 0 ≤ x → Real.sin x ≤ sinTaylorPoly (2 * (k + 1) + 1) x :=
        le_sin_taylor_step h1
      have h3 : ∀ x : ℝ, 0 ≤ x → cosTaylorPoly (2 * (k + 1) + 2) x ≤ Real.cos x :=
        cos_taylor_le_step h2
      have h4 : ∀ x : ℝ, 0 ≤ x → sinTaylorPoly (2 * (k + 1) + 2) x ≤ Real.sin x :=
        sin_taylor_le_step h3
      exact ⟨h1, h2, h3, h4⟩

private lemma sincTaylorPoly_le_sinc (k : ℕ) {t : ℝ} (ht : 0 < t) :
    sincTaylorPoly (2 * k + 2) t ≤ Real.sinc t := by
  rw [Real.sinc_of_ne_zero ht.ne', le_div_iff₀ ht, mul_comm, t_mul_sincTaylorPoly]
  exact (sin_cos_taylor_even k).2.2.2 t ht.le

private lemma sinc_le_sincTaylorPoly (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.sinc t ≤ sincTaylorPoly (2 * k + 1) t := by
  rw [Real.sinc_of_ne_zero ht.ne', div_le_iff₀ ht, mul_comm, t_mul_sincTaylorPoly]
  exact (sin_cos_taylor_even k).2.1 t ht.le

private lemma einIntegrandTaylorPoly_le (k : ℕ) {t : ℝ} (ht : 0 < t) :
    einIntegrandTaylorPoly (2 * k) t ≤ Real.sin (t / 2) * Real.sinc (t / 2) := by
  cases k with
  | zero =>
      simp only [einIntegrandTaylorPoly, mul_zero, Finset.range_zero, Finset.sum_empty]
      rw [sin_half_mul_sinc_half_of_ne_zero ht.ne']
      exact div_nonneg (sub_nonneg.2 (Real.cos_le_one t)) ht.le
  | succ k =>
      rw [sin_half_mul_sinc_half_of_ne_zero ht.ne', le_div_iff₀ ht, mul_comm,
        t_mul_einIntegrandTaylorPoly, sub_le_sub_iff_left]
      exact (sin_cos_taylor_even (k + 1)).1 t ht.le

private lemma le_einIntegrandTaylorPoly (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.sin (t / 2) * Real.sinc (t / 2) ≤ einIntegrandTaylorPoly (2 * k + 1) t := by
  rw [sin_half_mul_sinc_half_of_ne_zero ht.ne', div_le_iff₀ ht, mul_comm,
    t_mul_einIntegrandTaylorPoly, sub_le_sub_iff_left]
  exact (sin_cos_taylor_even k).2.2.1 t ht.le

private lemma integral_sincTaylorPoly (N : ℕ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, sincTaylorPoly N t = siPoly N x := by
  have hd : ∀ t : ℝ, HasDerivAt (siPoly N) (sincTaylorPoly N t) t := fun t ↦ by
    change HasDerivAt (fun x : ℝ ↦ ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 1)! : ℝ))) _ t
    have hterm : ∀ k ∈ Finset.range N,
        HasDerivAt
          (fun x : ℝ ↦ (-1 : ℝ) ^ k * x ^ (2 * k + 1) /
            (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 1)! : ℝ)))
          ((-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k + 1)! : ℝ)) t := fun k _ ↦ by
      have hk := ((hasDerivAt_pow (2 * k + 1) t).const_mul ((-1 : ℝ) ^ k)).div_const
        (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 1)! : ℝ))
      refine hk.congr_deriv ?_
      have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
      simp only [Nat.add_sub_cancel]
      field_simp [hne]
    exact (HasDerivAt.fun_sum hterm).congr_deriv (by simp [sincTaylorPoly])
  have hint : IntervalIntegrable (sincTaylorPoly N) MeasureTheory.volume 0 x := by
    unfold sincTaylorPoly; exact Continuous.intervalIntegrable (by fun_prop) 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hint]
  have h0 : siPoly N 0 = 0 := by
    simp only [siPoly, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div, Finset.sum_const_zero]
  rw [h0, sub_zero]

private lemma integral_einIntegrandTaylorPoly (N : ℕ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, einIntegrandTaylorPoly N t = cinPoly N x := by
  have hd : ∀ t : ℝ, HasDerivAt (cinPoly N) (einIntegrandTaylorPoly N t) t := fun t ↦ by
    change HasDerivAt (fun x : ℝ ↦ ∑ k ∈ Finset.range N,
      (-1 : ℝ) ^ k * x ^ (2 * k + 2) / (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 2)! : ℝ))) _ t
    have hterm : ∀ k ∈ Finset.range N,
        HasDerivAt
          (fun x : ℝ ↦ (-1 : ℝ) ^ k * x ^ (2 * k + 2) /
            (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 2)! : ℝ)))
          ((-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 2)! : ℝ)) t := fun k _ ↦ by
      have hk := ((hasDerivAt_pow (2 * k + 2) t).const_mul ((-1 : ℝ) ^ k)).div_const
        (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 2)! : ℝ))
      refine hk.congr_deriv ?_
      have hne : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
      have hsub : 2 * k + 2 - 1 = 2 * k + 1 := by omega
      rw [hsub]
      field_simp [hne]
    exact (HasDerivAt.fun_sum hterm).congr_deriv (by
      simp only [einIntegrandTaylorPoly])
  have hint : IntervalIntegrable (einIntegrandTaylorPoly N) MeasureTheory.volume 0 x := by
    unfold einIntegrandTaylorPoly; exact Continuous.intervalIntegrable (by fun_prop) 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) hint]
  have h0 : cinPoly N 0 = 0 := by
    simp only [cinPoly, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_div, Finset.sum_const_zero]
  rw [h0, sub_zero]

private lemma siPoly_le_sinIntegral (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    siPoly (2 * k + 2) x ≤ sinIntegral x := by
  rw [sinIntegral_def, ← integral_sincTaylorPoly (2 * k + 2) x]
  refine intervalIntegral.integral_mono_ae_restrict hx
    (Continuous.intervalIntegrable (by unfold sincTaylorPoly; fun_prop) 0 x)
    (Real.continuous_sinc.intervalIntegrable 0 x) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [Real.sinc_zero, sincTaylorPoly, Finset.sum_range_succ']
    simp
  · exact sincTaylorPoly_le_sinc k ht0

private lemma sinIntegral_le_siPoly (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    sinIntegral x ≤ siPoly (2 * k + 1) x := by
  rw [sinIntegral_def, ← integral_sincTaylorPoly (2 * k + 1) x]
  refine intervalIntegral.integral_mono_ae_restrict hx
    (Real.continuous_sinc.intervalIntegrable 0 x)
    (Continuous.intervalIntegrable (by unfold sincTaylorPoly; fun_prop) 0 x) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rw [Real.sinc_zero, sincTaylorPoly, Finset.sum_range_succ']
    simp
  · exact sinc_le_sincTaylorPoly k ht0

private lemma cinPoly_le_cosIntegralEin (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    cinPoly (2 * k) x ≤ cosIntegralEin x := by
  rw [cosIntegralEin_def, ← integral_einIntegrandTaylorPoly (2 * k) x]
  refine intervalIntegral.integral_mono_ae_restrict hx
    (Continuous.intervalIntegrable (by unfold einIntegrandTaylorPoly; fun_prop) 0 x)
    (Continuous.intervalIntegrable
      ((Real.continuous_sin.comp (continuous_id.div_const 2)).mul
        (Real.continuous_sinc.comp (continuous_id.div_const 2))) 0 x) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [einIntegrandTaylorPoly]
  · exact einIntegrandTaylorPoly_le k ht0

private lemma cosIntegralEin_le_cinPoly (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    cosIntegralEin x ≤ cinPoly (2 * k + 1) x := by
  rw [cosIntegralEin_def, ← integral_einIntegrandTaylorPoly (2 * k + 1) x]
  refine intervalIntegral.integral_mono_ae_restrict hx
    (Continuous.intervalIntegrable
      ((Real.continuous_sin.comp (continuous_id.div_const 2)).mul
        (Real.continuous_sinc.comp (continuous_id.div_const 2))) 0 x)
    (Continuous.intervalIntegrable (by unfold einIntegrandTaylorPoly; fun_prop) 0 x) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [einIntegrandTaylorPoly]
  · exact le_einIntegrandTaylorPoly k ht0

private lemma abs_sinIntegral_sub_le (x y : ℝ) :
    |sinIntegral x - sinIntegral y| ≤ |x - y| := by
  have hint : ∀ a b : ℝ, IntervalIntegrable Real.sinc MeasureTheory.volume a b :=
    fun a b ↦ Real.continuous_sinc.intervalIntegrable a b
  rw [sinIntegral_def, sinIntegral_def,
    intervalIntegral.integral_interval_sub_left (hint 0 x) (hint 0 y)]
  calc |∫ t in y..x, Real.sinc t|
      = ‖∫ t in y..x, Real.sinc t‖ := (Real.norm_eq_abs _).symm
    _ ≤ 1 * |x - y| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ ?_
        rw [Real.norm_eq_abs]
        exact Real.abs_sinc_le_one t
    _ = |x - y| := one_mul _

private lemma abs_cosIntegralEin_sub_le (x y : ℝ) :
    |cosIntegralEin x - cosIntegralEin y| ≤ |x - y| := by
  have hcont : Continuous (fun t : ℝ ↦ Real.sin (t / 2) * Real.sinc (t / 2)) :=
    (Real.continuous_sin.comp (continuous_id.div_const 2)).mul
      (Real.continuous_sinc.comp (continuous_id.div_const 2))
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun t : ℝ ↦ Real.sin (t / 2) * Real.sinc (t / 2)) MeasureTheory.volume a b :=
    fun a b ↦ hcont.intervalIntegrable a b
  rw [cosIntegralEin_def, cosIntegralEin_def,
    intervalIntegral.integral_interval_sub_left (hint 0 x) (hint 0 y)]
  calc |∫ t in y..x, Real.sin (t / 2) * Real.sinc (t / 2)|
      = ‖∫ t in y..x, Real.sin (t / 2) * Real.sinc (t / 2)‖ := (Real.norm_eq_abs _).symm
    _ ≤ 1 * |x - y| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        calc |Real.sin (t / 2)| * |Real.sinc (t / 2)|
            ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sinc_le_one _)
              (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = |x - y| := one_mul _

private def piApproxQ : ℚ := 103993 / 33102

private lemma abs_pi_sub_piApproxQ_lt : |Real.pi - (piApproxQ : ℝ)| < (1 / 10 ^ 9 : ℝ) := by
  have hlo : (3.14159265358979323846 : ℝ) < Real.pi := Real.pi_gt_d20
  have hhi : Real.pi < (3.14159265358979323847 : ℝ) := Real.pi_lt_d20
  have hq : (3.14159265301 : ℝ) < (piApproxQ : ℝ) ∧ (piApproxQ : ℝ) < (3.14159265302 : ℝ) := by
    norm_num [piApproxQ]
  rw [abs_lt]
  constructor <;> linarith

private lemma siPolyQ_piApproxQ_lo : (185193705 / 100000000 : ℚ) < siPolyQ 10 piApproxQ := by
  norm_num [siPolyQ, piApproxQ, Finset.sum_range_succ, Nat.factorial]

private lemma siPolyQ_piApproxQ_hi : siPolyQ 9 piApproxQ < (18519371 / 10000000 : ℚ) := by
  norm_num [siPolyQ, piApproxQ, Finset.sum_range_succ, Nat.factorial]

private lemma siPolyQ_two_piApproxQ_lo :
    (141815157 : ℚ) / 100000000 < siPolyQ 14 (2 * piApproxQ) := by
  norm_num [siPolyQ, piApproxQ, Finset.sum_range_succ, Nat.factorial]

private lemma siPolyQ_two_piApproxQ_hi :
    siPolyQ 13 (2 * piApproxQ) < (14181516 : ℚ) / 10000000 := by
  norm_num [siPolyQ, piApproxQ, Finset.sum_range_succ, Nat.factorial]

private lemma cinPolyQ_two_piApproxQ_lo :
    (243765339 : ℚ) / 100000000 < cinPolyQ 14 (2 * piApproxQ) := by
  norm_num [cinPolyQ, piApproxQ, Finset.sum_range_succ, Nat.factorial]

private lemma cinPolyQ_two_piApproxQ_hi :
    cinPolyQ 13 (2 * piApproxQ) < (24376534 : ℚ) / 10000000 := by
  norm_num [cinPolyQ, piApproxQ, Finset.sum_range_succ, Nat.factorial]

/-- Rational enclosure $1.8519370 < \mathrm{Si}(\pi) < 1.8519380$. -/
theorem sinIntegral_pi_bounds :
    (1.8519370 : ℝ) < sinIntegral Real.pi ∧ sinIntegral Real.pi < (1.8519380 : ℝ) := by
  have hpi_nn : (0 : ℝ) ≤ (piApproxQ : ℝ) := by norm_num [piApproxQ]
  have hdiff := abs_lt.1 ((abs_sinIntegral_sub_le Real.pi (piApproxQ : ℝ)).trans_lt
    abs_pi_sub_piApproxQ_lt)
  have hlo_poly : ((185193705 / 100000000 : ℚ) : ℝ) < siPoly 10 (piApproxQ : ℝ) := by
    rw [← siPolyQ_cast]
    exact_mod_cast siPolyQ_piApproxQ_lo
  have hhi_poly : siPoly 9 (piApproxQ : ℝ) < ((18519371 / 10000000 : ℚ) : ℝ) := by
    rw [← siPolyQ_cast]
    exact_mod_cast siPolyQ_piApproxQ_hi
  have h1 := hlo_poly.trans_le (siPoly_le_sinIntegral 4 hpi_nn)
  have h2 := (sinIntegral_le_siPoly 4 hpi_nn).trans_lt hhi_poly
  norm_num at h1 h2
  constructor <;> linarith

/-- Rational enclosure $1.4181515 < \mathrm{Si}(2\pi) < 1.4181517$. -/
theorem sinIntegral_two_pi_bounds :
    (1.4181515 : ℝ) < sinIntegral (2 * Real.pi) ∧
      sinIntegral (2 * Real.pi) < (1.4181517 : ℝ) := by
  have hpi_nn : (0 : ℝ) ≤ ((2 * piApproxQ : ℚ) : ℝ) := by norm_num [piApproxQ]
  have herr2 : |2 * Real.pi - ((2 * piApproxQ : ℚ) : ℝ)| < (2 / 10 ^ 9 : ℝ) := by
    have h := abs_pi_sub_piApproxQ_lt
    rw [Rat.cast_mul, Rat.cast_ofNat, ← mul_sub, abs_mul, abs_of_pos two_pos]
    linarith
  have hdiff := abs_lt.1
    ((abs_sinIntegral_sub_le (2 * Real.pi) ((2 * piApproxQ : ℚ) : ℝ)).trans_lt herr2)
  have hlo_poly : ((141815157 / 100000000 : ℚ) : ℝ) <
      siPoly 14 ((2 * piApproxQ : ℚ) : ℝ) := by
    rw [← siPolyQ_cast]
    exact_mod_cast siPolyQ_two_piApproxQ_lo
  have hhi_poly : siPoly 13 ((2 * piApproxQ : ℚ) : ℝ) < ((14181516 / 10000000 : ℚ) : ℝ) := by
    rw [← siPolyQ_cast]
    exact_mod_cast siPolyQ_two_piApproxQ_hi
  have h1 := hlo_poly.trans_le (siPoly_le_sinIntegral 6 hpi_nn)
  have h2 := (sinIntegral_le_siPoly 6 hpi_nn).trans_lt hhi_poly
  have hcast : ((2 * piApproxQ : ℚ) : ℝ) = 2 * (piApproxQ : ℝ) := by push_cast; rfl
  rw [hcast] at h1 h2 hdiff
  norm_num at h1 h2
  constructor <;> linarith

/-- Rational enclosure $2.4376533 < \mathrm{Cin}(2\pi) < 2.4376535$. -/
theorem cosIntegralEin_two_pi_bounds :
    (2.4376533 : ℝ) < cosIntegralEin (2 * Real.pi) ∧
      cosIntegralEin (2 * Real.pi) < (2.4376535 : ℝ) := by
  have hpi_nn : (0 : ℝ) ≤ ((2 * piApproxQ : ℚ) : ℝ) := by norm_num [piApproxQ]
  have herr2 : |2 * Real.pi - ((2 * piApproxQ : ℚ) : ℝ)| < (2 / 10 ^ 9 : ℝ) := by
    have h := abs_pi_sub_piApproxQ_lt
    rw [Rat.cast_mul, Rat.cast_ofNat, ← mul_sub, abs_mul, abs_of_pos two_pos]
    linarith
  have hdiff := abs_lt.1
    ((abs_cosIntegralEin_sub_le (2 * Real.pi) ((2 * piApproxQ : ℚ) : ℝ)).trans_lt herr2)
  have hlo_poly : ((243765339 / 100000000 : ℚ) : ℝ) <
      cinPoly 14 ((2 * piApproxQ : ℚ) : ℝ) := by
    rw [← cinPolyQ_cast]
    exact_mod_cast cinPolyQ_two_piApproxQ_lo
  have hhi_poly : cinPoly 13 ((2 * piApproxQ : ℚ) : ℝ) < ((24376534 / 10000000 : ℚ) : ℝ) := by
    rw [← cinPolyQ_cast]
    exact_mod_cast cinPolyQ_two_piApproxQ_hi
  have h1 := hlo_poly.trans_le (cinPoly_le_cosIntegralEin 7 hpi_nn)
  have h2 := (cosIntegralEin_le_cinPoly 6 hpi_nn).trans_lt hhi_poly
  have hcast : ((2 * piApproxQ : ℚ) : ℝ) = 2 * (piApproxQ : ℝ) := by push_cast; rfl
  rw [hcast] at h1 h2 hdiff
  norm_num at h1 h2
  constructor <;> linarith

end TrigTaylor

end Papers.arxiv_2608_07805
