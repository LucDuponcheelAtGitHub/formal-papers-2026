module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar E. Ortiz, Javier Peraza, "Periodic
   Analogs of Multiple Black Holes Solutions", arXiv:2602.22501 (v1),
   https://arxiv.org/abs/2602.22501v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22501.PeriodicRod

import Papers.arxiv_2602_22501.WlpMetric
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.PSeries

/-!
# Periodic Weyl Rod Series: Convergence, $C^2$ Smoothness, and Harmonicity

Constructs the symmetrized periodic Weyl rod series `periodicRod` (corresponding to the Myers /
Korotkin–Nicolai periodic Schwarzschild building blocks $u_{\mathrm{PS}}^{\pm}$ and
$u_{\mathrm{PS}}$ in `double_periodic_Kerr.tex:502-516`), proves series convergence, uniform
derivative bounds, termwise partial differentiation, $C^2$ regularity, and axisymmetric
harmonicity on `meridionalHalfPlane`.

## Main declarations

* `Papers.arxiv_2602_22501.periodicRodTerm`, `periodicRod`: symmetrized periodic Weyl rod
  series with convergence on `meridionalHalfPlane`.
* `Papers.arxiv_2602_22501.contDiffOn_periodicRod`, `partialRho_periodicRod`,
  `partialZ_periodicRod`, `isAxisymmetricHarmonicOn_periodicRod`: $C^2$ regularity, termwise
  differentiation, and axisymmetric harmonicity.

## Source correspondence

* `double_periodic_Kerr.tex:225-251`: static periodic Weyl rod solutions.
* `double_periodic_Kerr.tex:502-516`: periodic Schwarzschild series
  convergence and regularity.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_22501

open Filter MeasureTheory Set TauCeti.PDE
open scoped Interval Topology

/-! ### 1. Definition and Uniform Derivative Bounds on Shifted Rods -/

section PeriodicSeriesDef

/-- $n$-th symmetrized image-pair term in the periodic Weyl rod series ($n \ge 0$ corresponds to
shift $(n + 1) L$). -/
def periodicRodTerm (L m : ℝ) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  rodPot m (p.1, p.2 - (n + 1 : ℝ) * L) +
    rodPot m (p.1, p.2 + (n + 1 : ℝ) * L) - 4 * m / ((n + 1 : ℝ) * L)

theorem periodicRodTerm_def (L m : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    periodicRodTerm L m n p =
      rodPot m (p.1, p.2 - (n + 1 : ℝ) * L) +
        rodPot m (p.1, p.2 + (n + 1 : ℝ) * L) - 4 * m / ((n + 1 : ℝ) * L) := by rfl

/-- Symmetrized periodic Weyl rod potential of period `L` and half-length `m`. -/
def periodicRod (L m : ℝ) (p : ℝ × ℝ) : ℝ :=
  rodPot m p + ∑' n : ℕ, periodicRodTerm L m n p

theorem periodicRod_def (L m : ℝ) (p : ℝ × ℝ) :
    periodicRod L m p = rodPot m p + ∑' n : ℕ, periodicRodTerm L m n p := by rfl

theorem summable_inv_nat_add_one_sq (C : ℝ) :
    Summable (fun n : ℕ ↦ C / ((n : ℝ) + 1) ^ 2) := by
  have h1 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have h2 : Summable (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) 1).mpr h1
  simpa [Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using h2.mul_left C

theorem abs_partialRho_rodPot_pos_le {m ρ w s : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (hs : 0 < s) (hw : s / 2 ≤ w - m) :
    |partialRho (rodPot m) (ρ, w)| ≤ 4 * ρ / s ^ 2 := by
  have hwm : 0 < w - m := by linarith
  have hwp : 0 < w + m := by linarith
  have hp : (ρ, w) ∈ meridionalHalfPlane := hρ
  have hRp_pos : 0 < rodRPlus m (ρ, w) := rodRPlus_pos hp
  have hRm_pos : 0 < rodRMinus m (ρ, w) := rodRMinus_pos hp
  have hRp_ge : w + m ≤ rodRPlus m (ρ, w) := by
    rw [rodRPlus_def]
    refine Real.le_sqrt_of_sq_le ?_
    change (w + m) ^ 2 ≤ ρ ^ 2 + (w + m) ^ 2
    linarith [sq_nonneg ρ]
  have hRm_ge : w - m ≤ rodRMinus m (ρ, w) := by
    rw [rodRMinus_def]
    refine Real.le_sqrt_of_sq_le ?_
    change (w - m) ^ 2 ≤ ρ ^ 2 + (w - m) ^ 2
    linarith [sq_nonneg ρ]
  have hRp_den : s ^ 2 / 2 ≤ rodRPlus m (ρ, w) * (rodRPlus m (ρ, w) + (w + m)) := by
    have h1 : s / 2 ≤ rodRPlus m (ρ, w) := by linarith
    have h2 : s ≤ rodRPlus m (ρ, w) + (w + m) := by linarith
    have hmul := mul_le_mul h1 h2 hs.le hRp_pos.le
    linarith
  have hRm_den : s ^ 2 / 2 ≤ rodRMinus m (ρ, w) * (rodRMinus m (ρ, w) + (w - m)) := by
    have h1 : s / 2 ≤ rodRMinus m (ρ, w) := by linarith
    have h2 : s ≤ rodRMinus m (ρ, w) + (w - m) := by linarith
    have hmul := mul_le_mul h1 h2 hs.le hRm_pos.le
    linarith
  have hRp_id : 1 - (w + m) / rodRPlus m (ρ, w) =
      ρ ^ 2 / (rodRPlus m (ρ, w) * (rodRPlus m (ρ, w) + (w + m))) := by
    have hsq : rodRPlus m (ρ, w) ^ 2 = ρ ^ 2 + (w + m) ^ 2 := rodRPlus_sq m (ρ, w)
    have hden0 : rodRPlus m (ρ, w) + (w + m) ≠ 0 := by linarith
    field_simp [hRp_pos.ne', hden0]
    linarith
  have hRm_id : 1 - (w - m) / rodRMinus m (ρ, w) =
      ρ ^ 2 / (rodRMinus m (ρ, w) * (rodRMinus m (ρ, w) + (w - m))) := by
    have hsq : rodRMinus m (ρ, w) ^ 2 = ρ ^ 2 + (w - m) ^ 2 := rodRMinus_sq m (ρ, w)
    have hden0 : rodRMinus m (ρ, w) + (w - m) ≠ 0 := by linarith
    field_simp [hRm_pos.ne', hden0]
    linarith
  have hformula : partialRho (rodPot m) (ρ, w) =
      ρ / (rodRPlus m (ρ, w) * (rodRPlus m (ρ, w) + (w + m))) -
        ρ / (rodRMinus m (ρ, w) * (rodRMinus m (ρ, w) + (w - m))) := by
    rw [partialRho_rodPot m hp]
    dsimp only
    have heq : ((w - m) / rodRMinus m (ρ, w) - (w + m) / rodRPlus m (ρ, w)) / ρ =
        ((1 - (w + m) / rodRPlus m (ρ, w)) - (1 - (w - m) / rodRMinus m (ρ, w))) / ρ := by
      ring
    rw [heq, hRp_id, hRm_id]
    have hdp : rodRPlus m (ρ, w) * (rodRPlus m (ρ, w) + (w + m)) ≠ 0 := by positivity
    have hdm : rodRMinus m (ρ, w) * (rodRMinus m (ρ, w) + (w - m)) ≠ 0 := by positivity
    field_simp [hρ.ne', hdp, hdm]
  have ht1 : |ρ / (rodRPlus m (ρ, w) * (rodRPlus m (ρ, w) + (w + m)))| ≤ 2 * ρ / s ^ 2 := by
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (sq_pos_of_pos hs)]
    have := mul_le_mul_of_nonneg_left hRp_den (by positivity : 0 ≤ 2 * ρ)
    linarith
  have ht2 : |ρ / (rodRMinus m (ρ, w) * (rodRMinus m (ρ, w) + (w - m)))| ≤ 2 * ρ / s ^ 2 := by
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (sq_pos_of_pos hs)]
    have := mul_le_mul_of_nonneg_left hRm_den (by positivity : 0 ≤ 2 * ρ)
    linarith
  rw [hformula]
  calc |ρ / (rodRPlus m (ρ, w) * (rodRPlus m (ρ, w) + (w + m))) -
          ρ / (rodRMinus m (ρ, w) * (rodRMinus m (ρ, w) + (w - m)))|
      ≤ |ρ / (rodRPlus m (ρ, w) * (rodRPlus m (ρ, w) + (w + m)))| +
          |ρ / (rodRMinus m (ρ, w) * (rodRMinus m (ρ, w) + (w - m)))| := abs_sub _ _
    _ ≤ 2 * ρ / s ^ 2 + 2 * ρ / s ^ 2 := add_le_add ht1 ht2
    _ = 4 * ρ / s ^ 2 := by ring

theorem abs_partialZ_rodPot_pos_le {m ρ w s : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (hs : 0 < s) (hw : s / 2 ≤ w - m) :
    |partialZ (rodPot m) (ρ, w)| ≤ 8 * m / s ^ 2 := by
  have hp : (ρ, w) ∈ meridionalHalfPlane := hρ
  have hRp_pos : 0 < rodRPlus m (ρ, w) := rodRPlus_pos hp
  have hRm_pos : 0 < rodRMinus m (ρ, w) := rodRMinus_pos hp
  have hRp_ge : w + m ≤ rodRPlus m (ρ, w) := by
    rw [rodRPlus_def]
    exact Real.le_sqrt_of_sq_le
      (by change (w + m) ^ 2 ≤ ρ ^ 2 + (w + m) ^ 2; linarith [sq_nonneg ρ])
  have hRm_ge : w - m ≤ rodRMinus m (ρ, w) := by
    rw [rodRMinus_def]
    exact Real.le_sqrt_of_sq_le
      (by change (w - m) ^ 2 ≤ ρ ^ 2 + (w - m) ^ 2; linarith [sq_nonneg ρ])
  have hw0 : 0 < w := by linarith
  have hformula : partialZ (rodPot m) (ρ, w) =
      -(4 * m * w / (rodRPlus m (ρ, w) * rodRMinus m (ρ, w) *
        (rodRPlus m (ρ, w) + rodRMinus m (ρ, w)))) := by
    rw [partialZ_rodPot m hp]
    have hdiff : rodRMinus m (ρ, w) ^ 2 - rodRPlus m (ρ, w) ^ 2 = -(4 * m * w) := by
      rw [rodRMinus_sq, rodRPlus_sq]; dsimp only; ring
    have hsum_ne : rodRPlus m (ρ, w) + rodRMinus m (ρ, w) ≠ 0 := by positivity
    field_simp [hRp_pos.ne', hRm_pos.ne', hsum_ne]
    nlinarith
  have hsum : 2 * w ≤ rodRPlus m (ρ, w) + rodRMinus m (ρ, w) := by linarith
  have hprod : s ^ 2 / 4 ≤ rodRPlus m (ρ, w) * rodRMinus m (ρ, w) := by
    have h1 : s / 2 ≤ rodRPlus m (ρ, w) := by linarith
    have h2 : s / 2 ≤ rodRMinus m (ρ, w) := by linarith
    have := mul_le_mul h1 h2 (by positivity) hRp_pos.le
    linarith
  have hden : w * s ^ 2 / 2 ≤
      rodRPlus m (ρ, w) * rodRMinus m (ρ, w) * (rodRPlus m (ρ, w) + rodRMinus m (ρ, w)) := by
    have := mul_le_mul hprod hsum (by positivity) (by positivity)
    linarith
  rw [hformula, abs_neg, abs_of_pos (by positivity),
    div_le_div_iff₀ (by positivity) (sq_pos_of_pos hs)]
  have hmul := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 8 * m)
  linarith

private lemma abs_partialZ_partialZ_rodPot_pos_le {m ρ w s : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (hs : 0 < s) (hw : s / 2 ≤ w - m) :
    |partialZ (partialZ (rodPot m)) (ρ, w)| ≤ 8 / s ^ 2 := by
  have hp : (ρ, w) ∈ meridionalHalfPlane := hρ
  have hRp_pos : 0 < rodRPlus m (ρ, w) := rodRPlus_pos hp
  have hRm_pos : 0 < rodRMinus m (ρ, w) := rodRMinus_pos hp
  have hwm : 0 < w - m := by linarith
  have hwp : 0 < w + m := by linarith
  have hRp_ge : w + m ≤ rodRPlus m (ρ, w) := by
    rw [rodRPlus_def]
    exact Real.le_sqrt_of_sq_le
      (by change (w + m) ^ 2 ≤ ρ ^ 2 + (w + m) ^ 2; linarith [sq_nonneg ρ])
  have hRm_ge : w - m ≤ rodRMinus m (ρ, w) := by
    rw [rodRMinus_def]
    exact Real.le_sqrt_of_sq_le
      (by change (w - m) ^ 2 ≤ ρ ^ 2 + (w - m) ^ 2; linarith [sq_nonneg ρ])
  have hRp_s : s / 2 ≤ rodRPlus m (ρ, w) := by linarith
  have hRm_s : s / 2 ≤ rodRMinus m (ρ, w) := by linarith
  have ht1 : |(w + m) / rodRPlus m (ρ, w) ^ 3| ≤ 4 / s ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have hle : (w + m) / rodRPlus m (ρ, w) ^ 3 ≤ 1 / rodRPlus m (ρ, w) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hRp_pos 3) (sq_pos_of_pos hRp_pos)]
      nlinarith [sq_pos_of_pos hRp_pos]
    have hle2 : 1 / rodRPlus m (ρ, w) ^ 2 ≤ 4 / s ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hRp_pos) (sq_pos_of_pos hs)]
      nlinarith [hRp_s]
    exact hle.trans hle2
  have ht2 : |(w - m) / rodRMinus m (ρ, w) ^ 3| ≤ 4 / s ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have hle : (w - m) / rodRMinus m (ρ, w) ^ 3 ≤ 1 / rodRMinus m (ρ, w) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hRm_pos 3) (sq_pos_of_pos hRm_pos)]
      nlinarith [sq_pos_of_pos hRm_pos]
    have hle2 : 1 / rodRMinus m (ρ, w) ^ 2 ≤ 4 / s ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hRm_pos) (sq_pos_of_pos hs)]
      nlinarith [hRm_s]
    exact hle.trans hle2
  rw [partialZ_partialZ_rodPot m hp]
  dsimp only
  calc |-(w + m) / rodRPlus m (ρ, w) ^ 3 + (w - m) / rodRMinus m (ρ, w) ^ 3|
      ≤ |-(w + m) / rodRPlus m (ρ, w) ^ 3| + |(w - m) / rodRMinus m (ρ, w) ^ 3| :=
        abs_add_le _ _
    _ = |(w + m) / rodRPlus m (ρ, w) ^ 3| + |(w - m) / rodRMinus m (ρ, w) ^ 3| := by
        rw [neg_div, abs_neg]
    _ ≤ 4 / s ^ 2 + 4 / s ^ 2 := add_le_add ht1 ht2
    _ = 8 / s ^ 2 := by ring

private lemma abs_partialRho_partialZ_rodPot_pos_le {m ρ w s : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (hs : 1 ≤ s) (hw : s / 2 ≤ w - m) :
    |partialRho (partialZ (rodPot m)) (ρ, w)| ≤ 16 * ρ / s ^ 2 := by
  have hp : (ρ, w) ∈ meridionalHalfPlane := hρ
  have hRp_pos : 0 < rodRPlus m (ρ, w) := rodRPlus_pos hp
  have hRm_pos : 0 < rodRMinus m (ρ, w) := rodRMinus_pos hp
  have hs0 : 0 < s := by linarith
  have hRp_s : s / 2 ≤ rodRPlus m (ρ, w) := by
    have hle : w + m ≤ rodRPlus m (ρ, w) := by
      rw [rodRPlus_def]
      exact Real.le_sqrt_of_sq_le
        (by change (w + m) ^ 2 ≤ ρ ^ 2 + (w + m) ^ 2; linarith [sq_nonneg ρ])
    linarith
  have hRm_s : s / 2 ≤ rodRMinus m (ρ, w) := by
    have hle : w - m ≤ rodRMinus m (ρ, w) := by
      rw [rodRMinus_def]
      exact Real.le_sqrt_of_sq_le
        (by change (w - m) ^ 2 ≤ ρ ^ 2 + (w - m) ^ 2; linarith [sq_nonneg ρ])
    linarith
  have ht1 : |ρ / rodRPlus m (ρ, w) ^ 3| ≤ 8 * ρ / s ^ 2 := by
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (pow_pos hRp_pos 3) (sq_pos_of_pos hs0)]
    have hpow : s ^ 3 / 8 ≤ rodRPlus m (ρ, w) ^ 3 := by
      have : (s / 2) ^ 3 ≤ rodRPlus m (ρ, w) ^ 3 := pow_le_pow_left₀ (by positivity) hRp_s 3
      linarith
    have hs23 : s ^ 2 ≤ s ^ 3 := by nlinarith
    nlinarith
  have ht2 : |ρ / rodRMinus m (ρ, w) ^ 3| ≤ 8 * ρ / s ^ 2 := by
    rw [abs_of_pos (by positivity), div_le_div_iff₀ (pow_pos hRm_pos 3) (sq_pos_of_pos hs0)]
    have hpow : s ^ 3 / 8 ≤ rodRMinus m (ρ, w) ^ 3 := by
      have : (s / 2) ^ 3 ≤ rodRMinus m (ρ, w) ^ 3 := pow_le_pow_left₀ (by positivity) hRm_s 3
      linarith
    have hs23 : s ^ 2 ≤ s ^ 3 := by nlinarith
    nlinarith
  rw [partialRho_partialZ_rodPot m hp]
  dsimp only
  calc |-ρ / rodRPlus m (ρ, w) ^ 3 + ρ / rodRMinus m (ρ, w) ^ 3|
      ≤ |-ρ / rodRPlus m (ρ, w) ^ 3| + |ρ / rodRMinus m (ρ, w) ^ 3| := abs_add_le _ _
    _ = |ρ / rodRPlus m (ρ, w) ^ 3| + |ρ / rodRMinus m (ρ, w) ^ 3| := by rw [neg_div, abs_neg]
    _ ≤ 8 * ρ / s ^ 2 + 8 * ρ / s ^ 2 := add_le_add ht1 ht2
    _ = 16 * ρ / s ^ 2 := by ring

private lemma abs_partialRho_partialRho_rodPot_pos_le {m ρ w s : ℝ} (hm : 0 < m) (hρ : 0 < ρ)
    (hs : 0 < s) (hw : s / 2 ≤ w - m) :
    |partialRho (partialRho (rodPot m)) (ρ, w)| ≤ 12 / s ^ 2 := by
  have hp : (ρ, w) ∈ meridionalHalfPlane := hρ
  have hharm := isAxisymmetricHarmonicOn_rodPot m (ρ, w) hp
  rw [axisymmetricLaplacian_def] at hharm
  dsimp only at hharm
  have heq : partialRho (partialRho (rodPot m)) (ρ, w) =
      -(partialRho (rodPot m) (ρ, w) / ρ + partialZ (partialZ (rodPot m)) (ρ, w)) := by
    linarith
  have h1 : |partialRho (rodPot m) (ρ, w) / ρ| ≤ 4 / s ^ 2 := by
    rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
    calc |partialRho (rodPot m) (ρ, w)| ≤ 4 * ρ / s ^ 2 :=
          abs_partialRho_rodPot_pos_le hm hρ hs hw
      _ = (4 / s ^ 2) * ρ := by ring
  have h2 := abs_partialZ_partialZ_rodPot_pos_le hm hρ hs hw
  rw [heq, abs_neg]
  calc |partialRho (rodPot m) (ρ, w) / ρ + partialZ (partialZ (rodPot m)) (ρ, w)|
      ≤ |partialRho (rodPot m) (ρ, w) / ρ| + |partialZ (partialZ (rodPot m)) (ρ, w)| :=
        abs_add_le _ _
    _ ≤ 4 / s ^ 2 + 8 / s ^ 2 := add_le_add h1 h2
    _ = 12 / s ^ 2 := by ring

private lemma hasFDerivAt_shiftZ (a : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1, q.2 + a)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
  have heq : (fun q : ℝ × ℝ ↦ (q.1, q.2 + a)) = fun q ↦ q + ((0 : ℝ), a) := by
    ext q <;> simp
  rw [heq]
  exact (hasFDerivAt_id p).add_const ((0 : ℝ), a)

private lemma hasFDerivAt_rodPot_shift (m a : ℝ) {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ rodPot m (q.1, q.2 + a))
      (partialRho (rodPot m) (p.1, p.2 + a) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialZ (rodPot m) (p.1, p.2 + a) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hp' : (p.1, p.2 + a) ∈ meridionalHalfPlane := hp
  have hfd := (hasFDerivAt_rodPot m hp').comp p (hasFDerivAt_shiftZ a p)
  refine hfd.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    partialRho_rodPot m hp', partialZ_rodPot m hp']

private lemma hasFDerivAt_partialRho_rodPot_shift (m a : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ partialRho (fun r : ℝ × ℝ ↦ rodPot m (r.1, r.2 + a)) q)
      (partialRho (partialRho (rodPot m)) (p.1, p.2 + a) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialRho (partialZ (rodPot m)) (p.1, p.2 + a) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hp' : (p.1, p.2 + a) ∈ meridionalHalfPlane := hp
  have heq : (fun q : ℝ × ℝ ↦ partialRho (fun r : ℝ × ℝ ↦ rodPot m (r.1, r.2 + a)) q) =
      fun q : ℝ × ℝ ↦ partialRho (rodPot m) (q.1, q.2 + a) := by
    ext q; rfl
  rw [heq]
  have hfd := (hasFDerivAt_partialRho_rodPot m hp').comp p (hasFDerivAt_shiftZ a p)
  refine hfd.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    partialRho_partialRho_rodPot m hp', partialRho_partialZ_rodPot m hp']

private lemma hasFDerivAt_partialZ_rodPot_shift (m a : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ partialZ (fun r : ℝ × ℝ ↦ rodPot m (r.1, r.2 + a)) q)
      (partialRho (partialZ (rodPot m)) (p.1, p.2 + a) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialZ (partialZ (rodPot m)) (p.1, p.2 + a) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hp' : (p.1, p.2 + a) ∈ meridionalHalfPlane := hp
  have heq : (fun q : ℝ × ℝ ↦ partialZ (fun r : ℝ × ℝ ↦ rodPot m (r.1, r.2 + a)) q) =
      fun q : ℝ × ℝ ↦ partialZ (rodPot m) (q.1, q.2 + a) := by
    ext q
    rw [partialZ_def, partialZ_def]
    dsimp only
    simpa using deriv_comp_add_const (fun z ↦ rodPot m (q.1, z)) a q.2
  rw [heq]
  have hfd := (hasFDerivAt_partialZ_rodPot m hp').comp p (hasFDerivAt_shiftZ a p)
  refine hfd.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
    partialRho_partialZ_rodPot m hp', partialZ_partialZ_rodPot m hp']

theorem partialRho_rodPot_neg_z {m ρ z : ℝ} (hρ : 0 < ρ) :
    partialRho (rodPot m) (ρ, -z) = partialRho (rodPot m) (ρ, z) := by
  rw [partialRho_def, partialRho_def]
  dsimp only
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [eventually_gt_nhds hρ] with r hr
  exact rodPot_neg_z hr

private lemma rodRPlus_neg_z (m ρ z : ℝ) : rodRPlus m (ρ, -z) = rodRMinus m (ρ, z) := by
  rw [rodRPlus_def, rodRMinus_def]; dsimp only; congr 1; ring

private lemma rodRMinus_neg_z (m ρ z : ℝ) : rodRMinus m (ρ, -z) = rodRPlus m (ρ, z) := by
  rw [rodRPlus_def, rodRMinus_def]; dsimp only; congr 1; ring

theorem partialZ_rodPot_neg_z {m ρ z : ℝ} (hρ : 0 < ρ) :
    partialZ (rodPot m) (ρ, -z) = -partialZ (rodPot m) (ρ, z) := by
  rw [partialZ_rodPot m hρ, partialZ_rodPot m hρ, rodRPlus_neg_z, rodRMinus_neg_z]
  ring

private lemma partialRho_partialRho_rodPot_neg_z {m ρ z : ℝ} (hρ : 0 < ρ) :
    partialRho (partialRho (rodPot m)) (ρ, -z) =
      partialRho (partialRho (rodPot m)) (ρ, z) := by
  rw [partialRho_def, partialRho_def]
  dsimp only
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [eventually_gt_nhds hρ] with r hr
  exact partialRho_rodPot_neg_z hr

private lemma partialZ_partialZ_rodPot_neg_z {m ρ z : ℝ} (hρ : 0 < ρ) :
    partialZ (partialZ (rodPot m)) (ρ, -z) = partialZ (partialZ (rodPot m)) (ρ, z) := by
  rw [partialZ_partialZ_rodPot m hρ, partialZ_partialZ_rodPot m hρ]
  dsimp only
  rw [rodRPlus_neg_z, rodRMinus_neg_z]
  ring

private lemma partialRho_partialZ_rodPot_neg_z {m ρ z : ℝ} (hρ : 0 < ρ) :
    partialRho (partialZ (rodPot m)) (ρ, -z) = -partialRho (partialZ (rodPot m)) (ρ, z) := by
  rw [partialRho_partialZ_rodPot m hρ, partialRho_partialZ_rodPot m hρ]
  dsimp only
  rw [rodRPlus_neg_z, rodRMinus_neg_z]
  ring

private lemma opNorm_fst_snd_le (a b : ℝ) :
    ‖a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ |a| + |b| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, Real.norm_eq_abs]
  calc |a * v.1 + b * v.2| ≤ |a * v.1| + |b * v.2| := abs_add_le _ _
    _ = |a| * |v.1| + |b| * |v.2| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * ‖v‖ + |b| * ‖v‖ := by
        gcongr
        · exact norm_fst_le v
        · exact norm_snd_le v
    _ = (|a| + |b|) * ‖v‖ := by ring

end PeriodicSeriesDef

/-! ### 2. Convergence, $C^2$ Smoothness, and Axisymmetric Harmonicity -/

section SmoothnessAndHarmonicity

theorem summable_periodicRodTerm {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    Summable (fun n : ℕ ↦ periodicRodTerm L m n p) := by
  have hp1 : 0 < p.1 := hp
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * |p.2| + 4 * m + 2) / L)
  rw [← summable_nat_add_iff N₀]
  set C : ℝ := (16 * (8 * m * p.1 ^ 2 + 4 * m ^ 3) + 16 * m * |p.2| ^ 2) / L ^ 3
  refine Summable.of_norm_bounded (summable_inv_nat_add_one_sq C) fun k ↦ ?_
  have hN0_ge : 2 * |p.2| + 4 * m + 2 < ((k + N₀ : ℕ) : ℝ) * L := by
    have hk : (N₀ : ℝ) ≤ ((k + N₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N₀ k
    have h1 := (div_lt_iff₀ hL).mp (hN₀.trans_le hk)
    linarith
  set s : ℝ := ((k + N₀ : ℕ) + 1 : ℝ) * L
  have hs_big : 2 * |p.2| + 4 * m + 2 < s := by
    have hs_gt : ((k + N₀ : ℕ) : ℝ) * L < s := by dsimp [s]; nlinarith
    linarith
  have hs0 : 0 < s := by positivity
  have hw1 : s / 2 ≤ s - p.2 := by linarith [le_abs_self p.2]
  have hw2 : s / 2 ≤ s + p.2 := by linarith [neg_abs_le p.2]
  have hw1m : 2 * m ≤ s - p.2 := by linarith [abs_nonneg p.2, le_abs_self p.2]
  have hw2m : 2 * m ≤ s + p.2 := by linarith [abs_nonneg p.2, neg_abs_le p.2]
  have hsm : 0 < s - p.2 := by linarith
  have hsp : 0 < s + p.2 := by linarith
  have hb1 := abs_rodPot_sub_two_mul_div_le hm hp1 hw1m
  have hb2 := abs_rodPot_sub_two_mul_div_le hm hp1 hw2m
  have hneg : rodPot m (p.1, p.2 - s) = rodPot m (p.1, s - p.2) := by
    rw [← rodPot_neg_z hp1]; congr 1; ext <;> simp
  have hrem : |2 * m / (s - p.2) + 2 * m / (s + p.2) - 4 * m / s| ≤
      16 * m * |p.2| ^ 2 / s ^ 3 := by
    have hid : 2 * m / (s - p.2) + 2 * m / (s + p.2) - 4 * m / s =
        4 * m * p.2 ^ 2 / (s * (s - p.2) * (s + p.2)) := by
      field_simp [hs0.ne', hsm.ne', hsp.ne']
      ring
    have hden : s ^ 3 / 4 ≤ s * (s - p.2) * (s + p.2) := by
      have h12 : (s / 2) * (s / 2) ≤ (s - p.2) * (s + p.2) :=
        mul_le_mul hw1 hw2 (by positivity) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left h12 hs0.le]
    rw [hid, abs_of_nonneg (by positivity),
      div_le_div_iff₀ (by positivity) (pow_pos hs0 3), sq_abs]
    have hmul := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 16 * m * p.2 ^ 2)
    linarith
  have hdecomp : periodicRodTerm L m (k + N₀) p =
      (rodPot m (p.1, s - p.2) - 2 * m / (s - p.2)) +
        (rodPot m (p.1, s + p.2) - 2 * m / (s + p.2)) +
        (2 * m / (s - p.2) + 2 * m / (s + p.2) - 4 * m / s) := by
    rw [periodicRodTerm_def]
    push_cast at hneg ⊢
    rw [show ((k : ℝ) + (N₀ : ℝ) + 1) * L = s by dsimp [s]; push_cast; ring]
    rw [hneg]; ring
  rw [Real.norm_eq_abs, hdecomp]
  have hcube1 : (8 * m * p.1 ^ 2 + 4 * m ^ 3) / (s - p.2) ^ 3 ≤
      8 * (8 * m * p.1 ^ 2 + 4 * m ^ 3) / s ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (pow_pos hs0 3)]
    have h3 : (s / 2) ^ 3 ≤ (s - p.2) ^ 3 := pow_le_pow_left₀ (by positivity) hw1 3
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 8 * (8 * m * p.1 ^ 2 + 4 * m ^ 3))
    linarith
  have hcube2 : (8 * m * p.1 ^ 2 + 4 * m ^ 3) / (s + p.2) ^ 3 ≤
      8 * (8 * m * p.1 ^ 2 + 4 * m ^ 3) / s ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (pow_pos hs0 3)]
    have h3 : (s / 2) ^ 3 ≤ (s + p.2) ^ 3 := pow_le_pow_left₀ (by positivity) hw2 3
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 8 * (8 * m * p.1 ^ 2 + 4 * m ^ 3))
    linarith
  have hle3 : C * L ^ 3 / s ^ 3 ≤ C / ((k : ℝ) + 1) ^ 2 := by
    have hk_le : (k : ℝ) + 1 ≤ ((k + N₀ : ℕ) : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (Nat.le_add_right k N₀) 1
    have hs_ge : ((k : ℝ) + 1) * L ≤ s := by
      dsimp [s]; push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) hL.le
    have hs_ge1 : (k : ℝ) + 1 ≤ s / L := (le_div_iff₀ hL).mpr hs_ge
    have hs2 : ((k : ℝ) + 1) ^ 2 ≤ (s / L) ^ 2 := pow_le_pow_left₀ (by positivity) hs_ge1 2
    have h1 : C * L ^ 3 / s ^ 3 = C / (s / L) ^ 3 := by
      field_simp [hs0.ne', hL.ne']
    have hC0 : 0 ≤ C := by positivity
    rw [h1]
    have hs_geL : L ≤ s := by
      have : 1 * L ≤ ((k : ℝ) + 1) * L := mul_le_mul_of_nonneg_right (by linarith) hL.le
      linarith
    have hsL1 : 1 ≤ s / L := (one_le_div hL).mpr hs_geL
    have hs23 : (s / L) ^ 2 ≤ (s / L) ^ 3 := by nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left (hs2.trans hs23) hC0
  have hCeq : C * L ^ 3 / s ^ 3 =
      (16 * (8 * m * p.1 ^ 2 + 4 * m ^ 3) + 16 * m * |p.2| ^ 2) / s ^ 3 := by
    dsimp [C]; field_simp [hL.ne']
  calc |(rodPot m (p.1, s - p.2) - 2 * m / (s - p.2)) +
          (rodPot m (p.1, s + p.2) - 2 * m / (s + p.2)) +
          (2 * m / (s - p.2) + 2 * m / (s + p.2) - 4 * m / s)|
      ≤ |(rodPot m (p.1, s - p.2) - 2 * m / (s - p.2)) +
            (rodPot m (p.1, s + p.2) - 2 * m / (s + p.2))| +
          |2 * m / (s - p.2) + 2 * m / (s + p.2) - 4 * m / s| := abs_add_le _ _
    _ ≤ |rodPot m (p.1, s - p.2) - 2 * m / (s - p.2)| +
          |rodPot m (p.1, s + p.2) - 2 * m / (s + p.2)| +
          |2 * m / (s - p.2) + 2 * m / (s + p.2) - 4 * m / s| := by
        gcongr; exact abs_add_le _ _
    _ ≤ (8 * (8 * m * p.1 ^ 2 + 4 * m ^ 3) / s ^ 3 +
          8 * (8 * m * p.1 ^ 2 + 4 * m ^ 3) / s ^ 3) + 16 * m * |p.2| ^ 2 / s ^ 3 := by
        gcongr
        · exact hb1.trans hcube1
        · exact hb2.trans hcube2
    _ = C * L ^ 3 / s ^ 3 := by rw [hCeq]; ring
    _ ≤ C / ((k : ℝ) + 1) ^ 2 := hle3

private lemma hasFDerivAt_periodicRodTerm (L m : ℝ) (n : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) :
    HasFDerivAt (periodicRodTerm L m n)
      ((partialRho (rodPot m) (p.1, p.2 - (n + 1 : ℝ) * L) +
          partialRho (rodPot m) (p.1, p.2 + (n + 1 : ℝ) * L)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (partialZ (rodPot m) (p.1, p.2 - (n + 1 : ℝ) * L) +
          partialZ (rodPot m) (p.1, p.2 + (n + 1 : ℝ) * L)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      p := by
  have h1 := hasFDerivAt_rodPot_shift m (-((n + 1 : ℝ) * L)) hp
  have h2 := hasFDerivAt_rodPot_shift m ((n + 1 : ℝ) * L) hp
  have hsub := (h1.fun_add h2).sub_const (4 * m / ((n + 1 : ℝ) * L))
  have hfun : (fun q : ℝ × ℝ ↦
      rodPot m (q.1, q.2 + -((n + 1 : ℝ) * L)) +
        rodPot m (q.1, q.2 + (n + 1 : ℝ) * L) - 4 * m / ((n + 1 : ℝ) * L)) =
      periodicRodTerm L m n := by
    ext q; rw [periodicRodTerm_def]; ring_nf
  rw [hfun] at hsub
  refine hsub.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, sub_eq_add_neg]
  ring

theorem partialRho_periodicRodTerm {L m : ℝ} (n : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) :
    partialRho (periodicRodTerm L m n) p =
      partialRho (rodPot m) (p.1, p.2 - (n + 1 : ℝ) * L) +
        partialRho (rodPot m) (p.1, p.2 + (n + 1 : ℝ) * L) := by
  simpa [partialRho_def] using partialRho_of_hasFDerivAt (hasFDerivAt_periodicRodTerm L m n hp)

theorem partialZ_periodicRodTerm {L m : ℝ} (n : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) :
    partialZ (periodicRodTerm L m n) p =
      partialZ (rodPot m) (p.1, p.2 - (n + 1 : ℝ) * L) +
        partialZ (rodPot m) (p.1, p.2 + (n + 1 : ℝ) * L) := by
  simpa [partialZ_def] using partialZ_of_hasFDerivAt (hasFDerivAt_periodicRodTerm L m n hp)

private lemma hasFDerivAt_partialRho_periodicRodTerm (L m : ℝ) (n : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) :
    HasFDerivAt (partialRho (periodicRodTerm L m n))
      ((partialRho (partialRho (rodPot m)) (p.1, p.2 - (n + 1 : ℝ) * L) +
          partialRho (partialRho (rodPot m)) (p.1, p.2 + (n + 1 : ℝ) * L)) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
        (partialRho (partialZ (rodPot m)) (p.1, p.2 - (n + 1 : ℝ) * L) +
          partialRho (partialZ (rodPot m)) (p.1, p.2 + (n + 1 : ℝ) * L)) •
            ContinuousLinearMap.snd ℝ ℝ ℝ)
      p := by
  have h1 := hasFDerivAt_partialRho_rodPot_shift m (-((n + 1 : ℝ) * L)) hp
  have h2 := hasFDerivAt_partialRho_rodPot_shift m ((n + 1 : ℝ) * L) hp
  have hev : (fun q : ℝ × ℝ ↦
      partialRho (fun r : ℝ × ℝ ↦ rodPot m (r.1, r.2 + -((n + 1 : ℝ) * L))) q +
        partialRho (fun r : ℝ × ℝ ↦ rodPot m (r.1, r.2 + (n + 1 : ℝ) * L)) q) =ᶠ[𝓝 p]
      partialRho (periodicRodTerm L m n) :=
    Filter.eventually_of_mem (isOpen_meridionalHalfPlane.mem_nhds hp) fun q hq ↦ by
      dsimp only
      rw [partialRho_periodicRodTerm n hq, partialRho_def, partialRho_def, partialRho_def,
        partialRho_def]
      dsimp only
      simp [sub_eq_add_neg]
  refine ((h1.fun_add h2).congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, sub_eq_add_neg]
  ring

private lemma hasFDerivAt_partialZ_periodicRodTerm (L m : ℝ) (n : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ meridionalHalfPlane) :
    HasFDerivAt (partialZ (periodicRodTerm L m n))
      ((partialRho (partialZ (rodPot m)) (p.1, p.2 - (n + 1 : ℝ) * L) +
          partialRho (partialZ (rodPot m)) (p.1, p.2 + (n + 1 : ℝ) * L)) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
        (partialZ (partialZ (rodPot m)) (p.1, p.2 - (n + 1 : ℝ) * L) +
          partialZ (partialZ (rodPot m)) (p.1, p.2 + (n + 1 : ℝ) * L)) •
            ContinuousLinearMap.snd ℝ ℝ ℝ)
      p := by
  have h1 := hasFDerivAt_partialZ_rodPot_shift m (-((n + 1 : ℝ) * L)) hp
  have h2 := hasFDerivAt_partialZ_rodPot_shift m ((n + 1 : ℝ) * L) hp
  have hev : (fun q : ℝ × ℝ ↦
      partialZ (fun r : ℝ × ℝ ↦ rodPot m (r.1, r.2 + -((n + 1 : ℝ) * L))) q +
        partialZ (fun r : ℝ × ℝ ↦ rodPot m (r.1, r.2 + (n + 1 : ℝ) * L)) q) =ᶠ[𝓝 p]
      partialZ (periodicRodTerm L m n) :=
    Filter.eventually_of_mem (isOpen_meridionalHalfPlane.mem_nhds hp) fun q hq ↦ by
      dsimp only
      rw [partialZ_periodicRodTerm n hq, partialZ_def, partialZ_def, partialZ_def, partialZ_def]
      dsimp only
      have hd1 : deriv (fun z ↦ rodPot m (q.1, z + -((n + 1 : ℝ) * L))) q.2 =
          deriv (fun z ↦ rodPot m (q.1, z)) (q.2 - (n + 1 : ℝ) * L) := by
        simpa [sub_eq_add_neg] using
          deriv_comp_add_const (fun z ↦ rodPot m (q.1, z)) (-((n + 1 : ℝ) * L)) q.2
      have hd2 : deriv (fun z ↦ rodPot m (q.1, z + (n + 1 : ℝ) * L)) q.2 =
          deriv (fun z ↦ rodPot m (q.1, z)) (q.2 + (n + 1 : ℝ) * L) := by
        simpa using deriv_comp_add_const (fun z ↦ rodPot m (q.1, z)) ((n + 1 : ℝ) * L) q.2
      rw [hd1, hd2]
  refine ((h1.fun_add h2).congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, sub_eq_add_neg]
  ring

private lemma box_shift_ge {Z₀ m s z : ℝ} (hs : 2 * Z₀ + 4 * m + 2 ≤ s) (hz : |z| ≤ Z₀)
    (hm : 0 < m) : s / 2 ≤ s - z - m ∧ s / 2 ≤ s + z - m := by
  have hz1 : -Z₀ ≤ z := (abs_le.mp hz).1
  have hz2 : z ≤ Z₀ := (abs_le.mp hz).2
  exact ⟨by linarith, by linarith⟩

private lemma periodicRod_tail_bounds {m r₂ Z₀ s : ℝ} (hm : 0 < m)
    (hs : 2 * Z₀ + 4 * m + 2 ≤ s) (hs1 : 1 ≤ s) {p : ℝ × ℝ}
    (hp1 : 0 < p.1) (hp1_le : p.1 ≤ r₂) (hp2_le : |p.2| ≤ Z₀) :
    |partialRho (rodPot m) (p.1, p.2 - s) + partialRho (rodPot m) (p.1, p.2 + s)| ≤
        8 * p.1 / s ^ 2 ∧
      |partialZ (rodPot m) (p.1, p.2 - s) + partialZ (rodPot m) (p.1, p.2 + s)| ≤
        16 * m / s ^ 2 ∧
      |partialRho (partialRho (rodPot m)) (p.1, p.2 - s) +
          partialRho (partialRho (rodPot m)) (p.1, p.2 + s)| ≤ 24 / s ^ 2 ∧
      |partialRho (partialZ (rodPot m)) (p.1, p.2 - s) +
          partialRho (partialZ (rodPot m)) (p.1, p.2 + s)| ≤ 32 * r₂ / s ^ 2 ∧
      |partialZ (partialZ (rodPot m)) (p.1, p.2 - s) +
          partialZ (partialZ (rodPot m)) (p.1, p.2 + s)| ≤ 16 / s ^ 2 := by
  have hs0 : 0 < s := by linarith
  obtain ⟨hw1, hw2⟩ := box_shift_ge hs hp2_le hm
  have hr1 : p.2 - s = -(s - p.2) := by ring
  have hρ1 : partialRho (rodPot m) (p.1, p.2 - s) = partialRho (rodPot m) (p.1, s - p.2) := by
    rw [hr1, partialRho_rodPot_neg_z hp1]
  have hz1 : partialZ (rodPot m) (p.1, p.2 - s) = -partialZ (rodPot m) (p.1, s - p.2) := by
    rw [hr1, partialZ_rodPot_neg_z hp1]
  have hρρ1 : partialRho (partialRho (rodPot m)) (p.1, p.2 - s) =
      partialRho (partialRho (rodPot m)) (p.1, s - p.2) := by
    rw [hr1, partialRho_partialRho_rodPot_neg_z hp1]
  have hρz1 : partialRho (partialZ (rodPot m)) (p.1, p.2 - s) =
      -partialRho (partialZ (rodPot m)) (p.1, s - p.2) := by
    rw [hr1, partialRho_partialZ_rodPot_neg_z hp1]
  have hzz1 : partialZ (partialZ (rodPot m)) (p.1, p.2 - s) =
      partialZ (partialZ (rodPot m)) (p.1, s - p.2) := by
    rw [hr1, partialZ_partialZ_rodPot_neg_z hp1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hρ1]
    calc |partialRho (rodPot m) (p.1, s - p.2) + partialRho (rodPot m) (p.1, p.2 + s)|
        ≤ |partialRho (rodPot m) (p.1, s - p.2)| + |partialRho (rodPot m) (p.1, p.2 + s)| :=
          abs_add_le _ _
      _ ≤ 4 * p.1 / s ^ 2 + 4 * p.1 / s ^ 2 :=
          add_le_add (abs_partialRho_rodPot_pos_le hm hp1 hs0 hw1)
            (abs_partialRho_rodPot_pos_le hm hp1 hs0 (by linarith))
      _ = 8 * p.1 / s ^ 2 := by ring
  · rw [hz1]
    calc |-partialZ (rodPot m) (p.1, s - p.2) + partialZ (rodPot m) (p.1, p.2 + s)|
        ≤ |-partialZ (rodPot m) (p.1, s - p.2)| + |partialZ (rodPot m) (p.1, p.2 + s)| :=
          abs_add_le _ _
      _ = |partialZ (rodPot m) (p.1, s - p.2)| + |partialZ (rodPot m) (p.1, p.2 + s)| := by
          rw [abs_neg]
      _ ≤ 8 * m / s ^ 2 + 8 * m / s ^ 2 :=
          add_le_add (abs_partialZ_rodPot_pos_le hm hp1 hs0 hw1)
            (abs_partialZ_rodPot_pos_le hm hp1 hs0 (by linarith))
      _ = 16 * m / s ^ 2 := by ring
  · rw [hρρ1]
    calc |partialRho (partialRho (rodPot m)) (p.1, s - p.2) +
            partialRho (partialRho (rodPot m)) (p.1, p.2 + s)|
        ≤ |partialRho (partialRho (rodPot m)) (p.1, s - p.2)| +
            |partialRho (partialRho (rodPot m)) (p.1, p.2 + s)| := abs_add_le _ _
      _ ≤ 12 / s ^ 2 + 12 / s ^ 2 :=
          add_le_add (abs_partialRho_partialRho_rodPot_pos_le hm hp1 hs0 hw1)
            (abs_partialRho_partialRho_rodPot_pos_le hm hp1 hs0 (by linarith))
      _ = 24 / s ^ 2 := by ring
  · rw [hρz1]
    have hbd1 : |partialRho (partialZ (rodPot m)) (p.1, s - p.2)| ≤ 16 * r₂ / s ^ 2 :=
      (abs_partialRho_partialZ_rodPot_pos_le hm hp1 hs1 hw1).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp1_le (by norm_num))
          (by positivity))
    have hbd2 : |partialRho (partialZ (rodPot m)) (p.1, p.2 + s)| ≤ 16 * r₂ / s ^ 2 :=
      (abs_partialRho_partialZ_rodPot_pos_le hm hp1 hs1 (by linarith)).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp1_le (by norm_num))
          (by positivity))
    calc |-partialRho (partialZ (rodPot m)) (p.1, s - p.2) +
            partialRho (partialZ (rodPot m)) (p.1, p.2 + s)|
        ≤ |-partialRho (partialZ (rodPot m)) (p.1, s - p.2)| +
            |partialRho (partialZ (rodPot m)) (p.1, p.2 + s)| := abs_add_le _ _
      _ = |partialRho (partialZ (rodPot m)) (p.1, s - p.2)| +
            |partialRho (partialZ (rodPot m)) (p.1, p.2 + s)| := by rw [abs_neg]
      _ ≤ 16 * r₂ / s ^ 2 + 16 * r₂ / s ^ 2 := add_le_add hbd1 hbd2
      _ = 32 * r₂ / s ^ 2 := by ring
  · rw [hzz1]
    calc |partialZ (partialZ (rodPot m)) (p.1, s - p.2) +
            partialZ (partialZ (rodPot m)) (p.1, p.2 + s)|
        ≤ |partialZ (partialZ (rodPot m)) (p.1, s - p.2)| +
            |partialZ (partialZ (rodPot m)) (p.1, p.2 + s)| := abs_add_le _ _
      _ ≤ 8 / s ^ 2 + 8 / s ^ 2 :=
          add_le_add (abs_partialZ_partialZ_rodPot_pos_le hm hp1 hs0 hw1)
            (abs_partialZ_partialZ_rodPot_pos_le hm hp1 hs0 (by linarith))
      _ = 16 / s ^ 2 := by ring

private lemma div_s_sq_le {L : ℝ} (hL : 0 < L) {C : ℝ} (hC : 0 ≤ C) (k N₀ : ℕ) :
    C / (((k + N₀ : ℕ) + 1 : ℝ) * L) ^ 2 ≤ (C / L ^ 2) / ((k : ℝ) + 1) ^ 2 := by
  have hk_le : (k : ℝ) + 1 ≤ ((k + N₀ : ℕ) : ℝ) + 1 := by
    exact_mod_cast Nat.add_le_add_right (Nat.le_add_right k N₀) 1
  have h1 : (((k : ℝ) + 1) ^ 2) * L ^ 2 ≤ (((k + N₀ : ℕ) + 1 : ℝ) * L) ^ 2 := by
    have hmul : ((k : ℝ) + 1) * L ≤ ((k + N₀ : ℕ) + 1 : ℝ) * L :=
      mul_le_mul_of_nonneg_right hk_le hL.le
    calc (((k : ℝ) + 1) ^ 2) * L ^ 2 = (((k : ℝ) + 1) * L) ^ 2 := by ring
      _ ≤ (((k + N₀ : ℕ) + 1 : ℝ) * L) ^ 2 := pow_le_pow_left₀ (by positivity) hmul 2
  have heq : (C / L ^ 2) / ((k : ℝ) + 1) ^ 2 = C / ((((k : ℝ) + 1) ^ 2) * L ^ 2) := by
    field_simp [hL.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
  rw [heq]
  exact div_le_div_of_nonneg_left hC (by positivity) h1

private lemma periodicRod_box_derivs {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    {r₁ r₂ Z₀ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hZ₀ : 0 < Z₀) :
    ContDiffOn ℝ 2 (periodicRod L m) (Ioo r₁ r₂ ×ˢ Ioo (-Z₀) Z₀) ∧
      (∀ p ∈ Ioo r₁ r₂ ×ˢ Ioo (-Z₀) Z₀,
        partialRho (periodicRod L m) p =
          partialRho (rodPot m) p + ∑' n : ℕ, partialRho (periodicRodTerm L m n) p ∧
        partialZ (periodicRod L m) p =
          partialZ (rodPot m) p + ∑' n : ℕ, partialZ (periodicRodTerm L m n) p ∧
        IsAxisymmetricHarmonicOn (periodicRod L m) (Ioo r₁ r₂ ×ˢ Ioo (-Z₀) Z₀)) := by
  set B : Set (ℝ × ℝ) := Ioo r₁ r₂ ×ˢ Ioo (-Z₀) Z₀
  have hB_open : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hB_conn : IsPreconnected B :=
    (convex_Ioo r₁ r₂).isPreconnected.prod (convex_Ioo (-Z₀) Z₀).isPreconnected
  have hB_sub : B ⊆ meridionalHalfPlane := fun p hp ↦ hr₁.trans hp.1.1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * Z₀ + 4 * m + 3) / L)
  have hN₀_ge : ∀ k : ℕ, 2 * Z₀ + 4 * m + 3 ≤ ((k + N₀ : ℕ) + 1 : ℝ) * L := fun k ↦ by
    have h1 := (div_lt_iff₀ hL).mp hN₀
    have hk : (N₀ : ℝ) ≤ ((k + N₀ : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.le_add_left N₀ k).trans (Nat.le_succ _)
    have h2 : (N₀ : ℝ) * L ≤ (((k + N₀ : ℕ) : ℝ) + 1) * L :=
      mul_le_mul_of_nonneg_right hk hL.le
    linarith
  have hr₂ : 0 ≤ r₂ := (hr₁.trans hr).le
  let x₀ : ℝ × ℝ := ((r₁ + r₂) / 2, 0)
  have hx₀ : x₀ ∈ B := by
    dsimp [B, x₀]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let u₁ : ℕ → ℝ := fun k ↦ ((8 * r₂ + 16 * m) / L ^ 2) / ((k : ℝ) + 1) ^ 2
  let u₂ : ℕ → ℝ := fun k ↦ ((24 + 32 * r₂) / L ^ 2) / ((k : ℝ) + 1) ^ 2
  let u₃ : ℕ → ℝ := fun k ↦ ((32 * r₂ + 16) / L ^ 2) / ((k : ℝ) + 1) ^ 2
  have hu₁ : Summable u₁ := summable_inv_nat_add_one_sq ((8 * r₂ + 16 * m) / L ^ 2)
  have hu₂ : Summable u₂ := summable_inv_nat_add_one_sq ((24 + 32 * r₂) / L ^ 2)
  have hu₃ : Summable u₃ := summable_inv_nat_add_one_sq ((32 * r₂ + 16) / L ^ 2)
  have hb_all : ∀ k : ℕ, ∀ p ∈ B,
      let s := ((k + N₀ : ℕ) + 1 : ℝ) * L
      |partialRho (periodicRodTerm L m (k + N₀)) p| ≤ 8 * r₂ / s ^ 2 ∧
      |partialZ (periodicRodTerm L m (k + N₀)) p| ≤ 16 * m / s ^ 2 ∧
      |partialRho (partialRho (periodicRodTerm L m (k + N₀))) p| ≤ 24 / s ^ 2 ∧
      |partialRho (partialZ (periodicRodTerm L m (k + N₀))) p| ≤ 32 * r₂ / s ^ 2 ∧
      |partialZ (partialZ (periodicRodTerm L m (k + N₀))) p| ≤ 16 / s ^ 2 := by
    intro k p hp
    have hs_big := hN₀_ge k
    have hs1 : 1 ≤ ((k + N₀ : ℕ) + 1 : ℝ) * L := by linarith
    have hp1 : 0 < p.1 := hB_sub hp
    have hp1_le : p.1 ≤ r₂ := hp.1.2.le
    have hp2_le : |p.2| ≤ Z₀ := abs_le.mpr ⟨hp.2.1.le, hp.2.2.le⟩
    have htb := periodicRod_tail_bounds hm (by linarith : 2 * Z₀ + 4 * m + 2 ≤ _) hs1
      hp1 hp1_le hp2_le
    have hρρ_eq : partialRho (partialRho (periodicRodTerm L m (k + N₀))) p =
        partialRho (partialRho (rodPot m)) (p.1, p.2 - ((k + N₀ : ℕ) + 1 : ℝ) * L) +
          partialRho (partialRho (rodPot m)) (p.1, p.2 + ((k + N₀ : ℕ) + 1 : ℝ) * L) := by
      simpa [partialRho_def] using
        partialRho_of_hasFDerivAt (hasFDerivAt_partialRho_periodicRodTerm L m (k + N₀) (hB_sub hp))
    have hρz_eq : partialRho (partialZ (periodicRodTerm L m (k + N₀))) p =
        partialRho (partialZ (rodPot m)) (p.1, p.2 - ((k + N₀ : ℕ) + 1 : ℝ) * L) +
          partialRho (partialZ (rodPot m)) (p.1, p.2 + ((k + N₀ : ℕ) + 1 : ℝ) * L) := by
      simpa [partialRho_def] using
        partialRho_of_hasFDerivAt (hasFDerivAt_partialZ_periodicRodTerm L m (k + N₀) (hB_sub hp))
    have hzz_eq : partialZ (partialZ (periodicRodTerm L m (k + N₀))) p =
        partialZ (partialZ (rodPot m)) (p.1, p.2 - ((k + N₀ : ℕ) + 1 : ℝ) * L) +
          partialZ (partialZ (rodPot m)) (p.1, p.2 + ((k + N₀ : ℕ) + 1 : ℝ) * L) := by
      simpa [partialZ_def] using
        partialZ_of_hasFDerivAt (hasFDerivAt_partialZ_periodicRodTerm L m (k + N₀) (hB_sub hp))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [partialRho_periodicRodTerm (k + N₀) (hB_sub hp)]
      exact htb.1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp1_le (by norm_num))
        (by positivity))
    · rw [partialZ_periodicRodTerm (k + N₀) (hB_sub hp)]; exact htb.2.1
    · rw [hρρ_eq]; exact htb.2.2.1
    · rw [hρz_eq]; exact htb.2.2.2.1
    · rw [hzz_eq]; exact htb.2.2.2.2
  have hsum_term : ∀ p ∈ B, Summable fun n : ℕ ↦ periodicRodTerm L m n p :=
    fun p hp ↦ summable_periodicRodTerm hL hm (hB_sub hp)
  have hfd_tail : ∀ p ∈ B,
      HasFDerivAt (fun q : ℝ × ℝ ↦ ∑' k : ℕ, periodicRodTerm L m (k + N₀) q)
        (∑' k : ℕ,
          (partialRho (periodicRodTerm L m (k + N₀)) p • ContinuousLinearMap.fst ℝ ℝ ℝ +
            partialZ (periodicRodTerm L m (k + N₀)) p • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    intro p hp
    refine hasFDerivAt_tsum_of_isPreconnected
      (f := fun k q ↦ periodicRodTerm L m (k + N₀) q)
      (f' := fun k q ↦ partialRho (periodicRodTerm L m (k + N₀)) q • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialZ (periodicRodTerm L m (k + N₀)) q • ContinuousLinearMap.snd ℝ ℝ ℝ)
      hu₁ hB_open hB_conn ?_ ?_ hx₀ ?_ hp
    · intro k q hq
      have hq' := hB_sub hq
      simpa [partialRho_periodicRodTerm (k + N₀) hq', partialZ_periodicRodTerm (k + N₀) hq']
        using hasFDerivAt_periodicRodTerm L m (k + N₀) hq'
    · intro k q hq
      have hb := hb_all k q hq
      have hn : ‖partialRho (periodicRodTerm L m (k + N₀)) q • ContinuousLinearMap.fst ℝ ℝ ℝ +
            partialZ (periodicRodTerm L m (k + N₀)) q • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤
          (8 * r₂ + 16 * m) / (((k + N₀ : ℕ) + 1 : ℝ) * L) ^ 2 :=
        (opNorm_fst_snd_le _ _).trans (by
          rw [add_div]; exact add_le_add hb.1 hb.2.1)
      exact hn.trans (div_s_sq_le hL (by positivity) k N₀)
    · exact (summable_nat_add_iff N₀).mpr (hsum_term x₀ hx₀)
  have hsum_ρ : ∀ p ∈ B, Summable (fun n : ℕ ↦ partialRho (periodicRodTerm L m n) p) := by
    intro p hp
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_norm_bounded (summable_inv_nat_add_one_sq (8 * r₂ / L ^ 2)) fun k ↦ ?_
    rw [Real.norm_eq_abs]
    exact (hb_all k p hp).1.trans (div_s_sq_le hL (by positivity) k N₀)
  have hsum_z : ∀ p ∈ B, Summable (fun n : ℕ ↦ partialZ (periodicRodTerm L m n) p) := by
    intro p hp
    rw [← summable_nat_add_iff N₀]
    refine Summable.of_norm_bounded (summable_inv_nat_add_one_sq (16 * m / L ^ 2)) fun k ↦ ?_
    rw [Real.norm_eq_abs]
    exact (hb_all k p hp).2.1.trans (div_s_sq_le hL (by positivity) k N₀)
  have hhead_fd : ∀ p ∈ B,
      HasFDerivAt (fun q : ℝ × ℝ ↦ rodPot m q + ∑ n ∈ Finset.range N₀, periodicRodTerm L m n q)
        ((partialRho (rodPot m) p +
            ∑ n ∈ Finset.range N₀, partialRho (periodicRodTerm L m n) p) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          (partialZ (rodPot m) p +
            ∑ n ∈ Finset.range N₀, partialZ (periodicRodTerm L m n) p) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p hp
    have hp' := hB_sub hp
    have h0 : HasFDerivAt (rodPot m)
        (partialRho (rodPot m) p • ContinuousLinearMap.fst ℝ ℝ ℝ +
          partialZ (rodPot m) p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      simpa [partialRho_rodPot m hp', partialZ_rodPot m hp'] using hasFDerivAt_rodPot m hp'
    have hs := HasFDerivAt.fun_sum (u := Finset.range N₀)
      (A := fun n q ↦ periodicRodTerm L m n q)
      (A' := fun n ↦ partialRho (periodicRodTerm L m n) p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialZ (periodicRodTerm L m n) p • ContinuousLinearMap.snd ℝ ℝ ℝ)
      fun n _ ↦ by
        simpa [partialRho_periodicRodTerm n hp', partialZ_periodicRodTerm n hp']
          using hasFDerivAt_periodicRodTerm L m n hp'
    refine (h0.fun_add hs).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  have hfull_fd : ∀ p ∈ B,
      HasFDerivAt (periodicRod L m)
        ((partialRho (rodPot m) p + ∑' n : ℕ, partialRho (periodicRodTerm L m n) p) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          (partialZ (rodPot m) p + ∑' n : ℕ, partialZ (periodicRodTerm L m n) p) •
            ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro p hp
    have heq : (fun q : ℝ × ℝ ↦
        (rodPot m q + ∑ n ∈ Finset.range N₀, periodicRodTerm L m n q) +
          ∑' k : ℕ, periodicRodTerm L m (k + N₀) q) =ᶠ[𝓝 p] periodicRod L m :=
      Filter.eventually_of_mem (hB_open.mem_nhds hp) fun q hq ↦ by
        dsimp only
        rw [periodicRod_def, ← (hsum_term q hq).sum_add_tsum_nat_add N₀]
        ring
    refine (((hhead_fd p hp).fun_add (hfd_tail p hp)).congr_of_eventuallyEq
      heq.symm).congr_fderiv ?_
    have hsum_L : Summable (fun k : ℕ ↦
        partialRho (periodicRodTerm L m (k + N₀)) p • ContinuousLinearMap.fst ℝ ℝ ℝ +
          partialZ (periodicRodTerm L m (k + N₀)) p • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
      refine Summable.of_norm_bounded hu₁ fun k ↦ ?_
      have hb := hb_all k p hp
      exact ((opNorm_fst_snd_le _ _).trans
        (by rw [add_div]; exact add_le_add hb.1 hb.2.1)).trans
        (div_s_sq_le hL (by positivity) k N₀)
    have h1 : (∑' k : ℕ,
        (partialRho (periodicRodTerm L m (k + N₀)) p • ContinuousLinearMap.fst ℝ ℝ ℝ +
          partialZ (periodicRodTerm L m (k + N₀)) p • ContinuousLinearMap.snd ℝ ℝ ℝ)) (1, 0) =
        ∑' k : ℕ, partialRho (periodicRodTerm L m (k + N₀)) p := by
      change ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)) (∑' k : ℕ, _) = _
      rw [(ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).map_tsum hsum_L]
      simp
    have h2 : (∑' k : ℕ,
        (partialRho (periodicRodTerm L m (k + N₀)) p • ContinuousLinearMap.fst ℝ ℝ ℝ +
          partialZ (periodicRodTerm L m (k + N₀)) p • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 1) =
        ∑' k : ℕ, partialZ (periodicRodTerm L m (k + N₀)) p := by
      change ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)) (∑' k : ℕ, _) = _
      rw [(ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).map_tsum hsum_L]
      simp
    apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
    have hlin : ∀ Lmap : ℝ × ℝ →L[ℝ] ℝ,
        Lmap (x, y) = x * Lmap (1, 0) + y * Lmap (0, 1) := fun Lmap ↦ by
      have hxy : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      conv_lhs => rw [hxy, Lmap.map_add, Lmap.map_smul, Lmap.map_smul, smul_eq_mul, smul_eq_mul]
    rw [add_apply, hlin, hlin, h1, h2]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
    rw [← (hsum_ρ p hp).sum_add_tsum_nat_add N₀, ← (hsum_z p hp).sum_add_tsum_nat_add N₀]
    ring
  have hρ_eq : ∀ p ∈ B, partialRho (periodicRod L m) p =
      partialRho (rodPot m) p + ∑' n : ℕ, partialRho (periodicRodTerm L m n) p := fun p hp ↦ by
    simpa [partialRho_def] using partialRho_of_hasFDerivAt (hfull_fd p hp)
  have hz_eq : ∀ p ∈ B, partialZ (periodicRod L m) p =
      partialZ (rodPot m) p + ∑' n : ℕ, partialZ (periodicRodTerm L m n) p := fun p hp ↦ by
    simpa [partialZ_def] using partialZ_of_hasFDerivAt (hfull_fd p hp)
  have hfd_tail_ρ : ∀ p ∈ B,
      HasFDerivAt (fun q : ℝ × ℝ ↦ ∑' k : ℕ, partialRho (periodicRodTerm L m (k + N₀)) q)
        (∑' k : ℕ,
          (partialRho (partialRho (periodicRodTerm L m (k + N₀))) p •
              ContinuousLinearMap.fst ℝ ℝ ℝ +
            partialRho (partialZ (periodicRodTerm L m (k + N₀))) p •
              ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    intro p hp
    refine hasFDerivAt_tsum_of_isPreconnected
      (f := fun k q ↦ partialRho (periodicRodTerm L m (k + N₀)) q)
      (f' := fun k q ↦
        partialRho (partialRho (periodicRodTerm L m (k + N₀))) q • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialRho (partialZ (periodicRodTerm L m (k + N₀))) q • ContinuousLinearMap.snd ℝ ℝ ℝ)
      hu₂ hB_open hB_conn ?_ ?_ hx₀ ?_ hp
    · intro k q hq
      have hq' := hB_sub hq
      have hd := hasFDerivAt_partialRho_periodicRodTerm L m (k + N₀) hq'
      have hmix : partialRho (partialZ (rodPot m)) (q.1, q.2 - ((k + N₀ : ℕ) + 1 : ℝ) * L) +
          partialRho (partialZ (rodPot m)) (q.1, q.2 + ((k + N₀ : ℕ) + 1 : ℝ) * L) =
          partialRho (partialZ (periodicRodTerm L m (k + N₀))) q := by
        simpa [partialRho_def] using
          (partialRho_of_hasFDerivAt (hasFDerivAt_partialZ_periodicRodTerm L m (k + N₀) hq')).symm
      have hrr : partialRho (partialRho (rodPot m)) (q.1, q.2 - ((k + N₀ : ℕ) + 1 : ℝ) * L) +
          partialRho (partialRho (rodPot m)) (q.1, q.2 + ((k + N₀ : ℕ) + 1 : ℝ) * L) =
          partialRho (partialRho (periodicRodTerm L m (k + N₀))) q := by
        simpa [partialRho_def] using
          (partialRho_of_hasFDerivAt (hasFDerivAt_partialRho_periodicRodTerm L m (k + N₀) hq')).symm
      rwa [← hmix, ← hrr]
    · intro k q hq
      have hb := hb_all k q hq
      have hn : ‖partialRho (partialRho (periodicRodTerm L m (k + N₀))) q •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          partialRho (partialZ (periodicRodTerm L m (k + N₀))) q •
            ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤
          (24 + 32 * r₂) / (((k + N₀ : ℕ) + 1 : ℝ) * L) ^ 2 :=
        (opNorm_fst_snd_le _ _).trans (by rw [add_div]; exact add_le_add hb.2.2.1 hb.2.2.2.1)
      exact hn.trans (div_s_sq_le hL (by positivity) k N₀)
    · exact (summable_nat_add_iff N₀).mpr (hsum_ρ x₀ hx₀)
  have hfd_tail_z : ∀ p ∈ B,
      HasFDerivAt (fun q : ℝ × ℝ ↦ ∑' k : ℕ, partialZ (periodicRodTerm L m (k + N₀)) q)
        (∑' k : ℕ,
          (partialRho (partialZ (periodicRodTerm L m (k + N₀))) p •
              ContinuousLinearMap.fst ℝ ℝ ℝ +
            partialZ (partialZ (periodicRodTerm L m (k + N₀))) p •
              ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
    intro p hp
    refine hasFDerivAt_tsum_of_isPreconnected
      (f := fun k q ↦ partialZ (periodicRodTerm L m (k + N₀)) q)
      (f' := fun k q ↦
        partialRho (partialZ (periodicRodTerm L m (k + N₀))) q • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialZ (partialZ (periodicRodTerm L m (k + N₀))) q • ContinuousLinearMap.snd ℝ ℝ ℝ)
      hu₃ hB_open hB_conn ?_ ?_ hx₀ ?_ hp
    · intro k q hq
      have hq' := hB_sub hq
      have hd := hasFDerivAt_partialZ_periodicRodTerm L m (k + N₀) hq'
      have hrz : partialRho (partialZ (rodPot m)) (q.1, q.2 - ((k + N₀ : ℕ) + 1 : ℝ) * L) +
          partialRho (partialZ (rodPot m)) (q.1, q.2 + ((k + N₀ : ℕ) + 1 : ℝ) * L) =
          partialRho (partialZ (periodicRodTerm L m (k + N₀))) q := by
        simpa [partialRho_def] using
          (partialRho_of_hasFDerivAt (hasFDerivAt_partialZ_periodicRodTerm L m (k + N₀) hq')).symm
      have hzz : partialZ (partialZ (rodPot m)) (q.1, q.2 - ((k + N₀ : ℕ) + 1 : ℝ) * L) +
          partialZ (partialZ (rodPot m)) (q.1, q.2 + ((k + N₀ : ℕ) + 1 : ℝ) * L) =
          partialZ (partialZ (periodicRodTerm L m (k + N₀))) q := by
        simpa [partialZ_def] using
          (partialZ_of_hasFDerivAt (hasFDerivAt_partialZ_periodicRodTerm L m (k + N₀) hq')).symm
      rwa [← hrz, ← hzz]
    · intro k q hq
      have hb := hb_all k q hq
      have hn : ‖partialRho (partialZ (periodicRodTerm L m (k + N₀))) q •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          partialZ (partialZ (periodicRodTerm L m (k + N₀))) q •
            ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤
          (32 * r₂ + 16) / (((k + N₀ : ℕ) + 1 : ℝ) * L) ^ 2 :=
        (opNorm_fst_snd_le _ _).trans (by rw [add_div]; exact add_le_add hb.2.2.2.1 hb.2.2.2.2)
      exact hn.trans (div_s_sq_le hL (by positivity) k N₀)
    · exact (summable_nat_add_iff N₀).mpr (hsum_z x₀ hx₀)
  have hrod3 : ContDiffOn ℝ (((1 : WithTop ℕ∞) + 1) + 1) (rodPot m) meridionalHalfPlane :=
    contDiffOn_rodPot m (((1 : WithTop ℕ∞) + 1) + 1)
  have hrod_ρ_cd2 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1)
      (_root_.partialFst (rodPot m)) meridionalHalfPlane :=
    hrod3.partialFst isOpen_meridionalHalfPlane
  have hrod_z_cd2 : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1)
      (_root_.partialSnd (rodPot m)) meridionalHalfPlane :=
    hrod3.partialSnd isOpen_meridionalHalfPlane
  have hrod_ρρ_cont : ContinuousOn (partialRho (partialRho (rodPot m))) meridionalHalfPlane :=
    (hrod_ρ_cd2.partialFst isOpen_meridionalHalfPlane).continuousOn
  have hrod_ρz_cont : ContinuousOn (partialRho (partialZ (rodPot m))) meridionalHalfPlane :=
    (hrod_z_cd2.partialFst isOpen_meridionalHalfPlane).continuousOn
  have hrod_zz_cont : ContinuousOn (partialZ (partialZ (rodPot m))) meridionalHalfPlane :=
    (hrod_z_cd2.partialSnd isOpen_meridionalHalfPlane).continuousOn
  have hshift_cont : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f meridionalHalfPlane → ∀ a : ℝ,
      ContinuousOn (fun q : ℝ × ℝ ↦ f (q.1, q.2 + a)) B := fun hf a ↦
    hf.comp (continuousOn_fst.prodMk (continuousOn_snd.add continuousOn_const))
      fun q hq ↦ (mem_meridionalHalfPlane_iff (q.1, q.2 + a)).mpr
        ((mem_meridionalHalfPlane_iff q).mp (hB_sub hq))
  have hcd_tail_ρ_deriv : ContinuousOn (fun p ↦
      ∑' k : ℕ, (partialRho (partialRho (periodicRodTerm L m (k + N₀))) p •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialRho (partialZ (periodicRodTerm L m (k + N₀))) p •
          ContinuousLinearMap.snd ℝ ℝ ℝ)) B := by
    refine continuousOn_tsum (fun k ↦ ?_) hu₂ fun k q hq ↦ ?_
    · have hc1 : ContinuousOn (fun q ↦ partialRho (partialRho (periodicRodTerm L m (k + N₀))) q)
          B := by
        refine ((hshift_cont hrod_ρρ_cont (-(((k + N₀ : ℕ) + 1 : ℝ) * L))).add
          (hshift_cont hrod_ρρ_cont (((k + N₀ : ℕ) + 1 : ℝ) * L))).congr fun q hq ↦ ?_
        have ht := partialRho_of_hasFDerivAt
          (hasFDerivAt_partialRho_periodicRodTerm L m (k + N₀) (hB_sub hq))
        rw [partialRho_def] at ht
        simpa [partialRho_def, sub_eq_add_neg] using ht
      have hc2 : ContinuousOn (fun q ↦ partialRho (partialZ (periodicRodTerm L m (k + N₀))) q)
          B := by
        refine ((hshift_cont hrod_ρz_cont (-(((k + N₀ : ℕ) + 1 : ℝ) * L))).add
          (hshift_cont hrod_ρz_cont (((k + N₀ : ℕ) + 1 : ℝ) * L))).congr fun q hq ↦ ?_
        have ht := partialRho_of_hasFDerivAt
          (hasFDerivAt_partialZ_periodicRodTerm L m (k + N₀) (hB_sub hq))
        rw [partialRho_def] at ht
        simpa [partialRho_def, sub_eq_add_neg] using ht
      exact (hc1.smul continuousOn_const).add (hc2.smul continuousOn_const)
    · have hb := hb_all k q hq
      exact ((opNorm_fst_snd_le _ _).trans
        (by rw [add_div]; exact add_le_add hb.2.2.1 hb.2.2.2.1)).trans
          (div_s_sq_le hL (by positivity) k N₀)
  have hcd_tail_z_deriv : ContinuousOn (fun p ↦
      ∑' k : ℕ, (partialRho (partialZ (periodicRodTerm L m (k + N₀))) p •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialZ (partialZ (periodicRodTerm L m (k + N₀))) p •
          ContinuousLinearMap.snd ℝ ℝ ℝ)) B := by
    refine continuousOn_tsum (fun k ↦ ?_) hu₃ fun k q hq ↦ ?_
    · have hc1 : ContinuousOn (fun q ↦ partialRho (partialZ (periodicRodTerm L m (k + N₀))) q)
          B := by
        refine ((hshift_cont hrod_ρz_cont (-(((k + N₀ : ℕ) + 1 : ℝ) * L))).add
          (hshift_cont hrod_ρz_cont (((k + N₀ : ℕ) + 1 : ℝ) * L))).congr fun q hq ↦ ?_
        have ht := partialRho_of_hasFDerivAt
          (hasFDerivAt_partialZ_periodicRodTerm L m (k + N₀) (hB_sub hq))
        rw [partialRho_def] at ht
        simpa [partialRho_def, sub_eq_add_neg] using ht
      have hc2 : ContinuousOn (fun q ↦ partialZ (partialZ (periodicRodTerm L m (k + N₀))) q)
          B := by
        refine ((hshift_cont hrod_zz_cont (-(((k + N₀ : ℕ) + 1 : ℝ) * L))).add
          (hshift_cont hrod_zz_cont (((k + N₀ : ℕ) + 1 : ℝ) * L))).congr fun q hq ↦ ?_
        have ht := partialZ_of_hasFDerivAt
          (hasFDerivAt_partialZ_periodicRodTerm L m (k + N₀) (hB_sub hq))
        rw [partialZ_def] at ht
        simpa [partialZ_def, sub_eq_add_neg] using ht
      exact (hc1.smul continuousOn_const).add (hc2.smul continuousOn_const)
    · have hb := hb_all k q hq
      exact ((opNorm_fst_snd_le _ _).trans
        (by rw [add_div]; exact add_le_add hb.2.2.2.1 hb.2.2.2.2)).trans
          (div_s_sq_le hL (by positivity) k N₀)
  have hcd_tail_ρ : ContDiffOn ℝ 1
      (fun q : ℝ × ℝ ↦ ∑' k : ℕ, partialRho (periodicRodTerm L m (k + N₀)) q) B := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen hB_open]
    refine ⟨fun p hp ↦ (hfd_tail_ρ p hp).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_zero]
    exact hcd_tail_ρ_deriv.congr fun p hp ↦ (hfd_tail_ρ p hp).fderiv
  have hcd_tail_z : ContDiffOn ℝ 1
      (fun q : ℝ × ℝ ↦ ∑' k : ℕ, partialZ (periodicRodTerm L m (k + N₀)) q) B := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen hB_open]
    refine ⟨fun p hp ↦ (hfd_tail_z p hp).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_zero]
    exact hcd_tail_z_deriv.congr fun p hp ↦ (hfd_tail_z p hp).fderiv
  have hcd_term : ∀ n : ℕ, ContDiffOn ℝ 2 (periodicRodTerm L m n) B := fun n ↦ by
    have hsub1 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ rodPot m (q.1, q.2 - (n + 1 : ℝ) * L)) B :=
      (contDiffOn_rodPot m 2).comp (contDiffOn_fst.prodMk (contDiffOn_snd.sub contDiffOn_const))
        fun q hq ↦ (mem_meridionalHalfPlane_iff (q.1, q.2 - (n + 1 : ℝ) * L)).mpr
          ((mem_meridionalHalfPlane_iff q).mp (hB_sub hq))
    have hsub2 : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ rodPot m (q.1, q.2 + (n + 1 : ℝ) * L)) B :=
      (contDiffOn_rodPot m 2).comp (contDiffOn_fst.prodMk (contDiffOn_snd.add contDiffOn_const))
        fun q hq ↦ (mem_meridionalHalfPlane_iff (q.1, q.2 + (n + 1 : ℝ) * L)).mpr
          ((mem_meridionalHalfPlane_iff q).mp (hB_sub hq))
    exact (hsub1.add hsub2).sub contDiffOn_const
  have hcd_head : ContDiffOn ℝ 2
      (fun q : ℝ × ℝ ↦ rodPot m q + ∑ n ∈ Finset.range N₀, periodicRodTerm L m n q) B :=
    ((contDiffOn_rodPot m 2).mono hB_sub).add (ContDiffOn.sum fun n _ ↦ hcd_term n)
  have hcd_head_succ : ContDiffOn ℝ ((1 : WithTop ℕ∞) + 1)
      (fun q : ℝ × ℝ ↦ rodPot m q + ∑ n ∈ Finset.range N₀, periodicRodTerm L m n q) B := by
    rw [show ((1 : WithTop ℕ∞) + 1) = 2 by rfl]
    exact hcd_head
  have hhead_ρ_eq : ∀ p ∈ B, partialRho (fun q ↦ rodPot m q +
        ∑ n ∈ Finset.range N₀, periodicRodTerm L m n q) p =
      partialRho (rodPot m) p + ∑ n ∈ Finset.range N₀, partialRho (periodicRodTerm L m n) p :=
    fun p hp ↦ by simpa [partialRho_def] using partialRho_of_hasFDerivAt (hhead_fd p hp)
  have hhead_z_eq : ∀ p ∈ B, partialZ (fun q ↦ rodPot m q +
        ∑ n ∈ Finset.range N₀, periodicRodTerm L m n q) p =
      partialZ (rodPot m) p + ∑ n ∈ Finset.range N₀, partialZ (periodicRodTerm L m n) p :=
    fun p hp ↦ by simpa [partialZ_def] using partialZ_of_hasFDerivAt (hhead_fd p hp)
  have hρ_cd : ContDiffOn ℝ 1 (partialRho (periodicRod L m)) B := by
    have hhead_ρ_cd : ContDiffOn ℝ 1
        (_root_.partialFst (fun q : ℝ × ℝ ↦
          rodPot m q + ∑ n ∈ Finset.range N₀, periodicRodTerm L m n q)) B :=
      hcd_head_succ.partialFst hB_open
    refine (hhead_ρ_cd.add hcd_tail_ρ).congr fun p hp ↦ ?_
    change partialRho (periodicRod L m) p =
      partialRho (fun q ↦ rodPot m q + ∑ n ∈ Finset.range N₀, periodicRodTerm L m n q) p +
        ∑' k : ℕ, partialRho (periodicRodTerm L m (k + N₀)) p
    rw [hρ_eq p hp, hhead_ρ_eq p hp, ← (hsum_ρ p hp).sum_add_tsum_nat_add N₀]
    ring
  have hz_cd : ContDiffOn ℝ 1 (partialZ (periodicRod L m)) B := by
    have hhead_z_cd : ContDiffOn ℝ 1
        (_root_.partialSnd (fun q : ℝ × ℝ ↦
          rodPot m q + ∑ n ∈ Finset.range N₀, periodicRodTerm L m n q)) B :=
      hcd_head_succ.partialSnd hB_open
    refine (hhead_z_cd.add hcd_tail_z).congr fun p hp ↦ ?_
    change partialZ (periodicRod L m) p =
      partialZ (fun q ↦ rodPot m q + ∑ n ∈ Finset.range N₀, periodicRodTerm L m n q) p +
        ∑' k : ℕ, partialZ (periodicRodTerm L m (k + N₀)) p
    rw [hz_eq p hp, hhead_z_eq p hp, ← (hsum_z p hp).sum_add_tsum_nat_add N₀]
    ring
  have hcd2 : ContDiffOn ℝ 2 (periodicRod L m) B := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen hB_open]
    refine ⟨fun p hp ↦ (hfull_fd p hp).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    exact ((hρ_cd.smul (contDiffOn_const (c := ContinuousLinearMap.fst ℝ ℝ ℝ))).add
      (hz_cd.smul (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ ℝ)))).congr fun p hp ↦ by
        rw [(hfull_fd p hp).fderiv]
        exact congrArg₂ (· + ·) (congrArg (· • _) (hρ_eq p hp).symm)
          (congrArg (· • _) (hz_eq p hp).symm)
  refine ⟨hcd2, fun p hp ↦ ⟨hρ_eq p hp, hz_eq p hp, fun q hq ↦ ?_⟩⟩
  have hsum_Lρ : Summable (fun k : ℕ ↦
      partialRho (partialRho (periodicRodTerm L m (k + N₀))) q • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialRho (partialZ (periodicRodTerm L m (k + N₀))) q •
          ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    refine Summable.of_norm_bounded hu₂ fun k ↦ ?_
    have hb := hb_all k q hq
    exact ((opNorm_fst_snd_le _ _).trans
      (by rw [add_div]; exact add_le_add hb.2.2.1 hb.2.2.2.1)).trans
      (div_s_sq_le hL (by positivity) k N₀)
  have hsum_Lz : Summable (fun k : ℕ ↦
      partialRho (partialZ (periodicRodTerm L m (k + N₀))) q • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialZ (partialZ (periodicRodTerm L m (k + N₀))) q •
          ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    refine Summable.of_norm_bounded hu₃ fun k ↦ ?_
    have hb := hb_all k q hq
    exact ((opNorm_fst_snd_le _ _).trans
      (by rw [add_div]; exact add_le_add hb.2.2.2.1 hb.2.2.2.2)).trans
        (div_s_sq_le hL (by positivity) k N₀)
  have hsum_ρρ : Summable (fun k : ℕ ↦
      partialRho (partialRho (periodicRodTerm L m (k + N₀))) q) := by
    refine Summable.of_norm_bounded (summable_inv_nat_add_one_sq (24 / L ^ 2)) fun k ↦ ?_
    rw [Real.norm_eq_abs]
    exact (hb_all k q hq).2.2.1.trans (div_s_sq_le hL (by positivity) k N₀)
  have hsum_zz : Summable (fun k : ℕ ↦
      partialZ (partialZ (periodicRodTerm L m (k + N₀))) q) := by
    refine Summable.of_norm_bounded (summable_inv_nat_add_one_sq (16 / L ^ 2)) fun k ↦ ?_
    rw [Real.norm_eq_abs]
    exact (hb_all k q hq).2.2.2.2.trans (div_s_sq_le hL (by positivity) k N₀)
  have hρρ_tail : partialRho (fun r ↦ ∑' k : ℕ, partialRho (periodicRodTerm L m (k + N₀)) r) q =
      ∑' k : ℕ, partialRho (partialRho (periodicRodTerm L m (k + N₀))) q := by
    rw [partialRho_def]
    change _root_.partialFst (fun r ↦ ∑' k : ℕ, partialRho (periodicRodTerm L m (k + N₀)) r) q = _
    rw [(hfd_tail_ρ q hq).partialFst_eq]
    change ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)) (∑' k : ℕ, _) = _
    rw [(ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).map_tsum hsum_Lρ]
    simp
  have hzz_tail : partialZ (fun r ↦ ∑' k : ℕ, partialZ (periodicRodTerm L m (k + N₀)) r) q =
      ∑' k : ℕ, partialZ (partialZ (periodicRodTerm L m (k + N₀))) q := by
    rw [partialZ_def]
    change _root_.partialSnd (fun r ↦ ∑' k : ℕ, partialZ (periodicRodTerm L m (k + N₀)) r) q = _
    rw [(hfd_tail_z q hq).partialSnd_eq]
    change ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)) (∑' k : ℕ, _) = _
    rw [(ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).map_tsum hsum_Lz]
    simp
  have hρ_congr : partialRho (periodicRod L m) =ᶠ[𝓝 q]
      fun r ↦ partialRho (fun x ↦ rodPot m x + ∑ n ∈ Finset.range N₀, periodicRodTerm L m n x) r +
        ∑' k : ℕ, partialRho (periodicRodTerm L m (k + N₀)) r :=
    Filter.eventually_of_mem (hB_open.mem_nhds hq) fun r hr ↦ by
      dsimp only
      rw [hρ_eq r hr, hhead_ρ_eq r hr, ← (hsum_ρ r hr).sum_add_tsum_nat_add N₀]
      ring
  have hz_congr : partialZ (periodicRod L m) =ᶠ[𝓝 q]
      fun r ↦ partialZ (fun x ↦ rodPot m x + ∑ n ∈ Finset.range N₀, periodicRodTerm L m n x) r +
        ∑' k : ℕ, partialZ (periodicRodTerm L m (k + N₀)) r :=
    Filter.eventually_of_mem (hB_open.mem_nhds hq) fun r hr ↦ by
      dsimp only
      rw [hz_eq r hr, hhead_z_eq r hr, ← (hsum_z r hr).sum_add_tsum_nat_add N₀]
      ring
  have hd_head_ρ : DifferentiableAt ℝ
      (fun x ↦ partialRho (fun y ↦ rodPot m y +
        ∑ n ∈ Finset.range N₀, periodicRodTerm L m n y) (x, q.2)) q.1 :=
    (hcd_head_succ.partialFst hB_open).differentiableAt_fst hB_open le_rfl hq
  have hd_tail_ρ : DifferentiableAt ℝ
      (fun x ↦ ∑' k : ℕ, partialRho (periodicRodTerm L m (k + N₀)) (x, q.2)) q.1 :=
    (hfd_tail_ρ q hq).hasDerivAt_fst.differentiableAt
  have hd_head_z : DifferentiableAt ℝ
      (fun z ↦ partialZ (fun y ↦ rodPot m y +
        ∑ n ∈ Finset.range N₀, periodicRodTerm L m n y) (q.1, z)) q.2 :=
    (hcd_head_succ.partialSnd hB_open).differentiableAt_snd hB_open le_rfl hq
  have hd_tail_z : DifferentiableAt ℝ
      (fun z ↦ ∑' k : ℕ, partialZ (periodicRodTerm L m (k + N₀)) (q.1, z)) q.2 :=
    (hfd_tail_z q hq).hasDerivAt_snd.differentiableAt
  have hρρ_full : partialRho (partialRho (periodicRod L m)) q =
      partialRho (partialRho (fun x ↦ rodPot m x +
        ∑ n ∈ Finset.range N₀, periodicRodTerm L m n x)) q +
        ∑' k : ℕ, partialRho (partialRho (periodicRodTerm L m (k + N₀))) q := by
    have ht1 : Tendsto (fun x : ℝ ↦ (x, q.2)) (𝓝 q.1) (𝓝 q) := by
      simpa using (continuous_id.prodMk continuous_const).continuousAt.tendsto
    have hρ_sl : (fun x ↦ partialRho (periodicRod L m) (x, q.2)) =ᶠ[𝓝 q.1]
        fun x ↦ partialRho (fun y ↦ rodPot m y +
          ∑ n ∈ Finset.range N₀, periodicRodTerm L m n y) (x, q.2) +
          ∑' k : ℕ, partialRho (periodicRodTerm L m (k + N₀)) (x, q.2) :=
      hρ_congr.comp_tendsto ht1
    have hcongr1 : partialRho (partialRho (periodicRod L m)) q =
        partialRho (fun r ↦ partialRho (fun y ↦ rodPot m y +
          ∑ n ∈ Finset.range N₀, periodicRodTerm L m n y) r +
          ∑' k : ℕ, partialRho (periodicRodTerm L m (k + N₀)) r) q :=
      hρ_sl.deriv_eq
    rw [hcongr1, partialRho_eq_fst, partialFst_add hd_head_ρ hd_tail_ρ,
      ← partialRho_eq_fst, ← partialRho_eq_fst, hρρ_tail]
  have hzz_full : partialZ (partialZ (periodicRod L m)) q =
      partialZ (partialZ (fun x ↦ rodPot m x +
        ∑ n ∈ Finset.range N₀, periodicRodTerm L m n x)) q +
        ∑' k : ℕ, partialZ (partialZ (periodicRodTerm L m (k + N₀))) q := by
    have ht2 : Tendsto (fun z : ℝ ↦ (q.1, z)) (𝓝 q.2) (𝓝 q) := by
      simpa using (continuous_const.prodMk continuous_id).continuousAt.tendsto
    have hz_sl : (fun z ↦ partialZ (periodicRod L m) (q.1, z)) =ᶠ[𝓝 q.2]
        fun z ↦ partialZ (fun y ↦ rodPot m y +
          ∑ n ∈ Finset.range N₀, periodicRodTerm L m n y) (q.1, z) +
          ∑' k : ℕ, partialZ (periodicRodTerm L m (k + N₀)) (q.1, z) :=
      hz_congr.comp_tendsto ht2
    have hcongr2 : partialZ (partialZ (periodicRod L m)) q =
        partialZ (fun r ↦ partialZ (fun y ↦ rodPot m y +
          ∑ n ∈ Finset.range N₀, periodicRodTerm L m n y) r +
          ∑' k : ℕ, partialZ (periodicRodTerm L m (k + N₀)) r) q :=
      hz_sl.deriv_eq
    rw [hcongr2, partialZ_eq_snd, partialSnd_add hd_head_z hd_tail_z,
      ← partialZ_eq_snd, ← partialZ_eq_snd, hzz_tail]
  have hterm_harm_on : ∀ n : ℕ, IsAxisymmetricHarmonicOn (periodicRodTerm L m n) B := by
    intro n r hr
    have hr' := hB_sub hr
    have hρρ_n : partialRho (partialRho (periodicRodTerm L m n)) r =
        partialRho (partialRho (rodPot m)) (r.1, r.2 - (n + 1 : ℝ) * L) +
          partialRho (partialRho (rodPot m)) (r.1, r.2 + (n + 1 : ℝ) * L) := by
      simpa [partialRho_def] using
        partialRho_of_hasFDerivAt (hasFDerivAt_partialRho_periodicRodTerm L m n hr')
    have hzz_n : partialZ (partialZ (periodicRodTerm L m n)) r =
        partialZ (partialZ (rodPot m)) (r.1, r.2 - (n + 1 : ℝ) * L) +
          partialZ (partialZ (rodPot m)) (r.1, r.2 + (n + 1 : ℝ) * L) := by
      simpa [partialZ_def] using
        partialZ_of_hasFDerivAt (hasFDerivAt_partialZ_periodicRodTerm L m n hr')
    have h1 := isAxisymmetricHarmonicOn_rodPot m (r.1, r.2 - (n + 1 : ℝ) * L) hr'
    have h2 := isAxisymmetricHarmonicOn_rodPot m (r.1, r.2 + (n + 1 : ℝ) * L) hr'
    rw [axisymmetricLaplacian_def] at h1 h2 ⊢
    rw [hρρ_n, partialRho_periodicRodTerm n hr', hzz_n, add_div]
    dsimp only at h1 h2
    linarith
  have hterm_harm : ∀ n : ℕ, axisymmetricLaplacian (periodicRodTerm L m n) q = 0 :=
    fun n ↦ hterm_harm_on n q hq
  have hhead_harm : axisymmetricLaplacian (fun x ↦ rodPot m x +
      ∑ n ∈ Finset.range N₀, periodicRodTerm L m n x) q = 0 := by
    have hq' := hB_sub hq
    have h0 := isAxisymmetricHarmonicOn_rodPot m q hq'
    have hs : IsAxisymmetricHarmonicOn
        (fun x ↦ ∑ n ∈ Finset.range N₀, periodicRodTerm L m n x) B :=
      IsAxisymmetricHarmonicOn.sum (fun n _ r hr ↦ (hcd_term n).contDiffAt
        (hB_open.mem_nhds hr)) (fun n _ ↦ hterm_harm_on n)
    have h0cd : ContDiffAt ℝ 2 (rodPot m) q := (contDiffOn_rodPot m 2).contDiffAt
      (isOpen_meridionalHalfPlane.mem_nhds hq')
    have hscd : ContDiffAt ℝ 2 (fun x ↦ ∑ n ∈ Finset.range N₀, periodicRodTerm L m n x) q :=
      (ContDiffOn.sum fun n _ ↦ hcd_term n).contDiffAt (hB_open.mem_nhds hq)
    change axisymmetricLaplacian
      (rodPot m + fun x ↦ ∑ n ∈ Finset.range N₀, periodicRodTerm L m n x) q = 0
    rw [axisymmetricLaplacian_add h0cd hscd, h0, hs q hq, add_zero]
  have hsum_ρ_tail : Summable (fun k : ℕ ↦ partialRho (periodicRodTerm L m (k + N₀)) q / q.1) :=
    ((summable_nat_add_iff N₀).mpr (hsum_ρ q hq)).div_const q.1
  have hsum_all : ∑' k : ℕ, axisymmetricLaplacian (periodicRodTerm L m (k + N₀)) q =
      (∑' k : ℕ, partialRho (partialRho (periodicRodTerm L m (k + N₀))) q) +
        (∑' k : ℕ, partialRho (periodicRodTerm L m (k + N₀)) q / q.1) +
        (∑' k : ℕ, partialZ (partialZ (periodicRodTerm L m (k + N₀))) q) := by
    rw [← hsum_ρρ.tsum_add hsum_ρ_tail, ← (hsum_ρρ.add hsum_ρ_tail).tsum_add hsum_zz]
    refine tsum_congr fun k ↦ ?_
    rw [axisymmetricLaplacian_def]
  have htail_eq0 : (∑' k : ℕ, partialRho (partialRho (periodicRodTerm L m (k + N₀))) q) +
      (∑' k : ℕ, partialRho (periodicRodTerm L m (k + N₀)) q) / q.1 +
      (∑' k : ℕ, partialZ (partialZ (periodicRodTerm L m (k + N₀))) q) = 0 := by
    rw [← tsum_div_const, ← hsum_all]
    simp [hterm_harm]
  have hρ_split : partialRho (periodicRod L m) q =
      partialRho (fun x ↦ rodPot m x + ∑ n ∈ Finset.range N₀, periodicRodTerm L m n x) q +
      ∑' k : ℕ, partialRho (periodicRodTerm L m (k + N₀)) q := by
    rw [hρ_eq q hq, ← (hsum_ρ q hq).sum_add_tsum_nat_add N₀, ← add_assoc, ← hhead_ρ_eq q hq]
  rw [axisymmetricLaplacian_def, hρρ_full, hzz_full, hρ_split, add_div]
  rw [axisymmetricLaplacian_def] at hhead_harm
  linarith [htail_eq0, hhead_harm]
where
  partialRho_eq_fst (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : partialRho f p = _root_.partialFst f p := rfl
  partialZ_eq_snd (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : partialZ f p = _root_.partialSnd f p := rfl

private lemma mem_periodicRod_box (p : ℝ × ℝ) (hp : 0 < p.1) :
    p ∈ Ioo (p.1 / 2) (p.1 + 1) ×ˢ Ioo (-(|p.2| + 1)) (|p.2| + 1) :=
  ⟨⟨half_lt_self hp, lt_add_one p.1⟩,
    ⟨by linarith [neg_abs_le p.2], by linarith [le_abs_self p.2]⟩⟩

theorem contDiffOn_periodicRod {L m : ℝ} (hL : 0 < L) (hm : 0 < m) :
    ContDiffOn ℝ 2 (periodicRod L m) meridionalHalfPlane := fun p hp ↦ by
  have hp0 : 0 < p.1 := hp
  obtain ⟨hcd, _⟩ := periodicRod_box_derivs hL hm (half_pos hp0) (by linarith : p.1 / 2 < p.1 + 1)
    (by positivity : 0 < |p.2| + 1)
  exact (hcd.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
    (mem_periodicRod_box p hp0))).contDiffWithinAt

theorem partialRho_periodicRod {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialRho (periodicRod L m) p =
      partialRho (rodPot m) p + ∑' n : ℕ, partialRho (periodicRodTerm L m n) p := by
  have hp0 : 0 < p.1 := hp
  obtain ⟨_, h⟩ := periodicRod_box_derivs hL hm (half_pos hp0) (by linarith : p.1 / 2 < p.1 + 1)
    (by positivity : 0 < |p.2| + 1)
  exact (h p (mem_periodicRod_box p hp0)).1

theorem partialZ_periodicRod {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialZ (periodicRod L m) p =
      partialZ (rodPot m) p + ∑' n : ℕ, partialZ (periodicRodTerm L m n) p := by
  have hp0 : 0 < p.1 := hp
  obtain ⟨_, h⟩ := periodicRod_box_derivs hL hm (half_pos hp0) (by linarith : p.1 / 2 < p.1 + 1)
    (by positivity : 0 < |p.2| + 1)
  exact (h p (mem_periodicRod_box p hp0)).2.1

theorem isAxisymmetricHarmonicOn_periodicRod {L m : ℝ} (hL : 0 < L) (hm : 0 < m) :
    IsAxisymmetricHarmonicOn (periodicRod L m) meridionalHalfPlane := fun p hp ↦ by
  have hp0 : 0 < p.1 := hp
  obtain ⟨_, h⟩ := periodicRod_box_derivs hL hm (half_pos hp0) (by linarith : p.1 / 2 < p.1 + 1)
    (by positivity : 0 < |p.2| + 1)
  exact (h p (mem_periodicRod_box p hp0)).2.2 p (mem_periodicRod_box p hp0)

end SmoothnessAndHarmonicity

end Papers.arxiv_2602_22501

end



