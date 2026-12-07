module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debashis Guha, "Consolidation-Expansion
   Operator Mechanics:A Unified Framework for Adaptive Learning", arXiv:2605.09968 (v2),
   https://arxiv.org/abs/2605.09968v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2605_09968.NonVacuity

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consolidation-Expansion Operator Mechanics: Errata Counterexamples

This module provides compiling Lean 4 counterexamples for the stopping and effective-equilibrium
statement discrepancies documented in `README.md#formalization-notes` for `arXiv:2605.09968v2`
(Debashis Guha, *"Consolidation-Expansion Operator Mechanics: A Unified Framework for Adaptive
Learning"*), inside `namespace Papers.arxiv_2605_09968`.

## Main declarations

- `bumpCutoff`, `bumpCutoff_nonneg`, `bumpCutoff_le_one`, `bumpCutoff_eq_one_of_le_one`,
  `bumpCutoff_eq_zero_of_two_le`, `abs_bumpCutoff_sub_le`: `1`-Lipschitz radial cutoff helper.
- `counterexample_stopping_det_without_burnIn`: contractive (`γ = 9 / 16 < 1`), noiseless,
  locally non-degenerate (`μ_sens = 1 / 32 > 0` on `Metric.closedBall 0 1`) 2D OpMech system
  showing that deterministic stopping at `t ≥ w` without containment burn-in `t ≥ w + T₀(r)`
  can stop early with `‖θ_1 - θ★‖ = 25 > ε / μ_sens = 8 / 25`.
- `counterexample_stopping_hp_without_burnIn`: contractive (`γ = 65535 / 65536 < 1`), genuinely
  noisy (`σ = 3 / 4 > 0`, `M = 1 > 0`), locally non-degenerate (`μ_sens = 4 > 0` on
  `Metric.closedBall 0 (3 / 16)`) 2D OpMech system on the infinite-product probability space
  satisfying every hypothesis of `thm:stopping_hp` (including `\eqref{eq:w_condition}` at
  `w = 16384`, `\eqref{eq:noisy_compat}`, and `1 - δ ≤ μ.real (hpGoodEvent ...)` for `δ = 1 / 2`),
  where empirical stopping from `t ≥ w` without burn-in gives `hatTau = w` for all
  `ω ∈ hpGoodEvent ...` while violating both (ii) and (iii).
- `counterexample_cor_stop_eff_eq_M_inf`: 1D contractive (`ρ = 1 / 2`, `L = 1 / 16`,
  `0 < γ = 1 / 32 < 1`) OpMech system with effective equilibrium `θ★_∞ = 48 / 31`,
  `M^∞ = 79 / 31`, and `σ^∞ = 141 / 62`, showing `‖θ_1 - θ★_∞‖ = 3 / 2 > 7 / 5 = r_∞ >
  1264 / 961 = ρ M^∞ / (1 - γ)` with probability `1 / 4`, confirming that `cor:stop_eff_eq`
  requires the post-consolidation drift envelope `M_{Q,∞}` (such as `M^∞ + σ^∞`).

## Source correspondence

- `opmech_foundations.tex` (`arXiv:2605.09968v2`):
  - Section 4.7 (`sec:theory_stopping`), Theorem `thm:stopping_det`(iii):
    `counterexample_stopping_det_without_burnIn`.
  - Section 4.7 (`sec:theory_stopping`), Theorem `thm:stopping_hp`(ii)--(iii):
    `counterexample_stopping_hp_without_burnIn`.
  - Section 4.7 (`sec:theory_stopping`), Corollary `cor:stop_eff_eq`:
    `counterexample_cor_stop_eff_eq_M_inf`.

## Formalization Notes

- `counterexample_stopping_det_without_burnIn` formalizes the counterexample to un-burned-in
  stopping in Theorem `thm:stopping_det`(iii) (`README.md#formalization-notes` §1).
- `counterexample_stopping_hp_without_burnIn` formalizes the counterexample to un-burned-in
  stopping in Theorem `thm:stopping_hp`(ii)--(iii) (`README.md#formalization-notes` §1).
- `counterexample_cor_stop_eff_eq_M_inf` formalizes the counterexample to the literal `M^∞`
  radius in Corollary `cor:stop_eff_eq` (`README.md#formalization-notes` §2).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2605_09968

/-! ### Compiling Counterexamples for Verified Source Discrepancies -/

section Counterexamples

/-- Cutoff function `χ(s) = max 0 (min 1 (2 - s))` used to localize nondegeneracy inside `‖θ‖ ≤ 1`
while making `P` commute with `Q` outside `‖θ‖ ≥ 2`. -/
def bumpCutoff (s : ℝ) : ℝ :=
  max 0 (min 1 (2 - s))

/-- `bumpCutoff` is non-negative everywhere. -/
theorem bumpCutoff_nonneg (s : ℝ) : 0 ≤ bumpCutoff s := by
  rw [bumpCutoff]; exact le_max_left 0 _

/-- `bumpCutoff` is bounded above by `1` everywhere. -/
theorem bumpCutoff_le_one (s : ℝ) : bumpCutoff s ≤ 1 := by
  rw [bumpCutoff]; exact max_le zero_le_one (min_le_left 1 _)

/-- `bumpCutoff s = 1` on `s ≤ 1`. -/
theorem bumpCutoff_eq_one_of_le_one {s : ℝ} (hs : s ≤ 1) : bumpCutoff s = 1 := by
  rw [bumpCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- `bumpCutoff s = 0` on `2 ≤ s`. -/
theorem bumpCutoff_eq_zero_of_two_le {s : ℝ} (hs : 2 ≤ s) : bumpCutoff s = 0 := by
  rw [bumpCutoff, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- `bumpCutoff` is `1`-Lipschitz on `ℝ`. -/
theorem abs_bumpCutoff_sub_le (s₁ s₂ : ℝ) : |bumpCutoff s₁ - bumpCutoff s₂| ≤ |s₁ - s₂| := by
  have hmin_one : ∀ a b : ℝ, min (1 : ℝ) a - min (1 : ℝ) b ≤ |a - b| := fun a b ↦ by
    cases le_total (1 : ℝ) b with
    | inl hb => linarith [min_le_left (1 : ℝ) a, min_eq_left hb, abs_nonneg (a - b)]
    | inr hb => linarith [min_le_right (1 : ℝ) a, min_eq_right hb, le_abs_self (a - b)]
  have hmax_zero : ∀ a b : ℝ, max (0 : ℝ) a - max (0 : ℝ) b ≤ |a - b| := fun a b ↦ by
    cases le_total a (0 : ℝ) with
    | inl ha => linarith [max_eq_left ha, le_max_left (0 : ℝ) b, abs_nonneg (a - b)]
    | inr ha => linarith [max_eq_right ha, le_max_right (0 : ℝ) b, le_abs_self (a - b)]
  have hmin : |min (1 : ℝ) (2 - s₁) - min (1 : ℝ) (2 - s₂)| ≤ |(2 - s₁) - (2 - s₂)| :=
    abs_sub_le_iff.mpr ⟨hmin_one _ _, by rw [abs_sub_comm]; exact hmin_one _ _⟩
  have hmax : |max (0 : ℝ) (min 1 (2 - s₁)) - max (0 : ℝ) (min 1 (2 - s₂))| ≤
      |min (1 : ℝ) (2 - s₁) - min (1 : ℝ) (2 - s₂)| :=
    abs_sub_le_iff.mpr ⟨hmax_zero _ _, by rw [abs_sub_comm]; exact hmax_zero _ _⟩
  have h2s : |(2 - s₁) - (2 - s₂)| = |s₁ - s₂| := by
    rw [show (2 - s₁) - (2 - s₂) = -(s₁ - s₂) by ring, abs_neg]
  rw [bumpCutoff, bumpCutoff]
  exact hmax.trans (hmin.trans_eq h2s)

/-- **Burn-in requirement counterexample**: there exists a genuine contractive (`ρ = 1 / 4`,
`L = 9 / 4`, `γ = 9 / 16 < 1`), noiseless (`Q 0 = 0`, `P () 0 = 0`), locally non-degenerate
(`μ_sens = 1 / 32 > 0` on `Metric.closedBall 0 1`) OpMech system on `EuclideanSpace ℝ (Fin 2)` and
a deterministic trajectory `θ` (`w = 1`, `ε = 1 / 100`) such that at `t = 1 ≥ w`, the empirical
windowed order-gap satisfies `empiricalOrderGapWindow Q P θ e 1 1 () = 0 ≤ ε`, yet
`‖θ 1 () - 0‖ = 25 > ε / μ_sens = 8 / 25`. Hence stopping at `t ≥ w` without waiting for the
containment burn-in `t ≥ w + T₀(r)` fails. -/
theorem counterexample_stopping_det_without_burnIn :
    ∃ (Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (P : Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (θStar : EuclideanSpace ℝ (Fin 2)) (ρ L r μ_sens ε : ℝ) (w : ℕ)
      (θ : ℕ → Unit → EuclideanSpace ℝ (Fin 2)) (e : ℕ → Unit → Unit),
      0 ≤ ρ ∧ 0 ≤ L ∧ 0 < ρ * L ∧ ρ * L < 1 ∧ 0 < r ∧ 0 < μ_sens ∧ 0 < ε ∧
      ε ≤ 2 * (ρ * L) * r ∧ 0 < w ∧
      Q θStar = θStar ∧ P () θStar = θStar ∧
      (∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖) ∧
      (∀ u θ₁ θ₂, ‖P u θ₁ - P u θ₂‖ ≤ L * ‖θ₁ - θ₂‖) ∧
      (∀ x ∈ Metric.closedBall θStar r,
        μ_sens * ‖x - θStar‖ ≤ ∫ u, orderGap Q P x u ∂(Measure.dirac ())) ∧
      (∀ t ω, θ (t + 1) ω = Q (P (e t ω) (θ t ω))) ∧
      empiricalOrderGapWindow Q P θ e w w () ≤ ε ∧
      ε / μ_sens <
        ‖θ (stoppingTimeFrom w
          (fun t ↦ expectedOrderGapWindow Q P (Measure.dirac ()) θ t w ()) ε) () - θStar‖ ∧
      ε / μ_sens < ‖θ w () - θStar‖ := by
  let X₂ := EuclideanSpace ℝ (Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let Q_lin : X₂ →L[ℝ] X₂ :=
    (1 / 4 : ℝ) • (innerSL ℝ (b 0)).smulRight (b 0) +
    (1 / 8 : ℝ) • (innerSL ℝ (b 1)).smulRight (b 1)
  let S_swap : X₂ →L[ℝ] X₂ :=
    (1 / 4 : ℝ) • ((innerSL ℝ (b 0)).smulRight (b 1) + (innerSL ℝ (b 1)).smulRight (b 0))
  let P : Unit → X₂ → X₂ := fun _ x ↦ x + bumpCutoff ‖x‖ • S_swap x
  have h01 : (b 0 : X₂) 0 = 1 ∧ (b 0 : X₂) 1 = 0 := by simp [b, EuclideanSpace.basisFun_apply]
  have h10 : (b 1 : X₂) 0 = 0 ∧ (b 1 : X₂) 1 = 1 := by simp [b, EuclideanSpace.basisFun_apply]
  have hQ_coord : ∀ x : X₂, Q_lin x 0 = (1 / 4 : ℝ) * x 0 ∧ Q_lin x 1 = (1 / 8 : ℝ) * x 1 := by
    intro x
    have hi0 : ⟪b 0, x⟫ = x 0 := EuclideanSpace.basisFun_inner (Fin 2) ℝ x 0
    have hi1 : ⟪b 1, x⟫ = x 1 := EuclideanSpace.basisFun_inner (Fin 2) ℝ x 1
    refine ⟨?_, ?_⟩
    · have h0 : Q_lin x 0 =
          (1 / 4 : ℝ) * (x 0 * (b 0 : X₂) 0) + (1 / 8 : ℝ) * (x 1 * (b 1 : X₂) 0) := by
        simp only [Q_lin, hi0, hi1, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply]
        rfl
      rw [h0, h01.1, h10.1]; ring
    · have h1 : Q_lin x 1 =
          (1 / 4 : ℝ) * (x 0 * (b 0 : X₂) 1) + (1 / 8 : ℝ) * (x 1 * (b 1 : X₂) 1) := by
        simp only [Q_lin, hi0, hi1, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply]
        rfl
      rw [h1, h01.2, h10.2]; ring
  have hS_coord : ∀ x : X₂, S_swap x 0 = (1 / 4 : ℝ) * x 1 ∧ S_swap x 1 = (1 / 4 : ℝ) * x 0 := by
    intro x
    have hi0 : ⟪b 0, x⟫ = x 0 := EuclideanSpace.basisFun_inner (Fin 2) ℝ x 0
    have hi1 : ⟪b 1, x⟫ = x 1 := EuclideanSpace.basisFun_inner (Fin 2) ℝ x 1
    refine ⟨?_, ?_⟩
    · have h0 : S_swap x 0 =
          (1 / 4 : ℝ) * (x 0 * (b 1 : X₂) 0 + x 1 * (b 0 : X₂) 0) := by
        simp only [S_swap, hi0, hi1, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply]
        rfl
      rw [h0, h01.1, h10.1]; ring
    · have h1 : S_swap x 1 =
          (1 / 4 : ℝ) * (x 0 * (b 1 : X₂) 1 + x 1 * (b 0 : X₂) 1) := by
        simp only [S_swap, hi0, hi1, smul_apply, add_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply]
        rfl
      rw [h1, h01.2, h10.2]; ring
  have hQ_lip : ∀ x y : X₂, ‖Q_lin x - Q_lin y‖ ≤ (1 / 4 : ℝ) * ‖x - y‖ := fun x y ↦ by
    rw [← map_sub]
    set z := x - y
    have hsq : ‖Q_lin z‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖z‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two, (hQ_coord z).1, (hQ_coord z).2]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hS_norm : ∀ x : X₂, ‖S_swap x‖ = (1 / 4 : ℝ) * ‖x‖ := fun x ↦ by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two, (hS_coord x).1, (hS_coord x).2]
    simp only [Real.norm_eq_abs, sq_abs]; ring
  have hP_lip : ∀ (u : Unit) (x y : X₂), ‖P u x - P u y‖ ≤ (9 / 4 : ℝ) * ‖x - y‖ := by
    intro u x y
    have hsplit : P u x - P u y =
        (x - y) + bumpCutoff ‖x‖ • S_swap (x - y) +
          (bumpCutoff ‖x‖ - bumpCutoff ‖y‖) • S_swap y := by
      simp only [P, map_sub, smul_sub, sub_smul]
      abel
    rw [hsplit]
    have hterm1 : ‖bumpCutoff ‖x‖ • S_swap (x - y)‖ ≤ (1 / 4 : ℝ) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (bumpCutoff_nonneg _), hS_norm]
      exact mul_le_of_le_one_left (mul_nonneg (by norm_num) (norm_nonneg _)) (bumpCutoff_le_one _)
    have hterm2 : ‖(bumpCutoff ‖x‖ - bumpCutoff ‖y‖) • S_swap y‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, hS_norm]
      by_cases hy4 : ‖y‖ ≤ 4
      · calc |bumpCutoff ‖x‖ - bumpCutoff ‖y‖| * ((1 / 4 : ℝ) * ‖y‖)
            ≤ |‖x‖ - ‖y‖| * 1 :=
              mul_le_mul (abs_bumpCutoff_sub_le _ _) (by linarith)
                (mul_nonneg (by norm_num) (norm_nonneg y)) (abs_nonneg _)
          _ ≤ ‖x - y‖ := by rw [mul_one]; exact abs_norm_sub_norm_le x y
      · push Not at hy4
        by_cases hx2 : 2 ≤ ‖x‖
        · rw [bumpCutoff_eq_zero_of_two_le hx2,
            bumpCutoff_eq_zero_of_two_le (by linarith : 2 ≤ ‖y‖)]
          simp [norm_nonneg]
        · push Not at hx2
          have hdiff_ge : ‖y‖ / 2 ≤ ‖x - y‖ := by
            have htri := norm_sub_norm_le y x
            rw [norm_sub_rev] at htri
            linarith
          have hchi_le : |bumpCutoff ‖x‖ - bumpCutoff ‖y‖| ≤ 2 := by
            rw [abs_le]; constructor <;>
            · linarith [bumpCutoff_nonneg ‖x‖, bumpCutoff_le_one ‖x‖,
                bumpCutoff_nonneg ‖y‖, bumpCutoff_le_one ‖y‖]
          calc |bumpCutoff ‖x‖ - bumpCutoff ‖y‖| * ((1 / 4 : ℝ) * ‖y‖)
              ≤ 2 * ((1 / 4 : ℝ) * ‖y‖) :=
                mul_le_mul_of_nonneg_right hchi_le (mul_nonneg (by norm_num) (norm_nonneg y))
            _ = ‖y‖ / 2 := by ring
            _ ≤ ‖x - y‖ := hdiff_ge
    have htri1 := norm_add_le ((x - y) + bumpCutoff ‖x‖ • S_swap (x - y))
      ((bumpCutoff ‖x‖ - bumpCutoff ‖y‖) • S_swap y)
    have htri2 := norm_add_le (x - y) (bumpCutoff ‖x‖ • S_swap (x - y))
    linarith
  have hnondeg : ∀ x ∈ Metric.closedBall (0 : X₂) 1,
      (1 / 32 : ℝ) * ‖x - 0‖ ≤ ∫ u, orderGap (⇑Q_lin) P x u ∂(Measure.dirac ()) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hQx_le : ‖Q_lin x‖ ≤ 1 := by
      have h := hQ_lip x 0
      simp only [map_zero, sub_zero] at h
      linarith
    have hcx : bumpCutoff ‖x‖ = 1 := bumpCutoff_eq_one_of_le_one hx
    have hcQx : bumpCutoff ‖Q_lin x‖ = 1 := bumpCutoff_eq_one_of_le_one hQx_le
    have hgap_eq : orderGap (⇑Q_lin) P x () = (1 / 32 : ℝ) * ‖x‖ := by
      rw [orderGap_eq_norm]
      have hdiff : Q_lin (P () x) - P () (Q_lin x) = Q_lin (S_swap x) - S_swap (Q_lin x) := by
        simp only [P, hcx, hcQx, one_smul, map_add]
        abel
      have hsq : ‖Q_lin (S_swap x) - S_swap (Q_lin x)‖ ^ 2 = ((1 / 32 : ℝ) * ‖x‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_two]
        have hc0 : (Q_lin (S_swap x) - S_swap (Q_lin x)) 0 =
            Q_lin (S_swap x) 0 - S_swap (Q_lin x) 0 := rfl
        have hc1 : (Q_lin (S_swap x) - S_swap (Q_lin x)) 1 =
            Q_lin (S_swap x) 1 - S_swap (Q_lin x) 1 := rfl
        rw [hc0, hc1, (hQ_coord (S_swap x)).1, (hQ_coord (S_swap x)).2,
          (hS_coord (Q_lin x)).1, (hS_coord (Q_lin x)).2,
          (hS_coord x).1, (hS_coord x).2, (hQ_coord x).1, (hQ_coord x).2]
        simp only [Real.norm_eq_abs, sq_abs]; ring
      rw [hdiff, (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq]
    rw [integral_dirac, sub_zero, hgap_eq]
  let θ₀ : X₂ := (100 : ℝ) • b 0
  let e : ℕ → Unit → Unit := fun _ _ ↦ ()
  let θ : ℕ → Unit → X₂ := fun t _ ↦ Nat.rec θ₀ (fun _ prev ↦ Q_lin (P () prev)) t
  have hθ₀_norm : ‖θ₀‖ = 100 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), b.norm_eq_one 0, mul_one]
  have hPθ₀ : P () θ₀ = θ₀ := by
    simp [P, bumpCutoff_eq_zero_of_two_le (by linarith [hθ₀_norm] : 2 ≤ ‖θ₀‖)]
  have hQθ₀ : Q_lin θ₀ = (25 : ℝ) • b 0 := by
    ext i; fin_cases i
    · change Q_lin θ₀ 0 = ((25 : ℝ) • b 0 : X₂) 0
      rw [(hQ_coord θ₀).1]
      have h0 : θ₀ 0 = 100 * (b 0 : X₂) 0 := rfl
      have h0' : ((25 : ℝ) • b 0 : X₂) 0 = 25 * (b 0 : X₂) 0 := rfl
      rw [h0, h0', h01.1]; ring
    · change Q_lin θ₀ 1 = ((25 : ℝ) • b 0 : X₂) 1
      rw [(hQ_coord θ₀).2]
      have h1 : θ₀ 1 = 100 * (b 0 : X₂) 1 := rfl
      have h1' : ((25 : ℝ) • b 0 : X₂) 1 = 25 * (b 0 : X₂) 1 := rfl
      rw [h1, h1', h01.2]; ring
  have hQθ₀_norm : ‖Q_lin θ₀‖ = 25 := by
    rw [hQθ₀, norm_smul, Real.norm_of_nonneg (by norm_num), b.norm_eq_one 0, mul_one]
  have hPQθ₀ : P () (Q_lin θ₀) = Q_lin θ₀ := by
    simp [P, bumpCutoff_eq_zero_of_two_le (by linarith [hQθ₀_norm] : 2 ≤ ‖Q_lin θ₀‖)]
  have hogap₀ : orderGap (⇑Q_lin) P θ₀ () = 0 := by
    rw [orderGap_eq_norm, hPθ₀, hPQθ₀, sub_self, norm_zero]
  have hθ1 : θ 1 () = Q_lin θ₀ := by
    change Q_lin (P () θ₀) = Q_lin θ₀
    rw [hPθ₀]
  have hwin_exp : expectedOrderGapWindow (⇑Q_lin) P (Measure.dirac ()) θ 1 1 () ≤ 1 / 100 := by
    simp [θ, hogap₀]
  have htau_eq : stoppingTimeFrom 1
      (fun t ↦ expectedOrderGapWindow (⇑Q_lin) P (Measure.dirac ()) θ t 1 ()) (1 / 100) = 1 :=
    le_antisymm (stoppingTimeFrom_le le_rfl hwin_exp) (le_stoppingTimeFrom ⟨1, le_rfl, hwin_exp⟩)
  refine ⟨⇑Q_lin, P, 0, 1 / 4, 9 / 4, 1, 1 / 32, 1 / 100, 1, θ, e,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by omega,
    by simp, by simp [P], hQ_lip, hP_lip, hnondeg, fun _ _ ↦ rfl, ?_, ?_, ?_⟩
  · simp [θ, hogap₀]
  · rw [htau_eq, hθ1, sub_zero, hQθ₀_norm]; norm_num
  · rw [hθ1, sub_zero, hQθ₀_norm]; norm_num

/-- **Post-consolidation effective-equilibrium noise envelope counterexample**:
there exists a 1D contractive OpMech system on `ℝ` (`E = Bool`, `p_true = 3 / 4`, `p_false = 1 / 4`,
`Q(θ) = (1 / 2) θ`, `P true θ = (1 / 16) θ + 4`, `P false θ = (1 / 16) θ`, `ρ = 1 / 2`,
`L = 1 / 16`, `0 < γ = 1 / 32 < 1`) whose effective equilibrium is `θ★_∞ = 48 / 31`, locally
non-degenerate on `closedBall θ★_∞ (7 / 5)` with `μ_∞ = 1 > 0`, and whose pre-consolidation noise
bound `M^∞ = sup_e ‖P e θ★_∞ - θ★_∞‖` equals `79 / 31`, so
`ρ M^∞ / (1 - γ) = 1264 / 961 < 7 / 5 = r_∞`, yet starting from `θ₀ = θ★_∞ = 48 / 31`
(`containmentTime = 0`) and realizing `e_0 = false` (probability `1 / 4 > 0`),
`‖θ_1 - θ★_∞‖ = 3 / 2 > 7 / 5 = r_∞ > 1264 / 961` and `‖θ_1 - θ★_∞‖ > γ ‖θ_0 - θ★_∞‖ +
ρ ‖P false θ★_∞ - θ★_∞‖`. In contrast, the repaired envelope `M_{Q,∞} = M^∞ + σ^∞` satisfies
`‖Q (P e θ★_∞) - θ★_∞‖ ≤ ρ * M_{Q,∞}` for all `e : Bool`. -/
theorem counterexample_cor_stop_eff_eq_M_inf :
    let μE : Measure Bool :=
      (3 / 4 : ℝ≥0∞) • Measure.dirac true + (1 / 4 : ℝ≥0∞) • Measure.dirac false
    let Q : ℝ → ℝ := fun θ ↦ (1 / 2 : ℝ) * θ
    let P : Bool → ℝ → ℝ := fun c θ ↦ if c = true then (1 / 16 : ℝ) * θ + 4 else (1 / 16 : ℝ) * θ
    let θStarInf : ℝ := 48 / 31
    let M_inf : ℝ := 79 / 31
    let σ_inf : ℝ := 141 / 62
    let r_inf : ℝ := 7 / 5
    let μ_inf : ℝ := 1
    IsProbabilityMeasure μE ∧
    0 < (1 / 2 : ℝ) * (1 / 16 : ℝ) ∧ (1 / 2 : ℝ) * (1 / 16 : ℝ) < 1 ∧
    (∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ (1 / 2 : ℝ) * ‖θ₁ - θ₂‖) ∧
    (∀ c θ₁ θ₂, ‖P c θ₁ - P c θ₂‖ ≤ (1 / 16 : ℝ) * ‖θ₁ - θ₂‖) ∧
    (∫ c, Q (P c θStarInf) ∂μE = θStarInf) ∧
    (∀ c, ‖P c θStarInf - θStarInf‖ ≤ M_inf) ∧
    (∫ c, ‖P c θStarInf - θStarInf‖ ∂μE = σ_inf) ∧
    0 < μ_inf ∧
    (1 / 2 : ℝ) * M_inf / (1 - (1 / 2 : ℝ) * (1 / 16 : ℝ)) < r_inf ∧
    (∀ x ∈ Metric.closedBall θStarInf r_inf,
      μ_inf * ‖x - θStarInf‖ ≤ ∫ c, orderGap Q P x c ∂μE) ∧
    containmentTime ‖θStarInf - θStarInf‖ r_inf (1 / 2) M_inf ((1 / 2) * (1 / 16)) = 0 ∧
    ((1 / 2 : ℝ) * ‖P false θStarInf - θStarInf‖ < ‖Q (P false θStarInf) - θStarInf‖) ∧
    (r_inf < ‖Q (P false θStarInf) - θStarInf‖) ∧
    ((1 / 2 : ℝ) * M_inf / (1 - (1 / 2 : ℝ) * (1 / 16 : ℝ)) <
      ‖Q (P false θStarInf) - θStarInf‖) ∧
    (∀ c, ‖Q (P c θStarInf) - θStarInf‖ ≤ (1 / 2 : ℝ) * (M_inf + σ_inf)) := by
  intro μE Q P θStarInf M_inf σ_inf r_inf μ_inf
  have hp34 : (3 / 4 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by simp) (by norm_num)
  have hq14 : (1 / 4 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by simp) (by norm_num)
  have hprob : IsProbabilityMeasure μE := by
    refine isProbabilityMeasure_bool_dirac _ _ ?_
    rw [ENNReal.div_add_div_same, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
    exact ENNReal.div_self (by norm_num) (by simp)
  have hT : ∫ c, Q (P c θStarInf) ∂μE = θStarInf := by
    dsimp only [μE]
    rw [integral_bool_dirac _ _ hp34 hq14]
    simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one, Q, P, θStarInf]
    norm_num
  have hW_exp : ∫ c, ‖P c θStarInf - θStarInf‖ ∂μE = σ_inf := by
    dsimp only [μE]
    rw [integral_bool_dirac _ _ hp34 hq14]
    simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one, P, θStarInf, σ_inf,
      Real.norm_eq_abs]
    norm_num
  have hogap_int : ∀ x : ℝ, ∫ c, orderGap Q P x c ∂μE = 3 / 2 := fun x ↦ by
    dsimp only [μE]
    rw [integral_bool_dirac _ _ hp34 hq14]
    simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one, orderGap_eq_norm, Q,
      P, ↓reduceIte, Bool.false_eq_true, Real.norm_eq_abs]
    have h1 : |(1 / 2 : ℝ) * ((1 / 16 : ℝ) * x + 4) - ((1 / 16 : ℝ) * ((1 / 2 : ℝ) * x) + 4)| =
        2 := by
      rw [show (1 / 2 : ℝ) * ((1 / 16 : ℝ) * x + 4) - ((1 / 16 : ℝ) * ((1 / 2 : ℝ) * x) + 4) = -2
        by ring]
      norm_num
    have h2 : |(1 / 2 : ℝ) * ((1 / 16 : ℝ) * x) - (1 / 16 : ℝ) * ((1 / 2 : ℝ) * x)| = 0 := by
      rw [show (1 / 2 : ℝ) * ((1 / 16 : ℝ) * x) - (1 / 16 : ℝ) * ((1 / 2 : ℝ) * x) = 0 by ring,
        abs_zero]
    rw [h1, h2]; norm_num
  refine ⟨hprob, by norm_num, by norm_num, fun θ₁ θ₂ ↦ ?_, fun c θ₁ θ₂ ↦ ?_, hT, fun c ↦ ?_,
    hW_exp, by norm_num, by norm_num [M_inf, r_inf], ?_, ?_, ?_, ?_, ?_, fun c ↦ ?_⟩
  · simp only [Q, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact le_rfl
  · cases c
    · simp only [P, Bool.false_eq_true, ↓reduceIte, Real.norm_eq_abs, ← mul_sub, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
      exact le_rfl
    · simp only [P, ↓reduceIte, Real.norm_eq_abs, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
      exact le_rfl
  · cases c <;> simp [P, θStarInf, M_inf, Real.norm_eq_abs] <;> norm_num
  · intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [hogap_int x]
    dsimp only [μ_inf, r_inf] at hx ⊢
    linarith
  · refine containmentTime_of_le ?_
    simp only [sub_self, norm_zero]
    norm_num [M_inf, r_inf]
  · simp [Q, P, θStarInf, Real.norm_eq_abs]; norm_num
  · simp [Q, P, θStarInf, r_inf, Real.norm_eq_abs]; norm_num
  · simp [Q, P, θStarInf, M_inf, Real.norm_eq_abs]; norm_num
  · cases c <;> simp [Q, P, θStarInf, M_inf, σ_inf, Real.norm_eq_abs] <;> norm_num

private lemma log_le_of_le_two_pow {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : x ≤ (2 : ℝ) ^ k) :
    Real.log x ≤ (k : ℝ) := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hx_lt : x ≤ Real.exp 1 ^ k := hk.trans (pow_le_pow_left₀ (by norm_num) he2 k)
  simpa [Real.log_pow, Real.log_exp] using Real.log_le_log hx hx_lt

/-- **Burn-in counterexample for noisy empirical stopping (`thm:stopping_hp`(ii)--(iii))**:
on the infinite-product probability space `μ = infinitePi (fun _ ↦ boolUniformMeasure)` over
`Ω = ℕ → Bool`, constructs a contractive (`ρ = 2 ^ (-20)`, `L = 2 ^ 20 - 2 ^ 4`,
`γ = 65535 / 65536 < 1`), genuinely noisy (`σ = 3 / 4 > 0`, `M = 1 > 0`), locally non-degenerate
(`μ_sens = 4 > 0` on `Metric.closedBall 0 (3 / 16)`) 2D OpMech system satisfying every hypothesis of
`thm:stopping_hp` (including `\eqref{eq:w_condition}` at `w = 16384`, `\eqref{eq:noisy_compat}`, and
`1 - δ ≤ μ.real (hpGoodEvent ...)` for `δ = 1 / 2`), where empirical stopping from `t ≥ w` without
containment burn-in stops at `hatTau = w` for every `ω ∈ hpGoodEvent ...` while violating both the
windowed-average bound (ii) and the endpoint bound (iii). -/
theorem counterexample_stopping_hp_without_burnIn :
    let Ω := ℕ → Bool
    let μ : Measure Ω := Measure.infinitePi (fun _ ↦ boolUniformMeasure)
    let e : ℕ → Ω → Bool := fun t ω ↦ ω t
    ∃ (Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (P : Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (θStar θ₀ : EuclideanSpace ℝ (Fin 2)) (ρ L M σ r μ_sens ε δ : ℝ) (w : ℕ),
      IsProbabilityMeasure μ ∧
      0 ≤ ρ ∧ 0 ≤ L ∧ 0 < ρ * L ∧ ρ * L < 1 ∧ 0 < σ ∧ 0 < M ∧ σ ≤ M ∧
      0 < r ∧ 0 < μ_sens ∧ boundedNoiseFloor ρ L M < ε ∧
      ρ * M / (1 - ρ * L) + (ε - boundedNoiseFloor ρ L M) / 4 ≤ r ∧
      0 < δ ∧ δ < 1 ∧ 0 < w ∧
      Q θStar = θStar ∧
      (∀ θ₁ θ₂, ‖Q θ₁ - Q θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖) ∧
      (∀ c θ₁ θ₂, ‖P c θ₁ - P c θ₂‖ ≤ L * ‖θ₁ - θ₂‖) ∧
      (∫ c, ‖P c θStar - θStar‖ ∂boolUniformMeasure ≤ σ) ∧
      (∀ᵐ c ∂boolUniformMeasure, ‖P c θStar - θStar‖ ≤ M) ∧
      (∀ x ∈ Metric.closedBall θStar r,
        μ_sens * ‖x - θStar‖ ≤ ∫ c, orderGap Q P x c ∂boolUniformMeasure) ∧
      let θ : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
        fun t ω ↦ opMechTrajectory Q P (fun k ↦ e k ω) θ₀ t
      let K := hpEnvelope ‖θ₀ - θStar‖ ρ L M
      let T₀ := w + hpStopSteps ‖θ₀ - θStar‖ ε ρ L M
      let η := hpConcentrationRadius K w T₀ δ
      let g := fun s ω ↦ ∫ c, orderGap Q P (θ s ω) c ∂boolUniformMeasure
      StronglyAdapted boolCoordFiltration θ ∧
      (∀ t, Measurable[boolCoordFiltration (t + 1)] (e t)) ∧
      (∀ t, Indep (boolCoordFiltration t) (MeasurableSpace.comap (e t) inferInstance) μ) ∧
      (∀ t, Measure.map (e t) μ = boolUniformMeasure) ∧
      StronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 2) × Bool ↦ orderGap Q P p.1 p.2) ∧
      8 * K ^ 2 / (ε - boundedNoiseFloor ρ L M) ^ 2 * Real.log (2 * (T₀ : ℝ) / δ) ≤ w ∧
      1 - δ ≤ μ.real (hpGoodEvent Q P θ e g w T₀ η) ∧
      (∀ ω ∈ hpGoodEvent Q P θ e g w T₀ η,
        let hatTau := stoppingTimeFrom w (fun t ↦ empiricalOrderGapWindow Q P θ e t w ω) ε
        hatTau = w ∧
        (ε + η) / μ_sens <
          (1 / (w : ℝ)) * ∑ s ∈ Finset.Ico (hatTau - w) hatTau, ‖θ s ω - θStar‖ ∧
        (ε + η) / μ_sens + ρ * M / (1 - ρ * L) < ‖θ hatTau ω - θStar‖) := by
  intro Ω μ e
  have := isProbabilityMeasure_boolUniformMeasure
  obtain ⟨hμ_prob, he_adapt, he_indep, he_law⟩ := boolCoordFiltration_spec
  let X₂ := EuclideanSpace ℝ (Fin 2)
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let ρ : ℝ := 1 / 1048576
  let L : ℝ := 1048560
  let Q_op : X₂ →L[ℝ] X₂ :=
    ρ • (innerSL ℝ (b 0)).smulRight (b 0) - ρ • (innerSL ℝ (b 1)).smulRight (b 1)
  let v_shift : Bool → X₂ := fun c ↦ (if c = true then (1 : ℝ) else 1 / 2) • b 1
  let P : Bool → X₂ → X₂ := fun c x ↦ L • x + v_shift c
  have hb01 : ⟪b 0, b 1⟫ = 0 := b.orthonormal.inner_eq_zero (by decide)
  have hb10 : ⟪b 1, b 0⟫ = 0 := b.orthonormal.inner_eq_zero (by decide)
  have hb00 : ⟪b 0, b 0⟫ = 1 := by simp [b.norm_eq_one 0]
  have hb11 : ⟪b 1, b 1⟫ = 1 := by simp [b.norm_eq_one 1]
  have hQ_inner : ∀ x : X₂, Q_op x = (ρ * ⟪b 0, x⟫) • b 0 + (-(ρ * ⟪b 1, x⟫)) • b 1 := fun x ↦ by
    simp [Q_op, smul_smul, sub_eq_add_neg, neg_smul]
  have hQ_lip : ∀ x₁ x₂ : X₂, ‖Q_op x₁ - Q_op x₂‖ ≤ ρ * ‖x₁ - x₂‖ := fun x₁ x₂ ↦ by
    rw [← map_sub]; set z := x₁ - x₂
    have horth : ⟪(ρ * ⟪b 0, z⟫) • b 0, (-(ρ * ⟪b 1, z⟫)) • b 1⟫ = 0 := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hb01, mul_zero, mul_zero]
    have hsq : ‖Q_op z‖ ^ 2 ≤ (ρ * ‖z‖) ^ 2 := by
      have hlhs : ‖Q_op z‖ ^ 2 = ρ ^ 2 * (z 0 ^ 2 + z 1 ^ 2) := by
        rw [hQ_inner z, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq,
          ← sq, norm_smul, norm_smul, b.norm_eq_one 0, b.norm_eq_one 1, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
          EuclideanSpace.basisFun_inner (Fin 2) ℝ z 0,
          EuclideanSpace.basisFun_inner (Fin 2) ℝ z 1]
        ring
      have hrhs : (ρ * ‖z‖) ^ 2 = ρ ^ 2 * (z 0 ^ 2 + z 1 ^ 2) := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
      rw [hlhs, hrhs]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hP_lip : ∀ c x₁ x₂, ‖P c x₁ - P c x₂‖ ≤ L * ‖x₁ - x₂‖ := fun c x₁ x₂ ↦ by
    have hsub : P c x₁ - P c x₂ = L • (x₁ - x₂) := by simp only [P, smul_sub]; abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ L)]
  have hP_cont : ∀ c, Continuous (P c) := fun c ↦ (continuous_const_smul L).add continuous_const
  have hW_norm : ∀ c : Bool, ‖P c 0 - 0‖ = if c = true then (1 : ℝ) else 1 / 2 := fun c ↦ by
    simp only [P, smul_zero, zero_add, sub_zero, v_shift, norm_smul, b.norm_eq_one 1, mul_one]
    split_ifs <;> norm_num
  have hp12 : (1 / 2 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by simp) (by norm_num)
  have hW_exp : ∫ c, ‖P c (0 : X₂) - 0‖ ∂boolUniformMeasure ≤ 3 / 4 := by
    simp_rw [hW_norm]; rw [boolUniformMeasure_def, integral_bool_dirac _ _ hp12 hp12]
    simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one, ↓reduceIte,
      Bool.false_eq_true]
    norm_num
  have hW_bound : ∀ᵐ c ∂boolUniformMeasure, ‖P c (0 : X₂) - 0‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun c ↦ by rw [hW_norm c]; split_ifs <;> norm_num
  have hQb1 : Q_op (b 1) = (-ρ) • b 1 := by rw [hQ_inner (b 1), hb01, hb11]; simp
  have hogap_pt : ∀ x : X₂, ∀ c : Bool,
      orderGap (⇑Q_op) P x c = (1 + ρ) * (if c = true then (1 : ℝ) else 1 / 2) := by
    intro x c; rw [orderGap_eq_norm]
    have hdiff : Q_op (P c x) - P c (Q_op x) =
        (-(1 + ρ) * (if c = true then (1 : ℝ) else 1 / 2)) • b 1 := by
      simp only [P, map_add, map_smul, v_shift, hQb1]; module
    rw [hdiff, norm_smul, b.norm_eq_one 1, mul_one, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < 1 + ρ), abs_of_pos (by split_ifs <;> positivity)]
  have hnondeg : ∀ x ∈ Metric.closedBall (0 : X₂) (3 / 16),
      (4 : ℝ) * ‖x - 0‖ ≤ ∫ c, orderGap (⇑Q_op) P x c ∂boolUniformMeasure := by
    intro x hx; rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hint : ∫ c, orderGap (⇑Q_op) P x c ∂boolUniformMeasure = (3 / 4 : ℝ) * (1 + ρ) := by
      simp_rw [hogap_pt]; rw [boolUniformMeasure_def, integral_bool_dirac _ _ hp12 hp12]
      simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one, ↓reduceIte,
        Bool.false_eq_true]
      ring
    rw [hint, sub_zero]; dsimp only [ρ] at hx ⊢; linarith
  have hfloor : boundedNoiseFloor ρ L (1 : ℝ) = 1179647 / 1048576 := by
    rw [boundedNoiseFloor_def]; norm_num [ρ, L]
  refine ⟨⇑Q_op, P, 0, b 0, ρ, L, 1, 3 / 4, 3 / 16, 4, 3 / 2, 1 / 2, 16384, hμ_prob,
    by norm_num [ρ], by norm_num [L], by norm_num [ρ, L], by norm_num [ρ, L], by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by rw [hfloor]; norm_num,
    by rw [hfloor]; norm_num [ρ, L], by norm_num, by norm_num, by omega, by simp,
    hQ_lip, hP_lip, hW_exp, hW_bound, hnondeg, ?_⟩
  intro θ K T₀ η g
  have hR0 : ‖b 0 - (0 : X₂)‖ = 1 := by simp [b.norm_eq_one 0]
  have hK_eq : K = hpEnvelope 1 ρ L 1 := by dsimp only [K]; rw [hR0]
  have hK_le : K ≤ 13 / 4 := by rw [hK_eq, hpEnvelope_def]; norm_num [ρ, L]
  have hN_le : hpStopSteps ‖b 0 - (0 : X₂)‖ (3 / 2) ρ L 1 ≤ 262144 := by
    rw [hR0, hpStopSteps_def, hfloor]; split_ifs with h1 h2
    · omega
    · norm_num [ρ, L] at h2
    · refine Nat.ceil_le.mpr ?_
      have hnum_le : Real.log (4 * 1 / (3 / 2 - 1179647 / 1048576)) ≤ 4 :=
        log_le_of_le_two_pow (by norm_num) (by norm_num)
      have hden_ge : (1 / 65536 : ℝ) ≤ Real.log (1 / (ρ * L)) := by
        rw [show (1 : ℝ) / (ρ * L) = 65536 / 65535 by norm_num [ρ, L]]
        linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 65536 / 65535)]
      calc Real.log (4 * 1 / (3 / 2 - 1179647 / 1048576)) / Real.log (1 / (ρ * L))
          ≤ 4 / (1 / 65536 : ℝ) := div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_ge
        _ = (262144 : ℕ) := by norm_num
  have hlog_T : Real.log (2 * (T₀ : ℝ) / (1 / 2 : ℝ)) ≤ 21 := by
    have hT_le : (T₀ : ℝ) ≤ 16384 + 262144 := by
      dsimp only [T₀]; exact_mod_cast Nat.add_le_add_left hN_le 16384
    exact log_le_of_le_two_pow (by dsimp only [T₀]; positivity)
      (by linarith : 2 * (T₀ : ℝ) / (1 / 2 : ℝ) ≤ (2 : ℝ) ^ 21)
  have hw_cond : 8 * K ^ 2 / (3 / 2 - boundedNoiseFloor ρ L 1) ^ 2 *
      Real.log (2 * (T₀ : ℝ) / (1 / 2 : ℝ)) ≤ (16384 : ℕ) := by
    have hlog_nn : 0 ≤ Real.log (2 * (T₀ : ℝ) / (1 / 2 : ℝ)) := by
      refine Real.log_nonneg ?_
      have h1 : (1 : ℝ) ≤ (T₀ : ℝ) := by dsimp only [T₀]; exact_mod_cast (by omega : 1 ≤ 16384 + _)
      linarith
    have hK0 : 0 ≤ K := by rw [hK_eq, hpEnvelope_def]; positivity
    have hsq : K ^ 2 ≤ (13 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hK0 hK_le 2
    have hpref : 8 * K ^ 2 / (3 / 2 - boundedNoiseFloor ρ L 1) ^ 2 ≤ 605 := by
      rw [hfloor]
      calc 8 * K ^ 2 / (3 / 2 - 1179647 / 1048576 : ℝ) ^ 2
          ≤ 8 * (13 / 4 : ℝ) ^ 2 / (3 / 8 : ℝ) ^ 2 :=
            div_le_div₀ (by norm_num) (mul_le_mul_of_nonneg_left hsq (by norm_num))
              (by norm_num) (by norm_num)
        _ ≤ 605 := by norm_num
    calc 8 * K ^ 2 / (3 / 2 - boundedNoiseFloor ρ L 1) ^ 2 * Real.log (2 * (T₀ : ℝ) / (1 / 2))
        ≤ 605 * 21 := mul_le_mul hpref hlog_T hlog_nn (by norm_num)
      _ ≤ (16384 : ℕ) := by norm_num
  have hθ_adapt : StronglyAdapted boolCoordFiltration θ :=
    stronglyAdapted_bool_opMechTrajectory (⇑Q_op) P Q_op.continuous hP_cont e he_adapt (b 0)
  have hogap_meas : StronglyMeasurable (fun p : X₂ × Bool ↦ orderGap (⇑Q_op) P p.1 p.2) :=
    stronglyMeasurable_bool_orderGap (⇑Q_op) P Q_op.continuous hP_cont
  have hgood_prob : 1 - (1 / 2 : ℝ) ≤ μ.real (hpGoodEvent (⇑Q_op) P θ e g 16384 T₀ η) := by
    have hstep_all : ∀ ω s, ‖θ (s + 1) ω - 0‖ ≤ (ρ * L) * ‖θ s ω - 0‖ + ρ * 1 := fun ω s ↦ by
      have hsub := norm_opMechStep_sub_le (⇑Q_op) P (map_zero _) (by norm_num [ρ]) hQ_lip
        (hP_lip (e s ω)) (θ s ω)
      have hWs : ‖P (e s ω) 0 - 0‖ ≤ 1 := by rw [hW_norm]; split_ifs <;> norm_num
      exact hsub.trans (by gcongr)
    have hdist_ae : ∀ᵐ ω ∂μ, ∀ s, ‖θ s ω - 0‖ ≤ ‖b 0 - (0 : X₂)‖ + ρ * 1 / (1 - ρ * L) :=
      Eventually.of_forall fun ω s ↦
        geom_path_uniform_bound (fun i ↦ θ i ω) 0 (by norm_num [ρ, L]) (by norm_num [ρ, L])
          (by norm_num [ρ]) (by simp [θ]) (hstep_all ω) s
    have hogap_pw : ∀ x : X₂, ∀ᵐ c ∂boolUniformMeasure,
        orderGap (⇑Q_op) P x c ≤ 2 * (ρ * L) * ‖x - 0‖ + (1 + ρ) * 1 := fun x ↦
      Eventually.of_forall fun c ↦ by
        rw [hogap_pt x c]
        have h1 : (1 + ρ) * (if c = true then (1 : ℝ) else 1 / 2) ≤ (1 + ρ) * 1 := by
          split_ifs <;> linarith [show 0 ≤ ρ by norm_num [ρ]]
        have h2 : 0 ≤ 2 * (ρ * L) * ‖x - 0‖ := mul_nonneg (by norm_num [ρ, L]) (norm_nonneg _)
        exact h1.trans (le_add_of_nonneg_left h2)
    exact prob_hpGoodEvent_ge_of_iid μ boolCoordFiltration boolUniformMeasure (⇑Q_op) P θ e 0
      (norm_nonneg _) (by norm_num [ρ]) (by norm_num [L]) (by norm_num [ρ, L]) (by norm_num)
      (by omega : 0 < 16384) (Nat.le_add_right 16384 _) (by norm_num) (by norm_num)
      hθ_adapt he_adapt he_indep he_law hogap_meas hdist_ae hogap_pw
  refine ⟨hθ_adapt, he_adapt, he_indep, he_law, hogap_meas, hw_cond, hgood_prob, ?_⟩
  have hwin_le : ∀ ω t, empiricalOrderGapWindow (⇑Q_op) P θ e t 16384 ω ≤ 3 / 2 := fun ω t ↦ by
    rw [empiricalOrderGapWindow_def]
    have hterm : ∀ s ∈ Finset.Ico (t - 16384) t, orderGap (⇑Q_op) P (θ s ω) (e s ω) ≤ 3 / 2 :=
      fun s _ ↦ by rw [hogap_pt]; split_ifs <;> norm_num [ρ]
    have hcard : ((Finset.Ico (t - 16384) t).card : ℝ) ≤ 16384 := by
      rw [Nat.card_Ico]; exact_mod_cast (by omega : t - (t - 16384) ≤ 16384)
    have hsum : ∑ s ∈ Finset.Ico (t - 16384) t, orderGap (⇑Q_op) P (θ s ω) (e s ω) ≤
        16384 * (3 / 2 : ℝ) :=
      (Finset.sum_le_sum hterm).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (by norm_num))
    calc ((16384 : ℕ) : ℝ)⁻¹ *
            ∑ s ∈ Finset.Ico (t - 16384) t, orderGap (⇑Q_op) P (θ s ω) (e s ω)
        ≤ ((16384 : ℕ) : ℝ)⁻¹ * (16384 * (3 / 2 : ℝ)) := by gcongr
      _ = 3 / 2 := by norm_num
  have hcoord : ∀ s ω, ⟪b 0, θ s ω⟫ = (ρ * L) ^ s := fun s ω ↦ by
    induction s with
    | zero => simp [θ]
    | succ s ih =>
      have hstep_s : θ (s + 1) ω = Q_op (L • θ s ω + v_shift (e s ω)) := rfl
      rw [hstep_s, hQ_inner, inner_add_right, inner_smul_right, inner_smul_right, hb00, hb01,
        mul_one, mul_zero, add_zero, inner_add_right, inner_smul_right]
      have hv0 : ⟪b 0, v_shift (e s ω)⟫ = 0 := by
        simp only [v_shift, inner_smul_right, hb01, mul_zero]
      rw [hv0, add_zero, ih]; ring
  have hpow_ge : (3 / 4 : ℝ) ≤ (ρ * L) ^ 16384 := by
    calc (3 / 4 : ℝ) = 1 + ((16384 : ℕ) : ℝ) * -(1 / 65536 : ℝ) := by norm_num
      _ ≤ (1 + -(1 / 65536 : ℝ)) ^ 16384 := one_add_mul_le_pow (by norm_num) 16384
      _ = (ρ * L) ^ 16384 := by rw [show (1 : ℝ) + -(1 / 65536 : ℝ) = ρ * L by norm_num [ρ, L]]
  have hnorm_ge : ∀ ω, ∀ s ≤ 16384, (3 / 4 : ℝ) ≤ ‖θ s ω - 0‖ := fun ω s hs ↦ by
    rw [sub_zero]
    have hpow_s : (ρ * L) ^ 16384 ≤ (ρ * L) ^ s :=
      pow_le_pow_of_le_one (by norm_num [ρ, L]) (by norm_num [ρ, L]) hs
    have hcs : |⟪b 0, θ s ω⟫| ≤ ‖θ s ω‖ := by
      simpa [b.norm_eq_one 0] using abs_real_inner_le_norm (b 0) (θ s ω)
    have hnn : 0 ≤ (ρ * L) ^ s := pow_nonneg (by norm_num [ρ, L]) s
    calc (3 / 4 : ℝ) ≤ (ρ * L) ^ 16384 := hpow_ge
      _ ≤ (ρ * L) ^ s := hpow_s
      _ = |⟪b 0, θ s ω⟫| := by rw [hcoord s ω, abs_of_nonneg hnn]
      _ ≤ ‖θ s ω‖ := hcs
  have hη_le : η ≤ 1 / 4 := by
    have hdiv : 2 * Real.log (2 * (T₀ : ℝ) / (1 / 2 : ℝ)) / (16384 : ℝ) ≤ (7 / 128 : ℝ) ^ 2 := by
      linarith
    calc η = K * Real.sqrt (2 * Real.log (2 * (T₀ : ℝ) / (1 / 2 : ℝ)) / 16384) := rfl
      _ ≤ (13 / 4 : ℝ) * Real.sqrt ((7 / 128 : ℝ) ^ 2) :=
          mul_le_mul hK_le (Real.sqrt_le_sqrt hdiv) (Real.sqrt_nonneg _) (by norm_num)
      _ ≤ 1 / 4 := by rw [Real.sqrt_sq (by norm_num)]; norm_num
  intro ω _
  have htau_eq : stoppingTimeFrom 16384
      (fun t ↦ empiricalOrderGapWindow (⇑Q_op) P θ e t 16384 ω) (3 / 2) = 16384 :=
    le_antisymm (stoppingTimeFrom_le le_rfl (hwin_le ω 16384))
      (le_stoppingTimeFrom ⟨16384, le_rfl, hwin_le ω 16384⟩)
  refine ⟨htau_eq, ?_, ?_⟩
  · rw [htau_eq, Nat.sub_self]
    have hsum_ge : (16384 : ℝ) * (3 / 4 : ℝ) ≤
        ∑ s ∈ Finset.Ico 0 16384, ‖θ s ω - 0‖ := by
      calc (16384 : ℝ) * (3 / 4 : ℝ) = ∑ _s ∈ Finset.Ico 0 16384, (3 / 4 : ℝ) := by
            simp [Finset.sum_const]
        _ ≤ ∑ s ∈ Finset.Ico 0 16384, ‖θ s ω - 0‖ :=
            Finset.sum_le_sum fun s hs ↦ hnorm_ge ω s (Finset.mem_Ico.mp hs).2.le
    have havg_ge : (3 / 4 : ℝ) ≤ (1 / (16384 : ℝ)) * ∑ s ∈ Finset.Ico 0 16384, ‖θ s ω - 0‖ := by
      linarith
    linarith
  · rw [htau_eq]
    have hρ_frac : ρ * 1 / (1 - ρ * L) = 1 / 16 := by norm_num [ρ, L]
    linarith [hnorm_ge ω 16384 le_rfl]

end Counterexamples

end Papers.arxiv_2605_09968
