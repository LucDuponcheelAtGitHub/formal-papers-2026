module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sokolov, Laurent Condat, Peter
   Richtárik, "SILAGE: Memory-Efficient, Full-Gradient-Free Nonconvex Optimization for Nested
   Finite Sums", arXiv:2606.15832 (v2), https://arxiv.org/abs/2606.15832v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15832.RegimeNgtM

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Complexity, Polyak–Łojasiewicz Convergence, and Batch-Size Optimization (`n > m`)

Formalizes Corollary 2 (`cor:silage_ngt_m_arbitrary_init`, arbitrary, balanced `b_grp = m`, and
exact initialization complexity), Theorem 4 (`theo:silage_pl_ngtm`, Polyak–Łojasiewicz linear
convergence), and Appendix D.4 (`sec:app-opt-bgrp`, batch-size bounds, simplified objective
`\Phi`, continuous relaxation derivative, component minimizers, and endpoint tradeoffs) for
SILAGE in the `n > m` regime (`arXiv:2606.15832v2`) under standard Lean axioms.

## Main declarations

* Stepsize and complexity bounds: `stepsizeNgtMMax`, `stepsizeNgtMMax_pos`, `alg2StepGradCost`,
  `alg2StepGradCost_le`, `silage_ngt_m_complexity_arbitrary_init`,
  `silage_ngt_m_complexity_balanced_batch`, `silage_ngt_m_complexity_exact_init`.
* Polyak–Łojasiewicz convergence: `xiNgtM`, `xiNgtM_nonneg`, `lyapunovPLNgtMVal`,
  `silage_ngt_m_pl_general`, `silage_ngt_m_pl`.
* Batch-size coefficient bounds and simplified objective:
  `a1Batch_bounds`, `a2Batch_decomp`, `a2Batch_bounds`, `exactIfoFactor`, `batchObjReal`,
  `batchObj`, `batchObjL`, `batchObjDelta1`, `batchObjDelta2`, `batchObj_eq_add_parts`,
  `exactIfoFactor_sandwich`, `exists_optimal_batch_size`.
* Continuous relaxation and endpoint analysis:
  `hasDerivAt_batchObjReal`, `not_differentiableWithinAt_batchObjReal_right_endpoint`,
  `not_differentiableAt_batchObjReal_right_endpoint`, `batchObjL_mono`, `batchObjDelta2_ge`,
  `batchObjDelta2_eq_iff`, `batchObjDelta1_at_n`, `a1Batch_self`, `a2Batch_self`,
  `batchObj_at_m`, `batchObj_at_n`, `batchObj_n_lt_m_iff`.

## Source correspondence

From `arXiv_SILAGE.tex` (`arXiv:2606.15832v2`):
* `\label{cor:silage_ngt_m_arbitrary_init}`, `\label{eq:09709fy09gf}`: `stepsizeNgtMMax`,
  `alg2StepGradCost`, `alg2StepGradCost_le`, `silage_ngt_m_complexity_arbitrary_init`,
  `silage_ngt_m_complexity_balanced_batch`, `silage_ngt_m_complexity_exact_init`.
* `\label{theo:silage_pl_ngtm}`, `\label{eq:silage_pl_rate_ngtm}`:
  `xiNgtM`, `xiNgtM_nonneg`, `lyapunovPLNgtMVal`, `silage_ngt_m_pl_general`, `silage_ngt_m_pl`.
* `\label{sec:app-opt-bgrp}`: `a1Batch_bounds`, `a2Batch_decomp`, `a2Batch_bounds`,
  `exactIfoFactor`, `batchObjReal`, `batchObj`, `batchObjL`, `batchObjDelta1`, `batchObjDelta2`,
  `exactIfoFactor_sandwich`, `exists_optimal_batch_size`, `hasDerivAt_batchObjReal`,
  `not_differentiableWithinAt_batchObjReal_right_endpoint`,
  `not_differentiableAt_batchObjReal_right_endpoint`, `batchObjL_mono`, `batchObjDelta2_ge`,
  `batchObjDelta2_eq_iff`, `batchObjDelta1_at_n`, `a1Batch_self`, `a2Batch_self`, `batchObj_at_m`,
  `batchObj_at_n`, `batchObj_n_lt_m_iff`.

## Formalization Notes

* In `arXiv_SILAGE.tex` (Appendix D.4,
  lines 3992–3999 of `arXiv:2606.15832v2`), the formula for `Φ'(b_grp)` is stated for
  `b_grp ∈ [1, n]`. At the right endpoint `b_grp = n`, whenever `δ₁ > 0` and `m, n ≥ 1`, `Φ` is
  not differentiable on `[1, n]` (its left difference quotient diverges to `-∞`, and the stated
  expression divides by `2 √(n - b_grp) = 0`). The formalization restricts `hasDerivAt_batchObjReal`
  to `(0, n)` (`0 < b < n`) and proves the non-differentiability counterexample at `b = n = 2`
  (`not_differentiableWithinAt_batchObjReal_right_endpoint` and
  `not_differentiableAt_batchObjReal_right_endpoint`). -/

public section

noncomputable section

namespace Papers.arxiv_2606_15832

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Batch-size coefficient bounds (Appendix D.4) -/

/-- Exact two-sided bounds `5 (n - b_grp) ≤ A_1(b_grp) ≤ 14 (n - b_grp)` for `2 ≤ n` and
`b_grp ≤ n`. -/
theorem a1Batch_bounds {n b_grp : ℕ} (hn2 : 2 ≤ n) (hbn : b_grp ≤ n) :
    5 * ((n : ℝ) - (b_grp : ℝ)) ≤ a1Batch n b_grp ∧
      a1Batch n b_grp ≤ 14 * ((n : ℝ) - (b_grp : ℝ)) := by
  rw [a1Batch_apply]
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hbn_cast : (b_grp : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hdiff_nn : 0 ≤ (n : ℝ) - (b_grp : ℝ) := sub_nonneg.mpr hbn_cast
  have h5 : (5 : ℝ) ≤ (5 * (n : ℝ) + 4) / ((n : ℝ) - 1) := by
    rw [le_div_iff₀ hn1_pos]; linarith
  have h14 : (5 * (n : ℝ) + 4) / ((n : ℝ) - 1) ≤ 14 := by
    rw [div_le_iff₀ hn1_pos]; linarith
  rw [mul_div_assoc]
  exact ⟨mul_le_mul_of_nonneg_left h5 hdiff_nn |>.trans_eq' (by ring),
    (mul_le_mul_of_nonneg_left h14 hdiff_nn).trans_eq (by ring)⟩

/-- Exact decomposition
`A_2(b_grp) = n / (2 b_grp) + (2 b_grp^2 - (7/2) b_grp + n) / (b_grp n)` for `2 ≤ n` and
`1 ≤ b_grp`. -/
theorem a2Batch_decomp {n b_grp : ℕ} (hn2 : 2 ≤ n) (hb1 : 1 ≤ b_grp) :
    a2Batch n b_grp = (n : ℝ) / (2 * (b_grp : ℝ)) +
      (2 * (b_grp : ℝ) ^ 2 - (7 / 2 : ℝ) * (b_grp : ℝ) + (n : ℝ)) /
        ((b_grp : ℝ) * (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb_ne : (b_grp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [a2Batch_apply]; field_simp [hn_ne, hb_ne]; ring

/-- Two-sided bounds `n / (2 b_grp) < A_2(b_grp) ≤ 7 n / (2 b_grp)` for `2 ≤ n` and
`1 ≤ b_grp ≤ n`. -/
theorem a2Batch_bounds {n b_grp : ℕ} (hn2 : 2 ≤ n) (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) :
    (n : ℝ) / (2 * (b_grp : ℝ)) < a2Batch n b_grp ∧
      a2Batch n b_grp ≤ 7 * (n : ℝ) / (2 * (b_grp : ℝ)) := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hb1_cast : (1 : ℝ) ≤ (b_grp : ℝ) := by exact_mod_cast hb1
  have hbn_cast : (b_grp : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
  have hden_pos : (0 : ℝ) < (b_grp : ℝ) * (n : ℝ) := by positivity
  have hpar_pos : 0 < 2 * (b_grp : ℝ) ^ 2 - (7 / 2 : ℝ) * (b_grp : ℝ) + (n : ℝ) := by
    nlinarith [sq_nonneg ((b_grp : ℝ) - 1)]
  have hlo : (n : ℝ) / (2 * (b_grp : ℝ)) < a2Batch n b_grp := by
    rw [a2Batch_decomp hn2 hb1]
    linarith [div_pos hpar_pos hden_pos]
  have hhi : a2Batch n b_grp ≤ 7 * (n : ℝ) / (2 * (b_grp : ℝ)) := by
    rw [a2Batch_apply, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact ⟨hlo, hhi⟩

/-- Exact value of `a1Batch` at `b_grp = n`. -/
theorem a1Batch_self (n : ℕ) : a1Batch n n = 0 := by
  rw [a1Batch_apply]; simp

/-- Exact value `A_2(n) = (5 / 2) * (1 - 1 / n)` at `b_grp = n` for `0 < n`. -/
theorem a2Batch_self {n : ℕ} (hn : 0 < n) :
    a2Batch n n = (5 / 2 : ℝ) * (1 - 1 / (n : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [a2Batch_apply]; field_simp [hn_ne]; ring

/-! ### Corollary 2: Stepsize schedule and oracle complexity (`n > m`) -/

/-- Largest admissible nonconvex stepsize
`(L + √(δ₁^2 A_1(b_grp) + δ₂^2 A_2(b_grp)))⁻¹` for SILAGE in the `n > m` regime. -/
def stepsizeNgtMMax (L δ₁ δ₂ : ℝ) (n b_grp : ℕ) : ℝ :=
  (L + Real.sqrt (δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp))⁻¹

theorem stepsizeNgtMMax_def :
    stepsizeNgtMMax = fun L δ₁ δ₂ (n b_grp : ℕ) ↦
      (L + Real.sqrt (δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp))⁻¹ := by rfl

@[simp]
theorem stepsizeNgtMMax_apply (L δ₁ δ₂ : ℝ) (n b_grp : ℕ) :
    stepsizeNgtMMax L δ₁ δ₂ n b_grp =
      (L + Real.sqrt (δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp))⁻¹ := by rfl

/-- Positivity of `stepsizeNgtMMax L δ₁ δ₂ n b_grp` whenever `0 < L`. -/
theorem stepsizeNgtMMax_pos {L : ℝ} (hL : 0 < L) (δ₁ δ₂ : ℝ) (n b_grp : ℕ) :
    0 < stepsizeNgtMMax L δ₁ δ₂ n b_grp := by
  rw [stepsizeNgtMMax_apply]
  exact inv_pos.mpr (add_pos_of_pos_of_nonneg hL (Real.sqrt_nonneg _))

/-- Per-iteration component-gradient evaluation count of SILAGE in the `n > m` regime:
`m + 2 b_grp - 1` when `b_grp < n` and `m + 2 (b_grp - 1)` when `b_grp = n`. -/
def alg2StepGradCost (m n b_grp : ℕ) : ℕ :=
  if b_grp < n then m + 2 * b_grp - 1 else m + 2 * (b_grp - 1)

theorem alg2StepGradCost_def (m n b_grp : ℕ) :
    alg2StepGradCost m n b_grp =
      if b_grp < n then m + 2 * b_grp - 1 else m + 2 * (b_grp - 1) := by rfl

@[simp]
theorem alg2StepGradCost_apply (m n b_grp : ℕ) :
    alg2StepGradCost m n b_grp =
      if b_grp < n then m + 2 * b_grp - 1 else m + 2 * (b_grp - 1) := by rfl

/-- Linear upper bound `alg2StepGradCost m n b_grp ≤ 2 * (m + b_grp)`. -/
theorem alg2StepGradCost_le (m n b_grp : ℕ) :
    (alg2StepGradCost m n b_grp : ℝ) ≤ 2 * ((m : ℝ) + (b_grp : ℝ)) := by
  rw [alg2StepGradCost_apply]
  by_cases hlt : b_grp < n
  · simp only [hlt, ↓reduceIte]
    have hnat : m + 2 * b_grp - 1 ≤ 2 * (m + b_grp) := by omega
    exact_mod_cast hnat
  · simp only [hlt, ↓reduceIte]
    have hnat : m + 2 * (b_grp - 1) ≤ 2 * (m + b_grp) := by omega
    exact_mod_cast hnat

/-- Iteration and component-gradient oracle complexity of SILAGE (`n > m` regime) under arbitrary
initial table `g₀` and general group batch size `1 ≤ b_grp ≤ n`. -/
theorem silage_ngt_m_complexity_arbitrary_init {d n m b_grp : ℕ} (hm : 0 < m) (hnm : m < n)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {finf L δ₁ δ₂ ε : ℝ} (hL : 0 < L) (hε : 0 < ε) (hlow : IsLowerBounded fij finf)
    (hsmooth : IsAvgSmooth fij L) (hδ₁ : IsAcrossGroupSimilar fij δ₁)
    (hδ₂ : IsWithinGroupSimilar fij δ₂) (hdiff : ∀ i j, Differentiable ℝ (fij i j))
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) {T : ℕ}
    (hT : 2 * (stepsizeNgtMMax L δ₁ δ₂ n b_grp)⁻¹ *
        lyapunovNgtMVal fij finf (stepsizeNgtMMax L δ₁ δ₂ n b_grp) x₀ g₀ / ε ≤ (T : ℝ) + 1) :
    ∫ ω, ‖gradient (avgObj fij) (alg2OutX fij (stepsizeNgtMMax L δ₁ δ₂ n b_grp) x₀ g₀ T ω)‖ ^ 2
        ∂(alg2OutMeasure (hm.trans hnm) hm hb1 hbn T) ≤ ε ∧
      (alg2StepGradCost m n b_grp : ℝ) ≤ 2 * ((m : ℝ) + (b_grp : ℝ)) := by
  set γ := stepsizeNgtMMax L δ₁ δ₂ n b_grp
  set Ψ₀ := lyapunovNgtMVal fij finf γ x₀ g₀
  have hγ0 : 0 < γ := stepsizeNgtMMax_pos hL δ₁ δ₂ n b_grp
  have hconv := silage_ngt_m_convergence hm hnm hb1 hbn hL hlow hsmooth hδ₁ hδ₂ hdiff
    hγ0 (by rw [← stepsizeNgtMMax_apply]) x₀ g₀ T
  have hT_pos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hmul : 2 * γ⁻¹ * Ψ₀ ≤ ((T : ℝ) + 1) * ε := (div_le_iff₀ hε).mp hT
  have hstat : 2 * Ψ₀ / (γ * ((T : ℝ) + 1)) ≤ ε := by
    rw [div_le_iff₀ (mul_pos hγ0 hT_pos)]
    have hmul_γ := mul_le_mul_of_nonneg_left hmul hγ0.le
    linarith [show γ * (2 * γ⁻¹ * Ψ₀) = 2 * Ψ₀ by field_simp [hγ0.ne']]
  exact ⟨hconv.trans hstat, alg2StepGradCost_le m n b_grp⟩

/-- Balanced batch-size `b_grp = m` inverse-stepsize bound and post-initialization
component-gradient complexity of SILAGE (`n > m` regime) under arbitrary initial table `g₀`. -/
theorem silage_ngt_m_complexity_balanced_batch {d n m : ℕ} (hm : 0 < m) (hnm : m < n)
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {finf L δ₁ δ₂ ε : ℝ} (hL : 0 < L)
    (hε : 0 < ε) (hlow : IsLowerBounded fij finf) (hsmooth : IsAvgSmooth fij L)
    (hδ₁ : IsAcrossGroupSimilar fij δ₁) (hδ₂ : IsWithinGroupSimilar fij δ₂)
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (x₀ : EuclideanSpace ℝ (Fin d))
    (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    let γ : ℝ := stepsizeNgtMMax L δ₁ δ₂ n m
    let Ψ₀ : ℝ := lyapunovNgtMVal fij finf γ x₀ g₀
    let T : ℕ := ⌊2 * γ⁻¹ * Ψ₀ / ε⌋₊
    let B : ℝ := (m : ℝ) * L + Real.sqrt 14 * (m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ)) * δ₁ +
      Real.sqrt (7 / 2) * Real.sqrt ((n : ℝ) * (m : ℝ)) * δ₂
    (m : ℝ) * γ⁻¹ ≤ B ∧
      ∫ ω, ‖gradient (avgObj fij) (alg2OutX fij γ x₀ g₀ T ω)‖ ^ 2
          ∂(alg2OutMeasure (hm.trans hnm) hm hm hnm.le T) ≤ ε ∧
        ((T : ℝ) + 1) * (alg2StepGradCost m n m : ℝ) ≤ 8 * B * Ψ₀ / ε + 4 * (m : ℝ) := by
  dsimp only
  set γ : ℝ := stepsizeNgtMMax L δ₁ δ₂ n m
  set Ψ₀ : ℝ := lyapunovNgtMVal fij finf γ x₀ g₀
  set K : ℝ := 2 * γ⁻¹ * Ψ₀ / ε
  set T : ℕ := ⌊K⌋₊
  have hn2 : 2 ≤ n := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hδ₁0 : 0 ≤ δ₁ := (isAcrossGroupSimilar_iff.mp hδ₁).1
  have hδ₂0 : 0 ≤ δ₂ := (isWithinGroupSimilar_iff.mp hδ₂).1
  have hγ0 : 0 < γ := stepsizeNgtMMax_pos hL δ₁ δ₂ n m
  have hΨ₀_nn : 0 ≤ Ψ₀ := lyapunovNgtMVal_nonneg hlow hγ0.le x₀ g₀
  have hγ_inv_nn : 0 ≤ γ⁻¹ := inv_nonneg.mpr hγ0.le
  have hA1 := (a1Batch_bounds hn2 hnm.le).2
  have hA2 := (a2Batch_bounds hn2 hm hnm.le).2
  have hsqrt_sub : Real.sqrt (δ₁ ^ 2 * a1Batch n m + δ₂ ^ 2 * a2Batch n m) ≤
      Real.sqrt (δ₁ ^ 2 * a1Batch n m) + Real.sqrt (δ₂ ^ 2 * a2Batch n m) := by
    have h1_nn : 0 ≤ δ₁ ^ 2 * a1Batch n m := mul_nonneg (sq_nonneg _) (a1Batch_nonneg hn2 hnm.le)
    have h2_nn : 0 ≤ δ₂ ^ 2 * a2Batch n m := mul_nonneg (sq_nonneg _) (a2Batch_pos hn2 hm).le
    rw [Real.sqrt_le_left (by positivity), add_pow_two, Real.sq_sqrt h1_nn, Real.sq_sqrt h2_nn]
    linarith [mul_nonneg (Real.sqrt_nonneg (δ₁ ^ 2 * a1Batch n m))
      (Real.sqrt_nonneg (δ₂ ^ 2 * a2Batch n m))]
  have hs1 : (m : ℝ) * Real.sqrt (δ₁ ^ 2 * a1Batch n m) ≤
      Real.sqrt 14 * (m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ)) * δ₁ := by
    have hmul : δ₁ ^ 2 * a1Batch n m ≤ δ₁ ^ 2 * (14 * ((n : ℝ) - (m : ℝ))) :=
      mul_le_mul_of_nonneg_left hA1 (sq_nonneg _)
    calc (m : ℝ) * Real.sqrt (δ₁ ^ 2 * a1Batch n m)
        ≤ (m : ℝ) * Real.sqrt (δ₁ ^ 2 * (14 * ((n : ℝ) - (m : ℝ)))) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmul) hm_pos.le
      _ = (m : ℝ) * (δ₁ * (Real.sqrt 14 * Real.sqrt ((n : ℝ) - (m : ℝ)))) := by
          rw [Real.sqrt_mul (sq_nonneg δ₁), Real.sqrt_sq hδ₁0,
            Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 14)]
      _ = Real.sqrt 14 * (m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ)) * δ₁ := by ring
  have hs2 : (m : ℝ) * Real.sqrt (δ₂ ^ 2 * a2Batch n m) ≤
      Real.sqrt (7 / 2) * Real.sqrt ((n : ℝ) * (m : ℝ)) * δ₂ := by
    have hmul : δ₂ ^ 2 * a2Batch n m ≤ δ₂ ^ 2 * (7 * (n : ℝ) / (2 * (m : ℝ))) :=
      mul_le_mul_of_nonneg_left hA2 (sq_nonneg _)
    calc (m : ℝ) * Real.sqrt (δ₂ ^ 2 * a2Batch n m)
        ≤ (m : ℝ) * Real.sqrt (δ₂ ^ 2 * (7 * (n : ℝ) / (2 * (m : ℝ)))) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmul) hm_pos.le
      _ = δ₂ * ((m : ℝ) * Real.sqrt ((7 / 2 : ℝ) * ((n : ℝ) / (m : ℝ)))) := by
          rw [Real.sqrt_mul (sq_nonneg δ₂), Real.sqrt_sq hδ₂0,
            show 7 * (n : ℝ) / (2 * (m : ℝ)) = (7 / 2 : ℝ) * ((n : ℝ) / (m : ℝ)) by ring]; ring
      _ = δ₂ * (Real.sqrt (7 / 2) * ((m : ℝ) * Real.sqrt ((n : ℝ) / (m : ℝ)))) := by
          rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 7 / 2)]; ring
      _ = Real.sqrt (7 / 2) * Real.sqrt ((n : ℝ) * (m : ℝ)) * δ₂ := by
          have hnm_sqrt : (m : ℝ) * Real.sqrt ((n : ℝ) / (m : ℝ)) =
              Real.sqrt ((n : ℝ) * (m : ℝ)) := by
            calc (m : ℝ) * Real.sqrt ((n : ℝ) / (m : ℝ))
                = Real.sqrt ((m : ℝ) ^ 2) * Real.sqrt ((n : ℝ) / (m : ℝ)) :=
                  congrArg (· * _) (Real.sqrt_sq hm_pos.le).symm
              _ = Real.sqrt ((m : ℝ) ^ 2 * ((n : ℝ) / (m : ℝ))) :=
                  (Real.sqrt_mul (sq_nonneg _) _).symm
              _ = Real.sqrt ((n : ℝ) * (m : ℝ)) := by
                  congr 1; field_simp [hm_pos.ne']
          rw [hnm_sqrt]; ring
  have hB : (m : ℝ) * γ⁻¹ ≤ (m : ℝ) * L +
      Real.sqrt 14 * (m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ)) * δ₁ +
      Real.sqrt (7 / 2) * Real.sqrt ((n : ℝ) * (m : ℝ)) * δ₂ := by
    rw [show γ = stepsizeNgtMMax L δ₁ δ₂ n m from rfl, stepsizeNgtMMax_apply, inv_inv]
    nlinarith [hsqrt_sub, hs1, hs2]
  have hT_low : 2 * γ⁻¹ * Ψ₀ / ε ≤ (T : ℝ) + 1 := (Nat.lt_floor_add_one K).le
  have hconv := silage_ngt_m_complexity_arbitrary_init hm hnm hm hnm.le hL hε hlow hsmooth
    hδ₁ hδ₂ hdiff x₀ g₀ hT_low
  have hT_up : (T : ℝ) + 1 ≤ K + 1 := by linarith [Nat.floor_le (by positivity : 0 ≤ K)]
  have hcost : (alg2StepGradCost m n m : ℝ) ≤ 4 * (m : ℝ) := by
    have hc := alg2StepGradCost_le m n m; linarith
  have hprod : ((T : ℝ) + 1) * (alg2StepGradCost m n m : ℝ) ≤ (K + 1) * (4 * (m : ℝ)) :=
    mul_le_mul hT_up hcost (Nat.cast_nonneg _) (by positivity)
  have hprod2 : (K + 1) * (4 * (m : ℝ)) = 8 * ((m : ℝ) * γ⁻¹) * Ψ₀ / ε + 4 * (m : ℝ) := by
    dsimp only [K]; field_simp [hε.ne']; ring
  have hB_bound : 8 * ((m : ℝ) * γ⁻¹) * Ψ₀ / ε + 4 * (m : ℝ) ≤
      8 * ((m : ℝ) * L + Real.sqrt 14 * (m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ)) * δ₁ +
        Real.sqrt (7 / 2) * Real.sqrt ((n : ℝ) * (m : ℝ)) * δ₂) * Ψ₀ / ε + 4 * (m : ℝ) := by
    have hmul : 8 * ((m : ℝ) * γ⁻¹) * Ψ₀ ≤
        8 * ((m : ℝ) * L + Real.sqrt 14 * (m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ)) * δ₁ +
          Real.sqrt (7 / 2) * Real.sqrt ((n : ℝ) * (m : ℝ)) * δ₂) * Ψ₀ := by
      nlinarith [hB, hΨ₀_nn]
    linarith [div_le_div_of_nonneg_right hmul hε.le]
  exact ⟨hB, hconv.1, hprod.trans (hprod2 ▸ hB_bound)⟩

/-- Total component-gradient complexity of SILAGE (`n > m` regime) under exact group-gradient
initialization `g₀ = fun i ↦ ∇f_i(x₀)` and balanced batch size `b_grp = m`, including
initialization cost `n * m`. -/
theorem silage_ngt_m_complexity_exact_init {d n m : ℕ} (hm : 0 < m) (hnm : m < n)
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {finf L δ₁ δ₂ ε : ℝ} (hL : 0 < L)
    (hε : 0 < ε) (hlow : IsLowerBounded fij finf) (hsmooth : IsAvgSmooth fij L)
    (hδ₁ : IsAcrossGroupSimilar fij δ₁) (hδ₂ : IsWithinGroupSimilar fij δ₂)
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (x₀ : EuclideanSpace ℝ (Fin d))
    {g₀ : Fin n → EuclideanSpace ℝ (Fin d)} (hg₀ : g₀ = fun i ↦ gradient (groupObj fij i) x₀) :
    let γ : ℝ := stepsizeNgtMMax L δ₁ δ₂ n m
    let Δ₀ : ℝ := avgObj fij x₀ - finf
    let T : ℕ := ⌊2 * γ⁻¹ * Δ₀ / ε⌋₊
    let B : ℝ := (m : ℝ) * L + Real.sqrt 14 * (m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ)) * δ₁ +
      Real.sqrt (7 / 2) * Real.sqrt ((n : ℝ) * (m : ℝ)) * δ₂
    ∫ ω, ‖gradient (avgObj fij) (alg2OutX fij γ x₀ g₀ T ω)‖ ^ 2
        ∂(alg2OutMeasure (hm.trans hnm) hm hm hnm.le T) ≤ ε ∧
      (n * m : ℝ) + ((T : ℝ) + 1) * (alg2StepGradCost m n m : ℝ) ≤
        (n * m : ℝ) + 8 * B * Δ₀ / ε + 4 * (m : ℝ) := by
  dsimp only
  have hexact : lyapunovNgtMVal fij finf (stepsizeNgtMMax L δ₁ δ₂ n m) x₀ g₀ =
      avgObj fij x₀ - finf := by
    rw [hg₀]; exact lyapunovNgtMVal_exact_init hdiff finf _ x₀
  have hbal := silage_ngt_m_complexity_balanced_batch hm hnm hL hε hlow hsmooth hδ₁ hδ₂ hdiff
    x₀ g₀
  dsimp only at hbal; rw [hexact] at hbal
  exact ⟨hbal.2.1, by linarith [hbal.2.2]⟩

/-! ### Theorem 4: Linear convergence under the Polyak–Łojasiewicz condition (`n > m`) -/

/-- Batch-dependent similarity parameter `Ξ_{n, b_grp}` entering the Polyak–Łojasiewicz stepsize
in the `n > m` regime. -/
def xiNgtM (n b_grp : ℕ) (δ₁ δ₂ : ℝ) : ℝ :=
  (2 * ((n : ℝ) - (b_grp : ℝ)) / ((n : ℝ) - 1)) *
      ((n : ℝ) / (3 * (b_grp : ℝ)) + 4 * ((n : ℝ) + 1)) * δ₁ ^ 2 +
    (((n : ℝ) ^ 2 + 10 * (n : ℝ) - 23 * (b_grp : ℝ) + 12 * (b_grp : ℝ) ^ 2) /
      (3 * (b_grp : ℝ) * (n : ℝ))) * δ₂ ^ 2

theorem xiNgtM_def :
    xiNgtM = fun (n b_grp : ℕ) (δ₁ δ₂ : ℝ) ↦
      (2 * ((n : ℝ) - (b_grp : ℝ)) / ((n : ℝ) - 1)) *
          ((n : ℝ) / (3 * (b_grp : ℝ)) + 4 * ((n : ℝ) + 1)) * δ₁ ^ 2 +
        (((n : ℝ) ^ 2 + 10 * (n : ℝ) - 23 * (b_grp : ℝ) + 12 * (b_grp : ℝ) ^ 2) /
          (3 * (b_grp : ℝ) * (n : ℝ))) * δ₂ ^ 2 := by rfl

@[simp]
theorem xiNgtM_apply (n b_grp : ℕ) (δ₁ δ₂ : ℝ) :
    xiNgtM n b_grp δ₁ δ₂ =
      (2 * ((n : ℝ) - (b_grp : ℝ)) / ((n : ℝ) - 1)) *
          ((n : ℝ) / (3 * (b_grp : ℝ)) + 4 * ((n : ℝ) + 1)) * δ₁ ^ 2 +
        (((n : ℝ) ^ 2 + 10 * (n : ℝ) - 23 * (b_grp : ℝ) + 12 * (b_grp : ℝ) ^ 2) /
          (3 * (b_grp : ℝ) * (n : ℝ))) * δ₂ ^ 2 := by rfl

/-- Nonnegativity of `xiNgtM n b_grp δ₁ δ₂` for `2 ≤ n` and `1 ≤ b_grp ≤ n`. -/
theorem xiNgtM_nonneg {n b_grp : ℕ} (hn2 : 2 ≤ n) (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n)
    (δ₁ δ₂ : ℝ) : 0 ≤ xiNgtM n b_grp δ₁ δ₂ := by
  rw [xiNgtM_apply]
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hb1_cast : (1 : ℝ) ≤ (b_grp : ℝ) := by exact_mod_cast hb1
  have hbn_cast : (b_grp : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbn
  have h1 : 0 ≤ (2 * ((n : ℝ) - (b_grp : ℝ)) / ((n : ℝ) - 1)) *
      ((n : ℝ) / (3 * (b_grp : ℝ)) + 4 * ((n : ℝ) + 1)) * δ₁ ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith)) (by positivity)) (sq_nonneg _)
  have hnum2 : 0 ≤ (n : ℝ) ^ 2 + 10 * (n : ℝ) - 23 * (b_grp : ℝ) + 12 * (b_grp : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ((b_grp : ℝ) - 1)]
  have h2 : 0 ≤ (((n : ℝ) ^ 2 + 10 * (n : ℝ) - 23 * (b_grp : ℝ) + 12 * (b_grp : ℝ) ^ 2) /
      (3 * (b_grp : ℝ) * (n : ℝ))) * δ₂ ^ 2 :=
    mul_nonneg (div_nonneg hnum2 (by positivity)) (sq_nonneg _)
  linarith

/-- Initial Polyak–Łojasiewicz Lyapunov potential
`Ψ_PL^0 = (f(x^0) - f*) + (γ n / 3) ‖g^0 - ∇f(x^0)‖^2 + 4 γ (1 / n) ∑_i ‖g_i^0 - ∇f_i(x^0)‖^2`
in the `n > m` regime. -/
def lyapunovPLNgtMVal {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (avgObj fij x₀ - ⨅ y, avgObj fij y) +
    (γ * (n : ℝ) / 3) * ‖tableAvg g₀ - gradient (avgObj fij) x₀‖ ^ 2 +
    4 * γ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g₀ i - gradient (groupObj fij i) x₀‖ ^ 2)

theorem lyapunovPLNgtMVal_def {d n m : ℕ}
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ) :
    lyapunovPLNgtMVal fij γ = fun x₀ g₀ ↦
      (avgObj fij x₀ - ⨅ y, avgObj fij y) +
        (γ * (n : ℝ) / 3) * ‖tableAvg g₀ - gradient (avgObj fij) x₀‖ ^ 2 +
        4 * γ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g₀ i - gradient (groupObj fij i) x₀‖ ^ 2) := by rfl

@[simp]
theorem lyapunovPLNgtMVal_apply {d n m : ℕ}
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    lyapunovPLNgtMVal fij γ x₀ g₀ =
      (avgObj fij x₀ - ⨅ y, avgObj fij y) +
        (γ * (n : ℝ) / 3) * ‖tableAvg g₀ - gradient (avgObj fij) x₀‖ ^ 2 +
        4 * γ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g₀ i - gradient (groupObj fij i) x₀‖ ^ 2) := by rfl

/-- Cleared-denominator Polyak–Łojasiewicz linear convergence for SILAGE in the `n > m` regime,
valid for all `L ≥ 0` when `2 ≤ n`, `0 < m`, and `1 ≤ b_grp ≤ n`. -/
theorem silage_ngt_m_pl_general {d n m b_grp : ℕ} (hn2 : 2 ≤ n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) {L δ₁ δ₂ μ γ : ℝ}
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsmooth : IsAvgSmooth fij L) (hδ₁ : IsAcrossGroupSimilar fij δ₁)
    (hδ₂ : IsWithinGroupSimilar fij δ₂) (hPL : IsAvgPL fij μ)
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (hγ0 : 0 < γ)
    (hγL : γ * (L + Real.sqrt (2 * xiNgtM n b_grp δ₁ δ₂)) ≤ 1)
    (hγμ : γ ≤ 1 / (3 * μ * (n : ℝ)))
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∫ ξ, (avgObj fij (alg2IterX fij γ x₀ g₀ ξ T) - ⨅ y, avgObj fij y)
        ∂(alg2TrajMeasure (by omega) hm hb1 hbn) ≤
      (1 - γ * μ) ^ T * lyapunovPLNgtMVal fij γ x₀ g₀ := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hb_ne : (b_grp : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by linarith
  obtain ⟨_, hμ, _⟩ := isAvgPL_iff.mp hPL
  set P := alg2TrajMeasure hn hm hb1 hbn
  let Eglob : ℕ → ℝ := fun t ↦
    ∫ ξ, ‖alg2IterEst fij γ x₀ g₀ ξ t - gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2 ∂P
  let Eavg : ℕ → ℝ := fun t ↦ ∫ ξ, ((n : ℝ)⁻¹ * ∑ i : Fin n,
    ‖alg2IterTable fij γ x₀ g₀ ξ t i -
      gradient (groupObj fij i) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2) ∂P
  let Ψ : ℕ → ℝ := fun t ↦ ((n : ℝ) / 3) * Eglob t + 4 * Eavg t
  have hΨ_nn : ∀ t, 0 ≤ Ψ t := fun t ↦ by
    have h1 : 0 ≤ Eglob t := integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ Eavg t := integral_nonneg fun _ ↦
      mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    dsimp only [Ψ]; positivity
  have hγ_lt_inv : γ < 1 / μ :=
    hγμ.trans_lt (div_lt_div_of_pos_left one_pos hμ (by nlinarith))
  have hγμn : γ * μ * (n : ℝ) ≤ 1 / 3 := by
    have hm1 := (le_div_iff₀ (by positivity : 0 < 3 * μ * (n : ℝ))).mp hγμ; linarith
  have hstep_coef : L / 2 - 1 / (2 * γ) + γ * xiNgtM n b_grp δ₁ δ₂ ≤ 0 := by
    have ha : 0 ≤ 2 * xiNgtM n b_grp δ₁ δ₂ :=
      mul_nonneg (by norm_num) (xiNgtM_nonneg hn2 hb1 hbn δ₁ δ₂)
    have hL_nn := (isAvgSmooth_iff_lipschitz.mp hsmooth).1
    have hs : γ * Real.sqrt (2 * xiNgtM n b_grp δ₁ δ₂) ≤ 1 := by
      linarith [mul_nonneg hγ0.le hL_nn]
    have hq : (2 * xiNgtM n b_grp δ₁ δ₂) * γ ^ 2 + L * γ ≤ 1 := calc
      (2 * xiNgtM n b_grp δ₁ δ₂) * γ ^ 2 + L * γ
          = (γ * Real.sqrt (2 * xiNgtM n b_grp δ₁ δ₂)) *
              (γ * Real.sqrt (2 * xiNgtM n b_grp δ₁ δ₂)) + L * γ := by
            conv_lhs => rw [← Real.sq_sqrt ha]
            ring
      _ ≤ 1 * (γ * Real.sqrt (2 * xiNgtM n b_grp δ₁ δ₂)) + L * γ := by
            nlinarith [mul_nonneg hγ0.le (Real.sqrt_nonneg (2 * xiNgtM n b_grp δ₁ δ₂)), hs]
      _ ≤ 1 := by linarith
    rw [show L / 2 - 1 / (2 * γ) + γ * xiNgtM n b_grp δ₁ δ₂ =
        ((2 * xiNgtM n b_grp δ₁ δ₂) * γ ^ 2 + L * γ - 1) / (2 * γ) by
      field_simp [hγ0.ne']; ring]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hf_int : ∀ t, Integrable (fun ξ ↦ avgObj fij (alg2IterX fij γ x₀ g₀ ξ t)) P :=
    fun t ↦ integrable_alg2Iter hn hm hb1 hbn fij γ x₀ g₀ (fun x _ ↦ avgObj fij x) t
  have hg_int : ∀ t,
      Integrable (fun ξ ↦ ‖gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2) P :=
    fun t ↦ integrable_alg2Iter hn hm hb1 hbn fij γ x₀ g₀
      (fun x _ ↦ ‖gradient (avgObj fij) x‖ ^ 2) t
  have hs_int : ∀ t, Integrable (fun ξ ↦
      ‖alg2IterX fij γ x₀ g₀ ξ (t + 1) - alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2) P := fun t ↦ by
    have hfn : (fun ξ : ℕ → Alg2StepDraw n m b_grp ↦
          ‖alg2IterX fij γ x₀ g₀ ξ (t + 1) - alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2) =
        fun ξ ↦ ‖alg2IterX fij γ x₀ g₀ ξ t - γ • tableAvg (alg2IterTable fij γ x₀ g₀ ξ t) -
          alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2 := by
      ext ξ; simp only [alg2IterX_succ, alg2IterEst_eq_tableAvg]
    rw [hfn]; exact integrable_alg2Iter hn hm hb1 hbn fij γ x₀ g₀
      (fun x g ↦ ‖x - γ • tableAvg g - x‖ ^ 2) t
  have hrec : ∀ t, (∫ ξ, avgObj fij (alg2IterX fij γ x₀ g₀ ξ (t + 1)) ∂P) + γ * Ψ (t + 1) ≤
      (∫ ξ, avgObj fij (alg2IterX fij γ x₀ g₀ ξ t) ∂P) -
        (γ / 2) * (∫ ξ, ‖gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2 ∂P) +
        (1 - γ * μ) * γ * Ψ t + γ * 0 := fun t ↦ by
    have hdesc_pt : ∀ ξ : ℕ → Alg2StepDraw n m b_grp,
        avgObj fij (alg2IterX fij γ x₀ g₀ ξ (t + 1)) ≤
          avgObj fij (alg2IterX fij γ x₀ g₀ ξ t) +
            (γ / 2) * ‖alg2IterEst fij γ x₀ g₀ ξ t -
              gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2 -
            (γ / 2) * ‖gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2 +
            (L / 2 - 1 / (2 * γ)) *
              ‖alg2IterX fij γ x₀ g₀ ξ (t + 1) - alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2 := fun ξ ↦ by
      rw [alg2IterX_succ]
      exact inexact_descent (isAvgSmooth_iff.mp hsmooth) hγ0
        (alg2IterX fij γ x₀ g₀ ξ t) (alg2IterEst fij γ x₀ g₀ ξ t)
    have heglob_int : Integrable (fun ξ ↦ ‖alg2IterEst fij γ x₀ g₀ ξ t -
        gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2) P := by
      simp_rw [alg2IterEst_eq_tableAvg]
      exact integrable_alg2Iter hn hm hb1 hbn fij γ x₀ g₀
        (fun x g ↦ ‖tableAvg g - gradient (avgObj fij) x‖ ^ 2) t
    have hrhs_int : Integrable (fun ξ ↦ avgObj fij (alg2IterX fij γ x₀ g₀ ξ t) +
        (γ / 2) * ‖alg2IterEst fij γ x₀ g₀ ξ t -
          gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2 -
        (γ / 2) * ‖gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2 +
        (L / 2 - 1 / (2 * γ)) *
          ‖alg2IterX fij γ x₀ g₀ ξ (t + 1) - alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2) P :=
      (((hf_int t).add (heglob_int.const_mul _)).sub ((hg_int t).const_mul _)).add
        ((hs_int t).const_mul _)
    have hdesc_int := integral_mono (hf_int (t + 1)) hrhs_int hdesc_pt
    have hint12 : Integrable (fun ξ ↦ avgObj fij (alg2IterX fij γ x₀ g₀ ξ t) +
        (γ / 2) * ‖alg2IterEst fij γ x₀ g₀ ξ t -
          gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2) P :=
      (hf_int t).add (heglob_int.const_mul _)
    have hint123 : Integrable (fun ξ ↦ avgObj fij (alg2IterX fij γ x₀ g₀ ξ t) +
        (γ / 2) * ‖alg2IterEst fij γ x₀ g₀ ξ t -
          gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2 -
        (γ / 2) * ‖gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2) P :=
      hint12.sub ((hg_int t).const_mul _)
    have hsplit : ∫ ξ, (avgObj fij (alg2IterX fij γ x₀ g₀ ξ t) +
          (γ / 2) * ‖alg2IterEst fij γ x₀ g₀ ξ t -
            gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2 -
          (γ / 2) * ‖gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2 +
          (L / 2 - 1 / (2 * γ)) *
            ‖alg2IterX fij γ x₀ g₀ ξ (t + 1) - alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2) ∂P =
        (∫ ξ, avgObj fij (alg2IterX fij γ x₀ g₀ ξ t) ∂P) + (γ / 2) * Eglob t -
          (γ / 2) * (∫ ξ, ‖gradient (avgObj fij) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2 ∂P) +
          (L / 2 - 1 / (2 * γ)) *
            ∫ ξ, ‖alg2IterX fij γ x₀ g₀ ξ (t + 1) - alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2 ∂P := by
      rw [integral_add hint123 ((hs_int t).const_mul _),
        integral_sub hint12 ((hg_int t).const_mul _),
        integral_add (hf_int t) (heglob_int.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hsplit] at hdesc_int
    have htbl_eq : (∫ ξ, ∑ i : Fin n, ‖alg2IterTable fij γ x₀ g₀ ξ t i -
        gradient (groupObj fij i) (alg2IterX fij γ x₀ g₀ ξ t)‖ ^ 2 ∂P) = (n : ℝ) * Eavg t := by
      dsimp only [Eavg]; rw [integral_const_mul, mul_inv_cancel_left₀ hn_ne]
    have hg_raw := silage_ngt_m_global_error_integral hn2 hm hb1 hbn hδ₁ hδ₂ hdiff γ x₀ g₀ t
    dsimp only at hg_raw
    have ha_raw := silage_ngt_m_avg_comp_error_integral hn2 hm hb1 hbn hδ₁ hδ₂ hdiff γ x₀ g₀ t
    dsimp only at ha_raw
    rw [htbl_eq] at hg_raw
    let ν := γ * (n : ℝ) / 3
    let ρ := 4 * γ
    have hν_nn : 0 ≤ ν := by positivity
    have hρ_nn : 0 ≤ ρ := by positivity
    have hg_m := mul_le_mul_of_nonneg_left hg_raw hν_nn
    have ha_m := mul_le_mul_of_nonneg_left ha_raw hρ_nn
    have hEglob_nn : 0 ≤ Eglob t := integral_nonneg fun _ ↦ sq_nonneg _
    have hEavg_nn : 0 ≤ Eavg t := integral_nonneg fun _ ↦
      mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hS_nn : 0 ≤ ∫ ξ, ‖alg2IterX fij γ x₀ g₀ ξ (t + 1) - alg2IterX fij γ x₀ g₀ ξ t‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hc1 : γ / 2 + ν * (((n : ℝ) - 2) / (n : ℝ)) ≤ (1 - γ * μ) * ν := by
      have hd : (1 - γ * μ) * ν - (γ / 2 + ν * (((n : ℝ) - 2) / (n : ℝ))) =
          γ * (1 / 6 - (γ * μ * (n : ℝ)) / 3) := by dsimp [ν]; field_simp [hn_ne]; ring
      linarith [mul_nonneg hγ0.le (by linarith : 0 ≤ 1 / 6 - (γ * μ * (n : ℝ)) / 3)]
    have hc2 : ν * ((2 / (n : ℝ) ^ 3) * (n : ℝ)) + ρ * (1 - 1 / (2 * (n : ℝ))) ≤
        (1 - γ * μ) * ρ := by
      have hd : (1 - γ * μ) * ρ -
          (ν * ((2 / (n : ℝ) ^ 3) * (n : ℝ)) + ρ * (1 - 1 / (2 * (n : ℝ)))) =
          (4 * γ / (n : ℝ)) * (1 / 3 - γ * μ * (n : ℝ)) := by
        dsimp [ν, ρ]; field_simp [hn_ne]; ring
      linarith [mul_nonneg (by positivity : 0 ≤ 4 * γ / (n : ℝ))
        (by linarith : 0 ≤ 1 / 3 - γ * μ * (n : ℝ))]
    have hc_xi : ν * (2 * ((n : ℝ) - (b_grp : ℝ)) / ((b_grp : ℝ) * ((n : ℝ) - 1))) * δ₁ ^ 2 +
        ρ * (2 * ((n : ℝ) - (b_grp : ℝ)) * ((n : ℝ) + 1) / ((n : ℝ) - 1)) * δ₁ ^ 2 +
        (ν * (((n : ℝ) ^ 2 - 2 * (n : ℝ) + (b_grp : ℝ)) / ((b_grp : ℝ) * (n : ℝ) ^ 2)) * δ₂ ^ 2 +
          ρ * (((n : ℝ) - 2 * (b_grp : ℝ) + (b_grp : ℝ) ^ 2) /
            ((b_grp : ℝ) * (n : ℝ))) * δ₂ ^ 2) =
        γ * xiNgtM n b_grp δ₁ δ₂ := by
      rw [xiNgtM_apply]; dsimp [ν, ρ]; field_simp [hn_ne, hb_ne, hn1_ne]; ring
    have hΨ1 : γ * Ψ (t + 1) = ν * Eglob (t + 1) + ρ * Eavg (t + 1) := by
      dsimp only [Ψ, ν, ρ]; ring
    have hΨ0 : (1 - γ * μ) * γ * Ψ t = (1 - γ * μ) * (ν * Eglob t + ρ * Eavg t) := by
      dsimp only [Ψ, ν, ρ]; ring
    rw [hΨ1, hΨ0]
    dsimp only [Eglob, Eavg, P] at hdesc_int hg_m ha_m hEglob_nn hEavg_nn hS_nn ⊢
    nlinarith
  have hpl := good_recursion_pl hPL hΨ_nn le_rfl hγ0 hγ_lt_inv
    (fun _ ↦ alg2IterX_zero fij γ x₀ g₀ _) hf_int hg_int hrec T
  have hΨ0 : (avgObj fij x₀ - ⨅ y, avgObj fij y) + γ * Ψ 0 = lyapunovPLNgtMVal fij γ x₀ g₀ := by
    dsimp only [Ψ, Eglob, Eavg]
    simp only [alg2IterX_zero, alg2IterTable_zero, alg2IterEst_zero, integral_const,
      probReal_univ, one_smul, lyapunovPLNgtMVal_apply]
    ring
  rwa [hΨ0, zero_div, add_zero] at hpl

/-- Polyak–Łojasiewicz linear convergence guarantee for SILAGE in the `n > m` regime: for
`0 < γ ≤ min((L + √(2 Ξ_{n, b_grp}))⁻¹, 1 / (3 μ n))` (where `IsAvgPL fij μ` includes lower
boundedness `BddBelow (Set.range (avgObj fij))`), `E[f(x^T) - f*] ≤ (1 - γ μ)^T Ψ_PL^0`. -/
theorem silage_ngt_m_pl {d n m b_grp : ℕ} (hm : 0 < m) (hnm : m < n)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) {L δ₁ δ₂ μ γ : ℝ} (hL : 0 < L)
    {fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsmooth : IsAvgSmooth fij L) (hδ₁ : IsAcrossGroupSimilar fij δ₁)
    (hδ₂ : IsWithinGroupSimilar fij δ₂) (hPL : IsAvgPL fij μ)
    (hdiff : ∀ i j, Differentiable ℝ (fij i j)) (hγ0 : 0 < γ)
    (hγ : γ ≤ min ((L + Real.sqrt (2 * xiNgtM n b_grp δ₁ δ₂))⁻¹) (1 / (3 * μ * (n : ℝ))))
    (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∫ ξ, (avgObj fij (alg2IterX fij γ x₀ g₀ ξ T) - ⨅ y, avgObj fij y)
        ∂(alg2TrajMeasure (hm.trans hnm) hm hb1 hbn) ≤
      (1 - γ * μ) ^ T * lyapunovPLNgtMVal fij γ x₀ g₀ := by
  have hpos : 0 < L + Real.sqrt (2 * xiNgtM n b_grp δ₁ δ₂) :=
    add_pos_of_pos_of_nonneg hL (Real.sqrt_nonneg _)
  have hmul : γ * (L + Real.sqrt (2 * xiNgtM n b_grp δ₁ δ₂)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (hγ.trans (min_le_left _ _)) hpos.le).trans_eq
      (inv_mul_cancel₀ hpos.ne')
  exact silage_ngt_m_pl_general (by omega) hm hb1 hbn hsmooth hδ₁ hδ₂ hPL hdiff hγ0
    hmul (hγ.trans (min_le_right _ _)) x₀ g₀ T

/-! ### Batch-size optimization objective and continuous relaxation (Appendix D.4) -/

/-- Exact per-iteration component-gradient complexity factor
`alg2StepGradCost m n b_grp * (L + √(δ₁^2 A_1(b_grp) + δ₂^2 A_2(b_grp)))`. -/
def exactIfoFactor (m n : ℕ) (L δ₁ δ₂ : ℝ) (b_grp : ℕ) : ℝ :=
  (alg2StepGradCost m n b_grp : ℝ) *
    (L + Real.sqrt (δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp))

theorem exactIfoFactor_def (m n : ℕ) (L δ₁ δ₂ : ℝ) :
    exactIfoFactor m n L δ₁ δ₂ = fun b_grp ↦
      (alg2StepGradCost m n b_grp : ℝ) *
        (L + Real.sqrt (δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp)) := by rfl

@[simp]
theorem exactIfoFactor_apply (m n : ℕ) (L δ₁ δ₂ : ℝ) (b_grp : ℕ) :
    exactIfoFactor m n L δ₁ δ₂ b_grp =
      (alg2StepGradCost m n b_grp : ℝ) *
        (L + Real.sqrt (δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp)) := by rfl

/-- Continuous relaxation `Φ(b) = (m + b) * (L + δ₁ √(n - b) + δ₂ √(n / b))` of the simplified
batch-size oracle complexity objective in Appendix D.4. -/
def batchObjReal (m n L δ₁ δ₂ b : ℝ) : ℝ :=
  (m + b) * (L + δ₁ * Real.sqrt (n - b) + δ₂ * Real.sqrt (n / b))

theorem batchObjReal_def (m n L δ₁ δ₂ : ℝ) :
    batchObjReal m n L δ₁ δ₂ = fun b ↦
      (m + b) * (L + δ₁ * Real.sqrt (n - b) + δ₂ * Real.sqrt (n / b)) := by rfl

@[simp]
theorem batchObjReal_apply (m n L δ₁ δ₂ b : ℝ) :
    batchObjReal m n L δ₁ δ₂ b =
      (m + b) * (L + δ₁ * Real.sqrt (n - b) + δ₂ * Real.sqrt (n / b)) := by rfl

/-- Simplified discrete batch-size objective `Φ(b_grp)` evaluated at integer batch size
`b_grp`. -/
def batchObj (m n : ℕ) (L δ₁ δ₂ : ℝ) (b_grp : ℕ) : ℝ :=
  batchObjReal m n L δ₁ δ₂ b_grp

theorem batchObj_def (m n : ℕ) (L δ₁ δ₂ : ℝ) :
    batchObj m n L δ₁ δ₂ = fun b_grp : ℕ ↦ batchObjReal m n L δ₁ δ₂ (b_grp : ℝ) := by rfl

@[simp]
theorem batchObj_apply (m n : ℕ) (L δ₁ δ₂ : ℝ) (b_grp : ℕ) :
    batchObj m n L δ₁ δ₂ b_grp = batchObjReal m n L δ₁ δ₂ b_grp := by rfl

/-- Smoothness component `Φ_L(b) = (m + b) * L` of the simplified batch objective. -/
def batchObjL (m L b : ℝ) : ℝ := (m + b) * L

theorem batchObjL_def (m L : ℝ) : batchObjL m L = fun b ↦ (m + b) * L := by rfl

@[simp]
theorem batchObjL_apply (m L b : ℝ) : batchObjL m L b = (m + b) * L := by rfl

/-- Across-group heterogeneity component `Φ_{δ₁}(b) = (m + b) * √(n - b) * δ₁`. -/
def batchObjDelta1 (m n δ₁ b : ℝ) : ℝ := (m + b) * Real.sqrt (n - b) * δ₁

theorem batchObjDelta1_def (m n δ₁ : ℝ) :
    batchObjDelta1 m n δ₁ = fun b ↦ (m + b) * Real.sqrt (n - b) * δ₁ := by rfl

@[simp]
theorem batchObjDelta1_apply (m n δ₁ b : ℝ) :
    batchObjDelta1 m n δ₁ b = (m + b) * Real.sqrt (n - b) * δ₁ := by rfl

/-- Within-group heterogeneity component `Φ_{δ₂}(b) = (m + b) * √(n / b) * δ₂`. -/
def batchObjDelta2 (m n δ₂ b : ℝ) : ℝ := (m + b) * Real.sqrt (n / b) * δ₂

theorem batchObjDelta2_def (m n δ₂ : ℝ) :
    batchObjDelta2 m n δ₂ = fun b ↦ (m + b) * Real.sqrt (n / b) * δ₂ := by rfl

@[simp]
theorem batchObjDelta2_apply (m n δ₂ b : ℝ) :
    batchObjDelta2 m n δ₂ b = (m + b) * Real.sqrt (n / b) * δ₂ := by rfl

/-- Additive three-part decomposition `Φ(b) = Φ_L(b) + Φ_{δ₁}(b) + Φ_{δ₂}(b)`. -/
theorem batchObj_eq_add_parts (m n L δ₁ δ₂ b : ℝ) :
    batchObjReal m n L δ₁ δ₂ b =
      batchObjL m L b + batchObjDelta1 m n δ₁ b + batchObjDelta2 m n δ₂ b := by
  simp only [batchObjReal_apply, batchObjL_apply, batchObjDelta1_apply, batchObjDelta2_apply]
  ring

/-- Constant-factor equivalence `(1 / 2) * batchObj ≤ exactIfoFactor ≤ 2 * √14 * batchObj` for
`2 ≤ n`, `1 ≤ b_grp ≤ n`, and `0 ≤ L, δ₁, δ₂`. -/
theorem exactIfoFactor_sandwich {m n b_grp : ℕ} (hn2 : 2 ≤ n)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) {L δ₁ δ₂ : ℝ} (hL : 0 ≤ L) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    (1 / 2 : ℝ) * batchObj m n L δ₁ δ₂ b_grp ≤ exactIfoFactor m n L δ₁ δ₂ b_grp ∧
      exactIfoFactor m n L δ₁ δ₂ b_grp ≤ 2 * Real.sqrt 14 * batchObj m n L δ₁ δ₂ b_grp := by
  have hcost_lo : (m : ℝ) + (b_grp : ℝ) ≤ (alg2StepGradCost m n b_grp : ℝ) := by
    rw [alg2StepGradCost_apply]
    by_cases hlt : b_grp < n
    · simp only [hlt, ↓reduceIte]
      have hnat : m + b_grp ≤ m + 2 * b_grp - 1 := by omega
      exact_mod_cast hnat
    · simp only [hlt, ↓reduceIte]
      have hnat : m + b_grp ≤ m + 2 * (b_grp - 1) := by omega
      exact_mod_cast hnat
  have hcost_hi := alg2StepGradCost_le m n b_grp
  have hA1 := a1Batch_bounds hn2 hbn
  have hA2 := a2Batch_bounds hn2 hb1 hbn
  set X := δ₁ * Real.sqrt ((n : ℝ) - (b_grp : ℝ))
  set Y := δ₂ * Real.sqrt ((n : ℝ) / (b_grp : ℝ))
  have hX_nn : 0 ≤ X := mul_nonneg hδ₁ (Real.sqrt_nonneg _)
  have hY_nn : 0 ≤ Y := mul_nonneg hδ₂ (Real.sqrt_nonneg _)
  have hX_sq : X ^ 2 = δ₁ ^ 2 * ((n : ℝ) - (b_grp : ℝ)) := by
    dsimp [X]; rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr (by exact_mod_cast hbn))]
  have hY_sq : Y ^ 2 = δ₂ ^ 2 * ((n : ℝ) / (b_grp : ℝ)) := by
    dsimp [Y]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hrad_lo : (1 / 4 : ℝ) * (X + Y) ^ 2 ≤
      δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp := by
    have h1 := mul_le_mul_of_nonneg_left hA1.1 (sq_nonneg δ₁)
    have h2 := mul_le_mul_of_nonneg_left hA2.1.le (sq_nonneg δ₂)
    have hid : 5 * (δ₁ ^ 2 * ((n : ℝ) - (b_grp : ℝ))) +
          (1 / 2 : ℝ) * (δ₂ ^ 2 * ((n : ℝ) / (b_grp : ℝ))) - (1 / 4 : ℝ) * (X + Y) ^ 2 =
        (1 / 4 : ℝ) * (Y - X) ^ 2 + (9 / 2 : ℝ) * X ^ 2 := by
      rw [← hX_sq, ← hY_sq]; ring
    nlinarith [sq_nonneg (Y - X), sq_nonneg X,
      show (1 / 2 : ℝ) * (δ₂ ^ 2 * ((n : ℝ) / (b_grp : ℝ))) =
        δ₂ ^ 2 * ((n : ℝ) / (2 * (b_grp : ℝ))) by ring]
  have hsqrt_lo : (1 / 2 : ℝ) * (X + Y) ≤
      Real.sqrt (δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp) := by
    calc (1 / 2 : ℝ) * (X + Y) = Real.sqrt ((1 / 4 : ℝ) * (X + Y) ^ 2) := by
          rw [show (1 / 4 : ℝ) * (X + Y) ^ 2 = ((1 / 2 : ℝ) * (X + Y)) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt (δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp) :=
          Real.sqrt_le_sqrt hrad_lo
  have hrad_hi : δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp ≤
      14 * (X + Y) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hA1.2 (sq_nonneg δ₁)
    have h2 := mul_le_mul_of_nonneg_left hA2.2 (sq_nonneg δ₂)
    have hid : 14 * (X + Y) ^ 2 - (14 * (δ₁ ^ 2 * ((n : ℝ) - (b_grp : ℝ))) +
          (7 / 2 : ℝ) * (δ₂ ^ 2 * ((n : ℝ) / (b_grp : ℝ)))) =
        28 * X * Y + (21 / 2 : ℝ) * Y ^ 2 := by
      rw [← hX_sq, ← hY_sq]; ring
    nlinarith [mul_nonneg hX_nn hY_nn, sq_nonneg Y,
      show (7 / 2 : ℝ) * (δ₂ ^ 2 * ((n : ℝ) / (b_grp : ℝ))) =
        δ₂ ^ 2 * (7 * (n : ℝ) / (2 * (b_grp : ℝ))) by ring]
  have hsqrt_hi : Real.sqrt (δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp) ≤
      Real.sqrt 14 * (X + Y) := by
    calc Real.sqrt (δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp)
        ≤ Real.sqrt (14 * (X + Y) ^ 2) := Real.sqrt_le_sqrt hrad_hi
      _ = Real.sqrt 14 * (X + Y) := by
          rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 14), Real.sqrt_sq (by positivity)]
  have h14_ge1 : 1 ≤ Real.sqrt 14 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hfac_lo : (1 / 2 : ℝ) * (L + X + Y) ≤
      L + Real.sqrt (δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp) := by linarith
  have hfac_hi : L + Real.sqrt (δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp) ≤
      Real.sqrt 14 * (L + X + Y) := by nlinarith [hL]
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) + (b_grp : ℝ) := by positivity
  rw [exactIfoFactor_apply, batchObj_apply, batchObjReal_apply]
  refine ⟨?_, ?_⟩
  · calc (1 / 2 : ℝ) * (((m : ℝ) + (b_grp : ℝ)) * (L + X + Y))
        = ((m : ℝ) + (b_grp : ℝ)) * ((1 / 2 : ℝ) * (L + X + Y)) := by ring
      _ ≤ (alg2StepGradCost m n b_grp : ℝ) *
            (L + Real.sqrt (δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp)) :=
          mul_le_mul hcost_lo hfac_lo (by positivity) (by positivity)
  · calc (alg2StepGradCost m n b_grp : ℝ) *
          (L + Real.sqrt (δ₁ ^ 2 * a1Batch n b_grp + δ₂ ^ 2 * a2Batch n b_grp))
        ≤ (2 * ((m : ℝ) + (b_grp : ℝ))) * (Real.sqrt 14 * (L + X + Y)) :=
          mul_le_mul hcost_hi hfac_hi (by positivity) (by positivity)
      _ = 2 * Real.sqrt 14 * (((m : ℝ) + (b_grp : ℝ)) * (L + X + Y)) := by ring

/-- Existence of an optimal discrete batch size `b_star ∈ Finset.Icc 1 n` minimizing `batchObj`
over `[1, n]` whenever `1 ≤ n`. -/
theorem exists_optimal_batch_size (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (L δ₁ δ₂ : ℝ) :
    ∃ b_star ∈ Finset.Icc 1 n, ∀ b ∈ Finset.Icc 1 n,
      batchObj m n L δ₁ δ₂ b_star ≤ batchObj m n L δ₁ δ₂ b := by
  have hne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  obtain ⟨b_star, hb_mem, hb_min⟩ := Finset.exists_min_image (Finset.Icc 1 n)
    (batchObj m n L δ₁ δ₂) hne
  exact ⟨b_star, hb_mem, hb_min⟩

/-- Exact continuous derivative of `batchObjReal m n L δ₁ δ₂` on `(0, n)` for `0 < n`. -/
theorem hasDerivAt_batchObjReal (m L δ₁ δ₂ : ℝ) {n b : ℝ} (hb0 : 0 < b) (hbn : b < n) :
    HasDerivAt (batchObjReal m n L δ₁ δ₂)
      (L + δ₁ * ((2 * n - m - 3 * b) / (2 * Real.sqrt (n - b))) +
        δ₂ * (Real.sqrt n * (b - m) / (2 * b ^ ((3 : ℝ) / 2)))) b := by
  have hn0 : 0 < n := hb0.trans hbn
  have hnb0 : 0 < n - b := sub_pos.mpr hbn
  have hs1 : HasDerivAt (fun x ↦ Real.sqrt (n - x)) (-(1 : ℝ) / (2 * Real.sqrt (n - b))) b := by
    have hlin : HasDerivAt (fun x ↦ n - x) (-1 : ℝ) b := (hasDerivAt_id b).const_sub n
    exact (HasDerivAt.sqrt hlin hnb0.ne').congr_deriv (by ring)
  have hs2 : HasDerivAt (fun x ↦ Real.sqrt (n / x))
      (-(Real.sqrt n / (2 * b ^ ((3 : ℝ) / 2)))) b := by
    have hdiv : HasDerivAt (fun x ↦ n / x) (-n / b ^ 2) b := by
      simpa [div_eq_mul_inv, mul_neg] using ((hasDerivAt_id b).inv hb0.ne').const_mul n
    have hsq := HasDerivAt.sqrt hdiv (div_pos hn0 hb0).ne'
    have hpow : b ^ ((3 : ℝ) / 2) = b * Real.sqrt b := by
      rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hb0, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have heq : (-n / b ^ 2) / (2 * Real.sqrt (n / b)) =
        -(Real.sqrt n / (2 * b ^ ((3 : ℝ) / 2))) := by
      rw [Real.sqrt_div hn0.le, hpow]
      have hsn : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
      have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb0).ne'
      have hlhs : (-n / b ^ 2) / (2 * (Real.sqrt n / Real.sqrt b)) =
          -(n * Real.sqrt b / (2 * b ^ 2 * Real.sqrt n)) := by
        field_simp [hb0.ne', hsn, hsb]
      rw [hlhs]; congr 1
      rw [div_eq_div_iff (by positivity) (by positivity)]
      calc n * Real.sqrt b * (2 * (b * Real.sqrt b))
          = 2 * n * b * (Real.sqrt b * Real.sqrt b) := by ring
        _ = 2 * n * b * b := by rw [Real.mul_self_sqrt hb0.le]
        _ = 2 * (Real.sqrt n * Real.sqrt n) * b ^ 2 := by
            rw [Real.mul_self_sqrt hn0.le]; ring
        _ = Real.sqrt n * (2 * b ^ 2 * Real.sqrt n) := by ring
    exact heq ▸ hsq
  have hfac : HasDerivAt (fun x ↦ L + δ₁ * Real.sqrt (n - x) + δ₂ * Real.sqrt (n / x))
      (0 + δ₁ * (-(1 : ℝ) / (2 * Real.sqrt (n - b))) +
        δ₂ * (-(Real.sqrt n / (2 * b ^ ((3 : ℝ) / 2))))) b :=
    ((hasDerivAt_const b L).add (hs1.const_mul δ₁)).add (hs2.const_mul δ₂)
  have hmb : HasDerivAt (fun x ↦ m + x) (0 + 1 : ℝ) b :=
    (hasDerivAt_const b m).add (hasDerivAt_id b)
  have hprod := hmb.mul hfac
  have heq_fn : (fun x ↦ (m + x) * (L + δ₁ * Real.sqrt (n - x) + δ₂ * Real.sqrt (n / x))) =
      batchObjReal m n L δ₁ δ₂ := by
    ext x; rw [batchObjReal_apply]
  have hsnb_ne : Real.sqrt (n - b) ≠ 0 := (Real.sqrt_pos.mpr hnb0).ne'
  have hb32_ne : b ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hb0 _).ne'
  have hc1 : Real.sqrt (n - b) + (m + b) * (-(1 : ℝ) / (2 * Real.sqrt (n - b))) =
      (2 * n - m - 3 * b) / (2 * Real.sqrt (n - b)) := by
    have h1 : Real.sqrt (n - b) = (n - b) / Real.sqrt (n - b) := by
      rw [eq_div_iff hsnb_ne, Real.mul_self_sqrt hnb0.le]
    rw [h1]; field_simp [hsnb_ne]; rw [Real.sq_sqrt hnb0.le]; ring
  have hc2 : Real.sqrt (n / b) + (m + b) * -(Real.sqrt n / (2 * b ^ ((3 : ℝ) / 2))) =
      Real.sqrt n * (b - m) / (2 * b ^ ((3 : ℝ) / 2)) := by
    have h2 : Real.sqrt (n / b) = Real.sqrt n * b / b ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_div hn0.le, show b ^ ((3 : ℝ) / 2) = b * Real.sqrt b by
        rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hb0, Real.rpow_one,
          Real.sqrt_eq_rpow]]
      have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb0).ne'
      rw [div_eq_div_iff hsb (mul_ne_zero hb0.ne' hsb)]
      ring
    rw [h2]; field_simp [hb32_ne]; ring
  have hderiv_eq : (0 + 1) * (L + δ₁ * Real.sqrt (n - b) + δ₂ * Real.sqrt (n / b)) +
      (m + b) * (0 + δ₁ * (-(1 : ℝ) / (2 * Real.sqrt (n - b))) +
        δ₂ * (-(Real.sqrt n / (2 * b ^ ((3 : ℝ) / 2))))) =
      L + δ₁ * ((2 * n - m - 3 * b) / (2 * Real.sqrt (n - b))) +
        δ₂ * (Real.sqrt n * (b - m) / (2 * b ^ ((3 : ℝ) / 2))) := by
    rw [← hc1, ← hc2]; ring
  have hprod' : HasDerivAt (batchObjReal m n L δ₁ δ₂)
      ((0 + 1) * (L + δ₁ * Real.sqrt (n - b) + δ₂ * Real.sqrt (n / b)) +
        (m + b) * (0 + δ₁ * (-(1 : ℝ) / (2 * Real.sqrt (n - b))) +
          δ₂ * (-(Real.sqrt n / (2 * b ^ ((3 : ℝ) / 2)))))) b := by
    simpa only [Pi.mul_def, heq_fn] using hprod
  exact hderiv_eq ▸ hprod'

/-- Counterexample showing `batchObjReal` is not differentiable within `[1, n]` at the right
endpoint `b = n` (for `m = 1, n = 2, L = δ₁ = δ₂ = 1`), explaining why `hasDerivAt_batchObjReal`
must restrict the source's `[1, n]` claim to `[1, n)`. -/
theorem not_differentiableWithinAt_batchObjReal_right_endpoint :
    ¬ DifferentiableWithinAt ℝ (batchObjReal 1 2 1 1 1) (Set.Icc 1 2) 2 := by
  intro hd
  let f : ℝ → ℝ := batchObjReal 1 2 1 1 1
  let d' : ℝ := derivWithin f (Set.Icc 1 2) 2
  have htd : Filter.Tendsto (slope f 2) (nhdsWithin 2 (Set.Icc (1 : ℝ) 2 \ {2})) (nhds d') :=
    hasDerivWithinAt_iff_tendsto_slope.mp hd.hasDerivWithinAt
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.mem_nhdsWithin_iff.mp (htd (Metric.ball_mem_nhds d' one_pos))
  let t : ℝ := min (1 / 2) (min (Real.sqrt (δ / 2)) (1 / (|d'| + 4)))
  have ht_pos : 0 < t := by
    refine lt_min (by norm_num) (lt_min (Real.sqrt_pos.mpr (by positivity)) (by positivity))
  have ht_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_sqrt : t ≤ Real.sqrt (δ / 2) := (min_le_right _ _).trans (min_le_left _ _)
  have ht_inv : t ≤ 1 / (|d'| + 4) := (min_le_right _ _).trans (min_le_right _ _)
  let z : ℝ := 2 - t ^ 2
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have ht2_le : t ^ 2 ≤ 1 / 4 := by nlinarith
  have hz_mem : z ∈ Set.Icc (1 : ℝ) 2 \ {2} := by
    refine ⟨⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩, ?_⟩
    simp only [Set.mem_singleton_iff, z]
    linarith
  have hz_ball : z ∈ Metric.ball (2 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hdist : z - 2 = -(t ^ 2) := by dsimp [z]; ring
    rw [hdist, abs_neg, abs_of_pos ht2_pos]
    calc t ^ 2 ≤ (Real.sqrt (δ / 2)) ^ 2 := sq_le_sq' (by linarith) ht_sqrt
      _ = δ / 2 := Real.sq_sqrt (by positivity)
      _ < δ := by linarith
  have hslope_ball : slope f 2 z ∈ Metric.ball d' 1 := hball ⟨hz_ball, hz_mem⟩
  rw [Metric.mem_ball, Real.dist_eq] at hslope_ball
  have hslope_gt : d' - 1 < slope f 2 z := by linarith [(abs_lt.mp hslope_ball).1]
  have hf2 : f 2 = 6 := by
    simp only [f, batchObjReal_apply]
    norm_num
  have hz_pos : 0 < z := by dsimp [z]; linarith
  have hz_le2 : z ≤ 2 := by dsimp [z]; linarith
  have hsqrt_ge : 1 ≤ Real.sqrt (2 / z) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((one_le_div hz_pos).mpr hz_le2)
  have hfz : (3 - t ^ 2) * (2 + t) ≤ f z := by
    simp only [f, batchObjReal_apply, one_mul]
    have hz1 : 1 + z = 3 - t ^ 2 := by dsimp [z]; ring
    have h2z : 2 - z = t ^ 2 := by dsimp [z]; ring
    rw [hz1, h2z, Real.sqrt_sq ht_pos.le]
    nlinarith
  have hdiff_ge : 3 * t - 2 * t ^ 2 - t ^ 3 ≤ f z - f 2 := by
    rw [hf2]
    nlinarith
  have hslope_le : slope f 2 z ≤ 2 + t - 3 / t := by
    rw [slope_def_field]
    have hz2 : z - 2 = -(t ^ 2) := by dsimp [z]; ring
    rw [hz2]
    have hdiv : (f z - f 2) / (-(t ^ 2)) ≤ (3 * t - 2 * t ^ 2 - t ^ 3) / (-(t ^ 2)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right hdiff_ge (inv_nonpos.mpr (by nlinarith))
    have halg : (3 * t - 2 * t ^ 2 - t ^ 3) / (-(t ^ 2)) = 2 + t - 3 / t := by
      field_simp [ht_pos.ne']
      ring
    exact halg ▸ hdiv
  have hinv_ge : |d'| + 4 ≤ 1 / t := (le_div_iff₀ ht_pos).mpr (by
    have hmul := mul_le_mul_of_nonneg_left ht_inv (by positivity : (0 : ℝ) ≤ |d'| + 4)
    rwa [mul_one_div_cancel (by positivity : (|d'| + 4 : ℝ) ≠ 0)] at hmul)
  have hbound : 2 + t - 3 / t ≤ -3 * |d'| - 19 / 2 := by
    rw [show 3 / t = 3 * (1 / t) by ring]
    linarith
  linarith [neg_abs_le d', abs_nonneg d']

/-- Counterexample showing `batchObjReal` is not differentiable at `b = n` (for
`m = 1, n = 2, L = δ₁ = δ₂ = 1`). -/
theorem not_differentiableAt_batchObjReal_right_endpoint :
    ¬ DifferentiableAt ℝ (batchObjReal 1 2 1 1 1) 2 :=
  fun h ↦ not_differentiableWithinAt_batchObjReal_right_endpoint h.differentiableWithinAt

/-- The smoothness component `batchObjL m L` is monotone nondecreasing in `b` for `0 ≤ L`. -/
theorem batchObjL_mono {m L b₁ b₂ : ℝ} (hL : 0 ≤ L) (hb : b₁ ≤ b₂) :
    batchObjL m L b₁ ≤ batchObjL m L b₂ := by
  simp only [batchObjL_apply]; exact mul_le_mul_of_nonneg_right (by linarith) hL

/-- Exact lower bound `(m + b) √(n / b) δ₂ ≥ 2 √(n m) δ₂` for `0 < m`, `0 < b`, `0 ≤ n`,
`0 ≤ δ₂`. -/
theorem batchObjDelta2_ge {m n δ₂ b : ℝ} (hm : 0 < m) (hb : 0 < b) (hn : 0 ≤ n) (hδ₂ : 0 ≤ δ₂) :
    2 * Real.sqrt (n * m) * δ₂ ≤ batchObjDelta2 m n δ₂ b := by
  rw [batchObjDelta2_apply]
  have hid : (m + b) * Real.sqrt (n / b) =
      Real.sqrt n * (Real.sqrt b + m / Real.sqrt b) := by
    have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
    rw [Real.sqrt_div hn]
    calc (m + b) * (Real.sqrt n / Real.sqrt b)
        = Real.sqrt n * (m / Real.sqrt b + Real.sqrt b * Real.sqrt b / Real.sqrt b) := by
          rw [Real.mul_self_sqrt hb.le]; ring
      _ = Real.sqrt n * (Real.sqrt b + m / Real.sqrt b) := by
          rw [mul_div_cancel_right₀ _ hsb]; ring
  have ham : 2 * Real.sqrt m ≤ Real.sqrt b + m / Real.sqrt b := by
    have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    have hsq : 0 ≤ (Real.sqrt b - Real.sqrt m) ^ 2 := sq_nonneg _
    have h1 : 2 * Real.sqrt b * Real.sqrt m ≤ b + m := by
      nlinarith [Real.mul_self_sqrt hb.le, Real.mul_self_sqrt hm.le]
    rw [← div_le_div_iff_of_pos_right hsb_pos] at h1
    calc 2 * Real.sqrt m = (2 * Real.sqrt b * Real.sqrt m) / Real.sqrt b := by
          field_simp [hsb_pos.ne']
      _ ≤ (b + m) / Real.sqrt b := h1
      _ = Real.sqrt b + m / Real.sqrt b := by
          rw [add_div]
          have hbb : b / Real.sqrt b = Real.sqrt b := by
            rw [div_eq_iff hsb_pos.ne', Real.mul_self_sqrt hb.le]
          rw [hbb, add_comm]
  have hprod : 2 * Real.sqrt (n * m) ≤ (m + b) * Real.sqrt (n / b) := by
    rw [hid, Real.sqrt_mul hn]
    calc 2 * (Real.sqrt n * Real.sqrt m) = Real.sqrt n * (2 * Real.sqrt m) := by ring
      _ ≤ Real.sqrt n * (Real.sqrt b + m / Real.sqrt b) :=
          mul_le_mul_of_nonneg_left ham (Real.sqrt_nonneg _)
  exact mul_le_mul_of_nonneg_right hprod hδ₂

/-- Equality in `batchObjDelta2_ge` holds if and only if `b = m` (for `0 < m`, `0 < b`, `0 < n`,
`0 < δ₂`). -/
theorem batchObjDelta2_eq_iff {m n δ₂ b : ℝ} (hm : 0 < m) (hb : 0 < b) (hn : 0 < n)
    (hδ₂ : 0 < δ₂) :
    batchObjDelta2 m n δ₂ b = 2 * Real.sqrt (n * m) * δ₂ ↔ b = m := by
  constructor
  · intro heq
    rw [batchObjDelta2_apply] at heq
    have h1 : (m + b) * Real.sqrt (n / b) = 2 * Real.sqrt (n * m) :=
      mul_right_cancel₀ hδ₂.ne' heq
    have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
    rw [Real.sqrt_div hn.le, Real.sqrt_mul hn.le] at h1
    have h2 : (m + b) * Real.sqrt n / Real.sqrt b = 2 * Real.sqrt n * Real.sqrt m := by
      linarith [show (m + b) * (Real.sqrt n / Real.sqrt b) = (m + b) * Real.sqrt n / Real.sqrt b
        by ring]
    have h3 : (m + b) / Real.sqrt b = 2 * Real.sqrt m := by
      apply mul_left_cancel₀ hsn_pos.ne'
      linarith [show Real.sqrt n * ((m + b) / Real.sqrt b) = (m + b) * Real.sqrt n / Real.sqrt b
        by ring]
    have h4 : m + b = 2 * Real.sqrt m * Real.sqrt b := by
      have hmul := congrArg (· * Real.sqrt b) h3
      rwa [div_mul_cancel₀ _ hsb_pos.ne'] at hmul
    have hsq : (Real.sqrt b - Real.sqrt m) ^ 2 = 0 := by
      nlinarith [Real.mul_self_sqrt hb.le, Real.mul_self_sqrt hm.le]
    have hsqrt_eq : Real.sqrt b = Real.sqrt m := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hsq2 := congrArg (· ^ 2) hsqrt_eq
    rwa [Real.sq_sqrt hb.le, Real.sq_sqrt hm.le] at hsq2
  · intro hbm; subst hbm
    rw [batchObjDelta2_apply]
    have hsqrt_prod : (b + b) * Real.sqrt (n / b) = 2 * Real.sqrt (n * b) := by
      have h1 : (b + b) * Real.sqrt (n / b) = 2 * (b * Real.sqrt (n / b)) := by ring
      have h2 : b * Real.sqrt (n / b) = Real.sqrt (n * b) := by
        calc b * Real.sqrt (n / b) = Real.sqrt (b ^ 2) * Real.sqrt (n / b) :=
              congrArg (· * _) (Real.sqrt_sq hb.le).symm
          _ = Real.sqrt (b ^ 2 * (n / b)) := (Real.sqrt_mul (sq_nonneg b) _).symm
          _ = Real.sqrt (n * b) := by congr 1; field_simp [hb.ne']
      rw [h1, h2]
    rw [hsqrt_prod]

/-- Vanishing of the across-group component `batchObjDelta1` at `b = n`. -/
theorem batchObjDelta1_at_n (m n δ₁ : ℝ) : batchObjDelta1 m n δ₁ n = 0 := by
  simp [batchObjDelta1_apply]

/-- Closed form of the simplified objective at the balanced batch size `b_grp = m` (`m ≤ n`). -/
theorem batchObj_at_m {m n : ℕ} (hmn : m ≤ n) (L δ₁ δ₂ : ℝ) :
    batchObj m n L δ₁ δ₂ m =
      2 * (m : ℝ) * L + 2 * (m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ)) * δ₁ +
        2 * Real.sqrt ((n : ℝ) * (m : ℝ)) * δ₂ := by
  by_cases hm0 : m = 0
  · subst hm0; simp [batchObj_apply, batchObjReal_apply]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
  rw [batchObj_apply, batchObjReal_apply]
  have h2 : ((m : ℝ) + (m : ℝ)) * (δ₂ * Real.sqrt ((n : ℝ) / (m : ℝ))) =
      2 * Real.sqrt ((n : ℝ) * (m : ℝ)) * δ₂ := by
    have hsqrt : (m : ℝ) * Real.sqrt ((n : ℝ) / (m : ℝ)) = Real.sqrt ((n : ℝ) * (m : ℝ)) := by
      calc (m : ℝ) * Real.sqrt ((n : ℝ) / (m : ℝ))
          = Real.sqrt ((m : ℝ) ^ 2) * Real.sqrt ((n : ℝ) / (m : ℝ)) :=
            congrArg (· * _) (Real.sqrt_sq hm_pos.le).symm
        _ = Real.sqrt ((m : ℝ) ^ 2 * ((n : ℝ) / (m : ℝ))) := (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt ((n : ℝ) * (m : ℝ)) := by congr 1; field_simp [hm_pos.ne']
    calc ((m : ℝ) + (m : ℝ)) * (δ₂ * Real.sqrt ((n : ℝ) / (m : ℝ)))
        = 2 * ((m : ℝ) * Real.sqrt ((n : ℝ) / (m : ℝ))) * δ₂ := by ring
      _ = 2 * Real.sqrt ((n : ℝ) * (m : ℝ)) * δ₂ := by rw [hsqrt]
  linarith [h2, show ((m : ℝ) + (m : ℝ)) * (L + δ₁ * Real.sqrt ((n : ℝ) - (m : ℝ)) +
        δ₂ * Real.sqrt ((n : ℝ) / (m : ℝ))) =
      2 * (m : ℝ) * L + 2 * (m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ)) * δ₁ +
        ((m : ℝ) + (m : ℝ)) * (δ₂ * Real.sqrt ((n : ℝ) / (m : ℝ))) by ring]

/-- Closed form of the simplified objective at the full batch size `b_grp = n` (`0 < n`). -/
theorem batchObj_at_n (m : ℕ) {n : ℕ} (hn : 0 < n) (L δ₁ δ₂ : ℝ) :
    batchObj m n L δ₁ δ₂ n = ((m : ℝ) + (n : ℝ)) * (L + δ₂) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [batchObj_apply, batchObjReal_apply, sub_self, Real.sqrt_zero, mul_zero, add_zero,
    div_self hn_ne, Real.sqrt_one, mul_one]

/-- Exact characterization of when `b_grp = n` achieves a strictly smaller simplified objective
than `b_grp = m` (`0 < m < n`):
`batchObj m n L δ₁ δ₂ n < batchObj m n L δ₁ δ₂ m` iff
`((n : ℝ) - (m : ℝ)) * L + ((n : ℝ) + (m : ℝ) - 2 * √(n m)) * δ₂ < 2 m √(n - m) δ₁`. -/
theorem batchObj_n_lt_m_iff {m n : ℕ} (hm : 0 < m) (hnm : m < n) (L δ₁ δ₂ : ℝ) :
    batchObj m n L δ₁ δ₂ n < batchObj m n L δ₁ δ₂ m ↔
      ((n : ℝ) - (m : ℝ)) * L +
          ((n : ℝ) + (m : ℝ) - 2 * Real.sqrt ((n : ℝ) * (m : ℝ))) * δ₂ <
        2 * (m : ℝ) * Real.sqrt ((n : ℝ) - (m : ℝ)) * δ₁ := by
  rw [batchObj_at_n m (hm.trans hnm), batchObj_at_m hnm.le]
  constructor <;> intro h <;> linarith

end Papers.arxiv_2606_15832
