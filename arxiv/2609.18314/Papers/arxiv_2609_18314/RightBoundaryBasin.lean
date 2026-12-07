module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaoxiang Tang, Huanran Chen, and Ziming Liu, "Beyond Quadratic Loss: The Stability Phase
Diagram of Adam", arXiv:2609.18314 (v2), https://arxiv.org/abs/2609.18314v2. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_18314.PowerLawLoss
public import Papers.arxiv_2609_18314.RightBoundary

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max

/-!
# Right Phase Boundary: Self-Consistent Late-Training Basin Attraction and Trajectory Existence

Formalization of the self-contained late-training basin-of-attraction theorem (deriving bounded
rescaled iterates, second-moment self-decay, fixed-point attraction, and Edge-of-Stability spike
cessation `etaEff < etaCrit` directly from a small-`v_T` local entry condition without assuming
trajectory boundedness a priori) and universal nontrivial convergent trajectory existence across
all superquadratic exponents `2 < n` for *Beyond Quadratic Loss: The Stability Phase Diagram of
Adam* (`arXiv:2609.18314v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_18314.adam_rightBoundary_late_basin_attraction`
- `Papers.arxiv_2609_18314.exists_lateTrainingPowerLawAdam_convergent`
- `Papers.arxiv_2609_18314.witness_lateTrainingPowerLawAdam_fractional_exponent`

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.18314v2`):
- `\label{thm:right-boundary}` and `\label{proof:right-boundary}` (coupled rescaled basin
  invariance, automatic boundedness of `y_t = x_t / q^t`, convergence to `y_*(V_∞)`, eventual
  `etaEff < etaCrit` spike cessation on `powerLawLoss`, and universal trajectory non-vacuity across
  real exponents `n > 2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18314

open Filter Topology
open scoped Matrix

/-! ### Private scaling and normalized Stein contraction helpers -/

private def twoStepDev (y : ℕ → ℝ) (y1 : ℝ) (t : ℕ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then y (t + 1) - y1 else y t - y1

private lemma stein_coord_le {P : Matrix (Fin 2) (Fin 2) ℝ} {α : ℝ}
    (hα : 0 < α)
    (hlow : ∀ w : Fin 2 → ℝ, Real.sqrt α * Real.sqrt (w ⬝ᵥ w) ≤ steinQuadNorm P w)
    (w : Fin 2 → ℝ) (i : Fin 2) :
    |w i| ≤ steinQuadNorm P w / Real.sqrt α := by
  have hsα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hdot : (w i) ^ 2 ≤ w ⬝ᵥ w := by
    simp only [dotProduct, Fin.sum_univ_two, sq]
    rcases i with ⟨_ | _ | i, hi⟩
    · change w 0 * w 0 ≤ w 0 * w 0 + w 1 * w 1; nlinarith
    · change w 1 * w 1 ≤ w 0 * w 0 + w 1 * w 1; nlinarith
    · omega
  have habs : |w i| ≤ Real.sqrt (w ⬝ᵥ w) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hdot
  rw [le_div_iff₀ hsα]
  calc |w i| * Real.sqrt α = Real.sqrt α * |w i| := mul_comm _ _
    _ ≤ Real.sqrt α * Real.sqrt (w ⬝ᵥ w) := mul_le_mul_of_nonneg_left habs hsα.le
    _ ≤ steinQuadNorm P w := hlow w

private lemma stein_single0_le {P : Matrix (Fin 2) (Fin 2) ℝ} {β : ℝ}
    (hhigh : ∀ w : Fin 2 → ℝ, steinQuadNorm P w ≤ Real.sqrt β * Real.sqrt (w ⬝ᵥ w))
    (s : ℝ) :
    steinQuadNorm P (fun i : Fin 2 ↦ if i = 0 then s else 0) ≤ Real.sqrt β * |s| := by
  have hdot : (fun i : Fin 2 ↦ if i = 0 then s else 0) ⬝ᵥ
      (fun i : Fin 2 ↦ if i = 0 then s else 0) = s ^ 2 := by
    simp [dotProduct, sq]
  calc steinQuadNorm P (fun i : Fin 2 ↦ if i = 0 then s else 0)
      ≤ Real.sqrt β * Real.sqrt ((fun i : Fin 2 ↦ if i = 0 then s else 0) ⬝ᵥ
          (fun i : Fin 2 ↦ if i = 0 then s else 0)) := hhigh _
    _ = Real.sqrt β * |s| := by rw [hdot, Real.sqrt_sq_eq_abs]

private lemma powerLawGrad_sq (k : ℝ) {n : ℝ} (hn : 2 < n) (u : ℝ) :
    (powerLawGrad k n u) ^ 2 = (k * n) ^ 2 * |u| ^ (2 * (n - 1)) := by
  rw [powerLawGrad_def]
  by_cases hu : u = 0
  · subst hu
    rw [mul_zero, zero_pow two_ne_zero, abs_zero, Real.zero_rpow (by linarith), mul_zero]
  · have hpos : 0 < |u| := abs_pos.mpr hu
    have hpow : |u| ^ (2 * (n - 1)) = (|u| ^ (n - 2)) ^ 2 * u ^ 2 := by
      have hexp : 2 * (n - 1) = (n - 2) * ((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_add hpos, Real.rpow_mul hpos.le, Real.rpow_natCast, Real.rpow_natCast,
        sq_abs]
    calc (k * n * |u| ^ (n - 2) * u) ^ 2
        = (k * n) ^ 2 * ((|u| ^ (n - 2)) ^ 2 * u ^ 2) := by ring
      _ = (k * n) ^ 2 * |u| ^ (2 * (n - 1)) := by rw [← hpow]

private lemma abs_rpow_sub_two_mul_le {n u M : ℝ} (hn : 2 < n) (hu : |u| ≤ M) :
    |u| ^ (n - 2) * |u| ≤ M ^ (n - 1) := by
  have hM : 0 ≤ M := (abs_nonneg u).trans hu
  by_cases h0 : |u| = 0
  · rw [h0, mul_zero]
    exact Real.rpow_nonneg hM _
  · have hpos : 0 < |u| := lt_of_le_of_ne (abs_nonneg u) (Ne.symm h0)
    have h1 : |u| ^ (n - 1) = |u| ^ (n - 2) * |u| := by
      rw [show n - 1 = (n - 2) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
    rw [← h1]
    exact Real.rpow_le_rpow (abs_nonneg u) hu (by linarith)

private lemma rescaledFixedPoint_scale {β₁ β₂ k n η V : ℝ}
    (hβ1_1 : β₁ < 1) (hβ2_0 : 0 < β₂) (hβ2_1 : β₂ < 1)
    (hk : 0 < k) (hn : 2 < n) (hη : 0 < η) (hV : 0 < V)
    (hbq : powerLawRightBoundary β₁ β₂ n * rescaledDecayScale β₂ n < 1) (sgn : ℝ) :
    rescaledFixedPoint β₁ β₂ k n η V sgn =
      V ^ (1 / (2 * (n - 2))) * rescaledFixedPoint β₁ β₂ k n η 1 sgn := by
  set q := rescaledDecayScale β₂ n
  have hq_pos : 0 < q := rescaledDecayScale_pos hβ2_0 n
  have hq_lt : q < 1 := rescaledDecayScale_lt_one hβ2_0 hβ2_1 hn
  have hab_pos : 0 < limitRecurrenceA β₁ β₂ n - 1 - limitRecurrenceB β₁ β₂ n := by
    rw [limitRecurrenceB_eq_powerLawRightBoundary β₁ hβ2_0 n,
      limitRecurrenceA_sub_one_sub_B β₁ hβ2_0 hn.ne']
    exact div_pos (mul_pos (sub_pos.mpr hq_lt) (sub_pos.mpr hbq)) hq_pos
  have hc1_pos : 0 < limitRecurrenceC β₁ β₂ k n η 1 := by
    rw [limitRecurrenceC_def, Real.sqrt_one, mul_one]
    exact div_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr hβ1_1) hk) (by linarith)) hη) hq_pos
  have hcV_eq : limitRecurrenceC β₁ β₂ k n η V =
      limitRecurrenceC β₁ β₂ k n η 1 / Real.sqrt V := by
    rw [limitRecurrenceC_def, limitRecurrenceC_def, Real.sqrt_one, mul_one, div_div]
  have hdiv_eq : (limitRecurrenceA β₁ β₂ n - 1 - limitRecurrenceB β₁ β₂ n) /
      limitRecurrenceC β₁ β₂ k n η V =
      Real.sqrt V * ((limitRecurrenceA β₁ β₂ n - 1 - limitRecurrenceB β₁ β₂ n) /
        limitRecurrenceC β₁ β₂ k n η 1) := by
    rw [hcV_eq]
    field_simp [hc1_pos.ne', (Real.sqrt_pos.mpr hV).ne']
  have hsqrt_pow : (Real.sqrt V) ^ (1 / (n - 2)) = V ^ (1 / (2 * (n - 2))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hV.le]
    congr 1
    field_simp [(sub_pos.mpr hn).ne']
  rw [rescaledFixedPoint_def, rescaledFixedPoint_def, hdiv_eq,
    Real.mul_rpow (Real.sqrt_nonneg V) (div_nonneg hab_pos.le hc1_pos.le), hsqrt_pow]
  ring

private lemma normalized_rescaled_recurrence
    {β₁ β₂ k n η V_ref S_ref : ℝ} {x m v y_n V_n : ℕ → ℝ}
    (hβ2_0 : 0 < β₂) (hn : 2 < n) (hVref : 0 < V_ref)
    (hSref : S_ref = V_ref ^ (1 / (2 * (n - 2))))
    (hy : ∀ s : ℕ, y_n s = x s / (S_ref * (rescaledDecayScale β₂ n) ^ s))
    (hV : ∀ s : ℕ, V_n s = β₂⁻¹ ^ s * v s / V_ref)
    (hadam : LateTrainingPowerLawAdam β₁ β₂ k n η x m v)
    (hv_pos : ∀ t : ℕ, 0 < v t) (t : ℕ) :
    y_n (t + 2) =
      ((1 + β₁ * β₂ ^ (-(1 / 2 : ℝ)) * Real.sqrt (V_n t / V_n (t + 1))) /
          rescaledDecayScale β₂ n) * y_n (t + 1) -
        (β₁ * Real.sqrt (V_n t / V_n (t + 1)) / (rescaledDecayScale β₂ n) ^ n) * y_n t -
        (limitRecurrenceC β₁ β₂ k n η 1 / Real.sqrt (V_n (t + 1))) *
          |y_n (t + 1)| ^ (n - 2) * y_n (t + 1) := by
  have hq_pos : 0 < rescaledDecayScale β₂ n := rescaledDecayScale_pos hβ2_0 n
  have hSref_pos : 0 < S_ref := hSref ▸ Real.rpow_pos_of_pos hVref _
  have hSref_pow : S_ref ^ (n - 2) = Real.sqrt V_ref := by
    rw [hSref, ← Real.rpow_mul hVref.le, Real.sqrt_eq_rpow]
    congr 1
    field_simp [(sub_pos.mpr hn).ne']
  have hVn_pos : 0 < V_n (t + 1) := by
    rw [hV (t + 1)]
    exact div_pos (mul_pos (pow_pos (inv_pos.mpr hβ2_0) (t + 1)) (hv_pos (t + 1))) hVref
  have hrec := lateTrainingPowerLawAdam_rescaled_recurrence hβ2_0 hn hadam hv_pos t
  dsimp only at hrec
  have hVdiv : (β₂⁻¹ ^ t * v t) / (β₂⁻¹ ^ (t + 1) * v (t + 1)) = V_n t / V_n (t + 1) := by
    rw [hV t, hV (t + 1)]
    field_simp [hVref.ne']
  have hsqrtV : Real.sqrt (β₂⁻¹ ^ (t + 1) * v (t + 1)) =
      Real.sqrt V_ref * Real.sqrt (V_n (t + 1)) := by
    have h1 : β₂⁻¹ ^ (t + 1) * v (t + 1) = V_ref * V_n (t + 1) := by
      rw [hV (t + 1)]
      field_simp [hVref.ne']
    rw [h1, Real.sqrt_mul hVref.le]
  have hy_eq : ∀ s : ℕ, x s / (rescaledDecayScale β₂ n) ^ s = S_ref * y_n s := fun s ↦ by
    rw [hy s]
    field_simp [hSref_pos.ne', (pow_pos hq_pos s).ne']
  have habs_scale : |S_ref * y_n (t + 1)| ^ (n - 2) =
      Real.sqrt V_ref * |y_n (t + 1)| ^ (n - 2) := by
    rw [abs_mul, abs_of_pos hSref_pos, Real.mul_rpow hSref_pos.le (abs_nonneg _), hSref_pow]
  rw [hy_eq (t + 2), hy_eq (t + 1), hy_eq t, hVdiv, hsqrtV, habs_scale] at hrec
  have hct_eq : ((1 - β₁) * k * n * η /
        (rescaledDecayScale β₂ n * (Real.sqrt V_ref * Real.sqrt (V_n (t + 1))))) *
      Real.sqrt V_ref = limitRecurrenceC β₁ β₂ k n η 1 / Real.sqrt (V_n (t + 1)) := by
    rw [limitRecurrenceC_def, Real.sqrt_one, mul_one]
    field_simp [hq_pos.ne', (Real.sqrt_pos.mpr hVref).ne', (Real.sqrt_pos.mpr hVn_pos).ne']
  have hrec' : S_ref * y_n (t + 2) =
      S_ref * (((1 + β₁ * β₂ ^ (-(1 / 2 : ℝ)) * Real.sqrt (V_n t / V_n (t + 1))) /
          rescaledDecayScale β₂ n) * y_n (t + 1) -
        (β₁ * Real.sqrt (V_n t / V_n (t + 1)) / (rescaledDecayScale β₂ n) ^ n) * y_n t -
        (limitRecurrenceC β₁ β₂ k n η 1 / Real.sqrt (V_n (t + 1))) *
          |y_n (t + 1)| ^ (n - 2) * y_n (t + 1)) := by
    rw [hrec, ← hct_eq]
    ring
  exact mul_left_cancel₀ hSref_pos.ne' hrec'

private lemma normalized_stein_step
    {β₁ β₂ k n η y1 α β ρ₀ ρ K_nl1 r_0 L_pert V_ref S_ref ε : ℝ}
    {P : Matrix (Fin 2) (Fin 2) ℝ} {x m v y_n V_n : ℕ → ℝ}
    (hβ1_half : 1 / 2 < β₁) (hβ1_1 : β₁ < 1) (hβ2_0 : 0 < β₂)
    (hk : 0 < k) (hn : 2 < n) (hη : 0 < η)
    (hy1_ne : y1 ≠ 0)
    (hc1_pow : limitRecurrenceC β₁ β₂ k n η 1 * |y1| ^ (n - 2) =
      limitRecurrenceA β₁ β₂ n - 1 - powerLawRightBoundary β₁ β₂ n)
    (hy1_fp : y1 = limitRecurrenceA β₁ β₂ n * y1 - powerLawRightBoundary β₁ β₂ n * y1 -
      limitRecurrenceC β₁ β₂ k n η 1 * |y1| ^ (n - 2) * y1)
    (hP : P.PosDef) (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (hnorm_equiv : ∀ w : Fin 2 → ℝ,
      Real.sqrt α * Real.sqrt (w ⬝ᵥ w) ≤ steinQuadNorm P w ∧
      steinQuadNorm P w ≤ Real.sqrt β * Real.sqrt (w ⬝ᵥ w))
    (hA_contr : ∀ w : Fin 2 → ℝ,
      steinQuadNorm P (rightBoundaryJacobian β₁ β₂ n *ᵥ w) ≤ ρ₀ * steinQuadNorm P w)
    (hKnl1_def : K_nl1 = limitRecurrenceC β₁ β₂ k n η 1 * ((n - 1) * (n - 2) *
      max ((|y1| / 2) ^ (n - 3)) ((2 * |y1|) ^ (n - 3))))
    (hr0_le1 : r_0 ≤ Real.sqrt α * (|y1| / 2))
    (hr0_le2 : r_0 ≤ α * (ρ - ρ₀) / (Real.sqrt β * (K_nl1 + 1)))
    (hLpert_def : L_pert = Real.sqrt β *
      ((β₁ * β₂ ^ (-(1 / 2 : ℝ)) / rescaledDecayScale β₂ n + powerLawRightBoundary β₁ β₂ n) *
        (2 * |y1|) + limitRecurrenceC β₁ β₂ k n η 1 * (2 * |y1|) ^ (n - 1)))
    (hadam : LateTrainingPowerLawAdam β₁ β₂ k n η x m v)
    (hv_pos : ∀ s : ℕ, 0 < v s)
    (hVref : 0 < V_ref) (hSref : S_ref = V_ref ^ (1 / (2 * (n - 2)))) (hε : 0 ≤ ε)
    (hy : ∀ s : ℕ, y_n s = x s / (S_ref * (rescaledDecayScale β₂ n) ^ s))
    (hV : ∀ s : ℕ, V_n s = β₂⁻¹ ^ s * v s / V_ref)
    (t : ℕ)
    (hwt_le : steinQuadNorm P (twoStepDev y_n y1 t) ≤ r_0)
    (hR_err : |Real.sqrt (V_n t / V_n (t + 1)) - 1| ≤ ε)
    (hinv_err : |(Real.sqrt (V_n (t + 1)))⁻¹ - 1| ≤ ε) :
    steinQuadNorm P (twoStepDev y_n y1 (t + 1)) ≤
      ρ * steinQuadNorm P (twoStepDev y_n y1 t) + L_pert * ε := by
  have hq_pos : 0 < rescaledDecayScale β₂ n := rescaledDecayScale_pos hβ2_0 n
  have hb_pos : 0 < powerLawRightBoundary β₁ β₂ n := by
    rw [powerLawRightBoundary_def]
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos hβ2_0 _)
  have hc1_pos : 0 < limitRecurrenceC β₁ β₂ k n η 1 := by
    rw [limitRecurrenceC_def, Real.sqrt_one, mul_one]
    exact div_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr hβ1_1) hk) (by linarith)) hη) hq_pos
  have hsα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
  have hsβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hKnl1_nn : 0 ≤ K_nl1 := by
    rw [hKnl1_def]
    exact mul_nonneg hc1_pos.le (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)))
  have hu1_le : |y_n (t + 1) - y1| ≤ steinQuadNorm P (twoStepDev y_n y1 t) / Real.sqrt α :=
    stein_coord_le hα_pos (fun w ↦ (hnorm_equiv w).1) (twoStepDev y_n y1 t) 0
  have hu0_le : |y_n t - y1| ≤ steinQuadNorm P (twoStepDev y_n y1 t) / Real.sqrt α :=
    stein_coord_le hα_pos (fun w ↦ (hnorm_equiv w).1) (twoStepDev y_n y1 t) 1
  have hr0_half : steinQuadNorm P (twoStepDev y_n y1 t) / Real.sqrt α ≤ |y1| / 2 :=
    (div_le_iff₀ hsα_pos).mpr (by linarith [hwt_le, hr0_le1])
  have hu1_half : |y_n (t + 1) - y1| ≤ |y1| / 2 := hu1_le.trans hr0_half
  have hu0_half : |y_n t - y1| ≤ |y1| / 2 := hu0_le.trans hr0_half
  have hyn1_le : |y_n (t + 1)| ≤ 2 * |y1| := by
    have htri : |y_n (t + 1)| ≤ |y_n (t + 1) - y1| + |y1| := by
      simpa using abs_add_le (y_n (t + 1) - y1) y1
    linarith [abs_nonneg y1]
  have hyn0_le : |y_n t| ≤ 2 * |y1| := by
    have htri : |y_n t| ≤ |y_n t - y1| + |y1| := by
      simpa using abs_add_le (y_n t - y1) y1
    linarith [abs_nonneg y1]
  have hrec_n := normalized_rescaled_recurrence hβ2_0 hn hVref hSref hy hV hadam hv_pos t
  set R_t : ℝ := Real.sqrt (V_n t / V_n (t + 1))
  set a_t : ℝ := (1 + β₁ * β₂ ^ (-(1 / 2 : ℝ)) * R_t) / rescaledDecayScale β₂ n
  set b_t : ℝ := β₁ * R_t / (rescaledDecayScale β₂ n) ^ n
  set c_t : ℝ := limitRecurrenceC β₁ β₂ k n η 1 / Real.sqrt (V_n (t + 1))
  let s_nl : ℝ := -limitRecurrenceC β₁ β₂ k n η 1 *
    (|y_n (t + 1)| ^ (n - 2) * y_n (t + 1) - |y1| ^ (n - 2) * y1 -
      (n - 1) * |y1| ^ (n - 2) * (y_n (t + 1) - y1))
  let s_pert : ℝ := (a_t - limitRecurrenceA β₁ β₂ n) * y_n (t + 1) -
    (b_t - powerLawRightBoundary β₁ β₂ n) * y_n t -
    (c_t - limitRecurrenceC β₁ β₂ k n η 1) * |y_n (t + 1)| ^ (n - 2) * y_n (t + 1)
  let e_nl : Fin 2 → ℝ := fun i ↦ if i = 0 then s_nl else 0
  let e_pert : Fin 2 → ℝ := fun i ↦ if i = 0 then s_pert else 0
  have hw_decomp : twoStepDev y_n y1 (t + 1) =
      rightBoundaryJacobian β₁ β₂ n *ᵥ twoStepDev y_n y1 t + (e_nl + e_pert) := by
    funext i
    rcases i with ⟨_ | _ | i, hi⟩
    · change twoStepDev y_n y1 (t + 1) 0 =
        (rightBoundaryJacobian β₁ β₂ n *ᵥ twoStepDev y_n y1 t + (e_nl + e_pert)) 0
      simp only [twoStepDev, e_nl, e_pert, rightBoundaryJacobian_def, Pi.add_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      dsimp only [s_nl, s_pert]
      have hAw0 : ((n - 1) * (1 + powerLawRightBoundary β₁ β₂ n) -
            (n - 2) * limitRecurrenceA β₁ β₂ n) * (y_n (t + 1) - y1) +
          (-powerLawRightBoundary β₁ β₂ n) * (y_n t - y1) =
          (limitRecurrenceA β₁ β₂ n -
            limitRecurrenceC β₁ β₂ k n η 1 * ((n - 1) * |y1| ^ (n - 2))) * (y_n (t + 1) - y1) -
            powerLawRightBoundary β₁ β₂ n * (y_n t - y1) := by
        linear_combination (n - 1) * (y_n (t + 1) - y1) * hc1_pow
      rw [hAw0, show t + 1 + 1 = t + 2 by omega, hrec_n]
      linear_combination -hy1_fp
    · change twoStepDev y_n y1 (t + 1) 1 =
        (rightBoundaryJacobian β₁ β₂ n *ᵥ twoStepDev y_n y1 t + (e_nl + e_pert)) 1
      simp [twoStepDev, e_nl, e_pert, rightBoundaryJacobian_def, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two]
    · omega
  have hnl_bound : steinQuadNorm P e_nl ≤
      (ρ - ρ₀) * steinQuadNorm P (twoStepDev y_n y1 t) := by
    have hs_nl_le : |s_nl| ≤ K_nl1 * (y_n (t + 1) - y1) ^ 2 := by
      dsimp only [s_nl]
      rw [hKnl1_def, abs_mul, abs_neg, abs_of_pos hc1_pos]
      have htay := abs_powerLawCubic_taylor_error hn hy1_ne hu1_half
      calc limitRecurrenceC β₁ β₂ k n η 1 *
            |(|y_n (t + 1)| ^ (n - 2) * y_n (t + 1) - |y1| ^ (n - 2) * y1 -
              (n - 1) * |y1| ^ (n - 2) * (y_n (t + 1) - y1))|
          ≤ limitRecurrenceC β₁ β₂ k n η 1 * ((n - 1) * (n - 2) *
              max ((|y1| / 2) ^ (n - 3)) ((2 * |y1|) ^ (n - 3)) *
              (y_n (t + 1) - y1) ^ 2) :=
            mul_le_mul_of_nonneg_left htay hc1_pos.le
        _ = limitRecurrenceC β₁ β₂ k n η 1 * ((n - 1) * (n - 2) *
              max ((|y1| / 2) ^ (n - 3)) ((2 * |y1|) ^ (n - 3))) *
              (y_n (t + 1) - y1) ^ 2 := by ring
    have hu_sq : (y_n (t + 1) - y1) ^ 2 ≤
        (steinQuadNorm P (twoStepDev y_n y1 t)) ^ 2 / α := by
      rw [← sq_abs, show (steinQuadNorm P (twoStepDev y_n y1 t)) ^ 2 / α =
        (steinQuadNorm P (twoStepDev y_n y1 t) / Real.sqrt α) ^ 2 by
          rw [div_pow, Real.sq_sqrt hα_pos.le]]
      exact pow_le_pow_left₀ (abs_nonneg _) hu1_le 2
    have hrb_bound :
        Real.sqrt β * (K_nl1 + 1) * steinQuadNorm P (twoStepDev y_n y1 t) / α ≤ ρ - ρ₀ := by
      have hmul_pos : 0 < Real.sqrt β * (K_nl1 + 1) := mul_pos hsβ_pos (by linarith)
      have hle1 : Real.sqrt β * (K_nl1 + 1) * r_0 ≤ α * (ρ - ρ₀) := by
        linarith [(le_div_iff₀ hmul_pos).mp hr0_le2]
      have hle2 : Real.sqrt β * (K_nl1 + 1) * steinQuadNorm P (twoStepDev y_n y1 t) ≤
          α * (ρ - ρ₀) :=
        (mul_le_mul_of_nonneg_left hwt_le hmul_pos.le).trans hle1
      exact (div_le_iff₀ hα_pos).mpr (by linarith)
    calc steinQuadNorm P e_nl
        ≤ Real.sqrt β * |s_nl| := stein_single0_le (fun w ↦ (hnorm_equiv w).2) s_nl
      _ ≤ Real.sqrt β * (K_nl1 * (y_n (t + 1) - y1) ^ 2) :=
          mul_le_mul_of_nonneg_left hs_nl_le hsβ_pos.le
      _ ≤ Real.sqrt β * (K_nl1 * ((steinQuadNorm P (twoStepDev y_n y1 t)) ^ 2 / α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_sq hKnl1_nn) hsβ_pos.le
      _ ≤ Real.sqrt β * ((K_nl1 + 1) * ((steinQuadNorm P (twoStepDev y_n y1 t)) ^ 2 / α)) := by
          have hnn : 0 ≤ (steinQuadNorm P (twoStepDev y_n y1 t)) ^ 2 / α :=
            div_nonneg (sq_nonneg _) hα_pos.le
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by linarith) hnn) hsβ_pos.le
      _ = (Real.sqrt β * (K_nl1 + 1) * steinQuadNorm P (twoStepDev y_n y1 t) / α) *
            steinQuadNorm P (twoStepDev y_n y1 t) := by ring
      _ ≤ (ρ - ρ₀) * steinQuadNorm P (twoStepDev y_n y1 t) :=
          mul_le_mul_of_nonneg_right hrb_bound (steinQuadNorm_nonneg P _)
  have hpert_bound : steinQuadNorm P e_pert ≤ L_pert * ε := by
    have ha_err : |a_t - limitRecurrenceA β₁ β₂ n| ≤
        (β₁ * β₂ ^ (-(1 / 2 : ℝ)) / rescaledDecayScale β₂ n) * ε := by
      have hd : a_t - limitRecurrenceA β₁ β₂ n =
          (β₁ * β₂ ^ (-(1 / 2 : ℝ)) / rescaledDecayScale β₂ n) * (R_t - 1) := by
        dsimp only [a_t]
        rw [limitRecurrenceA_def]
        field_simp [hq_pos.ne']
        ring
      rw [hd, abs_mul, abs_of_pos (div_pos (mul_pos (by linarith)
        (Real.rpow_pos_of_pos hβ2_0 _)) hq_pos)]
      exact mul_le_mul_of_nonneg_left hR_err (by positivity)
    have hb_err : |b_t - powerLawRightBoundary β₁ β₂ n| ≤
        powerLawRightBoundary β₁ β₂ n * ε := by
      have hb_def : powerLawRightBoundary β₁ β₂ n = β₁ / (rescaledDecayScale β₂ n) ^ n := by
        rw [← limitRecurrenceB_eq_powerLawRightBoundary β₁ hβ2_0 n, limitRecurrenceB_def]
      have hd : b_t - powerLawRightBoundary β₁ β₂ n =
          powerLawRightBoundary β₁ β₂ n * (R_t - 1) := by
        rw [hb_def]
        dsimp only [b_t]
        field_simp [(Real.rpow_pos_of_pos hq_pos n).ne']
      rw [hd, abs_mul, abs_of_pos hb_pos]
      exact mul_le_mul_of_nonneg_left hR_err hb_pos.le
    have hc_err : |c_t - limitRecurrenceC β₁ β₂ k n η 1| ≤
        limitRecurrenceC β₁ β₂ k n η 1 * ε := by
      have hd : c_t - limitRecurrenceC β₁ β₂ k n η 1 =
          limitRecurrenceC β₁ β₂ k n η 1 * ((Real.sqrt (V_n (t + 1)))⁻¹ - 1) := by
        dsimp only [c_t]
        ring
      rw [hd, abs_mul, abs_of_pos hc1_pos]
      exact mul_le_mul_of_nonneg_left hinv_err hc1_pos.le
    have hpow_yn1 : |y_n (t + 1)| ^ (n - 2) * |y_n (t + 1)| ≤ (2 * |y1|) ^ (n - 1) :=
      abs_rpow_sub_two_mul_le hn hyn1_le
    have hs_pert_le : |s_pert| ≤
        ((β₁ * β₂ ^ (-(1 / 2 : ℝ)) / rescaledDecayScale β₂ n + powerLawRightBoundary β₁ β₂ n) *
          (2 * |y1|) + limitRecurrenceC β₁ β₂ k n η 1 * (2 * |y1|) ^ (n - 1)) * ε := by
      have htri : |s_pert| ≤
          |(a_t - limitRecurrenceA β₁ β₂ n) * y_n (t + 1)| +
            |(b_t - powerLawRightBoundary β₁ β₂ n) * y_n t| +
            |(c_t - limitRecurrenceC β₁ β₂ k n η 1) * |y_n (t + 1)| ^ (n - 2) * y_n (t + 1)| := by
        dsimp only [s_pert]
        have h1 := abs_sub
          ((a_t - limitRecurrenceA β₁ β₂ n) * y_n (t + 1) -
            (b_t - powerLawRightBoundary β₁ β₂ n) * y_n t)
          ((c_t - limitRecurrenceC β₁ β₂ k n η 1) * |y_n (t + 1)| ^ (n - 2) * y_n (t + 1))
        have h2 := abs_sub ((a_t - limitRecurrenceA β₁ β₂ n) * y_n (t + 1))
          ((b_t - powerLawRightBoundary β₁ β₂ n) * y_n t)
        linarith
      have ht1 : |(a_t - limitRecurrenceA β₁ β₂ n) * y_n (t + 1)| ≤
          (β₁ * β₂ ^ (-(1 / 2 : ℝ)) / rescaledDecayScale β₂ n) * (2 * |y1|) * ε := by
        rw [abs_mul]
        calc |a_t - limitRecurrenceA β₁ β₂ n| * |y_n (t + 1)|
            ≤ ((β₁ * β₂ ^ (-(1 / 2 : ℝ)) / rescaledDecayScale β₂ n) * ε) * (2 * |y1|) :=
              mul_le_mul ha_err hyn1_le (abs_nonneg _) (by positivity)
          _ = (β₁ * β₂ ^ (-(1 / 2 : ℝ)) / rescaledDecayScale β₂ n) * (2 * |y1|) * ε := by ring
      have ht2 : |(b_t - powerLawRightBoundary β₁ β₂ n) * y_n t| ≤
          powerLawRightBoundary β₁ β₂ n * (2 * |y1|) * ε := by
        rw [abs_mul]
        calc |b_t - powerLawRightBoundary β₁ β₂ n| * |y_n t|
            ≤ (powerLawRightBoundary β₁ β₂ n * ε) * (2 * |y1|) :=
              mul_le_mul hb_err hyn0_le (abs_nonneg _) (by positivity)
          _ = powerLawRightBoundary β₁ β₂ n * (2 * |y1|) * ε := by ring
      have ht3 :
          |(c_t - limitRecurrenceC β₁ β₂ k n η 1) * |y_n (t + 1)| ^ (n - 2) * y_n (t + 1)| ≤
            limitRecurrenceC β₁ β₂ k n η 1 * (2 * |y1|) ^ (n - 1) * ε := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), mul_assoc]
        calc |c_t - limitRecurrenceC β₁ β₂ k n η 1| * (|y_n (t + 1)| ^ (n - 2) * |y_n (t + 1)|)
            ≤ (limitRecurrenceC β₁ β₂ k n η 1 * ε) * (2 * |y1|) ^ (n - 1) :=
              mul_le_mul hc_err hpow_yn1
                (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
                (mul_nonneg hc1_pos.le hε)
          _ = limitRecurrenceC β₁ β₂ k n η 1 * (2 * |y1|) ^ (n - 1) * ε := by ring
      linarith
    calc steinQuadNorm P e_pert
        ≤ Real.sqrt β * |s_pert| := stein_single0_le (fun w ↦ (hnorm_equiv w).2) s_pert
      _ ≤ Real.sqrt β *
            (((β₁ * β₂ ^ (-(1 / 2 : ℝ)) / rescaledDecayScale β₂ n +
                powerLawRightBoundary β₁ β₂ n) * (2 * |y1|) +
              limitRecurrenceC β₁ β₂ k n η 1 * (2 * |y1|) ^ (n - 1)) * ε) :=
          mul_le_mul_of_nonneg_left hs_pert_le hsβ_pos.le
      _ = L_pert * ε := by rw [hLpert_def]; ring
  rw [hw_decomp]
  have htri1 := steinQuadNorm_add_le hP (rightBoundaryJacobian β₁ β₂ n *ᵥ twoStepDev y_n y1 t)
    (e_nl + e_pert)
  have htri2 := steinQuadNorm_add_le hP e_nl e_pert
  have hlin := hA_contr (twoStepDev y_n y1 t)
  linarith

private lemma stage1a_bounded_and_vhat
    {β₁ β₂ k n η y1 α β ρ₀ ρ K_nl1 r_0 C_0 L_pert δ₀ S : ℝ}
    {P : Matrix (Fin 2) (Fin 2) ℝ} {x m v yhat Vhat : ℕ → ℝ}
    (hβ1_half : 1 / 2 < β₁) (hβ1_1 : β₁ < 1) (hβ2_0 : 0 < β₂) (hβ2_1 : β₂ < 1)
    (hk : 0 < k) (hn : 2 < n) (hη : 0 < η)
    (hy1_ne : y1 ≠ 0)
    (hc1_pow : limitRecurrenceC β₁ β₂ k n η 1 * |y1| ^ (n - 2) =
      limitRecurrenceA β₁ β₂ n - 1 - powerLawRightBoundary β₁ β₂ n)
    (hy1_fp : y1 = limitRecurrenceA β₁ β₂ n * y1 - powerLawRightBoundary β₁ β₂ n * y1 -
      limitRecurrenceC β₁ β₂ k n η 1 * |y1| ^ (n - 2) * y1)
    (hP : P.PosDef) (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hnorm_equiv : ∀ w : Fin 2 → ℝ,
      Real.sqrt α * Real.sqrt (w ⬝ᵥ w) ≤ steinQuadNorm P w ∧
      steinQuadNorm P w ≤ Real.sqrt β * Real.sqrt (w ⬝ᵥ w))
    (hA_contr : ∀ w : Fin 2 → ℝ,
      steinQuadNorm P (rightBoundaryJacobian β₁ β₂ n *ᵥ w) ≤ ρ₀ * steinQuadNorm P w)
    (hKnl1_def : K_nl1 = limitRecurrenceC β₁ β₂ k n η 1 * ((n - 1) * (n - 2) *
      max ((|y1| / 2) ^ (n - 3)) ((2 * |y1|) ^ (n - 3))))
    (hr0_pos : 0 < r_0)
    (hr0_le1 : r_0 ≤ Real.sqrt α * (|y1| / 2))
    (hr0_le2 : r_0 ≤ α * (ρ - ρ₀) / (Real.sqrt β * (K_nl1 + 1)))
    (hC0_pos : 0 < C_0)
    (hC0_def : C_0 = (1 - β₂) * (k * n) ^ 2 * (2 * |y1|) ^ (2 * (n - 1)) /
      (1 - (rescaledDecayScale β₂ n) ^ 2))
    (hLpert_def : L_pert = Real.sqrt β *
      ((β₁ * β₂ ^ (-(1 / 2 : ℝ)) / rescaledDecayScale β₂ n + powerLawRightBoundary β₁ β₂ n) *
        (2 * |y1|) + limitRecurrenceC β₁ β₂ k n η 1 * (2 * |y1|) ^ (n - 1)))
    (hδ0_def : δ₀ = r_0 / (4 * Real.sqrt β))
    (hadam : LateTrainingPowerLawAdam β₁ β₂ k n η x m v)
    (hv_pos : ∀ s : ℕ, 0 < v s)
    (hS_def : S = (v 0) ^ (1 / (2 * (n - 2))))
    (hpert_cap : L_pert * (C_0 * S ^ 2) ≤ (1 - ρ) * r_0 / 2)
    (hyhat : ∀ t : ℕ, yhat t = x t / (S * (rescaledDecayScale β₂ n) ^ t))
    (hVhat : ∀ t : ℕ, Vhat t = β₂⁻¹ ^ t * v t / v 0)
    (hinit0 : |yhat 0 - y1| < δ₀) (hinit1 : |yhat 1 - y1| < δ₀) :
    Monotone Vhat ∧
    (∀ t : ℕ, 1 ≤ Vhat t) ∧
    (∀ s : ℕ, steinQuadNorm P (twoStepDev yhat y1 s) ≤ r_0 →
      Vhat (s + 1) - Vhat s ≤
        C_0 * S ^ 2 * (1 - (rescaledDecayScale β₂ n) ^ 2) *
          ((rescaledDecayScale β₂ n) ^ 2) ^ s) ∧
    (∀ t : ℕ,
      steinQuadNorm P (twoStepDev yhat y1 t) ≤ r_0 ∧
      Vhat (t + 1) ≤ 1 + C_0 * S ^ 2 * (1 - ((rescaledDecayScale β₂ n) ^ 2) ^ (t + 1))) ∧
    (∀ t : ℕ, |x t / (rescaledDecayScale β₂ n) ^ t| ≤ S * (2 * |y1|)) := by
  have hv0 : 0 < v 0 := hv_pos 0
  have hq_pos : 0 < rescaledDecayScale β₂ n := rescaledDecayScale_pos hβ2_0 n
  have hq_lt : rescaledDecayScale β₂ n < 1 := rescaledDecayScale_lt_one hβ2_0 hβ2_1 hn
  have hq2_nn : 0 ≤ (rescaledDecayScale β₂ n) ^ 2 := sq_nonneg _
  have hq2_lt : (rescaledDecayScale β₂ n) ^ 2 < 1 := by nlinarith
  have hsα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
  have hsβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hS_pos : 0 < S := hS_def ▸ Real.rpow_pos_of_pos hv0 _
  have hS_pow_v0 : S ^ (2 * (n - 2)) = v 0 := by
    rw [hS_def, ← Real.rpow_mul hv0.le, one_div_mul_cancel (by positivity), Real.rpow_one]
  have hv_rec : ∀ t : ℕ,
      v (t + 1) = β₂ * v t + (1 - β₂) * (powerLawGrad k n (x (t + 1))) ^ 2 :=
    fun t ↦ ((lateTrainingPowerLawAdam_def β₁ β₂ k n η x m v).mp hadam t).2.1
  have hVhat0 : Vhat 0 = 1 := by rw [hVhat 0]; simp [hv0.ne']
  have hVhat_diff : ∀ t : ℕ,
      Vhat (t + 1) - Vhat t =
        (1 - β₂) * (k * n) ^ 2 * S ^ 2 * ((rescaledDecayScale β₂ n) ^ 2) ^ (t + 1) *
          |yhat (t + 1)| ^ (2 * (n - 1)) := by
    intro t
    have hxt1 : x (t + 1) = S * (rescaledDecayScale β₂ n) ^ (t + 1) * yhat (t + 1) := by
      rw [hyhat (t + 1)]
      field_simp [hS_pos.ne', (pow_pos hq_pos (t + 1)).ne']
    have hS_2n1 : S ^ (2 * (n - 1)) = v 0 * S ^ 2 := by
      have hexp : 2 * (n - 1) = 2 * (n - 2) + (2 : ℕ) := by push_cast; ring
      rw [hexp, Real.rpow_add hS_pos, Real.rpow_natCast, hS_pow_v0]
    have hq_2n1 : ((rescaledDecayScale β₂ n) ^ (t + 1)) ^ (2 * (n - 1)) =
        β₂ ^ (t + 1) * ((rescaledDecayScale β₂ n) ^ 2) ^ (t + 1) := by
      have hbase : (rescaledDecayScale β₂ n) ^ (2 * (n - 1)) =
          β₂ * (rescaledDecayScale β₂ n) ^ 2 :=
        rescaledDecayScale_pow_two_sub_one hβ2_0 hn.ne'
      rw [← Real.rpow_natCast (rescaledDecayScale β₂ n) (t + 1), ← Real.rpow_mul hq_pos.le,
        mul_comm ((t + 1 : ℕ) : ℝ), Real.rpow_mul hq_pos.le, Real.rpow_natCast, hbase, mul_pow]
    have hgrad_sq : (powerLawGrad k n (x (t + 1))) ^ 2 =
        (k * n) ^ 2 * v 0 * S ^ 2 * β₂ ^ (t + 1) * ((rescaledDecayScale β₂ n) ^ 2) ^ (t + 1) *
          |yhat (t + 1)| ^ (2 * (n - 1)) := by
      rw [powerLawGrad_sq k hn, hxt1, abs_mul, abs_mul, abs_of_pos hS_pos,
        abs_of_pos (pow_pos hq_pos (t + 1)),
        Real.mul_rpow (mul_nonneg hS_pos.le (pow_nonneg hq_pos.le _)) (abs_nonneg _),
        Real.mul_rpow hS_pos.le (pow_nonneg hq_pos.le _), hS_2n1, hq_2n1]
      ring
    rw [hVhat (t + 1), hVhat t, hv_rec t, hgrad_sq, pow_succ']
    have hinv : β₂⁻¹ * β₂ = 1 := inv_mul_cancel₀ hβ2_0.ne'
    have hinvt : β₂⁻¹ ^ t * β₂ ^ t = 1 := by rw [← mul_pow, hinv, one_pow]
    calc (β₂⁻¹ * β₂⁻¹ ^ t) * (β₂ * v t + (1 - β₂) * ((k * n) ^ 2 * v 0 * S ^ 2 *
          (β₂ ^ t * β₂) * ((rescaledDecayScale β₂ n) ^ 2) ^ (t + 1) *
          |yhat (t + 1)| ^ (2 * (n - 1)))) / v 0 - β₂⁻¹ ^ t * v t / v 0
        = ((β₂⁻¹ * β₂) * (β₂⁻¹ ^ t * v t) +
            (1 - β₂) * (k * n) ^ 2 * v 0 * S ^ 2 * ((β₂⁻¹ * β₂) * (β₂⁻¹ ^ t * β₂ ^ t)) *
              ((rescaledDecayScale β₂ n) ^ 2) ^ (t + 1) * |yhat (t + 1)| ^ (2 * (n - 1)) -
            β₂⁻¹ ^ t * v t) / v 0 := by ring
      _ = ((1 - β₂) * (k * n) ^ 2 * v 0 * S ^ 2 *
            ((rescaledDecayScale β₂ n) ^ 2) ^ (t + 1) * |yhat (t + 1)| ^ (2 * (n - 1))) / v 0 := by
          rw [hinv, hinvt]; ring
      _ = (1 - β₂) * (k * n) ^ 2 * S ^ 2 * ((rescaledDecayScale β₂ n) ^ 2) ^ (t + 1) *
            |yhat (t + 1)| ^ (2 * (n - 1)) := by field_simp [hv0.ne']
  have hVhat_mono : Monotone Vhat := monotone_nat_of_le_succ fun t ↦ by
    rw [← sub_nonneg, hVhat_diff t]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sub_pos.mpr hβ2_1).le (sq_nonneg _))
      (sq_nonneg S)) (pow_nonneg hq2_nn _)) (Real.rpow_nonneg (abs_nonneg _) _)
  have hVhat_ge1 : ∀ t : ℕ, 1 ≤ Vhat t := fun t ↦ hVhat0 ▸ hVhat_mono (Nat.zero_le t)
  have hwhat0_le : steinQuadNorm P (twoStepDev yhat y1 0) ≤ r_0 := by
    have hdot : twoStepDev yhat y1 0 ⬝ᵥ twoStepDev yhat y1 0 ≤ 2 * δ₀ ^ 2 := by
      simp only [twoStepDev, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        sq]
      have h0 : (yhat 1 - y1) ^ 2 ≤ δ₀ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hinit1.le 2
      have h1 : (yhat 0 - y1) ^ 2 ≤ δ₀ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hinit0.le 2
      linarith
    have hδ0_pos : 0 < δ₀ := by rw [hδ0_def]; positivity
    have hsqrt_le : Real.sqrt (twoStepDev yhat y1 0 ⬝ᵥ twoStepDev yhat y1 0) ≤ 2 * δ₀ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    calc steinQuadNorm P (twoStepDev yhat y1 0)
        ≤ Real.sqrt β * Real.sqrt (twoStepDev yhat y1 0 ⬝ᵥ twoStepDev yhat y1 0) :=
          (hnorm_equiv _).2
      _ ≤ Real.sqrt β * (2 * δ₀) := mul_le_mul_of_nonneg_left hsqrt_le hsβ_pos.le
      _ = r_0 / 2 := by rw [hδ0_def]; field_simp [hsβ_pos.ne']; ring
      _ ≤ r_0 := by linarith
  have hvhat_step_bound : ∀ s : ℕ, steinQuadNorm P (twoStepDev yhat y1 s) ≤ r_0 →
      Vhat (s + 1) - Vhat s ≤
        C_0 * S ^ 2 * (1 - (rescaledDecayScale β₂ n) ^ 2) *
          ((rescaledDecayScale β₂ n) ^ 2) ^ s := by
    intro s hws
    have hu1_half : |yhat (s + 1) - y1| ≤ |y1| / 2 :=
      (stein_coord_le hα_pos (fun w ↦ (hnorm_equiv w).1) (twoStepDev yhat y1 s) 0).trans
        ((div_le_iff₀ hsα_pos).mpr (by linarith [hws, hr0_le1]))
    have hys_le : |yhat (s + 1)| ≤ 2 * |y1| := by
      have htri : |yhat (s + 1)| ≤ |yhat (s + 1) - y1| + |y1| := by
        simpa using abs_add_le (yhat (s + 1) - y1) y1
      linarith [abs_nonneg y1]
    have hrpow_le : |yhat (s + 1)| ^ (2 * (n - 1)) ≤ (2 * |y1|) ^ (2 * (n - 1)) :=
      Real.rpow_le_rpow (abs_nonneg _) hys_le (by linarith)
    have hpow_le : ((rescaledDecayScale β₂ n) ^ 2) ^ (s + 1) ≤
        ((rescaledDecayScale β₂ n) ^ 2) ^ s := by
      rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq2_nn _) hq2_lt.le
    have hC0_alg : C_0 * S ^ 2 * (1 - (rescaledDecayScale β₂ n) ^ 2) =
        (1 - β₂) * (k * n) ^ 2 * S ^ 2 * (2 * |y1|) ^ (2 * (n - 1)) := by
      rw [hC0_def]; field_simp [(sub_pos.mpr hq2_lt).ne']
    rw [hVhat_diff s, hC0_alg]
    calc (1 - β₂) * (k * n) ^ 2 * S ^ 2 * ((rescaledDecayScale β₂ n) ^ 2) ^ (s + 1) *
          |yhat (s + 1)| ^ (2 * (n - 1))
        ≤ (1 - β₂) * (k * n) ^ 2 * S ^ 2 * ((rescaledDecayScale β₂ n) ^ 2) ^ (s + 1) *
            (2 * |y1|) ^ (2 * (n - 1)) :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ = (1 - β₂) * (k * n) ^ 2 * S ^ 2 * (2 * |y1|) ^ (2 * (n - 1)) *
            ((rescaledDecayScale β₂ n) ^ 2) ^ (s + 1) := by ring
      _ ≤ (1 - β₂) * (k * n) ^ 2 * S ^ 2 * (2 * |y1|) ^ (2 * (n - 1)) *
            ((rescaledDecayScale β₂ n) ^ 2) ^ s :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
  have hind : ∀ t : ℕ,
      steinQuadNorm P (twoStepDev yhat y1 t) ≤ r_0 ∧
      Vhat (t + 1) ≤ 1 + C_0 * S ^ 2 * (1 - ((rescaledDecayScale β₂ n) ^ 2) ^ (t + 1)) := by
    intro t
    induction t with
    | zero =>
      refine ⟨hwhat0_le, ?_⟩
      have hd0 := hvhat_step_bound 0 hwhat0_le
      rw [hVhat0, pow_zero, mul_one] at hd0
      change Vhat 1 - 1 ≤ C_0 * S ^ 2 * (1 - (rescaledDecayScale β₂ n) ^ 2) at hd0
      change Vhat 1 ≤ 1 + C_0 * S ^ 2 * (1 - ((rescaledDecayScale β₂ n) ^ 2) ^ 1)
      rw [pow_one]
      linarith
    | succ t ih =>
      rcases ih with ⟨hwt_le, hVt1_le⟩
      have hVt1_pos : 0 < Vhat (t + 1) := by linarith [hVhat_ge1 (t + 1)]
      have hVt1_sub1 : Vhat (t + 1) - 1 ≤ C_0 * S ^ 2 := by
        have hle1 : 1 - ((rescaledDecayScale β₂ n) ^ 2) ^ (t + 1) ≤ 1 := by
          linarith [pow_nonneg hq2_nn (t + 1)]
        have hmul := mul_le_mul_of_nonneg_left hle1 (mul_nonneg hC0_pos.le (sq_nonneg S))
        linarith
      have hR_err : |Real.sqrt (Vhat t / Vhat (t + 1)) - 1| ≤ C_0 * S ^ 2 := by
        have h1 := abs_sqrt_sub_one_le (div_nonneg (zero_le_one.trans (hVhat_ge1 t)) hVt1_pos.le)
        have h2 : Vhat t / Vhat (t + 1) ≤ 1 :=
          (div_le_one hVt1_pos).mpr (hVhat_mono (Nat.le_succ t))
        rw [abs_of_nonpos (sub_nonpos.mpr h2), neg_sub] at h1
        have h3 : 1 - Vhat t / Vhat (t + 1) = (Vhat (t + 1) - Vhat t) / Vhat (t + 1) := by
          field_simp [hVt1_pos.ne']
        have h4 : (Vhat (t + 1) - Vhat t) / Vhat (t + 1) ≤ Vhat (t + 1) - 1 := by
          calc (Vhat (t + 1) - Vhat t) / Vhat (t + 1)
              ≤ (Vhat (t + 1) - 1) / 1 :=
                div_le_div₀ (sub_nonneg.mpr (hVhat_ge1 (t + 1))) (by linarith [hVhat_ge1 t])
                  zero_lt_one (hVhat_ge1 (t + 1))
            _ = Vhat (t + 1) - 1 := div_one _
        linarith
      have hinv_err : |(Real.sqrt (Vhat (t + 1)))⁻¹ - 1| ≤ C_0 * S ^ 2 := by
        have hs_ge1 : 1 ≤ Real.sqrt (Vhat (t + 1)) := by
          simpa using Real.sqrt_le_sqrt (hVhat_ge1 (t + 1))
        have hle1 : (Real.sqrt (Vhat (t + 1)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs_ge1
        rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
        have h1 : 1 - (Real.sqrt (Vhat (t + 1)))⁻¹ =
            (Real.sqrt (Vhat (t + 1)) - 1) / Real.sqrt (Vhat (t + 1)) := by
          field_simp [(by linarith : Real.sqrt (Vhat (t + 1)) ≠ 0)]
        have h2 : Real.sqrt (Vhat (t + 1)) - 1 ≤ Vhat (t + 1) - 1 := by
          have := abs_sqrt_sub_one_le hVt1_pos.le
          rwa [abs_of_nonneg (sub_nonneg.mpr hs_ge1),
            abs_of_nonneg (sub_nonneg.mpr (hVhat_ge1 (t + 1)))] at this
        calc 1 - (Real.sqrt (Vhat (t + 1)))⁻¹
            = (Real.sqrt (Vhat (t + 1)) - 1) / Real.sqrt (Vhat (t + 1)) := h1
          _ ≤ Real.sqrt (Vhat (t + 1)) - 1 := div_le_self (sub_nonneg.mpr hs_ge1) hs_ge1
          _ ≤ Vhat (t + 1) - 1 := h2
          _ ≤ C_0 * S ^ 2 := hVt1_sub1
      have hstep := normalized_stein_step hβ1_half hβ1_1 hβ2_0 hk hn hη hy1_ne hc1_pow hy1_fp
        hP hα_pos hβ_pos hnorm_equiv hA_contr hKnl1_def hr0_le1 hr0_le2 hLpert_def hadam
        hv_pos hv0 hS_def (mul_nonneg hC0_pos.le (sq_nonneg S)) hyhat hVhat t hwt_le hR_err
        hinv_err
      have hwt1_le : steinQuadNorm P (twoStepDev yhat y1 (t + 1)) ≤ r_0 := by
        have hmul : ρ * steinQuadNorm P (twoStepDev yhat y1 t) ≤ ρ * r_0 :=
          mul_le_mul_of_nonneg_left hwt_le hρ_pos.le
        linarith [mul_pos (sub_pos.mpr hρ_lt) hr0_pos]
      have hd_t1 := hvhat_step_bound (t + 1) hwt1_le
      have halg : 1 + C_0 * S ^ 2 * (1 - ((rescaledDecayScale β₂ n) ^ 2) ^ (t + 1)) +
          C_0 * S ^ 2 * (1 - (rescaledDecayScale β₂ n) ^ 2) *
            ((rescaledDecayScale β₂ n) ^ 2) ^ (t + 1) =
          1 + C_0 * S ^ 2 * (1 - ((rescaledDecayScale β₂ n) ^ 2) ^ (t + 2)) := by
        rw [pow_succ ((rescaledDecayScale β₂ n) ^ 2) (t + 1)]; ring
      exact ⟨hwt1_le, by linarith⟩
  have hy_bdd0 : ∀ t : ℕ, |x t / (rescaledDecayScale β₂ n) ^ t| ≤ S * (2 * |y1|) := by
    intro t
    have hyt : x t / (rescaledDecayScale β₂ n) ^ t = S * yhat t := by
      rw [hyhat t]; field_simp [hS_pos.ne', (pow_pos hq_pos t).ne']
    rw [hyt, abs_mul, abs_of_pos hS_pos]
    have hu_half : |yhat t - y1| ≤ |y1| / 2 :=
      (stein_coord_le hα_pos (fun w ↦ (hnorm_equiv w).1) (twoStepDev yhat y1 t) 1).trans
        ((div_le_iff₀ hsα_pos).mpr (by linarith [(hind t).1, hr0_le1]))
    have hyhat_le : |yhat t| ≤ 2 * |y1| := by
      have htri : |yhat t| ≤ |yhat t - y1| + |y1| := by
        simpa using abs_add_le (yhat t - y1) y1
      linarith [abs_nonneg y1]
    exact mul_le_mul_of_nonneg_left hyhat_le hS_pos.le
  exact ⟨hVhat_mono, hVhat_ge1, hvhat_step_bound, hind, hy_bdd0⟩

private lemma stage1b_rescale_and_converge
    {β₁ β₂ k n η sgn y1 α β ρ₀ ρ K_nl1 r_0 C_0 L_pert θ η_V δ₀ S V_inf : ℝ}
    {P : Matrix (Fin 2) (Fin 2) ℝ} {x m v yhat Vhat : ℕ → ℝ}
    (hβ1_half : 1 / 2 < β₁) (hβ1_1 : β₁ < 1) (hβ2_0 : 0 < β₂) (hβ2_1 : β₂ < 1)
    (hk : 0 < k) (hn : 2 < n) (hη : 0 < η)
    (hbq_lt : powerLawRightBoundary β₁ β₂ n * rescaledDecayScale β₂ n < 1)
    (hy1_eq : y1 = rescaledFixedPoint β₁ β₂ k n η 1 sgn)
    (hy1_ne : y1 ≠ 0)
    (hc1_pow : limitRecurrenceC β₁ β₂ k n η 1 * |y1| ^ (n - 2) =
      limitRecurrenceA β₁ β₂ n - 1 - powerLawRightBoundary β₁ β₂ n)
    (hy1_fp : y1 = limitRecurrenceA β₁ β₂ n * y1 - powerLawRightBoundary β₁ β₂ n * y1 -
      limitRecurrenceC β₁ β₂ k n η 1 * |y1| ^ (n - 2) * y1)
    (hP : P.PosDef) (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hnorm_equiv : ∀ w : Fin 2 → ℝ,
      Real.sqrt α * Real.sqrt (w ⬝ᵥ w) ≤ steinQuadNorm P w ∧
      steinQuadNorm P w ≤ Real.sqrt β * Real.sqrt (w ⬝ᵥ w))
    (hA_contr : ∀ w : Fin 2 → ℝ,
      steinQuadNorm P (rightBoundaryJacobian β₁ β₂ n *ᵥ w) ≤ ρ₀ * steinQuadNorm P w)
    (hKnl1_def : K_nl1 = limitRecurrenceC β₁ β₂ k n η 1 * ((n - 1) * (n - 2) *
      max ((|y1| / 2) ^ (n - 3)) ((2 * |y1|) ^ (n - 3))))
    (hr0_pos : 0 < r_0)
    (hr0_le1 : r_0 ≤ Real.sqrt α * (|y1| / 2))
    (hr0_le2 : r_0 ≤ α * (ρ - ρ₀) / (Real.sqrt β * (K_nl1 + 1)))
    (hC0_pos : 0 < C_0) (hLpert_pos : 0 < L_pert)
    (hLpert_def : L_pert = Real.sqrt β *
      ((β₁ * β₂ ^ (-(1 / 2 : ℝ)) / rescaledDecayScale β₂ n + powerLawRightBoundary β₁ β₂ n) *
        (2 * |y1|) + limitRecurrenceC β₁ β₂ k n η 1 * (2 * |y1|) ^ (n - 1)))
    (hθ_le_half : θ ≤ 1 / 2) (hθ_le2 : θ ≤ r_0 / (4 * Real.sqrt β * |y1|))
    (hηV_le_half : η_V ≤ 1 / 2) (hηV_le2 : η_V ≤ ((1 - θ)⁻¹) ^ (2 * (n - 2)) - 1)
    (hδ0_def : δ₀ = r_0 / (4 * Real.sqrt β))
    (hadam : LateTrainingPowerLawAdam β₁ β₂ k n η x m v)
    (hv_pos : ∀ s : ℕ, 0 < v s)
    (hS_def : S = (v 0) ^ (1 / (2 * (n - 2))))
    (hCS2_le_ηV : C_0 * S ^ 2 ≤ η_V)
    (hpert_cap : L_pert * (C_0 * S ^ 2) ≤ (1 - ρ) * r_0 / 2)
    (hyhat : ∀ t : ℕ, yhat t = x t / (S * (rescaledDecayScale β₂ n) ^ t))
    (hVhat : ∀ t : ℕ, Vhat t = β₂⁻¹ ^ t * v t / v 0)
    (hinit0 : |yhat 0 - y1| < δ₀) (hinit1 : |yhat 1 - y1| < δ₀)
    (hVhat_mono : Monotone Vhat) (hVhat_ge1 : ∀ t : ℕ, 1 ≤ Vhat t)
    (hvhat_step_bound : ∀ s : ℕ, steinQuadNorm P (twoStepDev yhat y1 s) ≤ r_0 →
      Vhat (s + 1) - Vhat s ≤
        C_0 * S ^ 2 * (1 - (rescaledDecayScale β₂ n) ^ 2) *
          ((rescaledDecayScale β₂ n) ^ 2) ^ s)
    (hind : ∀ t : ℕ,
      steinQuadNorm P (twoStepDev yhat y1 t) ≤ r_0 ∧
      Vhat (t + 1) ≤ 1 + C_0 * S ^ 2 * (1 - ((rescaledDecayScale β₂ n) ^ 2) ^ (t + 1)))
    (hV_mono : Monotone (fun t : ℕ ↦ β₂⁻¹ ^ t * v t))
    (hVinf_ge : v 0 ≤ V_inf) (hVinf_pos : 0 < V_inf)
    (hV_tend : Tendsto (fun t : ℕ ↦ β₂⁻¹ ^ t * v t) atTop (𝓝 V_inf)) :
    Tendsto (fun t : ℕ ↦ x t / (rescaledDecayScale β₂ n) ^ t) atTop
      (𝓝 (rescaledFixedPoint β₁ β₂ k n η V_inf sgn)) := by
  have hv0 : 0 < v 0 := hv_pos 0
  have hq_pos : 0 < rescaledDecayScale β₂ n := rescaledDecayScale_pos hβ2_0 n
  have hq_lt : rescaledDecayScale β₂ n < 1 := rescaledDecayScale_lt_one hβ2_0 hβ2_1 hn
  have hq2_nn : 0 ≤ (rescaledDecayScale β₂ n) ^ 2 := sq_nonneg _
  have hq2_lt : (rescaledDecayScale β₂ n) ^ 2 < 1 := pow_lt_one₀ hq_pos.le hq_lt (by norm_num)
  have hy1_abs_pos : 0 < |y1| := abs_pos.mpr hy1_ne
  have hsα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
  have hsβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hS_pos : 0 < S := hS_def ▸ Real.rpow_pos_of_pos hv0 _
  let Vhat_inf : ℝ := V_inf / v 0
  have hVhat_tend : Tendsto Vhat atTop (𝓝 Vhat_inf) := by
    refine (hV_tend.div_const (v 0)).congr fun t ↦ (hVhat t).symm
  have hVhat_inf_ge1 : 1 ≤ Vhat_inf := (one_le_div hv0).mpr hVinf_ge
  have hVhat_inf_le : Vhat_inf ≤ 1 + C_0 * S ^ 2 := by
    have h_all : ∀ t : ℕ, Vhat (t + 1) ≤ 1 + C_0 * S ^ 2 := fun t ↦ by
      have h1 := (hind t).2
      have h2 : 1 - ((rescaledDecayScale β₂ n) ^ 2) ^ (t + 1) ≤ 1 := by
        linarith [pow_nonneg hq2_nn (t + 1)]
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC0_pos.le (sq_nonneg S))
      linarith
    exact le_of_tendsto ((Filter.tendsto_add_atTop_iff_nat 1).mpr hVhat_tend)
      (Eventually.of_forall h_all)
  let S_inf : ℝ := V_inf ^ (1 / (2 * (n - 2)))
  have hSinf_pos : 0 < S_inf := Real.rpow_pos_of_pos hVinf_pos _
  have hS_le_Sinf : S ≤ S_inf := by
    rw [hS_def]
    exact Real.rpow_le_rpow hv0.le hVinf_ge (by positivity)
  have hratio_err : 0 ≤ 1 - S / S_inf ∧ 1 - S / S_inf ≤ θ := by
    have hle1 : S / S_inf ≤ 1 := (div_le_one hSinf_pos).mpr hS_le_Sinf
    refine ⟨sub_nonneg.mpr hle1, ?_⟩
    have hVhat_le_θ : Vhat_inf ≤ ((1 - θ)⁻¹) ^ (2 * (n - 2)) := by
      linarith [hηV_le2]
    have hSinf_div_S : S_inf / S = Vhat_inf ^ (1 / (2 * (n - 2))) := by
      have hVeq : V_inf = v 0 * Vhat_inf := by dsimp [Vhat_inf]; field_simp [hv0.ne']
      dsimp only [S_inf]
      rw [hS_def, hVeq, Real.mul_rpow hv0.le (by linarith)]
      field_simp [hS_pos.ne']
    have hSinf_div_le : S_inf / S ≤ (1 - θ)⁻¹ := by
      rw [hSinf_div_S]
      calc Vhat_inf ^ (1 / (2 * (n - 2)))
          ≤ (((1 - θ)⁻¹) ^ (2 * (n - 2))) ^ (1 / (2 * (n - 2))) :=
            Real.rpow_le_rpow (by linarith) hVhat_le_θ (by positivity)
        _ = (1 - θ)⁻¹ := by
            rw [← Real.rpow_mul (inv_nonneg.mpr (by linarith) : 0 ≤ (1 - θ)⁻¹),
              mul_one_div_cancel (by positivity), Real.rpow_one]
    have hge : 1 - θ ≤ S / S_inf := by
      have h1 : ((1 - θ)⁻¹)⁻¹ ≤ (S_inf / S)⁻¹ :=
        inv_anti₀ (div_pos hSinf_pos hS_pos) hSinf_div_le
      rwa [inv_inv, inv_div] at h1
    linarith
  let ytilde : ℕ → ℝ := fun t ↦ x t / (S_inf * (rescaledDecayScale β₂ n) ^ t)
  let Vtilde : ℕ → ℝ := fun t ↦ β₂⁻¹ ^ t * v t / V_inf
  have hwtilde0_le : steinQuadNorm P (twoStepDev ytilde y1 0) ≤ r_0 := by
    have hcoord_bd : ∀ s : ℕ, |yhat s - y1| < δ₀ →
        |ytilde s - y1| ≤ r_0 / (2 * Real.sqrt β) := by
      intro s hs
      have hrel : ytilde s - y1 = (S / S_inf) * (yhat s - y1) - (1 - S / S_inf) * y1 := by
        have h1 : ytilde s = (S / S_inf) * yhat s := by
          dsimp only [ytilde]
          rw [hyhat s]
          field_simp [hS_pos.ne', hSinf_pos.ne', (pow_pos hq_pos s).ne']
        rw [h1]; ring
      have htri : |ytilde s - y1| ≤
          |(S / S_inf) * (yhat s - y1)| + |(1 - S / S_inf) * y1| := by
        rw [hrel]; exact abs_sub _ _
      rw [abs_mul, abs_mul, abs_of_pos (div_pos hS_pos hSinf_pos),
        abs_of_nonneg hratio_err.1] at htri
      have hle_ratio : S / S_inf ≤ 1 := (div_le_one hSinf_pos).mpr hS_le_Sinf
      have ht1 : (S / S_inf) * |yhat s - y1| ≤ δ₀ :=
        (mul_le_of_le_one_left (abs_nonneg _) hle_ratio).trans hs.le
      have ht2 : (1 - S / S_inf) * |y1| ≤ r_0 / (4 * Real.sqrt β) := by
        calc (1 - S / S_inf) * |y1|
            ≤ (r_0 / (4 * Real.sqrt β * |y1|)) * |y1| :=
              mul_le_mul_of_nonneg_right (hratio_err.2.trans hθ_le2) hy1_abs_pos.le
          _ = r_0 / (4 * Real.sqrt β) := by field_simp [hsβ_pos.ne', hy1_abs_pos.ne']
      rw [hδ0_def] at ht1
      have hsum4 : r_0 / (4 * Real.sqrt β) + r_0 / (4 * Real.sqrt β) =
          r_0 / (2 * Real.sqrt β) := by
        rw [div_eq_mul_inv, div_eq_mul_inv r_0 (2 * Real.sqrt β), mul_inv, mul_inv]
        ring
      linarith
    have hb0 : |ytilde 0 - y1| ≤ r_0 / (2 * Real.sqrt β) := hcoord_bd 0 hinit0
    have hb1 : |ytilde 1 - y1| ≤ r_0 / (2 * Real.sqrt β) := hcoord_bd 1 hinit1
    have hdot : twoStepDev ytilde y1 0 ⬝ᵥ twoStepDev ytilde y1 0 ≤
        2 * (r_0 / (2 * Real.sqrt β)) ^ 2 := by
      simp only [twoStepDev, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        sq]
      have h0 : (ytilde 1 - y1) ^ 2 ≤ (r_0 / (2 * Real.sqrt β)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb1 2
      have h1 : (ytilde 0 - y1) ^ 2 ≤ (r_0 / (2 * Real.sqrt β)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb0 2
      linarith
    have hsqrt_le : Real.sqrt (twoStepDev ytilde y1 0 ⬝ᵥ twoStepDev ytilde y1 0) ≤
        r_0 / Real.sqrt β := by
      refine Real.sqrt_le_iff.mpr ⟨div_nonneg hr0_pos.le hsβ_pos.le, ?_⟩
      have hsq : (r_0 / Real.sqrt β) ^ 2 ≥ 0 := sq_nonneg _
      have hid : 2 * (r_0 / (2 * Real.sqrt β)) ^ 2 = (r_0 / Real.sqrt β) ^ 2 / 2 := by
        field_simp [hsβ_pos.ne']
      linarith
    calc steinQuadNorm P (twoStepDev ytilde y1 0)
        ≤ Real.sqrt β * Real.sqrt (twoStepDev ytilde y1 0 ⬝ᵥ twoStepDev ytilde y1 0) :=
          (hnorm_equiv _).2
      _ ≤ Real.sqrt β * (r_0 / Real.sqrt β) := mul_le_mul_of_nonneg_left hsqrt_le hsβ_pos.le
      _ = r_0 := mul_div_cancel₀ _ hsβ_pos.ne'
  have hVtilde_pos : ∀ t : ℕ, 0 < Vtilde t := fun t ↦
    div_pos (mul_pos (pow_pos (inv_pos.mpr hβ2_0) t) (hv_pos t)) hVinf_pos
  have hVtilde_le1 : ∀ t : ℕ, Vtilde t ≤ 1 := fun t ↦
    (div_le_one hVinf_pos).mpr (hV_mono.ge_of_tendsto hV_tend t)
  have hVtilde_ge_half : ∀ t : ℕ, 1 / 2 ≤ Vtilde t := fun t ↦ by
    have hVhat_inf_le2 : Vhat_inf ≤ 2 := by linarith [hηV_le_half]
    have hVt_eq : Vtilde t = Vhat t / Vhat_inf := by
      dsimp only [Vtilde, Vhat_inf]
      rw [hVhat t]
      field_simp [hv0.ne', hVinf_pos.ne']
    rw [hVt_eq, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < Vhat_inf)]
    linarith [hVhat_ge1 t]
  have hgeom : ∀ m : ℕ,
      (1 - (rescaledDecayScale β₂ n) ^ 2) *
        ∑ i ∈ Finset.range m, ((rescaledDecayScale β₂ n) ^ 2) ^ i =
      1 - ((rescaledDecayScale β₂ n) ^ 2) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hVtilde_tail : ∀ t : ℕ,
      1 - Vtilde t ≤ C_0 * S ^ 2 * ((rescaledDecayScale β₂ n) ^ 2) ^ t := by
    intro t
    have htele : ∀ j : ℕ,
        Vhat (t + j) - Vhat t ≤ C_0 * S ^ 2 * ((rescaledDecayScale β₂ n) ^ 2) ^ t := by
      intro j
      have hsum : Vhat (t + j) - Vhat t =
          ∑ i ∈ Finset.range j, (Vhat (t + i + 1) - Vhat (t + i)) := by
        induction j with
        | zero => simp
        | succ j ih => rw [Finset.sum_range_succ, ← ih]; ring
      rw [hsum]
      calc ∑ i ∈ Finset.range j, (Vhat (t + i + 1) - Vhat (t + i))
          ≤ ∑ i ∈ Finset.range j,
              C_0 * S ^ 2 * (1 - (rescaledDecayScale β₂ n) ^ 2) *
                ((rescaledDecayScale β₂ n) ^ 2) ^ (t + i) :=
            Finset.sum_le_sum fun i _ ↦ hvhat_step_bound (t + i) (hind (t + i)).1
        _ = C_0 * S ^ 2 * ((rescaledDecayScale β₂ n) ^ 2) ^ t *
              ((1 - (rescaledDecayScale β₂ n) ^ 2) *
                ∑ i ∈ Finset.range j, ((rescaledDecayScale β₂ n) ^ 2) ^ i) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [pow_add]; ring
        _ = C_0 * S ^ 2 * ((rescaledDecayScale β₂ n) ^ 2) ^ t *
              (1 - ((rescaledDecayScale β₂ n) ^ 2) ^ j) := by
            rw [hgeom j]
        _ ≤ C_0 * S ^ 2 * ((rescaledDecayScale β₂ n) ^ 2) ^ t * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hq2_nn j]) (by positivity)
        _ = C_0 * S ^ 2 * ((rescaledDecayScale β₂ n) ^ 2) ^ t := mul_one _
    have hlim : Vhat_inf - Vhat t ≤ C_0 * S ^ 2 * ((rescaledDecayScale β₂ n) ^ 2) ^ t := by
      have htend : Tendsto (fun j : ℕ ↦ Vhat (t + j) - Vhat t) atTop
          (𝓝 (Vhat_inf - Vhat t)) := by
        have h1 : Tendsto (fun j : ℕ ↦ Vhat (t + j)) atTop (𝓝 Vhat_inf) := by
          simpa only [add_comm] using (Filter.tendsto_add_atTop_iff_nat t).mpr hVhat_tend
        exact h1.sub tendsto_const_nhds
      exact le_of_tendsto htend (Eventually.of_forall htele)
    have hVt_eq : 1 - Vtilde t = (Vhat_inf - Vhat t) / Vhat_inf := by
      dsimp only [Vtilde, Vhat_inf]
      rw [hVhat t]
      field_simp [hv0.ne', hVinf_pos.ne']
    rw [hVt_eq]
    exact (div_le_self (sub_nonneg.mpr (hVhat_mono.ge_of_tendsto hVhat_tend t))
      hVhat_inf_ge1).trans hlim
  have hwtilde_step : ∀ t : ℕ, steinQuadNorm P (twoStepDev ytilde y1 t) ≤ r_0 →
      steinQuadNorm P (twoStepDev ytilde y1 (t + 1)) ≤
        ρ * steinQuadNorm P (twoStepDev ytilde y1 t) +
          (L_pert * (C_0 * S ^ 2)) * ((rescaledDecayScale β₂ n) ^ 2) ^ t := by
    intro t hwt_le
    have hR_err : |Real.sqrt (Vtilde t / Vtilde (t + 1)) - 1| ≤
        C_0 * S ^ 2 * ((rescaledDecayScale β₂ n) ^ 2) ^ t := by
      have hdiv_eq : Vtilde t / Vtilde (t + 1) = Vhat t / Vhat (t + 1) := by
        dsimp only [Vtilde]
        rw [hVhat t, hVhat (t + 1)]
        field_simp [hv0.ne', hVinf_pos.ne']
      rw [hdiv_eq]
      have hVt1_pos : 0 < Vhat (t + 1) := by linarith [hVhat_ge1 (t + 1)]
      have h1 := abs_sqrt_sub_one_le (div_nonneg (zero_le_one.trans (hVhat_ge1 t)) hVt1_pos.le)
      have h2 : Vhat t / Vhat (t + 1) ≤ 1 :=
        (div_le_one hVt1_pos).mpr (hVhat_mono (Nat.le_succ t))
      rw [abs_of_nonpos (sub_nonpos.mpr h2), neg_sub] at h1
      have h3 : 1 - Vhat t / Vhat (t + 1) = (Vhat (t + 1) - Vhat t) / Vhat (t + 1) := by
        field_simp [hVt1_pos.ne']
      have h4 : (Vhat (t + 1) - Vhat t) / Vhat (t + 1) ≤ 1 - Vtilde t := by
        have hVt1_le_inf : Vhat (t + 1) ≤ Vhat_inf :=
          hVhat_mono.ge_of_tendsto hVhat_tend (t + 1)
        have hVt_eq : 1 - Vtilde t = (Vhat_inf - Vhat t) / Vhat_inf := by
          dsimp only [Vtilde, Vhat_inf]
          rw [hVhat t]
          field_simp [hv0.ne', hVinf_pos.ne']
        rw [hVt_eq]
        have hcross : (Vhat (t + 1) - Vhat t) * Vhat_inf ≤
            (Vhat_inf - Vhat t) * Vhat (t + 1) := by
          have hnn : 0 ≤ Vhat t * (Vhat_inf - Vhat (t + 1)) :=
            mul_nonneg (by linarith [hVhat_ge1 t]) (sub_nonneg.mpr hVt1_le_inf)
          have hid : (Vhat_inf - Vhat t) * Vhat (t + 1) -
              (Vhat (t + 1) - Vhat t) * Vhat_inf =
              Vhat t * (Vhat_inf - Vhat (t + 1)) := by ring
          linarith
        exact (div_le_div_iff₀ hVt1_pos (by linarith)).mpr hcross
      exact (h1.trans (h3.le.trans h4)).trans (hVtilde_tail t)
    have hinv_err : |(Real.sqrt (Vtilde (t + 1)))⁻¹ - 1| ≤
        C_0 * S ^ 2 * ((rescaledDecayScale β₂ n) ^ 2) ^ t := by
      have hs_le1 : Real.sqrt (Vtilde (t + 1)) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt (hVtilde_le1 (t + 1))
      have hs_pos : 0 < Real.sqrt (Vtilde (t + 1)) := Real.sqrt_pos.mpr (hVtilde_pos (t + 1))
      have hge1 : 1 ≤ (Real.sqrt (Vtilde (t + 1)))⁻¹ := one_le_inv₀ hs_pos |>.mpr hs_le1
      rw [abs_of_nonneg (sub_nonneg.mpr hge1)]
      have h1 : (Real.sqrt (Vtilde (t + 1)))⁻¹ - 1 =
          (1 - Vtilde (t + 1)) /
            (Real.sqrt (Vtilde (t + 1)) * (1 + Real.sqrt (Vtilde (t + 1)))) := by
        have hsq := Real.mul_self_sqrt (hVtilde_pos (t + 1)).le
        field_simp [hs_pos.ne', (by linarith : 1 + Real.sqrt (Vtilde (t + 1)) ≠ 0)]
        linarith
      have hden_ge1 : 1 ≤ Real.sqrt (Vtilde (t + 1)) * (1 + Real.sqrt (Vtilde (t + 1))) := by
        have hsq := Real.mul_self_sqrt (hVtilde_pos (t + 1)).le
        have hs_ge_half : (1 / 2 : ℝ) ≤ Real.sqrt (Vtilde (t + 1)) :=
          (Real.le_sqrt_of_sq_le (by norm_num)).trans
            (Real.sqrt_le_sqrt (hVtilde_ge_half (t + 1)))
        have hexp : Real.sqrt (Vtilde (t + 1)) * (1 + Real.sqrt (Vtilde (t + 1))) =
            Real.sqrt (Vtilde (t + 1)) + Vtilde (t + 1) := by
          rw [mul_add, mul_one, hsq]
        linarith [hVtilde_ge_half (t + 1)]
      have htail_le : 1 - Vtilde (t + 1) ≤
          C_0 * S ^ 2 * ((rescaledDecayScale β₂ n) ^ 2) ^ t := by
        have hpow : ((rescaledDecayScale β₂ n) ^ 2) ^ (t + 1) ≤
            ((rescaledDecayScale β₂ n) ^ 2) ^ t := by
          rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq2_nn _) hq2_lt.le
        exact (hVtilde_tail (t + 1)).trans
          (mul_le_mul_of_nonneg_left hpow (mul_nonneg hC0_pos.le (sq_nonneg S)))
      rw [h1]
      exact (div_le_self (sub_nonneg.mpr (hVtilde_le1 (t + 1))) hden_ge1).trans htail_le
    have hstep := normalized_stein_step hβ1_half hβ1_1 hβ2_0 hk hn hη hy1_ne hc1_pow hy1_fp
      hP hα_pos hβ_pos hnorm_equiv hA_contr hKnl1_def hr0_le1 hr0_le2 hLpert_def hadam
      hv_pos hVinf_pos rfl (by positivity) (fun _ ↦ rfl) (fun _ ↦ rfl) t hwt_le hR_err hinv_err
    simpa only [mul_assoc] using hstep
  have hwtilde_stay : ∀ t : ℕ, steinQuadNorm P (twoStepDev ytilde y1 t) ≤ r_0 := by
    intro t
    induction t with
    | zero => exact hwtilde0_le
    | succ t ih =>
      have hstep := hwtilde_step t ih
      have hpow_le1 : ((rescaledDecayScale β₂ n) ^ 2) ^ t ≤ 1 := pow_le_one₀ hq2_nn hq2_lt.le
      have hpert_le :
          (L_pert * (C_0 * S ^ 2)) * ((rescaledDecayScale β₂ n) ^ 2) ^ t ≤ (1 - ρ) * r_0 := by
        have h1 : (L_pert * (C_0 * S ^ 2)) * ((rescaledDecayScale β₂ n) ^ 2) ^ t ≤
            L_pert * (C_0 * S ^ 2) :=
          mul_le_of_le_one_right (by positivity) hpow_le1
        linarith [mul_pos (sub_pos.mpr hρ_lt) hr0_pos]
      have hmul : ρ * steinQuadNorm P (twoStepDev ytilde y1 t) ≤ ρ * r_0 :=
        mul_le_mul_of_nonneg_left ih hρ_pos.le
      linarith
  have hiter := linear_recurrence_bound (e := fun t ↦ steinQuadNorm P (twoStepDev ytilde y1 t))
    (r := (rescaledDecayScale β₂ n) ^ 2) (C := L_pert * (C_0 * S ^ 2)) hρ_pos.le 0 fun j ↦ by
      simpa only [zero_add] using hwtilde_step j (hwtilde_stay j)
  have hrhs_tend : Tendsto
      (fun j : ℕ ↦ ρ ^ j * steinQuadNorm P (twoStepDev ytilde y1 0) +
        (L_pert * (C_0 * S ^ 2)) *
          ∑ s ∈ Finset.range j, ρ ^ (j - 1 - s) * ((rescaledDecayScale β₂ n) ^ 2) ^ (0 + s))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ ↦ ρ ^ j * steinQuadNorm P (twoStepDev ytilde y1 0))
        atTop (𝓝 0) := by
      simpa [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt).mul_const
          (steinQuadNorm P (twoStepDev ytilde y1 0))
    have h2 := geometric_convolution_tendsto_zero hρ_pos.le hρ_lt hq2_nn hq2_lt
      (L_pert * (C_0 * S ^ 2)) 0
    simpa [add_zero] using h1.add h2
  have hw_tend : Tendsto (fun j : ℕ ↦ steinQuadNorm P (twoStepDev ytilde y1 j)) atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ steinQuadNorm_nonneg P _)
      (fun j ↦ by simpa only [zero_add] using hiter j) hrhs_tend
  have hytilde_tend : Tendsto ytilde atTop (𝓝 y1) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1, Metric.tendsto_atTop]
    intro ε hε
    have hdiv_tend : Tendsto
        (fun j : ℕ ↦ steinQuadNorm P (twoStepDev ytilde y1 j) / Real.sqrt α) atTop (𝓝 0) := by
      simpa [zero_div] using hw_tend.div_const (Real.sqrt α)
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hdiv_tend) ε hε
    refine ⟨K, fun j hj ↦ ?_⟩
    have hdist := hK j hj
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (steinQuadNorm_nonneg P _) hsα_pos.le)] at hdist
    rw [Real.dist_eq]
    exact lt_of_le_of_lt
      (stein_coord_le hα_pos (fun w ↦ (hnorm_equiv w).1) (twoStepDev ytilde y1 j) 0) hdist
  rw [rescaledFixedPoint_scale hβ1_1 hβ2_0 hβ2_1 hk hn hη hVinf_pos hbq_lt sgn, ← hy1_eq]
  refine (hytilde_tend.const_mul S_inf).congr fun t ↦ ?_
  dsimp only [ytilde]
  field_simp [hSinf_pos.ne', (pow_pos hq_pos t).ne']

/-! ### Self-consistent late-training basin attraction and universal trajectory existence -/

/-- **Self-Consistent Late-Training Right-Boundary Basin Attraction**:
For any `1/2 < β₁ < 1`, `0 < β₂ < 1`, `0 < k`, `2 < n`, `0 < η`,
`powerLawRightBoundary β₁ β₂ n < 1`, and `sgn ∈ {1, -1}`, there exist thresholds `0 < v_max` and
`0 < δ₀` such that for any late-training Adam trajectory `(x, m, v)` on `L(x) = k |x|^n` with
`0 < v 0`, if at some step `T : ℕ` the second moment has decayed below `v_max` (`v T < v_max`) and
two consecutive instantaneously rescaled iterates lie within `δ₀` of the unit-scale fixed point
`y_*(1, sgn)`, then **without assuming boundedness of `x_t / q^t` a priori**:
1. the rescaled trajectory `x_t / q^t` is globally bounded (`∃ M, ∀ t, |x_t / q^t| ≤ M`),
2. `V_t = β₂^{-t} v_t → V_∞ > 0`, `x_t / q^t → y_*(V_∞, sgn)`, and `x_t → 0`, and
3. the EoS stability ratio satisfies `S_t → S_* < 1` with eventual nonzero-iterate spike cessation
   (`∃ T_stop, ∀ t ≥ T_stop, x_t ≠ 0 ∧ powerLawStabilityRatio β₁ k n η (v t) (x t) < 1 ∧
     etaEff η (v t) 0 < etaCrit β₁ (iteratedDeriv 2 (powerLawLoss k n) (x t))`). -/
theorem adam_rightBoundary_late_basin_attraction
    {β₁ β₂ k n η sgn : ℝ}
    (hβ1_half : 1 / 2 < β₁) (hβ1_1 : β₁ < 1) (hβ2_0 : 0 < β₂) (hβ2_1 : β₂ < 1)
    (hk : 0 < k) (hn : 2 < n) (hη : 0 < η)
    (hb_lt : powerLawRightBoundary β₁ β₂ n < 1)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    ∃ v_max δ₀ : ℝ, 0 < v_max ∧ 0 < δ₀ ∧
      ∀ (x m v : ℕ → ℝ),
        LateTrainingPowerLawAdam β₁ β₂ k n η x m v →
        0 < v 0 →
        ∀ T : ℕ,
          v T < v_max →
          |x T / (v T) ^ (1 / (2 * (n - 2))) - rescaledFixedPoint β₁ β₂ k n η 1 sgn| < δ₀ →
          |x (T + 1) / (rescaledDecayScale β₂ n * (v T) ^ (1 / (2 * (n - 2)))) -
            rescaledFixedPoint β₁ β₂ k n η 1 sgn| < δ₀ →
          (∃ M : ℝ, ∀ t : ℕ, |x t / (rescaledDecayScale β₂ n) ^ t| ≤ M) ∧
          ∃ V_inf : ℝ,
            0 < V_inf ∧
            Tendsto (fun t : ℕ ↦ β₂⁻¹ ^ t * v t) atTop (𝓝 V_inf) ∧
            Tendsto (fun t : ℕ ↦ x t / (rescaledDecayScale β₂ n) ^ t) atTop
              (𝓝 (rescaledFixedPoint β₁ β₂ k n η V_inf sgn)) ∧
            Tendsto x atTop (𝓝 0) ∧
            Tendsto (fun t : ℕ ↦ powerLawStabilityRatio β₁ k n η (v t) (x t)) atTop
              (𝓝 (limitStabilityRatio β₁ β₂ n)) ∧
            ∃ T_stop : ℕ, ∀ t ≥ T_stop,
              x t ≠ 0 ∧
              powerLawStabilityRatio β₁ k n η (v t) (x t) < 1 ∧
              etaEff η (v t) 0 < etaCrit β₁ (iteratedDeriv 2 (powerLawLoss k n) (x t)) := by
  have hq_pos : 0 < rescaledDecayScale β₂ n := rescaledDecayScale_pos hβ2_0 n
  have hq_lt : rescaledDecayScale β₂ n < 1 := rescaledDecayScale_lt_one hβ2_0 hβ2_1 hn
  have hq2_lt : (rescaledDecayScale β₂ n) ^ 2 < 1 := by nlinarith
  have hb_pos : 0 < powerLawRightBoundary β₁ β₂ n := by
    rw [powerLawRightBoundary_def]
    exact mul_pos (by linarith) (Real.rpow_pos_of_pos hβ2_0 _)
  have hbq_lt : powerLawRightBoundary β₁ β₂ n * rescaledDecayScale β₂ n < 1 := by
    calc powerLawRightBoundary β₁ β₂ n * rescaledDecayScale β₂ n
        < 1 * rescaledDecayScale β₂ n := mul_lt_mul_of_pos_right hb_lt hq_pos
      _ = rescaledDecayScale β₂ n := one_mul _
      _ < 1 := hq_lt
  obtain ⟨hy1_ne, hc1_pow, hy1_fp⟩ :=
    rescaledFixedPoint_eq hβ1_1 hβ2_0 hβ2_1 hk hn hη zero_lt_one hbq_lt hsgn
  set y1 := rescaledFixedPoint β₁ β₂ k n η 1 sgn
  have hy1_abs_pos : 0 < |y1| := abs_pos.mpr hy1_ne
  have hc1_pos : 0 < limitRecurrenceC β₁ β₂ k n η 1 := by
    rw [limitRecurrenceC_def, Real.sqrt_one, mul_one]
    exact div_pos (mul_pos (mul_pos (mul_pos (sub_pos.mpr hβ1_1) hk) (by linarith)) hη) hq_pos
  have hA_schur : (rightBoundaryJacobian β₁ β₂ n).IsSchurStable :=
    (rightBoundaryJacobian_isSchurStable_iff hβ1_half hβ1_1 hβ2_0 hβ2_1 hn).mpr hb_lt
  obtain ⟨P, α, β, ρ₀, hP, hα_pos, hαβ, hρ₀_nn, hρ₀_lt, hnorm_equiv, hA_contr⟩ :=
    exists_steinQuadNorm_data hA_schur
  have hβ_pos : 0 < β := lt_of_lt_of_le hα_pos hαβ
  have hsα_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
  have hsβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  obtain ⟨ρ, hρ_def⟩ : ∃ x : ℝ, x = (ρ₀ + 1) / 2 := ⟨_, rfl⟩
  have hρ_gt : ρ₀ < ρ := by linarith [hρ_def, hρ₀_lt]
  have hρ_pos : 0 < ρ := by linarith [hρ_def, hρ₀_nn]
  have hρ_lt : ρ < 1 := by linarith [hρ_def, hρ₀_lt]
  obtain ⟨K_nl1, hKnl1_def⟩ : ∃ x : ℝ, x = limitRecurrenceC β₁ β₂ k n η 1 *
      ((n - 1) * (n - 2) * max ((|y1| / 2) ^ (n - 3)) ((2 * |y1|) ^ (n - 3))) := ⟨_, rfl⟩
  have hKnl1_nn : 0 ≤ K_nl1 := by
    rw [hKnl1_def]
    exact mul_nonneg hc1_pos.le (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (le_trans (Real.rpow_nonneg (by positivity) _) (le_max_left _ _)))
  obtain ⟨r_0, hr0_def⟩ : ∃ x : ℝ,
      x = min (Real.sqrt α * (|y1| / 2)) (α * (ρ - ρ₀) / (Real.sqrt β * (K_nl1 + 1))) := ⟨_, rfl⟩
  have hr0_pos : 0 < r_0 := by
    rw [hr0_def]
    exact lt_min (mul_pos hsα_pos (half_pos hy1_abs_pos))
      (div_pos (mul_pos hα_pos (sub_pos.mpr hρ_gt)) (mul_pos hsβ_pos (by linarith)))
  have hr0_le1 : r_0 ≤ Real.sqrt α * (|y1| / 2) := by rw [hr0_def]; exact min_le_left _ _
  have hr0_le2 : r_0 ≤ α * (ρ - ρ₀) / (Real.sqrt β * (K_nl1 + 1)) := by
    rw [hr0_def]; exact min_le_right _ _
  obtain ⟨C_0, hC0_def⟩ : ∃ x : ℝ,
      x = (1 - β₂) * (k * n) ^ 2 * (2 * |y1|) ^ (2 * (n - 1)) /
        (1 - (rescaledDecayScale β₂ n) ^ 2) := ⟨_, rfl⟩
  have hC0_pos : 0 < C_0 := by
    rw [hC0_def]
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr hβ2_1) (sq_pos_of_pos (by positivity)))
      (Real.rpow_pos_of_pos (mul_pos zero_lt_two hy1_abs_pos) _)) (sub_pos.mpr hq2_lt)
  obtain ⟨L_pert, hLpert_def⟩ : ∃ x : ℝ, x = Real.sqrt β *
      ((β₁ * β₂ ^ (-(1 / 2 : ℝ)) / rescaledDecayScale β₂ n + powerLawRightBoundary β₁ β₂ n) *
        (2 * |y1|) + limitRecurrenceC β₁ β₂ k n η 1 * (2 * |y1|) ^ (n - 1)) := ⟨_, rfl⟩
  have hLpert_pos : 0 < L_pert := by
    rw [hLpert_def]
    have h1 : 0 < β₁ * β₂ ^ (-(1 / 2 : ℝ)) / rescaledDecayScale β₂ n :=
      div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hβ2_0 _)) hq_pos
    exact mul_pos hsβ_pos (add_pos (mul_pos (add_pos h1 hb_pos) (mul_pos zero_lt_two hy1_abs_pos))
      (mul_pos hc1_pos (Real.rpow_pos_of_pos (mul_pos zero_lt_two hy1_abs_pos) _)))
  obtain ⟨θ, hθ_def⟩ : ∃ x : ℝ, x = min (1 / 2) (r_0 / (4 * Real.sqrt β * |y1|)) := ⟨_, rfl⟩
  have hθ_pos : 0 < θ := by
    rw [hθ_def]
    exact lt_min (by norm_num)
      (div_pos hr0_pos (mul_pos (mul_pos (by norm_num) hsβ_pos) hy1_abs_pos))
  have hθ_le_half : θ ≤ 1 / 2 := by rw [hθ_def]; exact min_le_left _ _
  have hθ_le2 : θ ≤ r_0 / (4 * Real.sqrt β * |y1|) := by rw [hθ_def]; exact min_le_right _ _
  have hrpow_θ_gt1 : 1 < ((1 - θ)⁻¹) ^ (2 * (n - 2)) :=
    Real.one_lt_rpow (one_lt_inv₀ (by linarith) |>.mpr (by linarith)) (by linarith)
  obtain ⟨η_V, hηV_def⟩ : ∃ x : ℝ,
      x = min (1 / 2) (((1 - θ)⁻¹) ^ (2 * (n - 2)) - 1) := ⟨_, rfl⟩
  have hηV_pos : 0 < η_V := by rw [hηV_def]; exact lt_min (by norm_num) (sub_pos.mpr hrpow_θ_gt1)
  have hηV_le_half : η_V ≤ 1 / 2 := by rw [hηV_def]; exact min_le_left _ _
  have hηV_le2 : η_V ≤ ((1 - θ)⁻¹) ^ (2 * (n - 2)) - 1 := by rw [hηV_def]; exact min_le_right _ _
  obtain ⟨S_max, hSmax_def⟩ : ∃ x : ℝ,
      x = Real.sqrt (min (η_V / C_0) ((1 - ρ) * r_0 / (2 * L_pert * C_0))) := ⟨_, rfl⟩
  have hSmax_pos : 0 < S_max := by
    rw [hSmax_def]
    exact Real.sqrt_pos.mpr (lt_min (div_pos hηV_pos hC0_pos)
      (div_pos (mul_pos (sub_pos.mpr hρ_lt) hr0_pos)
        (mul_pos (mul_pos zero_lt_two hLpert_pos) hC0_pos)))
  obtain ⟨v_max, hvmax_def⟩ : ∃ x : ℝ, x = S_max ^ (2 * (n - 2)) := ⟨_, rfl⟩
  have hvmax_pos : 0 < v_max := by rw [hvmax_def]; exact Real.rpow_pos_of_pos hSmax_pos _
  obtain ⟨δ₀, hδ0_def⟩ : ∃ x : ℝ, x = r_0 / (4 * Real.sqrt β) := ⟨_, rfl⟩
  have hδ0_pos : 0 < δ₀ := by rw [hδ0_def]; exact div_pos hr0_pos (mul_pos (by norm_num) hsβ_pos)
  refine ⟨v_max, δ₀, hvmax_pos, hδ0_pos, fun x m v hadam hv0 T hvT_lt hT0 hT1 ↦ ?_⟩
  have hadam_step := (lateTrainingPowerLawAdam_def β₁ β₂ k n η x m v).mp hadam
  have hv_pos : ∀ t : ℕ, 0 < v t := by
    intro t
    induction t with
    | zero => exact hv0
    | succ t ih =>
      rw [(hadam_step t).2.1]
      exact add_pos_of_pos_of_nonneg (mul_pos hβ2_0 ih)
        (mul_nonneg (sub_pos.mpr hβ2_1).le (sq_nonneg _))
  let x' : ℕ → ℝ := fun j ↦ x (T + j)
  let m' : ℕ → ℝ := fun j ↦ m (T + j)
  let v' : ℕ → ℝ := fun j ↦ v (T + j)
  have hadam' : LateTrainingPowerLawAdam β₁ β₂ k n η x' m' v' := by
    rw [lateTrainingPowerLawAdam_def]
    intro j
    simpa only [x', m', v', Nat.add_assoc] using hadam_step (T + j)
  have hv'_pos : ∀ j : ℕ, 0 < v' j := fun j ↦ hv_pos (T + j)
  let S' : ℝ := (v' 0) ^ (1 / (2 * (n - 2)))
  have hS'_pos : 0 < S' := Real.rpow_pos_of_pos (hv'_pos 0) _
  have hS'_lt_max : S' < S_max := by
    have h1 : (v' 0) ^ (1 / (2 * (n - 2))) < v_max ^ (1 / (2 * (n - 2))) :=
      Real.rpow_lt_rpow (hv'_pos 0).le (by simpa [v'] using hvT_lt) (by positivity)
    have h2 : v_max ^ (1 / (2 * (n - 2))) = S_max := by
      rw [hvmax_def, ← Real.rpow_mul hSmax_pos.le, mul_one_div_cancel (by positivity),
        Real.rpow_one]
    rwa [h2] at h1
  have hS'2_le : S' ^ 2 ≤ min (η_V / C_0) ((1 - ρ) * r_0 / (2 * L_pert * C_0)) := by
    calc S' ^ 2 ≤ S_max ^ 2 := pow_le_pow_left₀ hS'_pos.le hS'_lt_max.le 2
      _ = min (η_V / C_0) ((1 - ρ) * r_0 / (2 * L_pert * C_0)) := by
          rw [hSmax_def]
          exact Real.sq_sqrt (le_min (div_nonneg hηV_pos.le hC0_pos.le)
            (div_nonneg (mul_nonneg (sub_pos.mpr hρ_lt).le hr0_pos.le)
              (mul_nonneg (mul_nonneg zero_le_two hLpert_pos.le) hC0_pos.le)))
  have hCS'2_le_ηV : C_0 * S' ^ 2 ≤ η_V := by
    calc C_0 * S' ^ 2 ≤ C_0 * (η_V / C_0) :=
          mul_le_mul_of_nonneg_left (hS'2_le.trans (min_le_left _ _)) hC0_pos.le
      _ = η_V := mul_div_cancel₀ _ hC0_pos.ne'
  have hpert_cap' : L_pert * (C_0 * S' ^ 2) ≤ (1 - ρ) * r_0 / 2 := by
    calc L_pert * (C_0 * S' ^ 2)
        = (L_pert * C_0) * S' ^ 2 := by ring
      _ ≤ (L_pert * C_0) * ((1 - ρ) * r_0 / (2 * L_pert * C_0)) :=
          mul_le_mul_of_nonneg_left (hS'2_le.trans (min_le_right _ _)) (by positivity)
      _ = (1 - ρ) * r_0 / 2 := by field_simp [hLpert_pos.ne', hC0_pos.ne']
  let yhat : ℕ → ℝ := fun j ↦ x' j / (S' * (rescaledDecayScale β₂ n) ^ j)
  let Vhat : ℕ → ℝ := fun j ↦ β₂⁻¹ ^ j * v' j / v' 0
  have hinit0' : |yhat 0 - y1| < δ₀ := by simpa [yhat, S', x', v'] using hT0
  have hinit1' : |yhat 1 - y1| < δ₀ := by
    simpa [yhat, S', x', v', mul_comm (rescaledDecayScale β₂ n)] using hT1
  obtain ⟨hVhat_mono, hVhat_ge1, hvhat_step_bound, hind, hy_bdd0⟩ :=
    stage1a_bounded_and_vhat hβ1_half hβ1_1 hβ2_0 hβ2_1 hk hn hη hy1_ne hc1_pow hy1_fp
      hP hα_pos hβ_pos hρ_pos hρ_lt hnorm_equiv hA_contr hKnl1_def hr0_pos hr0_le1 hr0_le2
      hC0_pos hC0_def hLpert_def hδ0_def hadam' hv'_pos rfl hpert_cap' (fun _ ↦ rfl) (fun _ ↦ rfl)
      hinit0' hinit1'
  have hv'_rec : ∀ j : ℕ,
      v' (j + 1) = β₂ * v' j + (1 - β₂) * (powerLawGrad k n (x' (j + 1))) ^ 2 :=
    fun j ↦ ((lateTrainingPowerLawAdam_def β₁ β₂ k n η x' m' v').mp hadam' j).2.1
  rcases second_moment_self_decay β₂ k n (v' 0) (S' * (2 * |y1|)) x' v' hβ2_0 hβ2_1 hn
    (hv'_pos 0) rfl hv'_rec hy_bdd0 with
      ⟨hV'_mono, _, V'_inf, hV'inf_ge, hV'inf_pos, hV'_tend, _, _, _, _, _, _⟩
  have hy'_tend : Tendsto (fun j : ℕ ↦ x' j / (rescaledDecayScale β₂ n) ^ j) atTop
      (𝓝 (rescaledFixedPoint β₁ β₂ k n η V'_inf sgn)) :=
    stage1b_rescale_and_converge hβ1_half hβ1_1 hβ2_0 hβ2_1 hk hn hη hbq_lt rfl hy1_ne hc1_pow
      hy1_fp hP hα_pos hβ_pos hρ_pos hρ_lt hnorm_equiv hA_contr hKnl1_def hr0_pos hr0_le1
      hr0_le2 hC0_pos hLpert_pos hLpert_def hθ_le_half hθ_le2 hηV_le_half hηV_le2 hδ0_def hadam'
      hv'_pos rfl hCS'2_le_ηV hpert_cap' (fun _ ↦ rfl) (fun _ ↦ rfl) hinit0' hinit1' hVhat_mono
      hVhat_ge1 hvhat_step_bound hind hV'_mono hV'inf_ge hV'inf_pos hV'_tend
  have hy_bdd : ∃ M : ℝ, ∀ t : ℕ, |x t / (rescaledDecayScale β₂ n) ^ t| ≤ M := by
    let M' : ℝ := S' * (2 * |y1|)
    let M_pre : ℝ := (Finset.range (T + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ T)⟩
      fun s ↦ |x s / (rescaledDecayScale β₂ n) ^ s|
    refine ⟨max M_pre ((rescaledDecayScale β₂ n)⁻¹ ^ T * |M'|), fun t ↦ ?_⟩
    by_cases ht : t ≤ T
    · exact (Finset.le_sup' (fun s ↦ |x s / (rescaledDecayScale β₂ n) ^ s|)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))).trans (le_max_left _ _)
    · push Not at ht
      have hidx : t = T + (t - T) := by omega
      have hval : |x t / (rescaledDecayScale β₂ n) ^ t| =
          (rescaledDecayScale β₂ n)⁻¹ ^ T *
            |x' (t - T) / (rescaledDecayScale β₂ n) ^ (t - T)| := by
        conv_lhs => rw [hidx, pow_add]
        have hpos_inv : 0 < (rescaledDecayScale β₂ n)⁻¹ ^ T := pow_pos (inv_pos.mpr hq_pos) T
        rw [← abs_of_pos hpos_inv, ← abs_mul]
        congr 1
        dsimp only [x']
        rw [inv_pow]
        field_simp [(pow_pos hq_pos T).ne', (pow_pos hq_pos (t - T)).ne']
      rw [hval]
      exact (mul_le_mul_of_nonneg_left ((hy_bdd0 (t - T)).trans (le_abs_self M'))
        (pow_nonneg (inv_pos.mpr hq_pos).le T)).trans (le_max_right _ _)
  let V_inf : ℝ := β₂⁻¹ ^ T * V'_inf
  have hVinf_pos : 0 < V_inf := mul_pos (pow_pos (inv_pos.mpr hβ2_0) T) hV'inf_pos
  have hV_tend : Tendsto (fun t : ℕ ↦ β₂⁻¹ ^ t * v t) atTop (𝓝 V_inf) := by
    rw [← Filter.tendsto_add_atTop_iff_nat T]
    refine (hV'_tend.const_mul (β₂⁻¹ ^ T)).congr fun j ↦ ?_
    dsimp only [v']
    rw [add_comm j T, pow_add]
    ring
  have hy_tend : Tendsto (fun t : ℕ ↦ x t / (rescaledDecayScale β₂ n) ^ t) atTop
      (𝓝 (rescaledFixedPoint β₁ β₂ k n η V_inf sgn)) := by
    have hq_scale : (β₂⁻¹ ^ T) ^ (1 / (2 * (n - 2))) = (rescaledDecayScale β₂ n)⁻¹ ^ T := by
      rw [← Real.rpow_natCast β₂⁻¹ T, ← Real.rpow_mul (inv_pos.mpr hβ2_0).le,
        mul_comm (T : ℝ), Real.rpow_mul (inv_pos.mpr hβ2_0).le, Real.rpow_natCast,
        Real.inv_rpow hβ2_0.le, ← rescaledDecayScale_def]
    have hfp_shift : rescaledFixedPoint β₁ β₂ k n η V_inf sgn =
        (rescaledDecayScale β₂ n)⁻¹ ^ T * rescaledFixedPoint β₁ β₂ k n η V'_inf sgn := by
      rw [rescaledFixedPoint_scale hβ1_1 hβ2_0 hβ2_1 hk hn hη hVinf_pos hbq_lt sgn,
        rescaledFixedPoint_scale hβ1_1 hβ2_0 hβ2_1 hk hn hη hV'inf_pos hbq_lt sgn]
      dsimp only [V_inf]
      rw [Real.mul_rpow (pow_nonneg (inv_pos.mpr hβ2_0).le T) hV'inf_pos.le, hq_scale, mul_assoc]
    rw [hfp_shift, ← Filter.tendsto_add_atTop_iff_nat T]
    refine (hy'_tend.const_mul ((rescaledDecayScale β₂ n)⁻¹ ^ T)).congr fun j ↦ ?_
    dsimp only [x']
    rw [add_comm j T, pow_add, inv_pow]
    field_simp [(pow_pos hq_pos T).ne', (pow_pos hq_pos j).ne']
  have hx_tend : Tendsto x atTop (𝓝 0) := by
    have hq_tend := tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt
    have hprod := hq_tend.mul hy_tend
    rw [zero_mul] at hprod
    refine hprod.congr fun t ↦ ?_
    field_simp [(pow_pos hq_pos t).ne']
  obtain ⟨hS_tend, T_stop1, hT_stop1⟩ :=
    adam_rightBoundary_spike_cessation_of_tendsto hβ1_half hβ1_1 hβ2_0 hβ2_1 hk hn hη hVinf_pos
      hb_lt hsgn hy_tend hV_tend
  have hyStar_ne : rescaledFixedPoint β₁ β₂ k n η V_inf sgn ≠ 0 :=
    (rescaledFixedPoint_eq hβ1_1 hβ2_0 hβ2_1 hk hn hη hVinf_pos hbq_lt hsgn).1
  have hy_ev_ne : ∀ᶠ t : ℕ in atTop, x t / (rescaledDecayScale β₂ n) ^ t ≠ 0 :=
    hy_tend.eventually_ne hyStar_ne
  rw [Filter.eventually_atTop] at hy_ev_ne
  obtain ⟨T_ne, hT_ne⟩ := hy_ev_ne
  refine ⟨hy_bdd, V_inf, hVinf_pos, hV_tend, hy_tend, hx_tend, hS_tend, max T_stop1 T_ne,
    fun t ht ↦ ?_⟩
  have hxt_ne : x t ≠ 0 := fun h0 ↦
    hT_ne t (le_trans (le_max_right _ _) ht) (by rw [h0, zero_div])
  have hSt_lt : powerLawStabilityRatio β₁ k n η (v t) (x t) < 1 :=
    hT_stop1 t (le_trans (le_max_left _ _) ht)
  exact ⟨hxt_ne, hSt_lt,
    (powerLawStabilityRatio_lt_one_iff (by linarith) hβ1_1 hk hn hxt_ne).mp hSt_lt⟩

/-- **Universal Existence of Nontrivial Convergent Late-Training Power-Law Adam Trajectories**:
For every hyperparameter tuple `(β₁, β₂, k, n, η)` and branch sign `sgn ∈ {1, -1}` satisfying
`1/2 < β₁ < 1`, `0 < β₂ < 1`, `0 < k`, `2 < n`, `0 < η`, and `powerLawRightBoundary β₁ β₂ n < 1`,
there exists an explicit forward-simulated trajectory `(x, m, v)` of `LateTrainingPowerLawAdam`
with `0 < v 0` and `x 0 ≠ 0` whose rescaled iterates are globally bounded, converge to the nonzero
rescaled fixed point `rescaledFixedPoint β₁ β₂ k n η V_inf sgn ≠ 0`, satisfy `x_t → 0`, and
eventually cease Edge-of-Stability threshold crossings (`S_t → S_* < 1` and
`etaEff η (v t) 0 < etaCrit β₁ (iteratedDeriv 2 (powerLawLoss k n) (x t))`). -/
theorem exists_lateTrainingPowerLawAdam_convergent
    {β₁ β₂ k n η sgn : ℝ}
    (hβ1_half : 1 / 2 < β₁) (hβ1_1 : β₁ < 1) (hβ2_0 : 0 < β₂) (hβ2_1 : β₂ < 1)
    (hk : 0 < k) (hn : 2 < n) (hη : 0 < η)
    (hb_lt : powerLawRightBoundary β₁ β₂ n < 1)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    ∃ (x m v : ℕ → ℝ) (V_inf : ℝ),
      LateTrainingPowerLawAdam β₁ β₂ k n η x m v ∧
      0 < v 0 ∧ x 0 ≠ 0 ∧
      (∃ M : ℝ, ∀ t : ℕ, |x t / (rescaledDecayScale β₂ n) ^ t| ≤ M) ∧
      0 < V_inf ∧
      rescaledFixedPoint β₁ β₂ k n η V_inf sgn ≠ 0 ∧
      Tendsto (fun t : ℕ ↦ β₂⁻¹ ^ t * v t) atTop (𝓝 V_inf) ∧
      Tendsto (fun t : ℕ ↦ x t / (rescaledDecayScale β₂ n) ^ t) atTop
        (𝓝 (rescaledFixedPoint β₁ β₂ k n η V_inf sgn)) ∧
      Tendsto x atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ ↦ powerLawStabilityRatio β₁ k n η (v t) (x t)) atTop
        (𝓝 (limitStabilityRatio β₁ β₂ n)) ∧
      ∃ T_stop : ℕ, ∀ t ≥ T_stop,
        x t ≠ 0 ∧
        powerLawStabilityRatio β₁ k n η (v t) (x t) < 1 ∧
        etaEff η (v t) 0 < etaCrit β₁ (iteratedDeriv 2 (powerLawLoss k n) (x t)) := by
  obtain ⟨v_max, δ₀, hvmax_pos, hδ0_pos, hbasin⟩ :=
    adam_rightBoundary_late_basin_attraction hβ1_half hβ1_1 hβ2_0 hβ2_1 hk hn hη hb_lt hsgn
  set q := rescaledDecayScale β₂ n
  set y1 := rescaledFixedPoint β₁ β₂ k n η 1 sgn
  have hq_pos : 0 < q := rescaledDecayScale_pos hβ2_0 n
  have hq_lt : q < 1 := rescaledDecayScale_lt_one hβ2_0 hβ2_1 hn
  have hbq_lt : powerLawRightBoundary β₁ β₂ n * q < 1 := by
    calc powerLawRightBoundary β₁ β₂ n * q < 1 * q := mul_lt_mul_of_pos_right hb_lt hq_pos
      _ = q := one_mul q
      _ < 1 := hq_lt
  have hy1_ne : y1 ≠ 0 :=
    (rescaledFixedPoint_eq hβ1_1 hβ2_0 hβ2_1 hk hn hη zero_lt_one hbq_lt hsgn).1
  let v₀ : ℝ := v_max / 2
  have hv0_pos : 0 < v₀ := half_pos hvmax_pos
  have hv0_lt : v₀ < v_max := half_lt_self hvmax_pos
  let S : ℝ := v₀ ^ (1 / (2 * (n - 2)))
  have hS_pos : 0 < S := Real.rpow_pos_of_pos hv0_pos _
  have hS_sqrt : Real.sqrt v₀ = S ^ (n - 2) := by
    dsimp only [S]
    rw [← Real.rpow_mul hv0_pos.le, Real.sqrt_eq_rpow]
    congr 1
    field_simp [(sub_pos.mpr hn).ne']
  let step : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun ⟨xt, mt, vt⟩ ↦
    let x1 := xt - η * (mt / Real.sqrt vt)
    let g1 := powerLawGrad k n x1
    let m1 := β₁ * mt + (1 - β₁) * g1
    let v1 := β₂ * vt + (1 - β₂) * g1 ^ 2
    (x1, m1, v1)
  let state : ℕ → ℝ × ℝ × ℝ := fun t ↦ step^[t] (S * y1, S ^ (n - 1) * (1 - q) * y1 / η, v₀)
  let x : ℕ → ℝ := fun t ↦ (state t).1
  let m : ℕ → ℝ := fun t ↦ (state t).2.1
  let v : ℕ → ℝ := fun t ↦ (state t).2.2
  have hstate_succ : ∀ t : ℕ, state (t + 1) = step (state t) := fun t ↦
    Function.iterate_succ_apply' step t _
  have hadam : LateTrainingPowerLawAdam β₁ β₂ k n η x m v := by
    rw [lateTrainingPowerLawAdam_def]
    intro t
    have hst : state (t + 1) = step (state t) := hstate_succ t
    change (state (t + 1)).2.1 =
        β₁ * (state t).2.1 + (1 - β₁) * powerLawGrad k n (state (t + 1)).1 ∧
      (state (t + 1)).2.2 =
        β₂ * (state t).2.2 + (1 - β₂) * (powerLawGrad k n (state (t + 1)).1) ^ 2 ∧
      (state (t + 1)).1 = (state t).1 - η * ((state t).2.1 / Real.sqrt (state t).2.2)
    rw [hst]
    rcases state t with ⟨xt, mt, vt⟩
    exact ⟨rfl, rfl, rfl⟩
  have hx0_ne : x 0 ≠ 0 := mul_ne_zero hS_pos.ne' hy1_ne
  have hinit0 : |x 0 / (v 0) ^ (1 / (2 * (n - 2))) - y1| < δ₀ := by
    have h0 : x 0 / (v 0) ^ (1 / (2 * (n - 2))) - y1 = 0 := by
      change (S * y1) / S - y1 = 0
      field_simp [hS_pos.ne']; ring
    rw [h0, abs_zero]
    exact hδ0_pos
  have hinit1 : |x 1 / (q * (v 0) ^ (1 / (2 * (n - 2)))) - y1| < δ₀ := by
    have hx1_eq : x 1 = q * S * y1 := by
      have hx1_raw : x 1 = S * y1 - η * ((S ^ (n - 1) * (1 - q) * y1 / η) / Real.sqrt v₀) := by
        simpa [x, m, v, state] using ((lateTrainingPowerLawAdam_def _ _ _ _ _ x m v).mp hadam 0).2.2
      have hSn1 : S ^ (n - 1) = S ^ (n - 2) * S := by
        rw [show n - 1 = (n - 2) + 1 by ring, Real.rpow_add hS_pos, Real.rpow_one]
      have hSn2_ne : S ^ (n - 2) ≠ 0 := (Real.rpow_pos_of_pos hS_pos _).ne'
      rw [hx1_raw, hS_sqrt, hSn1]
      field_simp [hSn2_ne, hη.ne']
      ring
    have h1 : x 1 / (q * (v 0) ^ (1 / (2 * (n - 2)))) - y1 = 0 := by
      change x 1 / (q * S) - y1 = 0
      rw [hx1_eq]
      field_simp [hq_pos.ne', hS_pos.ne']; ring
    rw [h1, abs_zero]
    exact hδ0_pos
  obtain ⟨hy_bdd, V_inf, hVinf_pos, hV_tend, hy_tend, hx_tend, hS_tend, T_stop, hT_stop⟩ :=
    hbasin x m v hadam hv0_pos 0 hv0_lt hinit0 hinit1
  have hyStar_ne : rescaledFixedPoint β₁ β₂ k n η V_inf sgn ≠ 0 :=
    (rescaledFixedPoint_eq hβ1_1 hβ2_0 hβ2_1 hk hn hη hVinf_pos hbq_lt hsgn).1
  exact ⟨x, m, v, V_inf, hadam, hv0_pos, hx0_ne, hy_bdd, hVinf_pos, hyStar_ne, hV_tend, hy_tend,
    hx_tend, hS_tend, T_stop, hT_stop⟩

/-- **Fractional-Exponent Non-Vacuity Witness (`n = 8 / 3`)**:
At fractional superquadratic exponent `n = 8 / 3 > 2` with `(β₁, β₂, k, η) = (3 / 4, 9 / 10, 1, 1)`,
the right-boundary parameter equals `b = 25 / 27 < 1`, and there exists a nontrivial
forward-simulated late-training Adam trajectory `(x, m, v)` (`x 0 ≠ 0`, `0 < v 0`) converging to
the positive rescaled fixed point with eventual Edge-of-Stability spike cessation
(`etaEff 1 (v t) 0 < etaCrit (3 / 4) (iteratedDeriv 2 (powerLawLoss 1 (8 / 3)) (x t))`). -/
theorem witness_lateTrainingPowerLawAdam_fractional_exponent :
    powerLawRightBoundary (3 / 4) (9 / 10) (8 / 3) = 25 / 27 ∧
    ∃ (x m v : ℕ → ℝ) (V_inf : ℝ),
      LateTrainingPowerLawAdam (3 / 4) (9 / 10) 1 (8 / 3) 1 x m v ∧
      0 < v 0 ∧ x 0 ≠ 0 ∧ 0 < V_inf ∧
      rescaledFixedPoint (3 / 4) (9 / 10) 1 (8 / 3) 1 V_inf 1 ≠ 0 ∧
      Tendsto (fun t : ℕ ↦ (9 / 10 : ℝ)⁻¹ ^ t * v t) atTop (𝓝 V_inf) ∧
      Tendsto (fun t : ℕ ↦ x t / (rescaledDecayScale (9 / 10) (8 / 3)) ^ t) atTop
        (𝓝 (rescaledFixedPoint (3 / 4) (9 / 10) 1 (8 / 3) 1 V_inf 1)) ∧
      Tendsto x atTop (𝓝 0) ∧
      Tendsto (fun t : ℕ ↦ powerLawStabilityRatio (3 / 4) 1 (8 / 3) 1 (v t) (x t)) atTop
        (𝓝 (limitStabilityRatio (3 / 4) (9 / 10) (8 / 3))) ∧
      ∃ T_stop : ℕ, ∀ t ≥ T_stop,
        x t ≠ 0 ∧
        powerLawStabilityRatio (3 / 4) 1 (8 / 3) 1 (v t) (x t) < 1 ∧
        etaEff 1 (v t) 0 < etaCrit (3 / 4) (iteratedDeriv 2 (powerLawLoss 1 (8 / 3)) (x t)) := by
  have hb : powerLawRightBoundary (3 / 4) (9 / 10) (8 / 3) = 25 / 27 := by
    rw [powerLawRightBoundary_def,
      show -((8 / 3 : ℝ) / (2 * ((8 / 3 : ℝ) - 2))) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  obtain ⟨x, m, v, V_inf, hadam, hv0, hx0, _, hVinf, hyStar_ne, hVt, hyt, hxt, hSt, hstop⟩ :=
    exists_lateTrainingPowerLawAdam_convergent
      (β₁ := 3 / 4) (β₂ := 9 / 10) (k := 1) (n := 8 / 3) (η := 1) (sgn := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by rw [hb]; norm_num) (Or.inl rfl)
  exact ⟨hb, x, m, v, V_inf, hadam, hv0, hx0, hVinf, hyStar_ne, hVt, hyt, hxt, hSt, hstop⟩

end Papers.arxiv_2609_18314
