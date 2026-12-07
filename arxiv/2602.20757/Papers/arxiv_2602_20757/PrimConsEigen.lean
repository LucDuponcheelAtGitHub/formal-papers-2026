module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetan Singh, Harish Kumar, Deepak Bhoriya,
   Dinshaw S. Balsara, "Entropy stable numerical schemes for divergence diminishing Chew,
   Goldberger & Low equations for plasma flows", arXiv:2602.20757 (v2),
   https://arxiv.org/abs/2602.20757. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20757.KatoHyperbolicity
public import Papers.arxiv_2602_20757.PrimConsMetric

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primitive and Conservative Right Eigenvectors for the GLM-CGL System

Formalization of the Barth renormalization coefficients (`alphaF`, `alphaS`, `betaPair1`,
`betaPair2`), primitive right eigenvector matrices (`primRightEigX`, `primRightEigY`), exact
directional eigenvector equations (`primRightEigX_col_eig`, `primRightEigY_col_eig`), linear
independence / invertibility (`isUnit_primRightEigX`, `isUnit_primRightEigY`), and conservative
right eigenvector matrices (`consRightEigX`, `consRightEigY`) for the GLM-CGL equations of
Singh, Kumar, Bhoriya, and Balsara (`arXiv:2602.20757v2`), under standard Lean axioms.

## Main declarations

* Sign and Barth renormalization factors (`sgnNonneg`, `alphaF`, `alphaS`, `alphaFX`, `alphaSX`,
  `alphaFY`, `alphaSY`, `betaPair1`, `betaPair2`, `betaTransYX`, `betaTransZX`, `betaTransXY`,
  `betaTransZY`) and their quadratic normalization and magnetosonic identities.
* Primitive right eigenvector matrices (`primRightEigX`, `primRightEigY`), directional
  eigenvector theorems (`primRightEigX_col_eig`, `primRightEigY_col_eig`), and invertibility
  (`isUnit_primRightEigX`, `isUnit_primRightEigY`).
* Conservative right eigenvector matrices (`consRightEigX`, `consRightEigY`) and invertibility
  (`isUnit_consRightEigX`, `isUnit_consRightEigY`).

## Source correspondence

* `cas-sc-main.tex` (`arXiv:2602.20757v2`):
  Section 3.3 (`\eqref{eq:eigenval_x}`, `\eqref{eq:eigenval_y}`) and
  Appendix C.1 (`\label{App:RE}`, `cas-sc-main.tex:1402-1580`).
-/

public section

namespace Papers.arxiv_2602_20757

open scoped Matrix

private lemma fin10_val_3 : ((3 : Fin 10) : ℕ) = 3 := rfl
private lemma fin10_val_4 : ((4 : Fin 10) : ℕ) = 4 := rfl
private lemma fin10_val_5 : ((5 : Fin 10) : ℕ) = 5 := rfl
private lemma fin10_val_6 : ((6 : Fin 10) : ℕ) = 6 := rfl
private lemma fin10_val_7 : ((7 : Fin 10) : ℕ) = 7 := rfl
private lemma fin10_val_8 : ((8 : Fin 10) : ℕ) = 8 := rfl
private lemma fin10_val_9 : ((9 : Fin 10) : ℕ) = 9 := rfl

private lemma forall_fin10 {P : Fin 10 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) :
    ∀ i : Fin 10, P i := by
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9

section RenormalizationCoefficients

/-- Nonnegative sign function $\mathrm{sgn}(x) \in \{1, -1\}$ (`1` at `0`). -/
noncomputable def sgnNonneg (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem sgnNonneg_def (x : ℝ) : sgnNonneg x = if 0 ≤ x then 1 else -1 := by rfl

@[simp] theorem sgnNonneg_apply (x : ℝ) : sgnNonneg x = if 0 ≤ x then 1 else -1 := by rfl

theorem sgnNonneg_sq (x : ℝ) : sgnNonneg x ^ 2 = 1 := by
  rw [sgnNonneg_def]
  split_ifs <;> norm_num

theorem sgnNonneg_mul_abs (x : ℝ) : sgnNonneg x * |x| = x := by
  rw [sgnNonneg_def]
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [not_le] at h
    rw [abs_of_neg h]
    ring

theorem mul_sgnNonneg (x : ℝ) : x * sgnNonneg x = |x| := by
  calc
    x * sgnNonneg x = (sgnNonneg x * |x|) * sgnNonneg x := by rw [sgnNonneg_mul_abs]
    _ = sgnNonneg x ^ 2 * |x| := by ring
    _ = |x| := by rw [sgnNonneg_sq, one_mul]

/-- Fast magnetosonic renormalization parameter $\alpha_f$ with fallback $1/\sqrt{2}$ when
$c_f^2 = c_s^2$. -/
noncomputable def alphaF (U : Fin 10 → ℝ) (Bd : ℝ) : ℝ :=
  if symFastSq U Bd = symSlowSq U Bd then 1 / Real.sqrt 2
  else Real.sqrt ((perpSoundSq U - symSlowSq U Bd) / (symFastSq U Bd - symSlowSq U Bd))

theorem alphaF_def (U : Fin 10 → ℝ) (Bd : ℝ) :
    alphaF U Bd =
      if symFastSq U Bd = symSlowSq U Bd then 1 / Real.sqrt 2
      else Real.sqrt ((perpSoundSq U - symSlowSq U Bd) / (symFastSq U Bd - symSlowSq U Bd)) :=
  by rfl

@[simp] theorem alphaF_apply (U : Fin 10 → ℝ) (Bd : ℝ) :
    alphaF U Bd =
      if symFastSq U Bd = symSlowSq U Bd then 1 / Real.sqrt 2
      else Real.sqrt ((perpSoundSq U - symSlowSq U Bd) / (symFastSq U Bd - symSlowSq U Bd)) :=
  by rfl

/-- Slow magnetosonic renormalization parameter $\alpha_s$ with fallback $1/\sqrt{2}$ when
$c_f^2 = c_s^2$. -/
noncomputable def alphaS (U : Fin 10 → ℝ) (Bd : ℝ) : ℝ :=
  if symFastSq U Bd = symSlowSq U Bd then 1 / Real.sqrt 2
  else Real.sqrt ((symFastSq U Bd - perpSoundSq U) / (symFastSq U Bd - symSlowSq U Bd))

theorem alphaS_def (U : Fin 10 → ℝ) (Bd : ℝ) :
    alphaS U Bd =
      if symFastSq U Bd = symSlowSq U Bd then 1 / Real.sqrt 2
      else Real.sqrt ((symFastSq U Bd - perpSoundSq U) / (symFastSq U Bd - symSlowSq U Bd)) :=
  by rfl

@[simp] theorem alphaS_apply (U : Fin 10 → ℝ) (Bd : ℝ) :
    alphaS U Bd =
      if symFastSq U Bd = symSlowSq U Bd then 1 / Real.sqrt 2
      else Real.sqrt ((symFastSq U Bd - perpSoundSq U) / (symFastSq U Bd - symSlowSq U Bd)) :=
  by rfl

/-- Fast renormalization parameter $\alpha_{f,x}$ in the $x$-direction. -/
noncomputable def alphaFX (U : Fin 10 → ℝ) : ℝ := alphaF U (U 6)

theorem alphaFX_def (U : Fin 10 → ℝ) : alphaFX U = alphaF U (U 6) := by rfl

@[simp] theorem alphaFX_apply (U : Fin 10 → ℝ) : alphaFX U = alphaF U (U 6) := by rfl

/-- Slow renormalization parameter $\alpha_{s,x}$ in the $x$-direction. -/
noncomputable def alphaSX (U : Fin 10 → ℝ) : ℝ := alphaS U (U 6)

theorem alphaSX_def (U : Fin 10 → ℝ) : alphaSX U = alphaS U (U 6) := by rfl

@[simp] theorem alphaSX_apply (U : Fin 10 → ℝ) : alphaSX U = alphaS U (U 6) := by rfl

/-- Fast renormalization parameter $\alpha_{f,y}$ in the $y$-direction. -/
noncomputable def alphaFY (U : Fin 10 → ℝ) : ℝ := alphaF U (U 7)

theorem alphaFY_def (U : Fin 10 → ℝ) : alphaFY U = alphaF U (U 7) := by rfl

@[simp] theorem alphaFY_apply (U : Fin 10 → ℝ) : alphaFY U = alphaF U (U 7) := by rfl

/-- Slow renormalization parameter $\alpha_{s,y}$ in the $y$-direction. -/
noncomputable def alphaSY (U : Fin 10 → ℝ) : ℝ := alphaS U (U 7)

theorem alphaSY_def (U : Fin 10 → ℝ) : alphaSY U = alphaS U (U 7) := by rfl

@[simp] theorem alphaSY_apply (U : Fin 10 → ℝ) : alphaSY U = alphaS U (U 7) := by rfl

theorem alphaF_nonneg (U : Fin 10 → ℝ) (Bd : ℝ) : 0 ≤ alphaF U Bd := by
  rw [alphaF_def]
  split_ifs <;> positivity

theorem alphaS_nonneg (U : Fin 10 → ℝ) (Bd : ℝ) : 0 ≤ alphaS U Bd := by
  rw [alphaS_def]
  split_ifs <;> positivity

theorem alphaF_sq_eq {U : Fin 10 → ℝ} {Bd : ℝ}
    (hρ : 0 < U 0) (hp : 0 ≤ pPerp U) (hBd : Bd ^ 2 ≤ magSq U)
    (hne : symFastSq U Bd ≠ symSlowSq U Bd) :
    alphaF U Bd ^ 2 = (perpSoundSq U - symSlowSq U Bd) / (symFastSq U Bd - symSlowSq U Bd) := by
  have hord := symSlowSq_le_perpSoundSq_le_symFastSq hρ hp hBd
  have hden : 0 < symFastSq U Bd - symSlowSq U Bd :=
    sub_pos.mpr (lt_of_le_of_ne (symSlowSq_le_symFastSq U Bd) hne.symm)
  rw [alphaF_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hord.1) hden.le)]

theorem alphaS_sq_eq {U : Fin 10 → ℝ} {Bd : ℝ}
    (hρ : 0 < U 0) (hp : 0 ≤ pPerp U) (hBd : Bd ^ 2 ≤ magSq U)
    (hne : symFastSq U Bd ≠ symSlowSq U Bd) :
    alphaS U Bd ^ 2 = (symFastSq U Bd - perpSoundSq U) / (symFastSq U Bd - symSlowSq U Bd) := by
  have hord := symSlowSq_le_perpSoundSq_le_symFastSq hρ hp hBd
  have hden : 0 < symFastSq U Bd - symSlowSq U Bd :=
    sub_pos.mpr (lt_of_le_of_ne (symSlowSq_le_symFastSq U Bd) hne.symm)
  rw [alphaS_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hord.2) hden.le)]

theorem alphaF_sq_add_alphaS_sq {U : Fin 10 → ℝ} {Bd : ℝ}
    (hρ : 0 < U 0) (hp : 0 ≤ pPerp U) (hBd : Bd ^ 2 ≤ magSq U) :
    alphaF U Bd ^ 2 + alphaS U Bd ^ 2 = 1 := by
  by_cases hne : symFastSq U Bd = symSlowSq U Bd
  · rw [alphaF_def, alphaS_def, ite_eq_left_iff.mpr fun h ↦ absurd hne h,
      ite_eq_left_iff.mpr fun h ↦ absurd hne h]
    norm_num [div_pow]
  · rw [alphaF_sq_eq hρ hp hBd hne, alphaS_sq_eq hρ hp hBd hne]
    have hden : symFastSq U Bd - symSlowSq U Bd ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hden]
    ring

theorem alphaFX_sq_add_alphaSX_sq {U : Fin 10 → ℝ} (hρ : 0 < U 0) (hp : 0 ≤ pPerp U) :
    alphaFX U ^ 2 + alphaSX U ^ 2 = 1 := by
  rw [alphaFX_def, alphaSX_def]
  refine alphaF_sq_add_alphaS_sq hρ hp ?_
  rw [magSq_apply]
  linarith [sq_nonneg (U 7), sq_nonneg (U 8)]

theorem alphaFY_sq_add_alphaSY_sq {U : Fin 10 → ℝ} (hρ : 0 < U 0) (hp : 0 ≤ pPerp U) :
    alphaFY U ^ 2 + alphaSY U ^ 2 = 1 := by
  rw [alphaFY_def, alphaSY_def]
  refine alphaF_sq_add_alphaS_sq hρ hp ?_
  rw [magSq_apply]
  linarith [sq_nonneg (U 6), sq_nonneg (U 8)]

private lemma alphaF_sq_mul_diff {U : Fin 10 → ℝ} {Bd : ℝ}
    (hρ : 0 < U 0) (hp : 0 ≤ pPerp U) (hBd : Bd ^ 2 ≤ magSq U) :
    alphaF U Bd ^ 2 * (symFastSq U Bd - symSlowSq U Bd) = perpSoundSq U - symSlowSq U Bd := by
  have hord := symSlowSq_le_perpSoundSq_le_symFastSq hρ hp hBd
  by_cases heq : symFastSq U Bd = symSlowSq U Bd
  · have ha : perpSoundSq U = symSlowSq U Bd := le_antisymm (heq ▸ hord.2) hord.1
    rw [heq, ha, sub_self, mul_zero]
  · rw [alphaF_sq_eq hρ hp hBd heq]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr heq)

private lemma alphaS_sq_mul_diff {U : Fin 10 → ℝ} {Bd : ℝ}
    (hρ : 0 < U 0) (hp : 0 ≤ pPerp U) (hBd : Bd ^ 2 ≤ magSq U) :
    alphaS U Bd ^ 2 * (symFastSq U Bd - symSlowSq U Bd) = symFastSq U Bd - perpSoundSq U := by
  have hord := symSlowSq_le_perpSoundSq_le_symFastSq hρ hp hBd
  by_cases heq : symFastSq U Bd = symSlowSq U Bd
  · have ha : perpSoundSq U = symSlowSq U Bd := le_antisymm (heq ▸ hord.2) hord.1
    rw [heq, ha, sub_self, mul_zero]
  · rw [alphaS_sq_eq hρ hp hBd heq]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr heq)

/-- Convex-combination identity $\alpha_f^2 c_f^2 + \alpha_s^2 c_s^2 = a^2$. -/
theorem alphaF_sq_cf_add_alphaS_sq_cs {U : Fin 10 → ℝ} {Bd : ℝ}
    (hρ : 0 < U 0) (hp : 0 ≤ pPerp U) (hBd : Bd ^ 2 ≤ magSq U) :
    alphaF U Bd ^ 2 * symFastSq U Bd + alphaS U Bd ^ 2 * symSlowSq U Bd = perpSoundSq U := by
  by_cases heq : symFastSq U Bd = symSlowSq U Bd
  · have hord := symSlowSq_le_perpSoundSq_le_symFastSq hρ hp hBd
    have ha : perpSoundSq U = symSlowSq U Bd := le_antisymm (heq ▸ hord.2) hord.1
    have hsum := alphaF_sq_add_alphaS_sq hρ hp hBd
    calc
      alphaF U Bd ^ 2 * symFastSq U Bd + alphaS U Bd ^ 2 * symSlowSq U Bd
          = (alphaF U Bd ^ 2 + alphaS U Bd ^ 2) * symSlowSq U Bd := by rw [heq]; ring
      _ = perpSoundSq U := by rw [hsum, one_mul, ha]
  · rw [alphaF_sq_eq hρ hp hBd heq, alphaS_sq_eq hρ hp hBd heq]
    have hden : symFastSq U Bd - symSlowSq U Bd ≠ 0 := sub_ne_zero.mpr heq
    field_simp [hden]
    ring

/-- Complementary convex-combination identity $\alpha_s^2 c_f^2 + \alpha_f^2 c_s^2 = v_a^2$. -/
theorem alphaS_sq_cf_add_alphaF_sq_cs {U : Fin 10 → ℝ} {Bd : ℝ}
    (hρ : 0 < U 0) (hp : 0 ≤ pPerp U) (hBd : Bd ^ 2 ≤ magSq U) :
    alphaS U Bd ^ 2 * symFastSq U Bd + alphaF U Bd ^ 2 * symSlowSq U Bd =
      totalAlfvenSq U := by
  have h1 := alphaF_sq_cf_add_alphaS_sq_cs hρ hp hBd
  have hsum := alphaF_sq_add_alphaS_sq hρ hp hBd
  have hfs := symFastSq_add_symSlowSq U Bd
  linear_combination (symFastSq U Bd + symSlowSq U Bd) * hsum - h1 + hfs

/-- Fundamental bilinear identities coupling $\alpha_f$ and $\alpha_s$ with the transverse
magnetic speed $v_t = \sqrt{|\mathbf{B}|^2 - B_d^2}/\sqrt{\rho}$. -/
theorem alphaF_mul_alphaS_identities {U : Fin 10 → ℝ} {Bd : ℝ}
    (hρ : 0 < U 0) (hp : 0 ≤ pPerp U) (hBd : Bd ^ 2 ≤ magSq U) :
    let a := Real.sqrt (perpSoundSq U)
    let vt := Real.sqrt (magSq U - Bd ^ 2) / Real.sqrt (U 0)
    alphaF U Bd * (symFastSq U Bd - perpSoundSq U) = alphaS U Bd * a * vt ∧
      alphaS U Bd * (perpSoundSq U - symSlowSq U Bd) = alphaF U Bd * a * vt := by
  intro a vt
  have ha2 : 0 ≤ perpSoundSq U := by rw [perpSoundSq_apply]; positivity
  have hbt2 : 0 ≤ magSq U - Bd ^ 2 := sub_nonneg.mpr hBd
  have hvsq : vt ^ 2 = totalAlfvenSq U - dirAlfvenSq U Bd := by
    dsimp [vt]
    rw [div_pow, Real.sq_sqrt hbt2, Real.sq_sqrt hρ.le, totalAlfvenSq_apply,
      dirAlfvenSq_apply, sub_div]
  have hord := symSlowSq_le_perpSoundSq_le_symFastSq hρ hp hBd
  have hfs_sum := symFastSq_add_symSlowSq U Bd
  have hfs_mul := symFastSq_mul_symSlowSq hρ hp hBd
  have hprod_sq :
      (perpSoundSq U - symSlowSq U Bd) * (symFastSq U Bd - perpSoundSq U) =
        perpSoundSq U * (totalAlfvenSq U - dirAlfvenSq U Bd) := by
    nlinarith [hfs_sum, hfs_mul]
  have hmul_eq : alphaF U Bd * alphaS U Bd * (symFastSq U Bd - symSlowSq U Bd) = a * vt := by
    by_cases heq : symFastSq U Bd = symSlowSq U Bd
    · have ha_eq : perpSoundSq U = symSlowSq U Bd := le_antisymm (heq ▸ hord.2) hord.1
      have hprod0 : perpSoundSq U * (totalAlfvenSq U - dirAlfvenSq U Bd) = 0 := by
        rw [← hprod_sq, heq, ha_eq]; ring
      have ha_vt0 : (a * vt) ^ 2 = 0 := by
        dsimp [a]
        rw [mul_pow, Real.sq_sqrt ha2, hvsq, hprod0]
      have havt : a * vt = 0 := sq_eq_zero_iff.mp ha_vt0
      rw [heq, sub_self, mul_zero, havt]
    · have hden : 0 < symFastSq U Bd - symSlowSq U Bd :=
        sub_pos.mpr (lt_of_le_of_ne (symSlowSq_le_symFastSq U Bd) (Ne.symm heq))
      have hsq_eq :
          (alphaF U Bd * alphaS U Bd * (symFastSq U Bd - symSlowSq U Bd)) ^ 2 = (a * vt) ^ 2 := by
        have haf := alphaF_sq_mul_diff hρ hp hBd
        have has_ := alphaS_sq_mul_diff hρ hp hBd
        calc
          (alphaF U Bd * alphaS U Bd * (symFastSq U Bd - symSlowSq U Bd)) ^ 2
              = (alphaF U Bd ^ 2 * (symFastSq U Bd - symSlowSq U Bd)) *
                  (alphaS U Bd ^ 2 * (symFastSq U Bd - symSlowSq U Bd)) := by ring
          _ = (perpSoundSq U - symSlowSq U Bd) * (symFastSq U Bd - perpSoundSq U) := by
              rw [haf, has_]
          _ = perpSoundSq U * (totalAlfvenSq U - dirAlfvenSq U Bd) := hprod_sq
          _ = (a * vt) ^ 2 := by dsimp [a]; rw [mul_pow, Real.sq_sqrt ha2, hvsq]
      have hlhs_nn : 0 ≤ alphaF U Bd * alphaS U Bd * (symFastSq U Bd - symSlowSq U Bd) :=
        mul_nonneg (mul_nonneg (alphaF_nonneg U Bd) (alphaS_nonneg U Bd)) hden.le
      have hrhs_nn : 0 ≤ a * vt := by dsimp [a, vt]; positivity
      nlinarith [hsq_eq, hlhs_nn, hrhs_nn]
  by_cases heq : symFastSq U Bd = symSlowSq U Bd
  · have ha_eq : perpSoundSq U = symSlowSq U Bd := le_antisymm (heq ▸ hord.2) hord.1
    have havt : a * vt = 0 := by
      rw [heq, sub_self, mul_zero] at hmul_eq
      exact hmul_eq.symm
    have h1 : symFastSq U Bd - perpSoundSq U = 0 := by linarith
    have h2 : perpSoundSq U - symSlowSq U Bd = 0 := by linarith
    rw [h1, h2, mul_zero, mul_zero, mul_assoc, havt, mul_zero, mul_assoc, havt, mul_zero]
    exact ⟨rfl, rfl⟩
  · have hden : symFastSq U Bd - symSlowSq U Bd ≠ 0 := sub_ne_zero.mpr heq
    have haf := alphaF_sq_mul_diff hρ hp hBd
    have has_ := alphaS_sq_mul_diff hρ hp hBd
    constructor
    · apply mul_left_cancel₀ hden
      calc
        (symFastSq U Bd - symSlowSq U Bd) * (alphaF U Bd * (symFastSq U Bd - perpSoundSq U))
            = alphaF U Bd * (alphaS U Bd ^ 2 * (symFastSq U Bd - symSlowSq U Bd)) *
                (symFastSq U Bd - symSlowSq U Bd) := by rw [has_]; ring
        _ = (symFastSq U Bd - symSlowSq U Bd) *
              (alphaS U Bd * (alphaF U Bd * alphaS U Bd *
                (symFastSq U Bd - symSlowSq U Bd))) := by
            ring
        _ = (symFastSq U Bd - symSlowSq U Bd) * (alphaS U Bd * a * vt) := by
            rw [hmul_eq]; ring
    · apply mul_left_cancel₀ hden
      calc
        (symFastSq U Bd - symSlowSq U Bd) * (alphaS U Bd * (perpSoundSq U - symSlowSq U Bd))
            = alphaS U Bd * (alphaF U Bd ^ 2 * (symFastSq U Bd - symSlowSq U Bd)) *
                (symFastSq U Bd - symSlowSq U Bd) := by rw [haf]; ring
        _ = (symFastSq U Bd - symSlowSq U Bd) *
              (alphaF U Bd * (alphaF U Bd * alphaS U Bd *
                (symFastSq U Bd - symSlowSq U Bd))) := by
            ring
        _ = (symFastSq U Bd - symSlowSq U Bd) * (alphaF U Bd * a * vt) := by
            rw [hmul_eq]; ring

/-- Normalized transverse magnetic component $a / \sqrt{a^2 + b^2}$ with fallback
$1/\sqrt{2}$ when $a = b = 0$. -/
noncomputable def betaPair1 (a b : ℝ) : ℝ :=
  if a ^ 2 + b ^ 2 = 0 then 1 / Real.sqrt 2 else a / Real.sqrt (a ^ 2 + b ^ 2)

theorem betaPair1_def (a b : ℝ) :
    betaPair1 a b =
      if a ^ 2 + b ^ 2 = 0 then 1 / Real.sqrt 2 else a / Real.sqrt (a ^ 2 + b ^ 2) := by rfl

@[simp] theorem betaPair1_apply (a b : ℝ) :
    betaPair1 a b =
      if a ^ 2 + b ^ 2 = 0 then 1 / Real.sqrt 2 else a / Real.sqrt (a ^ 2 + b ^ 2) := by rfl

/-- Normalized second transverse magnetic component $b / \sqrt{a^2 + b^2}$ with fallback
$1/\sqrt{2}$ when $a = b = 0$. -/
noncomputable def betaPair2 (a b : ℝ) : ℝ :=
  if a ^ 2 + b ^ 2 = 0 then 1 / Real.sqrt 2 else b / Real.sqrt (a ^ 2 + b ^ 2)

theorem betaPair2_def (a b : ℝ) :
    betaPair2 a b =
      if a ^ 2 + b ^ 2 = 0 then 1 / Real.sqrt 2 else b / Real.sqrt (a ^ 2 + b ^ 2) := by rfl

@[simp] theorem betaPair2_apply (a b : ℝ) :
    betaPair2 a b =
      if a ^ 2 + b ^ 2 = 0 then 1 / Real.sqrt 2 else b / Real.sqrt (a ^ 2 + b ^ 2) := by rfl

/-- Transverse magnetic unit component $\beta_y = B_y / \sqrt{B_y^2 + B_z^2}$ in $x$-direction. -/
noncomputable def betaTransYX (U : Fin 10 → ℝ) : ℝ := betaPair1 (U 7) (U 8)

theorem betaTransYX_def (U : Fin 10 → ℝ) : betaTransYX U = betaPair1 (U 7) (U 8) := by rfl

@[simp] theorem betaTransYX_apply (U : Fin 10 → ℝ) :
    betaTransYX U = betaPair1 (U 7) (U 8) := by rfl

/-- Transverse magnetic unit component $\beta_z = B_z / \sqrt{B_y^2 + B_z^2}$ in $x$-direction. -/
noncomputable def betaTransZX (U : Fin 10 → ℝ) : ℝ := betaPair2 (U 7) (U 8)

theorem betaTransZX_def (U : Fin 10 → ℝ) : betaTransZX U = betaPair2 (U 7) (U 8) := by rfl

@[simp] theorem betaTransZX_apply (U : Fin 10 → ℝ) :
    betaTransZX U = betaPair2 (U 7) (U 8) := by rfl

/-- Transverse magnetic unit component $\beta_x = B_x / \sqrt{B_x^2 + B_z^2}$ in $y$-direction. -/
noncomputable def betaTransXY (U : Fin 10 → ℝ) : ℝ := betaPair1 (U 6) (U 8)

theorem betaTransXY_def (U : Fin 10 → ℝ) : betaTransXY U = betaPair1 (U 6) (U 8) := by rfl

@[simp] theorem betaTransXY_apply (U : Fin 10 → ℝ) :
    betaTransXY U = betaPair1 (U 6) (U 8) := by rfl

/-- Transverse magnetic unit component $\beta_z = B_z / \sqrt{B_x^2 + B_z^2}$ in $y$-direction. -/
noncomputable def betaTransZY (U : Fin 10 → ℝ) : ℝ := betaPair2 (U 6) (U 8)

theorem betaTransZY_def (U : Fin 10 → ℝ) : betaTransZY U = betaPair2 (U 6) (U 8) := by rfl

@[simp] theorem betaTransZY_apply (U : Fin 10 → ℝ) :
    betaTransZY U = betaPair2 (U 6) (U 8) := by rfl

theorem betaPair_sq_add (a b : ℝ) : betaPair1 a b ^ 2 + betaPair2 a b ^ 2 = 1 := by
  rw [betaPair1_def, betaPair2_def]
  by_cases h0 : a ^ 2 + b ^ 2 = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    norm_num [div_pow]
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, ite_eq_right_iff.mpr fun h ↦ absurd h h0,
      div_pow, div_pow, Real.sq_sqrt hpos.le]
    field_simp [h0]

theorem betaPair1_mul_norm (a b : ℝ) : betaPair1 a b * Real.sqrt (a ^ 2 + b ^ 2) = a := by
  rw [betaPair1_def]
  by_cases h0 : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, h0, Real.sqrt_zero, mul_zero, ha]
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hpos)

theorem betaPair2_mul_norm (a b : ℝ) : betaPair2 a b * Real.sqrt (a ^ 2 + b ^ 2) = b := by
  rw [betaPair2_def]
  by_cases h0 : a ^ 2 + b ^ 2 = 0
  · have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, h0, Real.sqrt_zero, mul_zero, hb]
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hpos)

theorem betaTransYX_sq_add_betaTransZX_sq (U : Fin 10 → ℝ) :
    betaTransYX U ^ 2 + betaTransZX U ^ 2 = 1 := betaPair_sq_add _ _

theorem betaTransXY_sq_add_betaTransZY_sq (U : Fin 10 → ℝ) :
    betaTransXY U ^ 2 + betaTransZY U ^ 2 = 1 := betaPair_sq_add _ _

theorem betaTransYX_eq_of_ne_zero {U : Fin 10 → ℝ} (h : U 7 ^ 2 + U 8 ^ 2 ≠ 0) :
    betaTransYX U = U 7 / Real.sqrt (U 7 ^ 2 + U 8 ^ 2) := by
  rw [betaTransYX_def, betaPair1_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

theorem betaTransZX_eq_of_ne_zero {U : Fin 10 → ℝ} (h : U 7 ^ 2 + U 8 ^ 2 ≠ 0) :
    betaTransZX U = U 8 / Real.sqrt (U 7 ^ 2 + U 8 ^ 2) := by
  rw [betaTransZX_def, betaPair2_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

theorem betaTransXY_eq_of_ne_zero {U : Fin 10 → ℝ} (h : U 6 ^ 2 + U 8 ^ 2 ≠ 0) :
    betaTransXY U = U 6 / Real.sqrt (U 6 ^ 2 + U 8 ^ 2) := by
  rw [betaTransXY_def, betaPair1_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

theorem betaTransZY_eq_of_ne_zero {U : Fin 10 → ℝ} (h : U 6 ^ 2 + U 8 ^ 2 ≠ 0) :
    betaTransZY U = U 8 / Real.sqrt (U 6 ^ 2 + U 8 ^ 2) := by
  rw [betaTransZY_def, betaPair2_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

end RenormalizationCoefficients

section PrimitiveEigenvectors

/-- Primitive right eigenvector matrix $R_{\mathbf{w}}^x$ in the $x$-direction
(`cas-sc-main.tex:1405-1480,1598-1603`). -/
noncomputable def primRightEigX (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦
    let af := alphaFX U; let as_ := alphaSX U
    let by_ := betaTransYX U; let bz_ := betaTransZX U
    let sgn := sgnNonneg (U 6); let sr := Real.sqrt (U 0)
    let a2 := perpSoundSq U; let a := Real.sqrt a2
    let cf := Real.sqrt (symFastSq U (U 6)); let cs := Real.sqrt (symSlowSq U (U 6))
    match j.1, i.1 with
    | 0, 0 => af * U 0 | 0, 1 => -(af * cf)
    | 0, 2 => as_ * cs * by_ * sgn | 0, 3 => as_ * cs * bz_ * sgn
    | 0, 4 => af * U 4 | 0, 5 => af * U 0 * a2
    | 0, 7 => as_ * a * by_ * sr | 0, 8 => as_ * a * bz_ * sr
    | 1, 0 => as_ * U 0 | 1, 1 => -(as_ * cs)
    | 1, 2 => -(af * cf * by_ * sgn) | 1, 3 => -(af * cf * bz_ * sgn)
    | 1, 4 => as_ * U 4 | 1, 5 => as_ * U 0 * a2
    | 1, 7 => -(af * a * by_ * sr) | 1, 8 => -(af * a * bz_ * sr)
    | 2, 6 => -1 | 2, 9 => 1
    | 3, 2 => -bz_ | 3, 3 => by_ | 3, 7 => -(bz_ * sgn * sr) | 3, 8 => by_ * sgn * sr
    | 4, 0 => 1
    | 5, 4 => 1
    | 6, 2 => bz_ | 6, 3 => -by_ | 6, 7 => -(bz_ * sgn * sr) | 6, 8 => by_ * sgn * sr
    | 7, 6 => 1 | 7, 9 => 1
    | 8, 0 => as_ * U 0 | 8, 1 => as_ * cs
    | 8, 2 => af * cf * by_ * sgn | 8, 3 => af * cf * bz_ * sgn
    | 8, 4 => as_ * U 4 | 8, 5 => as_ * U 0 * a2
    | 8, 7 => -(af * a * by_ * sr) | 8, 8 => -(af * a * bz_ * sr)
    | 9, 0 => af * U 0 | 9, 1 => af * cf
    | 9, 2 => -(as_ * cs * by_ * sgn) | 9, 3 => -(as_ * cs * bz_ * sgn)
    | 9, 4 => af * U 4 | 9, 5 => af * U 0 * a2
    | 9, 7 => as_ * a * by_ * sr | 9, 8 => as_ * a * bz_ * sr
    | _, _ => 0

theorem primRightEigX_def (U : Fin 10 → ℝ) :
    primRightEigX U = Matrix.of fun i j ↦
      let af := alphaFX U; let as_ := alphaSX U
      let by_ := betaTransYX U; let bz_ := betaTransZX U
      let sgn := sgnNonneg (U 6); let sr := Real.sqrt (U 0)
      let a2 := perpSoundSq U; let a := Real.sqrt a2
      let cf := Real.sqrt (symFastSq U (U 6)); let cs := Real.sqrt (symSlowSq U (U 6))
      match j.1, i.1 with
      | 0, 0 => af * U 0 | 0, 1 => -(af * cf)
      | 0, 2 => as_ * cs * by_ * sgn | 0, 3 => as_ * cs * bz_ * sgn
      | 0, 4 => af * U 4 | 0, 5 => af * U 0 * a2
      | 0, 7 => as_ * a * by_ * sr | 0, 8 => as_ * a * bz_ * sr
      | 1, 0 => as_ * U 0 | 1, 1 => -(as_ * cs)
      | 1, 2 => -(af * cf * by_ * sgn) | 1, 3 => -(af * cf * bz_ * sgn)
      | 1, 4 => as_ * U 4 | 1, 5 => as_ * U 0 * a2
      | 1, 7 => -(af * a * by_ * sr) | 1, 8 => -(af * a * bz_ * sr)
      | 2, 6 => -1 | 2, 9 => 1
      | 3, 2 => -bz_ | 3, 3 => by_ | 3, 7 => -(bz_ * sgn * sr) | 3, 8 => by_ * sgn * sr
      | 4, 0 => 1
      | 5, 4 => 1
      | 6, 2 => bz_ | 6, 3 => -by_ | 6, 7 => -(bz_ * sgn * sr) | 6, 8 => by_ * sgn * sr
      | 7, 6 => 1 | 7, 9 => 1
      | 8, 0 => as_ * U 0 | 8, 1 => as_ * cs
      | 8, 2 => af * cf * by_ * sgn | 8, 3 => af * cf * bz_ * sgn
      | 8, 4 => as_ * U 4 | 8, 5 => as_ * U 0 * a2
      | 8, 7 => -(af * a * by_ * sr) | 8, 8 => -(af * a * bz_ * sr)
      | 9, 0 => af * U 0 | 9, 1 => af * cf
      | 9, 2 => -(as_ * cs * by_ * sgn) | 9, 3 => -(as_ * cs * bz_ * sgn)
      | 9, 4 => af * U 4 | 9, 5 => af * U 0 * a2
      | 9, 7 => as_ * a * by_ * sr | 9, 8 => as_ * a * bz_ * sr
      | _, _ => 0 := by rfl

@[simp] theorem primRightEigX_apply (U : Fin 10 → ℝ) (i j : Fin 10) :
    primRightEigX U i j =
      let af := alphaFX U; let as_ := alphaSX U
      let by_ := betaTransYX U; let bz_ := betaTransZX U
      let sgn := sgnNonneg (U 6); let sr := Real.sqrt (U 0)
      let a2 := perpSoundSq U; let a := Real.sqrt a2
      let cf := Real.sqrt (symFastSq U (U 6)); let cs := Real.sqrt (symSlowSq U (U 6))
      match j.1, i.1 with
      | 0, 0 => af * U 0 | 0, 1 => -(af * cf)
      | 0, 2 => as_ * cs * by_ * sgn | 0, 3 => as_ * cs * bz_ * sgn
      | 0, 4 => af * U 4 | 0, 5 => af * U 0 * a2
      | 0, 7 => as_ * a * by_ * sr | 0, 8 => as_ * a * bz_ * sr
      | 1, 0 => as_ * U 0 | 1, 1 => -(as_ * cs)
      | 1, 2 => -(af * cf * by_ * sgn) | 1, 3 => -(af * cf * bz_ * sgn)
      | 1, 4 => as_ * U 4 | 1, 5 => as_ * U 0 * a2
      | 1, 7 => -(af * a * by_ * sr) | 1, 8 => -(af * a * bz_ * sr)
      | 2, 6 => -1 | 2, 9 => 1
      | 3, 2 => -bz_ | 3, 3 => by_ | 3, 7 => -(bz_ * sgn * sr) | 3, 8 => by_ * sgn * sr
      | 4, 0 => 1
      | 5, 4 => 1
      | 6, 2 => bz_ | 6, 3 => -by_ | 6, 7 => -(bz_ * sgn * sr) | 6, 8 => by_ * sgn * sr
      | 7, 6 => 1 | 7, 9 => 1
      | 8, 0 => as_ * U 0 | 8, 1 => as_ * cs
      | 8, 2 => af * cf * by_ * sgn | 8, 3 => af * cf * bz_ * sgn
      | 8, 4 => as_ * U 4 | 8, 5 => as_ * U 0 * a2
      | 8, 7 => -(af * a * by_ * sr) | 8, 8 => -(af * a * bz_ * sr)
      | 9, 0 => af * U 0 | 9, 1 => af * cf
      | 9, 2 => -(as_ * cs * by_ * sgn) | 9, 3 => -(as_ * cs * bz_ * sgn)
      | 9, 4 => af * U 4 | 9, 5 => af * U 0 * a2
      | 9, 7 => as_ * a * by_ * sr | 9, 8 => as_ * a * bz_ * sr
      | _, _ => 0 := by rfl

/-- Primitive right eigenvector matrix $R_{\mathbf{w}}^y$ in the $y$-direction
(`cas-sc-main.tex:1489-1571`). -/
noncomputable def primRightEigY (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.of fun i j ↦
    let af := alphaFY U; let as_ := alphaSY U
    let bx_ := betaTransXY U; let bz_ := betaTransZY U
    let sgn := sgnNonneg (U 7); let sr := Real.sqrt (U 0)
    let a2 := perpSoundSq U; let a := Real.sqrt a2
    let cf := Real.sqrt (symFastSq U (U 7)); let cs := Real.sqrt (symSlowSq U (U 7))
    match j.1, i.1 with
    | 0, 0 => af * U 0 | 0, 1 => as_ * cs * bx_ * sgn
    | 0, 2 => -(af * cf) | 0, 3 => as_ * cs * bz_ * sgn
    | 0, 4 => af * U 4 | 0, 5 => af * U 0 * a2
    | 0, 6 => as_ * a * bx_ * sr | 0, 8 => as_ * a * bz_ * sr
    | 1, 0 => as_ * U 0 | 1, 1 => -(af * cf * bx_ * sgn)
    | 1, 2 => -(as_ * cs) | 1, 3 => -(af * cf * bz_ * sgn)
    | 1, 4 => as_ * U 4 | 1, 5 => as_ * U 0 * a2
    | 1, 6 => -(af * a * bx_ * sr) | 1, 8 => -(af * a * bz_ * sr)
    | 2, 7 => -1 | 2, 9 => 1
    | 3, 1 => -bz_ | 3, 3 => bx_ | 3, 6 => -(bz_ * sgn * sr) | 3, 8 => bx_ * sgn * sr
    | 4, 0 => 1
    | 5, 4 => 1
    | 6, 1 => bz_ | 6, 3 => -bx_ | 6, 6 => -(bz_ * sgn * sr) | 6, 8 => bx_ * sgn * sr
    | 7, 7 => 1 | 7, 9 => 1
    | 8, 0 => as_ * U 0 | 8, 1 => af * cf * bx_ * sgn
    | 8, 2 => as_ * cs | 8, 3 => af * cf * bz_ * sgn
    | 8, 4 => as_ * U 4 | 8, 5 => as_ * U 0 * a2
    | 8, 6 => -(af * a * bx_ * sr) | 8, 8 => -(af * a * bz_ * sr)
    | 9, 0 => af * U 0 | 9, 1 => -(as_ * cs * bx_ * sgn)
    | 9, 2 => af * cf | 9, 3 => -(as_ * cs * bz_ * sgn)
    | 9, 4 => af * U 4 | 9, 5 => af * U 0 * a2
    | 9, 6 => as_ * a * bx_ * sr | 9, 8 => as_ * a * bz_ * sr
    | _, _ => 0

theorem primRightEigY_def (U : Fin 10 → ℝ) :
    primRightEigY U = Matrix.of fun i j ↦
      let af := alphaFY U; let as_ := alphaSY U
      let bx_ := betaTransXY U; let bz_ := betaTransZY U
      let sgn := sgnNonneg (U 7); let sr := Real.sqrt (U 0)
      let a2 := perpSoundSq U; let a := Real.sqrt a2
      let cf := Real.sqrt (symFastSq U (U 7)); let cs := Real.sqrt (symSlowSq U (U 7))
      match j.1, i.1 with
      | 0, 0 => af * U 0 | 0, 1 => as_ * cs * bx_ * sgn
      | 0, 2 => -(af * cf) | 0, 3 => as_ * cs * bz_ * sgn
      | 0, 4 => af * U 4 | 0, 5 => af * U 0 * a2
      | 0, 6 => as_ * a * bx_ * sr | 0, 8 => as_ * a * bz_ * sr
      | 1, 0 => as_ * U 0 | 1, 1 => -(af * cf * bx_ * sgn)
      | 1, 2 => -(as_ * cs) | 1, 3 => -(af * cf * bz_ * sgn)
      | 1, 4 => as_ * U 4 | 1, 5 => as_ * U 0 * a2
      | 1, 6 => -(af * a * bx_ * sr) | 1, 8 => -(af * a * bz_ * sr)
      | 2, 7 => -1 | 2, 9 => 1
      | 3, 1 => -bz_ | 3, 3 => bx_ | 3, 6 => -(bz_ * sgn * sr) | 3, 8 => bx_ * sgn * sr
      | 4, 0 => 1
      | 5, 4 => 1
      | 6, 1 => bz_ | 6, 3 => -bx_ | 6, 6 => -(bz_ * sgn * sr) | 6, 8 => bx_ * sgn * sr
      | 7, 7 => 1 | 7, 9 => 1
      | 8, 0 => as_ * U 0 | 8, 1 => af * cf * bx_ * sgn
      | 8, 2 => as_ * cs | 8, 3 => af * cf * bz_ * sgn
      | 8, 4 => as_ * U 4 | 8, 5 => as_ * U 0 * a2
      | 8, 6 => -(af * a * bx_ * sr) | 8, 8 => -(af * a * bz_ * sr)
      | 9, 0 => af * U 0 | 9, 1 => -(as_ * cs * bx_ * sgn)
      | 9, 2 => af * cf | 9, 3 => -(as_ * cs * bz_ * sgn)
      | 9, 4 => af * U 4 | 9, 5 => af * U 0 * a2
      | 9, 6 => as_ * a * bx_ * sr | 9, 8 => as_ * a * bz_ * sr
      | _, _ => 0 := by rfl

@[simp] theorem primRightEigY_apply (U : Fin 10 → ℝ) (i j : Fin 10) :
    primRightEigY U i j =
      let af := alphaFY U; let as_ := alphaSY U
      let bx_ := betaTransXY U; let bz_ := betaTransZY U
      let sgn := sgnNonneg (U 7); let sr := Real.sqrt (U 0)
      let a2 := perpSoundSq U; let a := Real.sqrt a2
      let cf := Real.sqrt (symFastSq U (U 7)); let cs := Real.sqrt (symSlowSq U (U 7))
      match j.1, i.1 with
      | 0, 0 => af * U 0 | 0, 1 => as_ * cs * bx_ * sgn
      | 0, 2 => -(af * cf) | 0, 3 => as_ * cs * bz_ * sgn
      | 0, 4 => af * U 4 | 0, 5 => af * U 0 * a2
      | 0, 6 => as_ * a * bx_ * sr | 0, 8 => as_ * a * bz_ * sr
      | 1, 0 => as_ * U 0 | 1, 1 => -(af * cf * bx_ * sgn)
      | 1, 2 => -(as_ * cs) | 1, 3 => -(af * cf * bz_ * sgn)
      | 1, 4 => as_ * U 4 | 1, 5 => as_ * U 0 * a2
      | 1, 6 => -(af * a * bx_ * sr) | 1, 8 => -(af * a * bz_ * sr)
      | 2, 7 => -1 | 2, 9 => 1
      | 3, 1 => -bz_ | 3, 3 => bx_ | 3, 6 => -(bz_ * sgn * sr) | 3, 8 => bx_ * sgn * sr
      | 4, 0 => 1
      | 5, 4 => 1
      | 6, 1 => bz_ | 6, 3 => -bx_ | 6, 6 => -(bz_ * sgn * sr) | 6, 8 => bx_ * sgn * sr
      | 7, 7 => 1 | 7, 9 => 1
      | 8, 0 => as_ * U 0 | 8, 1 => af * cf * bx_ * sgn
      | 8, 2 => as_ * cs | 8, 3 => af * cf * bz_ * sgn
      | 8, 4 => as_ * U 4 | 8, 5 => as_ * U 0 * a2
      | 8, 6 => -(af * a * bx_ * sr) | 8, 8 => -(af * a * bz_ * sr)
      | 9, 0 => af * U 0 | 9, 1 => -(as_ * cs * bx_ * sgn)
      | 9, 2 => af * cf | 9, 3 => -(as_ * cs * bz_ * sgn)
      | 9, 4 => af * U 4 | 9, 5 => af * U 0 * a2
      | 9, 6 => as_ * a * bx_ * sr | 9, 8 => as_ * a * bz_ * sr
      | _, _ => 0 := by rfl

/-- Directional magnetosonic algebraic identities linking $c_f, c_s, v_{ad}, a, v_t$ and
$\alpha_f, \alpha_s$ on positive states. -/
theorem mag_identities_dir {U : Fin 10 → ℝ} {Bd : ℝ}
    (hρ : 0 < U 0) (hp : 0 < pPerp U) (hBd : Bd ^ 2 ≤ magSq U) :
    let a2 := perpSoundSq U; let a := Real.sqrt a2
    let cf2 := symFastSq U Bd; let cs2 := symSlowSq U Bd
    let cf := Real.sqrt cf2; let cs := Real.sqrt cs2
    let vad := Real.sqrt (dirAlfvenSq U Bd)
    let vt := Real.sqrt (magSq U - Bd ^ 2) / Real.sqrt (U 0)
    let af := alphaF U Bd; let as_ := alphaS U Bd
    (cf * cs = vad * a) ∧
    (0 < cf) ∧
    (af * (cf2 - a2) = as_ * a * vt) ∧
    (as_ * (a2 - cs2) = af * a * vt) ∧
    (af * cf * vt + as_ * vad * cs = as_ * cf * a) ∧
    (as_ * cs * vt + af * cs * a = af * vad * cf) := by
  intro a2 a cf2 cs2 cf cs vad vt af as_
  have ha2 : 0 < a2 := by dsimp [a2]; rw [perpSoundSq_apply]; positivity
  have hord := symSlowSq_le_perpSoundSq_le_symFastSq hρ hp.le hBd
  have hcf2_pos : 0 < cf2 := lt_of_lt_of_le ha2 hord.2
  have hcs2_nn : 0 ≤ cs2 := symSlowSq_nonneg hρ hp.le
  have hvad2_nn : 0 ≤ dirAlfvenSq U Bd := by rw [dirAlfvenSq_apply]; positivity
  have hcf_pos : 0 < cf := Real.sqrt_pos.mpr hcf2_pos
  have hcf_sq : cf ^ 2 = cf2 := Real.sq_sqrt hcf2_pos.le
  have hcs_sq : cs ^ 2 = cs2 := Real.sq_sqrt hcs2_nn
  have ha_sq : a ^ 2 = a2 := Real.sq_sqrt ha2.le
  have hvad_sq : vad ^ 2 = dirAlfvenSq U Bd := Real.sq_sqrt hvad2_nn
  have hvt_sq : vt ^ 2 = totalAlfvenSq U - dirAlfvenSq U Bd := by
    dsimp [vt]
    rw [div_pow, Real.sq_sqrt (sub_nonneg.mpr hBd), Real.sq_sqrt hρ.le, totalAlfvenSq_apply,
      dirAlfvenSq_apply, sub_div]
  have hprod : cf * cs = vad * a := by
    have hsq : (cf * cs) ^ 2 = (vad * a) ^ 2 := by
      rw [mul_pow, mul_pow, hcf_sq, hcs_sq, hvad_sq, ha_sq]
      exact symFastSq_mul_symSlowSq hρ hp.le hBd
    have hl : 0 ≤ cf * cs := mul_nonneg hcf_pos.le (Real.sqrt_nonneg _)
    have hr : 0 ≤ vad * a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [hsq, hl, hr]
  have hmom := alphaF_mul_alphaS_identities hρ hp.le hBd
  refine ⟨hprod, hcf_pos, hmom.1, hmom.2, ?_, ?_⟩
  · apply mul_left_cancel₀ hcf_pos.ne'
    have h1 : cf * (af * cf * vt) = af * a2 * vt + as_ * a * vt ^ 2 := by
      calc
        cf * (af * cf * vt) = af * (cf ^ 2) * vt := by ring
        _ = af * a2 * vt + (af * (cf2 - a2)) * vt := by rw [hcf_sq]; ring
        _ = af * a2 * vt + as_ * a * vt ^ 2 := by rw [hmom.1]; ring
    have h2 : cf * (as_ * vad * cs) = as_ * dirAlfvenSq U Bd * a := by
      calc
        cf * (as_ * vad * cs) = as_ * vad * (cf * cs) := by ring
        _ = as_ * vad ^ 2 * a := by rw [hprod]; ring
        _ = as_ * dirAlfvenSq U Bd * a := by rw [hvad_sq]
    have h3 : cf * (as_ * cf * a) = as_ * cf2 * a := by
      calc
        cf * (as_ * cf * a) = as_ * cf ^ 2 * a := by ring
        _ = as_ * cf2 * a := by rw [hcf_sq]
    rw [mul_add, h1, h2, h3]
    have hva : vt ^ 2 + dirAlfvenSq U Bd = cf2 + cs2 - a2 := by
      rw [hvt_sq, symFastSq_add_symSlowSq]; ring
    calc
      af * a2 * vt + as_ * a * vt ^ 2 + as_ * dirAlfvenSq U Bd * a
          = af * a2 * vt + as_ * a * (vt ^ 2 + dirAlfvenSq U Bd) := by ring
      _ = af * a2 * vt + as_ * a * (cf2 + cs2 - a2) := by rw [hva]
      _ = as_ * cf2 * a + a * (af * a * vt - as_ * (a2 - cs2)) := by
          rw [← ha_sq]; ring
      _ = as_ * cf2 * a := by rw [hmom.2]; ring
  · apply mul_left_cancel₀ hcf_pos.ne'
    calc
      cf * (as_ * cs * vt + af * cs * a)
          = (as_ * vt + af * a) * (cf * cs) := by ring
      _ = (as_ * vt + af * a) * (vad * a) := by rw [hprod]
      _ = vad * (as_ * a * vt + af * a2) := by rw [← ha_sq]; ring
      _ = vad * (af * (cf2 - a2) + af * a2) := by rw [← hmom.1]
      _ = cf * (af * vad * cf) := by rw [← hcf_sq]; ring

private noncomputable def magVecX (U : Fin 10 → ℝ) (α₁ α₂ c₁ c₂ σ s : ℝ) : Fin 10 → ℝ :=
  fun i ↦
    let by_ := betaTransYX U; let bz_ := betaTransZX U
    let sgn := sgnNonneg (U 6); let sr := Real.sqrt (U 0)
    let a2 := perpSoundSq U; let a := Real.sqrt a2
    match i.1 with
    | 0 => α₁ * U 0 | 1 => s * α₁ * c₁
    | 2 => -(s * σ * α₂ * c₂ * by_ * sgn) | 3 => -(s * σ * α₂ * c₂ * bz_ * sgn)
    | 4 => α₁ * U 4 | 5 => α₁ * U 0 * a2
    | 7 => σ * α₂ * a * by_ * sr | 8 => σ * α₂ * a * bz_ * sr
    | _ => 0

private lemma primJacX_magnetosonic_col {ch : ℝ} {U : Fin 10 → ℝ}
    (hρ : 0 < U 0) (hp : 0 < pPerp U)
    {α₁ α₂ c₁ c₂ σ s : ℝ}
    (hs2 : s ^ 2 = 1) (hσ2 : σ ^ 2 = 1)
    (hc_prod : c₁ * c₂ = Real.sqrt (dirAlfvenSq U (U 6)) * Real.sqrt (perpSoundSq U))
    (hmom : σ * α₁ * (c₁ ^ 2 - perpSoundSq U) =
      α₂ * Real.sqrt (perpSoundSq U) * (Real.sqrt (U 7 ^ 2 + U 8 ^ 2) / Real.sqrt (U 0)))
    (hmag : α₁ * c₁ * (Real.sqrt (U 7 ^ 2 + U 8 ^ 2) / Real.sqrt (U 0)) +
        σ * α₂ * Real.sqrt (dirAlfvenSq U (U 6)) * c₂ =
      σ * α₂ * c₁ * Real.sqrt (perpSoundSq U)) :
    primJacX ch U *ᵥ magVecX U α₁ α₂ c₁ c₂ σ s =
      (vx U + s * c₁) • magVecX U α₁ α₂ c₁ c₂ σ s := by
  have hsρ : Real.sqrt (U 0) ^ 2 = U 0 := Real.sq_sqrt hρ.le
  have hneρ : Real.sqrt (U 0) ≠ 0 := Real.sqrt_ne_zero'.mpr hρ
  have ha2 : perpSoundSq U * U 0 = 2 * pPerp U := by
    rw [perpSoundSq_apply]; field_simp [hρ.ne']
  have hby : U 7 = betaTransYX U * Real.sqrt (U 7 ^ 2 + U 8 ^ 2) :=
    (betaPair1_mul_norm (U 7) (U 8)).symm
  have hbz : U 8 = betaTransZX U * Real.sqrt (U 7 ^ 2 + U 8 ^ 2) :=
    (betaPair2_mul_norm (U 7) (U 8)).symm
  have hbyz : betaTransYX U ^ 2 + betaTransZX U ^ 2 = 1 := betaTransYX_sq_add_betaTransZX_sq U
  have hbt : U 7 * betaTransYX U + U 8 * betaTransZX U = Real.sqrt (U 7 ^ 2 + U 8 ^ 2) := by
    calc
      U 7 * betaTransYX U + U 8 * betaTransZX U
          = betaTransYX U * (betaTransYX U * Real.sqrt (U 7 ^ 2 + U 8 ^ 2)) +
              betaTransZX U * (betaTransZX U * Real.sqrt (U 7 ^ 2 + U 8 ^ 2)) := by
            rw [← hby, ← hbz]; ring
      _ = (betaTransYX U ^ 2 + betaTransZX U ^ 2) * Real.sqrt (U 7 ^ 2 + U 8 ^ 2) := by ring
      _ = Real.sqrt (U 7 ^ 2 + U 8 ^ 2) := by rw [hbyz, one_mul]
  have hvax : Real.sqrt (dirAlfvenSq U (U 6)) = |U 6| / Real.sqrt (U 0) := by
    rw [dirAlfvenSq_apply, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hsgn_abs : sgnNonneg (U 6) * |U 6| = U 6 := sgnNonneg_mul_abs (U 6)
  have hbx : U 6 * Real.sqrt (U 0) / U 0 =
      sgnNonneg (U 6) * Real.sqrt (dirAlfvenSq U (U 6)) := by
    rw [hvax]
    calc
      U 6 * Real.sqrt (U 0) / U 0
          = (sgnNonneg (U 6) * |U 6|) * Real.sqrt (U 0) / (Real.sqrt (U 0) ^ 2) := by
            rw [hsgn_abs, hsρ]
      _ = sgnNonneg (U 6) * (|U 6| / Real.sqrt (U 0)) := by field_simp [hneρ]
  have hbx' : U 6 * sgnNonneg (U 6) = Real.sqrt (dirAlfvenSq U (U 6)) * Real.sqrt (U 0) := by
    rw [hvax, div_mul_cancel₀ _ hneρ]
    exact mul_sgnNonneg (U 6)
  have hmom' :
      σ * α₁ * (c₁ ^ 2 - perpSoundSq U) * Real.sqrt (U 0) =
        α₂ * Real.sqrt (perpSoundSq U) * Real.sqrt (U 7 ^ 2 + U 8 ^ 2) := by
    have h1 := congrArg (· * Real.sqrt (U 0)) hmom
    rw [mul_assoc (α₂ * Real.sqrt (perpSoundSq U)), div_mul_cancel₀ _ hneρ] at h1
    exact h1
  have hmag' :
      α₁ * c₁ * Real.sqrt (U 7 ^ 2 + U 8 ^ 2) +
          σ * α₂ * Real.sqrt (dirAlfvenSq U (U 6)) * c₂ * Real.sqrt (U 0) =
        σ * α₂ * c₁ * Real.sqrt (perpSoundSq U) * Real.sqrt (U 0) := by
    have h1 := congrArg (· * Real.sqrt (U 0)) hmag
    rw [add_mul, mul_assoc (α₁ * c₁), div_mul_cancel₀ _ hneρ] at h1
    exact h1
  have hrow23 (β : ℝ) :
      U 6 / U 0 * (σ * α₂ * Real.sqrt (perpSoundSq U) * β * Real.sqrt (U 0)) =
        s ^ 2 * σ * α₂ * (c₁ * c₂) * β * sgnNonneg (U 6) := by
    calc
      U 6 / U 0 * (σ * α₂ * Real.sqrt (perpSoundSq U) * β * Real.sqrt (U 0))
          = (U 6 * Real.sqrt (U 0) / U 0) *
              (σ * α₂ * Real.sqrt (perpSoundSq U) * β) := by ring
      _ = (sgnNonneg (U 6) * Real.sqrt (dirAlfvenSq U (U 6))) *
            (σ * α₂ * Real.sqrt (perpSoundSq U) * β) := by rw [hbx]
      _ = σ * α₂ * (Real.sqrt (dirAlfvenSq U (U 6)) * Real.sqrt (perpSoundSq U)) *
            β * sgnNonneg (U 6) := by ring
      _ = 1 * σ * α₂ * (c₁ * c₂) * β * sgnNonneg (U 6) := by rw [← hc_prod]; ring
      _ = s ^ 2 * σ * α₂ * (c₁ * c₂) * β * sgnNonneg (U 6) := by rw [hs2]
  have hrow78 {B β : ℝ} (hB : B = β * Real.sqrt (U 7 ^ 2 + U 8 ^ 2)) :
      B * (s * α₁ * c₁) - U 6 * (-(s * σ * α₂ * c₂ * β * sgnNonneg (U 6))) =
        s * c₁ * (σ * α₂ * Real.sqrt (perpSoundSq U) * β * Real.sqrt (U 0)) := by
    calc
      B * (s * α₁ * c₁) - U 6 * (-(s * σ * α₂ * c₂ * β * sgnNonneg (U 6)))
          = s * β * (α₁ * c₁ * Real.sqrt (U 7 ^ 2 + U 8 ^ 2) +
              σ * α₂ * (U 6 * sgnNonneg (U 6)) * c₂) := by nth_rw 1 [hB]; ring
      _ = s * β * (α₁ * c₁ * Real.sqrt (U 7 ^ 2 + U 8 ^ 2) +
            σ * α₂ * Real.sqrt (dirAlfvenSq U (U 6)) * c₂ * Real.sqrt (U 0)) := by
            rw [hbx']; ring
      _ = s * β * (σ * α₂ * c₁ * Real.sqrt (perpSoundSq U) * Real.sqrt (U 0)) := by
            rw [hmag']
      _ = s * c₁ * (σ * α₂ * Real.sqrt (perpSoundSq U) * β * Real.sqrt (U 0)) := by ring
  ext i
  rw [primJacX_mulVec]
  fin_cases i <;>
    simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, magVecX,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3, fin10_val_4, fin10_val_5,
      fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9]
  · ring
  · have hrow1 :
        (1 / U 0) * (α₁ * U 0 * perpSoundSq U) +
          (U 7 / U 0) * (σ * α₂ * Real.sqrt (perpSoundSq U) * betaTransYX U * Real.sqrt (U 0)) +
          (U 8 / U 0) * (σ * α₂ * Real.sqrt (perpSoundSq U) * betaTransZX U * Real.sqrt (U 0)) =
          α₁ * c₁ ^ 2 := by
      field_simp [hρ.ne']
      linear_combination σ * α₂ * Real.sqrt (perpSoundSq U) * Real.sqrt (U 0) * hbt -
        σ * Real.sqrt (U 0) * hmom' +
        α₁ * (c₁ ^ 2 - perpSoundSq U) * Real.sqrt (U 0) ^ 2 * hσ2 +
        α₁ * (c₁ ^ 2 - perpSoundSq U) * hsρ
    linear_combination hrow1 - (α₁ * c₁ ^ 2) * hs2
  · linear_combination -(hrow23 (betaTransYX U))
  · linear_combination -(hrow23 (betaTransZX U))
  · ring
  · linear_combination -(s * α₁ * c₁) * ha2
  · ring
  · linear_combination hrow78 hby
  · linear_combination hrow78 hbz
  · ring

private noncomputable def alfvenVecX (U : Fin 10 → ℝ) (ε : ℝ) : Fin 10 → ℝ :=
  fun i ↦
    let by_ := betaTransYX U; let bz_ := betaTransZX U
    let sgn := sgnNonneg (U 6); let sr := Real.sqrt (U 0)
    match i.1 with
    | 2 => ε * bz_ | 3 => -(ε * by_)
    | 7 => -(bz_ * sgn * sr) | 8 => by_ * sgn * sr
    | _ => 0

private lemma primJacX_alfven_col {ch : ℝ} {U : Fin 10 → ℝ} (hρ : 0 < U 0)
    {ε : ℝ} (hε : ε ^ 2 = 1) :
    primJacX ch U *ᵥ alfvenVecX U ε =
      (vx U + ε * Real.sqrt (dirAlfvenSq U (U 6))) • alfvenVecX U ε := by
  have hsρ : Real.sqrt (U 0) ^ 2 = U 0 := Real.sq_sqrt hρ.le
  have hneρ : Real.sqrt (U 0) ≠ 0 := Real.sqrt_ne_zero'.mpr hρ
  have hby : U 7 = betaTransYX U * Real.sqrt (U 7 ^ 2 + U 8 ^ 2) :=
    (betaPair1_mul_norm (U 7) (U 8)).symm
  have hbz : U 8 = betaTransZX U * Real.sqrt (U 7 ^ 2 + U 8 ^ 2) :=
    (betaPair2_mul_norm (U 7) (U 8)).symm
  have hvax : Real.sqrt (dirAlfvenSq U (U 6)) = |U 6| / Real.sqrt (U 0) := by
    rw [dirAlfvenSq_apply, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hsgn_abs : sgnNonneg (U 6) * |U 6| = U 6 := sgnNonneg_mul_abs (U 6)
  have hmul_sgn : U 6 * sgnNonneg (U 6) = |U 6| := mul_sgnNonneg (U 6)
  have hal1 (β : ℝ) :
      -(U 6 / U 0 * (β * sgnNonneg (U 6) * Real.sqrt (U 0))) =
        -(ε ^ 2 * (|U 6| / Real.sqrt (U 0)) * β) := by
    rw [hε]
    calc
      -(U 6 / U 0 * (β * sgnNonneg (U 6) * Real.sqrt (U 0)))
          = -((U 6 * sgnNonneg (U 6)) * Real.sqrt (U 0) / (Real.sqrt (U 0) ^ 2) * β) := by
            rw [hsρ]; ring
      _ = -(1 * (|U 6| / Real.sqrt (U 0)) * β) := by rw [hmul_sgn]; field_simp [hneρ]
  have hal2 (β : ℝ) :
      U 6 * (ε * β) =
        ε * (|U 6| / Real.sqrt (U 0)) * (β * sgnNonneg (U 6) * Real.sqrt (U 0)) := by
    calc
      U 6 * (ε * β) = ε * (sgnNonneg (U 6) * |U 6|) * β := by rw [hsgn_abs]; ring
      _ = ε * (|U 6| / Real.sqrt (U 0)) * (β * sgnNonneg (U 6) * Real.sqrt (U 0)) := by
          field_simp [hneρ]
  ext i
  rw [primJacX_mulVec]
  fin_cases i <;>
    simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, alfvenVecX,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3, fin10_val_4, fin10_val_5,
      fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9]
  · ring
  · linear_combination
      (-(betaTransZX U * sgnNonneg (U 6) * Real.sqrt (U 0)) / U 0) * hby +
        (betaTransYX U * sgnNonneg (U 6) * Real.sqrt (U 0) / U 0) * hbz
  · rw [hvax]; linear_combination -(hal1 (betaTransZX U))
  · rw [hvax]; linear_combination hal1 (betaTransYX U)
  · ring
  · ring
  · ring
  · rw [hvax]; linear_combination -(hal2 (betaTransZX U))
  · rw [hvax]; linear_combination hal2 (betaTransYX U)
  · ring

private def trivVecX (k : Fin 10) : Fin 10 → ℝ := fun i ↦
  match k.1, i.1 with
  | 2, 6 => -1 | 2, 9 => 1 | 4, 0 => 1 | 5, 4 => 1 | 7, 6 => 1 | 7, 9 => 1 | _, _ => 0

private lemma primRightEigX_col_triv_eq {U : Fin 10 → ℝ} {k : Fin 10}
    (hk : k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 7) :
    (fun i ↦ primRightEigX U i k) = trivVecX k := by
  rcases hk with rfl | rfl | rfl | rfl <;>
    (ext i; fin_cases i <;>
     simp only [Fin.isValue, primRightEigX_apply, trivVecX,
       Fin.val_two, fin10_val_4, fin10_val_5, fin10_val_7])

private lemma primRightEigX_col_triv {ch : ℝ} {U : Fin 10 → ℝ} {k : Fin 10}
    (hk : k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 7) :
    primJacX ch U *ᵥ (fun i ↦ primRightEigX U i k) =
      symEigX ch U k • (fun i ↦ primRightEigX U i k) := by
  rw [primRightEigX_col_triv_eq hk]
  rcases hk with rfl | rfl | rfl | rfl <;>
    (ext i; rw [primJacX_mulVec]; fin_cases i <;>
     simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, trivVecX, symEigX_apply,
       Fin.val_zero, Fin.val_two, fin10_val_4, fin10_val_5, fin10_val_6, fin10_val_7,
       fin10_val_9] <;>
     ring)

private lemma primRightEigX_col_mag (U : Fin 10 → ℝ) :
    ((fun i ↦ primRightEigX U i 0) =
      magVecX U (alphaFX U) (alphaSX U)
        (Real.sqrt (symFastSq U (U 6))) (Real.sqrt (symSlowSq U (U 6))) 1 (-1)) ∧
    ((fun i ↦ primRightEigX U i 1) =
      magVecX U (alphaSX U) (alphaFX U)
        (Real.sqrt (symSlowSq U (U 6))) (Real.sqrt (symFastSq U (U 6))) (-1) (-1)) ∧
    ((fun i ↦ primRightEigX U i 8) =
      magVecX U (alphaSX U) (alphaFX U)
        (Real.sqrt (symSlowSq U (U 6))) (Real.sqrt (symFastSq U (U 6))) (-1) 1) ∧
    ((fun i ↦ primRightEigX U i 9) =
      magVecX U (alphaFX U) (alphaSX U)
        (Real.sqrt (symFastSq U (U 6))) (Real.sqrt (symSlowSq U (U 6))) 1 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;>
     simp only [Fin.isValue, primRightEigX_apply, magVecX,
       Fin.val_zero, Fin.val_one, fin10_val_8, fin10_val_9] <;>
     ring)

private lemma primRightEigX_col_alf (U : Fin 10 → ℝ) :
    ((fun i ↦ primRightEigX U i 3) = alfvenVecX U (-1)) ∧
    ((fun i ↦ primRightEigX U i 6) = alfvenVecX U 1) := by
  refine ⟨?_, ?_⟩ <;>
    (ext i; fin_cases i <;>
     simp only [Fin.isValue, primRightEigX_apply, alfvenVecX, fin10_val_3, fin10_val_6] <;>
     ring)

/-- Every column of `primRightEigX U` is a right eigenvector of `primJacX ch U` with
eigenvalue `symEigX ch U k` on `IsPositiveState U`. -/
theorem primRightEigX_col_eig {ch : ℝ} {U : Fin 10 → ℝ} (hpos : IsPositiveState U)
    (k : Fin 10) :
    primJacX ch U *ᵥ (fun i ↦ primRightEigX U i k) =
      symEigX ch U k • (fun i ↦ primRightEigX U i k) := by
  rw [isPositiveState_iff] at hpos
  have hρ : 0 < U 0 := hpos.1
  have hpp : 0 < pPerp U := hpos.2.2
  have hBd : U 6 ^ 2 ≤ magSq U := by
    rw [magSq_apply]; linarith [sq_nonneg (U 7), sq_nonneg (U 8)]
  have hord := symSlowSq_le_perpSoundSq_le_symFastSq hρ hpp.le hBd
  have ha2_nn : 0 ≤ perpSoundSq U := by rw [perpSoundSq_apply]; positivity
  have hcf_sq : Real.sqrt (symFastSq U (U 6)) ^ 2 = symFastSq U (U 6) :=
    Real.sq_sqrt (le_trans ha2_nn hord.2)
  have hcs_sq : Real.sqrt (symSlowSq U (U 6)) ^ 2 = symSlowSq U (U 6) :=
    Real.sq_sqrt (symSlowSq_nonneg hρ hpp.le)
  have hsub : magSq U - U 6 ^ 2 = U 7 ^ 2 + U 8 ^ 2 := by rw [magSq_apply]; ring
  rcases mag_identities_dir hρ hpp hBd with ⟨hprod, _, hfmom, hsmom, hfmag, hsmag⟩
  rw [hsub] at hfmom hsmom hfmag hsmag
  obtain ⟨hm0, hm1, hm8, hm9⟩ := primRightEigX_col_mag U
  obtain ⟨ha3, ha6⟩ := primRightEigX_col_alf U
  revert k
  refine forall_fin10 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have heig : symEigX ch U 0 = vx U + (-1) * Real.sqrt (symFastSq U (U 6)) := by
      simp only [symEigX_apply, Fin.val_zero]; ring
    rw [hm0, heig]
    refine primJacX_magnetosonic_col hρ hpp (by norm_num) (by norm_num) hprod ?_ ?_
    · simpa only [alphaFX_apply, alphaSX_apply, one_mul, hcf_sq] using hfmom
    · simpa only [alphaFX_apply, alphaSX_apply, one_mul] using hfmag
  · have heig : symEigX ch U 1 = vx U + (-1) * Real.sqrt (symSlowSq U (U 6)) := by
      simp only [symEigX_apply, Fin.val_one]; ring
    rw [hm1, heig]
    refine primJacX_magnetosonic_col hρ hpp (by norm_num) (by norm_num)
      (by rw [mul_comm]; exact hprod) ?_
      (by simp only [alphaFX_apply, alphaSX_apply]; linarith [hsmag])
    simp only [alphaSX_apply, alphaFX_apply, hcs_sq]
    linarith [hsmom]
  · exact primRightEigX_col_triv (Or.inl rfl)
  · have heig : symEigX ch U 3 = vx U + (-1) * Real.sqrt (dirAlfvenSq U (U 6)) := by
      simp only [symEigX_apply, fin10_val_3]; ring
    rw [ha3, heig]
    exact primJacX_alfven_col hρ (by norm_num)
  · exact primRightEigX_col_triv (Or.inr (Or.inl rfl))
  · exact primRightEigX_col_triv (Or.inr (Or.inr (Or.inl rfl)))
  · have heig : symEigX ch U 6 = vx U + 1 * Real.sqrt (dirAlfvenSq U (U 6)) := by
      simp only [symEigX_apply, fin10_val_6]; ring
    rw [ha6, heig]
    exact primJacX_alfven_col hρ (by norm_num)
  · exact primRightEigX_col_triv (Or.inr (Or.inr (Or.inr rfl)))
  · have heig : symEigX ch U 8 = vx U + 1 * Real.sqrt (symSlowSq U (U 6)) := by
      simp only [symEigX_apply, fin10_val_8]; ring
    rw [hm8, heig]
    refine primJacX_magnetosonic_col hρ hpp (by norm_num) (by norm_num)
      (by rw [mul_comm]; exact hprod) ?_
      (by simp only [alphaFX_apply, alphaSX_apply]; linarith [hsmag])
    simp only [alphaSX_apply, alphaFX_apply, hcs_sq]
    linarith [hsmom]
  · have heig : symEigX ch U 9 = vx U + 1 * Real.sqrt (symFastSq U (U 6)) := by
      simp only [symEigX_apply, fin10_val_9]; ring
    rw [hm9, heig]
    refine primJacX_magnetosonic_col hρ hpp (by norm_num) (by norm_num) hprod ?_ ?_
    · simpa only [alphaFX_apply, alphaSX_apply, one_mul, hcf_sq] using hfmom
    · simpa only [alphaFX_apply, alphaSX_apply, one_mul] using hfmag

private def swapIdx (i : Fin 10) : Fin 10 :=
  match i.1 with | 1 => 2 | 2 => 1 | 6 => 7 | 7 => 6 | _ => i

private lemma swapIdx_invol (i : Fin 10) : swapIdx (swapIdx i) = i := by
  fin_cases i <;> rfl

private def swapXY (v : Fin 10 → ℝ) : Fin 10 → ℝ := fun i ↦ v (swapIdx i)

private lemma swapXY_apply (v : Fin 10 → ℝ) (i : Fin 10) : swapXY v i = v (swapIdx i) := rfl

private lemma swapXY_invol (v : Fin 10 → ℝ) : swapXY (swapXY v) = v := by
  ext i; exact congrArg v (swapIdx_invol i)

private lemma swapXY_injective : Function.Injective swapXY := by
  intro u v h; simpa only [swapXY_invol] using congrArg swapXY h

private lemma swapXY_smul (c : ℝ) (v : Fin 10 → ℝ) : swapXY (c • v) = c • swapXY v := rfl

private lemma vx_swapXY (U : Fin 10 → ℝ) : vx (swapXY U) = vy U := by
  simp only [vx_apply, vy_apply, swapXY_apply, swapIdx]; rfl

private lemma velSq_swapXY (U : Fin 10 → ℝ) : velSq (swapXY U) = velSq U := by
  simp only [velSq_apply, swapXY_apply, swapIdx]; norm_num; ring

private lemma magSq_swapXY (U : Fin 10 → ℝ) : magSq (swapXY U) = magSq U := by
  simp only [magSq_apply, swapXY_apply, swapIdx]; norm_num; ring

private lemma pPerp_swapXY (U : Fin 10 → ℝ) : pPerp (swapXY U) = pPerp U := by
  rw [pPerp_def, pPerp_def, velSq_swapXY, magSq_swapXY]
  simp only [swapXY_apply, swapIdx]

private lemma isPositiveState_swapXY {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    IsPositiveState (swapXY U) := by
  rw [isPositiveState_iff] at hpos ⊢
  rw [pPerp_swapXY]
  exact hpos

private lemma perpSoundSq_swapXY (U : Fin 10 → ℝ) : perpSoundSq (swapXY U) = perpSoundSq U := by
  simp only [perpSoundSq_apply, pPerp_swapXY]; rfl

private lemma totalAlfvenSq_swapXY (U : Fin 10 → ℝ) :
    totalAlfvenSq (swapXY U) = totalAlfvenSq U := by
  simp only [totalAlfvenSq_apply, magSq_swapXY]; rfl

private lemma dirAlfvenSq_swapXY (U : Fin 10 → ℝ) :
    dirAlfvenSq (swapXY U) ((swapXY U) 6) = dirAlfvenSq U (U 7) := by
  simp only [dirAlfvenSq_apply, swapXY_apply, swapIdx]; rfl

private lemma symFastSq_swapXY (U : Fin 10 → ℝ) :
    symFastSq (swapXY U) ((swapXY U) 6) = symFastSq U (U 7) := by
  simp only [symFastSq_apply, totalAlfvenSq_swapXY, perpSoundSq_swapXY, dirAlfvenSq_swapXY]

private lemma symSlowSq_swapXY (U : Fin 10 → ℝ) :
    symSlowSq (swapXY U) ((swapXY U) 6) = symSlowSq U (U 7) := by
  simp only [symSlowSq_apply, totalAlfvenSq_swapXY, perpSoundSq_swapXY, dirAlfvenSq_swapXY]

private lemma alphaFX_swapXY (U : Fin 10 → ℝ) : alphaFX (swapXY U) = alphaFY U := by
  simp only [alphaFX_apply, alphaFY_apply, alphaF_apply,
    symFastSq_swapXY, symSlowSq_swapXY, perpSoundSq_swapXY]

private lemma alphaSX_swapXY (U : Fin 10 → ℝ) : alphaSX (swapXY U) = alphaSY U := by
  simp only [alphaSX_apply, alphaSY_apply, alphaS_apply,
    symFastSq_swapXY, symSlowSq_swapXY, perpSoundSq_swapXY]

private lemma symEigX_swapXY (ch : ℝ) (U : Fin 10 → ℝ) (k : Fin 10) :
    symEigX ch (swapXY U) k = symEigY ch U k := by
  simp only [symEigX_apply, symEigY_apply, vx_swapXY, dirAlfvenSq_swapXY,
    symFastSq_swapXY, symSlowSq_swapXY]

private lemma primRightEigY_entry_eq (U : Fin 10 → ℝ) (i j : Fin 10) :
    primRightEigY U i j = primRightEigX (swapXY U) (swapIdx i) j := by
  have hb1 : betaTransYX (swapXY U) = betaTransXY U := by
    simp only [betaTransYX_apply, betaTransXY_apply, swapXY_apply, swapIdx]; rfl
  have hb2 : betaTransZX (swapXY U) = betaTransZY U := by
    simp only [betaTransZX_apply, betaTransZY_apply, swapXY_apply, swapIdx]; rfl
  have hsgn : sgnNonneg ((swapXY U) 6) = sgnNonneg (U 7) := by
    simp only [swapXY_apply, swapIdx]; rfl
  have h0 : (swapXY U) 0 = U 0 := rfl
  have h4 : (swapXY U) 4 = U 4 := rfl
  rw [primRightEigY_apply, primRightEigX_apply]
  simp only [alphaFX_swapXY, alphaSX_swapXY, hb1, hb2, hsgn, h0, h4,
    perpSoundSq_swapXY, symFastSq_swapXY, symSlowSq_swapXY]
  fin_cases j <;> fin_cases i <;> rfl

private lemma primJacY_mulVec_swapXY (ch : ℝ) (U v : Fin 10 → ℝ) :
    primJacY ch U *ᵥ v = swapXY (primJacX ch (swapXY U) *ᵥ swapXY v) := by
  ext i
  rw [swapXY_apply, primJacY_mulVec, primJacX_mulVec]
  fin_cases i <;>
    simp only [Fin.isValue, swapIdx, swapXY_apply, vx_swapXY, pPerp_swapXY,
      Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3, fin10_val_4, fin10_val_5,
      fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9];
    ring

/-- Every column of `primRightEigY U` is a right eigenvector of `primJacY ch U` with
eigenvalue `symEigY ch U k` on `IsPositiveState U`. -/
theorem primRightEigY_col_eig {ch : ℝ} {U : Fin 10 → ℝ} (hpos : IsPositiveState U)
    (k : Fin 10) :
    primJacY ch U *ᵥ (fun i ↦ primRightEigY U i k) =
      symEigY ch U k • (fun i ↦ primRightEigY U i k) := by
  let w' : Fin 10 → ℝ := fun i ↦ primRightEigX (swapXY U) i k
  have hw : (fun i ↦ primRightEigY U i k) = swapXY w' := by
    ext i; exact primRightEigY_entry_eq U i k
  have hswap : swapXY (fun i ↦ primRightEigY U i k) = w' := by
    rw [hw, swapXY_invol]
  calc
    primJacY ch U *ᵥ (fun i ↦ primRightEigY U i k)
        = swapXY (primJacX ch (swapXY U) *ᵥ swapXY (fun i ↦ primRightEigY U i k)) :=
          primJacY_mulVec_swapXY ch U _
    _ = swapXY (primJacX ch (swapXY U) *ᵥ w') := by rw [hswap]
    _ = swapXY (symEigX ch (swapXY U) k • w') := by
          rw [primRightEigX_col_eig (isPositiveState_swapXY hpos) k]
    _ = symEigY ch U k • (fun i ↦ primRightEigY U i k) := by
          rw [swapXY_smul, symEigX_swapXY, ← hw]

private lemma lin_elim_2x2 {c1 c2 u v : ℝ} (hc : c1 ^ 2 + c2 ^ 2 ≠ 0)
    (h1 : c1 * u + c2 * v = 0) (h2 : c2 * u - c1 * v = 0) : u = 0 ∧ v = 0 := by
  have hu : (c1 ^ 2 + c2 ^ 2) * u = 0 := by linear_combination c1 * h1 + c2 * h2
  have hv : (c1 ^ 2 + c2 ^ 2) * v = 0 := by linear_combination c2 * h1 - c1 * h2
  exact ⟨(mul_eq_zero.mp hu).resolve_left hc, (mul_eq_zero.mp hv).resolve_left hc⟩

private noncomputable def primRightEigX_mulVec_rhs (U x : Fin 10 → ℝ) (i : Fin 10) : ℝ :=
  let af := alphaFX U; let as_ := alphaSX U
  let by_ := betaTransYX U; let bz_ := betaTransZX U
  let sgn := sgnNonneg (U 6); let sr := Real.sqrt (U 0)
  let a2 := perpSoundSq U; let a := Real.sqrt a2
  let cf := Real.sqrt (symFastSq U (U 6)); let cs := Real.sqrt (symSlowSq U (U 6))
  match i.1 with
  | 0 => U 0 * (af * (x 0 + x 9) + as_ * (x 1 + x 8)) + x 4
  | 1 => -(af * cf * (x 0 - x 9) + as_ * cs * (x 1 - x 8))
  | 2 => by_ * (as_ * cs * sgn * (x 0 - x 9) - af * cf * sgn * (x 1 - x 8)) + bz_ * (x 6 - x 3)
  | 3 => bz_ * (as_ * cs * sgn * (x 0 - x 9) - af * cf * sgn * (x 1 - x 8)) - by_ * (x 6 - x 3)
  | 4 => U 4 * (af * (x 0 + x 9) + as_ * (x 1 + x 8)) + x 5
  | 5 => U 0 * a2 * (af * (x 0 + x 9) + as_ * (x 1 + x 8))
  | 6 => -x 2 + x 7
  | 7 => by_ * (a * sr * (as_ * (x 0 + x 9) - af * (x 1 + x 8))) +
      bz_ * (-(sgn * sr * (x 3 + x 6)))
  | 8 => bz_ * (a * sr * (as_ * (x 0 + x 9) - af * (x 1 + x 8))) -
      by_ * (-(sgn * sr * (x 3 + x 6)))
  | _ => x 2 + x 7

private lemma primRightEigX_mulVec_part1 (U x : Fin 10 → ℝ) {i : Fin 10} (hi : i.1 < 3) :
    (primRightEigX U *ᵥ x) i = primRightEigX_mulVec_rhs U x i := by
  fin_cases i
  all_goals first
    | exact absurd hi (by decide)
    | (simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, primRightEigX_apply,
        primRightEigX_mulVec_rhs, Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3,
        fin10_val_4, fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9]; ring)

private lemma primRightEigX_mulVec_part2 (U x : Fin 10 → ℝ) {i : Fin 10}
    (hi1 : 3 ≤ i.1) (hi2 : i.1 < 6) :
    (primRightEigX U *ᵥ x) i = primRightEigX_mulVec_rhs U x i := by
  fin_cases i
  all_goals first
    | exact absurd hi1 (by decide)
    | exact absurd hi2 (by decide)
    | (simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, primRightEigX_apply,
        primRightEigX_mulVec_rhs, Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3,
        fin10_val_4, fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9]; ring)

private lemma primRightEigX_mulVec_part3 (U x : Fin 10 → ℝ) {i : Fin 10}
    (hi1 : 6 ≤ i.1) (hi2 : i.1 < 8) :
    (primRightEigX U *ᵥ x) i = primRightEigX_mulVec_rhs U x i := by
  fin_cases i
  all_goals first
    | exact absurd hi1 (by decide)
    | exact absurd hi2 (by decide)
    | (simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, primRightEigX_apply,
        primRightEigX_mulVec_rhs, Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3,
        fin10_val_4, fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9]; ring)

private lemma primRightEigX_mulVec_part4 (U x : Fin 10 → ℝ) {i : Fin 10} (hi : 8 ≤ i.1) :
    (primRightEigX U *ᵥ x) i = primRightEigX_mulVec_rhs U x i := by
  fin_cases i
  all_goals first
    | exact absurd hi (by decide)
    | (simp only [Fin.isValue, Matrix.mulVec, dotProduct, sum_fin10, primRightEigX_apply,
        primRightEigX_mulVec_rhs, Fin.val_zero, Fin.val_one, Fin.val_two, fin10_val_3,
        fin10_val_4, fin10_val_5, fin10_val_6, fin10_val_7, fin10_val_8, fin10_val_9]; ring)

private lemma primRightEigX_mulVec (U x : Fin 10 → ℝ) :
    primRightEigX U *ᵥ x = primRightEigX_mulVec_rhs U x := by
  ext i
  by_cases h1 : i.1 < 3
  · exact primRightEigX_mulVec_part1 U x h1
  · by_cases h2 : i.1 < 6
    · exact primRightEigX_mulVec_part2 U x (by omega) h2
    · by_cases h3 : i.1 < 8
      · exact primRightEigX_mulVec_part3 U x (by omega) h3
      · exact primRightEigX_mulVec_part4 U x (by omega)

private lemma primRightEigX_mulVec_eq_zero {U x : Fin 10 → ℝ} (hpos : IsPositiveState U)
    (hx : primRightEigX U *ᵥ x = 0) : x = 0 := by
  rw [isPositiveState_iff] at hpos
  have hρ : 0 < U 0 := hpos.1
  have hpp : 0 < pPerp U := hpos.2.2
  have hBd : U 6 ^ 2 ≤ magSq U := by
    rw [magSq_apply]; linarith [sq_nonneg (U 7), sq_nonneg (U 8)]
  have hord := symSlowSq_le_perpSoundSq_le_symFastSq hρ hpp.le hBd
  have ha2_pos : 0 < perpSoundSq U := by rw [perpSoundSq_apply]; positivity
  have ha_pos : 0 < Real.sqrt (perpSoundSq U) := Real.sqrt_pos.mpr ha2_pos
  have hsr_pos : 0 < Real.sqrt (U 0) := Real.sqrt_pos.mpr hρ
  have hcf_sq : Real.sqrt (symFastSq U (U 6)) ^ 2 = symFastSq U (U 6) :=
    Real.sq_sqrt (le_trans ha2_pos.le hord.2)
  have hcs_sq : Real.sqrt (symSlowSq U (U 6)) ^ 2 = symSlowSq U (U 6) :=
    Real.sq_sqrt (symSlowSq_nonneg hρ hpp.le)
  have hafas : alphaFX U ^ 2 + alphaSX U ^ 2 = 1 := alphaFX_sq_add_alphaSX_sq hρ hpp.le
  have hbyz : betaTransYX U ^ 2 + betaTransZX U ^ 2 = 1 := betaTransYX_sq_add_betaTransZX_sq U
  have hsgn2 : sgnNonneg (U 6) ^ 2 = 1 := sgnNonneg_sq (U 6)
  have hcomb_pos :
      (alphaFX U * Real.sqrt (symFastSq U (U 6))) ^ 2 +
        (alphaSX U * Real.sqrt (symSlowSq U (U 6))) ^ 2 = perpSoundSq U := by
    calc
      (alphaFX U * Real.sqrt (symFastSq U (U 6))) ^ 2 +
          (alphaSX U * Real.sqrt (symSlowSq U (U 6))) ^ 2
          = alphaF U (U 6) ^ 2 * symFastSq U (U 6) +
              alphaS U (U 6) ^ 2 * symSlowSq U (U 6) := by
            rw [mul_pow, mul_pow, hcf_sq, hcs_sq, alphaFX_def, alphaSX_def]
      _ = perpSoundSq U := alphaF_sq_cf_add_alphaS_sq_cs hρ hpp.le hBd
  rw [primRightEigX_mulVec] at hx
  have r0 : U 0 * (alphaFX U * (x 0 + x 9) + alphaSX U * (x 1 + x 8)) + x 4 = 0 :=
    congrFun hx 0
  have r1 :
      -(alphaFX U * Real.sqrt (symFastSq U (U 6)) * (x 0 - x 9) +
        alphaSX U * Real.sqrt (symSlowSq U (U 6)) * (x 1 - x 8)) = 0 := congrFun hx 1
  have r2 :
      betaTransYX U * (alphaSX U * Real.sqrt (symSlowSq U (U 6)) * sgnNonneg (U 6) * (x 0 - x 9) -
        alphaFX U * Real.sqrt (symFastSq U (U 6)) * sgnNonneg (U 6) * (x 1 - x 8)) +
        betaTransZX U * (x 6 - x 3) = 0 := congrFun hx 2
  have r3 :
      betaTransZX U * (alphaSX U * Real.sqrt (symSlowSq U (U 6)) * sgnNonneg (U 6) * (x 0 - x 9) -
        alphaFX U * Real.sqrt (symFastSq U (U 6)) * sgnNonneg (U 6) * (x 1 - x 8)) -
        betaTransYX U * (x 6 - x 3) = 0 := congrFun hx 3
  have r4 : U 4 * (alphaFX U * (x 0 + x 9) + alphaSX U * (x 1 + x 8)) + x 5 = 0 :=
    congrFun hx 4
  have r5 : U 0 * perpSoundSq U * (alphaFX U * (x 0 + x 9) + alphaSX U * (x 1 + x 8)) = 0 :=
    congrFun hx 5
  have r6 : -x 2 + x 7 = 0 := congrFun hx 6
  have r7 :
      betaTransYX U * (Real.sqrt (perpSoundSq U) * Real.sqrt (U 0) *
          (alphaSX U * (x 0 + x 9) - alphaFX U * (x 1 + x 8))) +
        betaTransZX U * (-(sgnNonneg (U 6) * Real.sqrt (U 0) * (x 3 + x 6))) = 0 := congrFun hx 7
  have r8 :
      betaTransZX U * (Real.sqrt (perpSoundSq U) * Real.sqrt (U 0) *
          (alphaSX U * (x 0 + x 9) - alphaFX U * (x 1 + x 8))) -
        betaTransYX U * (-(sgnNonneg (U 6) * Real.sqrt (U 0) * (x 3 + x 6))) = 0 := congrFun hx 8
  have r9 : x 2 + x 7 = 0 := congrFun hx 9
  have hx2 : x 2 = 0 := by linarith
  have hx7 : x 7 = 0 := by linarith
  have haf_sum : alphaFX U * (x 0 + x 9) + alphaSX U * (x 1 + x 8) = 0 :=
    (mul_eq_zero.mp r5).resolve_left (mul_ne_zero hρ.ne' ha2_pos.ne')
  have hx4 : x 4 = 0 := by linear_combination r0 - U 0 * haf_sum
  have hx5 : x 5 = 0 := by linear_combination r4 - U 4 * haf_sum
  have hbyz_ne : betaTransYX U ^ 2 + betaTransZX U ^ 2 ≠ 0 := by rw [hbyz]; norm_num
  obtain ⟨hdiff_sgn, hx36_diff⟩ := lin_elim_2x2 hbyz_ne r2 r3
  have hdiff1 :
      alphaSX U * Real.sqrt (symSlowSq U (U 6)) * (x 0 - x 9) -
        alphaFX U * Real.sqrt (symFastSq U (U 6)) * (x 1 - x 8) = 0 := by
    linear_combination sgnNonneg (U 6) * hdiff_sgn -
      (alphaSX U * Real.sqrt (symSlowSq U (U 6)) * (x 0 - x 9) -
        alphaFX U * Real.sqrt (symFastSq U (U 6)) * (x 1 - x 8)) * hsgn2
  have hdiff2 :
      alphaFX U * Real.sqrt (symFastSq U (U 6)) * (x 0 - x 9) +
        alphaSX U * Real.sqrt (symSlowSq U (U 6)) * (x 1 - x 8) = 0 := by
    linear_combination -r1
  obtain ⟨hx09_diff, hx18_diff⟩ :=
    lin_elim_2x2 (by rw [hcomb_pos]; exact ha2_pos.ne') hdiff2 hdiff1
  obtain ⟨hsum_asr, hsum_36_sgn⟩ := lin_elim_2x2 hbyz_ne r7 r8
  have has_sum : alphaSX U * (x 0 + x 9) - alphaFX U * (x 1 + x 8) = 0 :=
    (mul_eq_zero.mp hsum_asr).resolve_left (mul_ne_zero ha_pos.ne' hsr_pos.ne')
  have hsgn_ne : sgnNonneg (U 6) ≠ 0 := fun h ↦ by rw [h] at hsgn2; norm_num at hsgn2
  have hx36_sum : x 3 + x 6 = 0 := by
    have h1 : sgnNonneg (U 6) * Real.sqrt (U 0) * (x 3 + x 6) = 0 := by linarith
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hsgn_ne hsr_pos.ne')
  obtain ⟨hx09_sum, hx18_sum⟩ := lin_elim_2x2 (by rw [hafas]; norm_num) haf_sum has_sum
  ext i
  simp only [Pi.zero_apply]
  revert i
  refine forall_fin10 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith

/-- Invertibility (linear independence of columns) of `primRightEigX U` on `IsPositiveState U`. -/
theorem isUnit_primRightEigX {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    IsUnit (primRightEigX U) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hsub : primRightEigX U *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  exact sub_eq_zero.mp (primRightEigX_mulVec_eq_zero hpos hsub)

/-- Invertibility (linear independence of columns) of `primRightEigY U` on `IsPositiveState U`. -/
theorem isUnit_primRightEigY {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    IsUnit (primRightEigY U) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have hmul : ∀ z : Fin 10 → ℝ,
      primRightEigY U *ᵥ z = swapXY (primRightEigX (swapXY U) *ᵥ z) := by
    intro z
    ext i
    simp only [Matrix.mulVec, dotProduct, swapXY_apply, primRightEigY_entry_eq]
  have hu := Matrix.mulVec_injective_iff_isUnit.mpr
    (isUnit_primRightEigX (isPositiveState_swapXY hpos))
  apply hu
  apply swapXY_injective
  simpa only [hmul] using hxy

end PrimitiveEigenvectors

section ConservativeEigenvectors

/-- Conservative right eigenvector matrix $R^x = (\partial \mathbf{U} / \partial \mathbf{w})
R_{\mathbf{w}}^x$ in the $x$-direction (`cas-sc-main.tex:1579`). -/
noncomputable def consRightEigX (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  dUdW U * primRightEigX U

theorem consRightEigX_def (U : Fin 10 → ℝ) :
    consRightEigX U = dUdW U * primRightEigX U := by rfl

@[simp] theorem consRightEigX_apply (U : Fin 10 → ℝ) (i j : Fin 10) :
    consRightEigX U i j = (dUdW U * primRightEigX U) i j := by rfl

/-- Conservative right eigenvector matrix $R^y = (\partial \mathbf{U} / \partial \mathbf{w})
R_{\mathbf{w}}^y$ in the $y$-direction. -/
noncomputable def consRightEigY (U : Fin 10 → ℝ) : Matrix (Fin 10) (Fin 10) ℝ :=
  dUdW U * primRightEigY U

theorem consRightEigY_def (U : Fin 10 → ℝ) :
    consRightEigY U = dUdW U * primRightEigY U := by rfl

@[simp] theorem consRightEigY_apply (U : Fin 10 → ℝ) (i j : Fin 10) :
    consRightEigY U i j = (dUdW U * primRightEigY U) i j := by rfl

/-- Invertibility of the primitive-to-conservative Jacobian `dUdW U` when `U 0 ≠ 0`. -/
theorem isUnit_dUdW {U : Fin 10 → ℝ} (hρ : U 0 ≠ 0) : IsUnit (dUdW U) :=
  ⟨⟨dUdW U, dWdU U, dUdW_mul_dWdU hρ, dWdU_mul_dUdW hρ⟩, rfl⟩

/-- Invertibility of the conservative right eigenvector matrix `consRightEigX U` on
`IsPositiveState U`. -/
theorem isUnit_consRightEigX {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    IsUnit (consRightEigX U) := by
  rw [consRightEigX_def]
  exact (isUnit_dUdW (isPositiveState_iff.mp hpos).1.ne').mul (isUnit_primRightEigX hpos)

/-- Invertibility of the conservative right eigenvector matrix `consRightEigY U` on
`IsPositiveState U`. -/
theorem isUnit_consRightEigY {U : Fin 10 → ℝ} (hpos : IsPositiveState U) :
    IsUnit (consRightEigY U) := by
  rw [consRightEigY_def]
  exact (isUnit_dUdW (isPositiveState_iff.mp hpos).1.ne').mul (isUnit_primRightEigY hpos)

end ConservativeEigenvectors

end Papers.arxiv_2602_20757
