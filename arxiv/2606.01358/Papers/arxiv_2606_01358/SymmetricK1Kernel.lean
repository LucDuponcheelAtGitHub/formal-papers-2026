module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
public import Papers.arxiv_2606_01358.LinearizedOperator

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Papers.arxiv_2606_01358.CollisionalInvariants
import Papers.arxiv_2606_01358.DenominatorMinusBounds
import Papers.arxiv_2606_01358.KineticWaveProperties
import Papers.arxiv_2606_01358.NearestNeighborBranchCalculus
import Papers.arxiv_2606_01358.ResonantSets

/-!
# Symmetric Kernel Representation for $K_1$ and Source Discrepancy in `\eqref{chardonneret}`

Formalizes the exact symmetric integral kernel `fputK1SymKernel` of `fputLinearizedK1`, proves
symmetry, parity, measurability, the three complementary algebraic upper bounds
($\omega_0 \omega_1$, $\omega_0^2$, $\omega_1^2$), the $2$-to-$1$ branch change-of-variables
formula `(fputLinearizedK1 β γ g ξ₀ = ∫ ξ₁, fputK1SymKernel β γ ξ₀ ξ₁ * g ξ₁ ∂brillouinMeasure)`,
and the counterexample showing that the printed formula for $K_1$ in
`\eqref{chardonneret}` (`arXiv:2606.01358v1`, Section 8.3, line 2744) omits the multiplicity
factor of $2$, under standard Lean axioms.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local notation "μB" => brillouinMeasure
local instance instFactTwoPiPosSymK1 : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Symmetric Kernel `fputK1SymKernel` and Algebraic Bounds -/

section KernelProperties

/-- Exact symmetric kernel $K_1^{\mathrm{sym}}(\xi_0, \xi_1)$ of `fputLinearizedK1`, including
the $2$-to-$1$ branch multiplicity factor $2$ (corrected `\eqref{chardonneret}`, line 2744). -/
def fputK1SymKernel (β γ : ℝ) (ξ₀ ξ₁ : AddCircle (2 * Real.pi)) : ℝ :=
  let x₀ := toIcoTwoPi ξ₀; let x₁ := toIcoTwoPi ξ₁
  let ω₀ := fputDispersion ξ₀; let ω₁ := fputDispersion ξ₁
  let F := fputDenominatorMinus ξ₀ ξ₁
  if 0 < F ∧ ξ₀ ≠ 0 ∧ ξ₁ ≠ 0 then
    let p := ω₀ * ω₁ * Real.tan ((x₀ + x₁) / 4) ^ 2
    (2 / Real.sqrt F) * (ω₀ * ω₁ * p) / (β ^ 2 * p + β * γ * (ω₀ + ω₁) + γ ^ 2)
  else 0

theorem fputK1SymKernel_def (β γ : ℝ) (ξ₀ ξ₁ : AddCircle (2 * Real.pi)) :
    fputK1SymKernel β γ ξ₀ ξ₁ =
      let x₀ := toIcoTwoPi ξ₀; let x₁ := toIcoTwoPi ξ₁
      let ω₀ := fputDispersion ξ₀; let ω₁ := fputDispersion ξ₁
      let F := fputDenominatorMinus ξ₀ ξ₁
      if 0 < F ∧ ξ₀ ≠ 0 ∧ ξ₁ ≠ 0 then
        let p := ω₀ * ω₁ * Real.tan ((x₀ + x₁) / 4) ^ 2
        (2 / Real.sqrt F) * (ω₀ * ω₁ * p) / (β ^ 2 * p + β * γ * (ω₀ + ω₁) + γ ^ 2)
      else 0 := by rfl

theorem fputK1SymKernel_symm (β γ : ℝ) (ξ₀ ξ₁ : AddCircle (2 * Real.pi)) :
    fputK1SymKernel β γ ξ₀ ξ₁ = fputK1SymKernel β γ ξ₁ ξ₀ := by
  dsimp only [fputK1SymKernel]
  have hcond : (0 < fputDenominatorMinus ξ₀ ξ₁ ∧ ξ₀ ≠ 0 ∧ ξ₁ ≠ 0) ↔
      (0 < fputDenominatorMinus ξ₁ ξ₀ ∧ ξ₁ ≠ 0 ∧ ξ₀ ≠ 0) := by
    rw [fputDenominatorMinus_comm, and_comm (a := ξ₀ ≠ 0)]
  by_cases h1 : 0 < fputDenominatorMinus ξ₀ ξ₁ ∧ ξ₀ ≠ 0 ∧ ξ₁ ≠ 0
  · have h2 := hcond.1 h1
    rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
      fputDenominatorMinus_comm, add_comm (toIcoTwoPi ξ₀), mul_comm (fputDispersion ξ₀),
      add_comm (fputDispersion ξ₀)]
  · have h2 : ¬(0 < fputDenominatorMinus ξ₁ ξ₀ ∧ ξ₁ ≠ 0 ∧ ξ₀ ≠ 0) := fun h ↦ h1 (hcond.2 h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]

theorem fputK1SymKernel_nonneg {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (ξ₀ ξ₁ : AddCircle (2 * Real.pi)) : 0 ≤ fputK1SymKernel β γ ξ₀ ξ₁ := by
  dsimp only [fputK1SymKernel]
  split_ifs with h
  · have hω₀ := fputDispersion_nonneg ξ₀; have hω₁ := fputDispersion_nonneg ξ₁
    have hp : 0 ≤ fputDispersion ξ₀ * fputDispersion ξ₁ *
        Real.tan ((toIcoTwoPi ξ₀ + toIcoTwoPi ξ₁) / 4) ^ 2 := by positivity
    have hden : 0 < β ^ 2 * (fputDispersion ξ₀ * fputDispersion ξ₁ *
        Real.tan ((toIcoTwoPi ξ₀ + toIcoTwoPi ξ₁) / 4) ^ 2) +
        β * γ * (fputDispersion ξ₀ + fputDispersion ξ₁) + γ ^ 2 := by positivity
    positivity
  · exact le_rfl

theorem fputK1SymKernel_neg (β γ : ℝ) (ξ₀ ξ₁ : AddCircle (2 * Real.pi)) :
    fputK1SymKernel β γ (-ξ₀) (-ξ₁) = fputK1SymKernel β γ ξ₀ ξ₁ := by
  by_cases h₀ : ξ₀ = 0
  · subst h₀; simp [fputK1SymKernel]
  · by_cases h₁ : ξ₁ = 0
    · subst h₁; simp [fputK1SymKernel]
    · have hn₀ : -ξ₀ ≠ 0 := neg_ne_zero.2 h₀; have hn₁ : -ξ₁ ≠ 0 := neg_ne_zero.2 h₁
      have hx₀ : toIcoTwoPi (-ξ₀) = 2 * Real.pi - toIcoTwoPi ξ₀ := toIcoTwoPi_neg_of_ne_zero h₀
      have hx₁ : toIcoTwoPi (-ξ₁) = 2 * Real.pi - toIcoTwoPi ξ₁ := toIcoTwoPi_neg_of_ne_zero h₁
      have hF : fputDenominatorMinus (-ξ₀) (-ξ₁) = fputDenominatorMinus ξ₀ ξ₁ := by
        have h0_mem : toIcoTwoPi ξ₀ ∈ Ico 0 (2 * Real.pi) := toIcoTwoPi_mem_Ico ξ₀
        have h1_mem : toIcoTwoPi ξ₁ ∈ Ico 0 (2 * Real.pi) := toIcoTwoPi_mem_Ico ξ₁
        have hn0_mem : toIcoTwoPi (-ξ₀) ∈ Ico 0 (2 * Real.pi) := toIcoTwoPi_mem_Ico (-ξ₀)
        have hn1_mem : toIcoTwoPi (-ξ₁) ∈ Ico 0 (2 * Real.pi) := toIcoTwoPi_mem_Ico (-ξ₁)
        rw [← coe_toIcoTwoPi (-ξ₀), ← coe_toIcoTwoPi (-ξ₁),
          fputDenominatorMinus_eq_phiMinus hn0_mem hn1_mem, hx₀, hx₁, phiMinus_reflect,
          ← fputDenominatorMinus_eq_phiMinus h0_mem h1_mem, coe_toIcoTwoPi, coe_toIcoTwoPi]
      have htan : Real.tan ((toIcoTwoPi (-ξ₀) + toIcoTwoPi (-ξ₁)) / 4) ^ 2 =
          Real.tan ((toIcoTwoPi ξ₀ + toIcoTwoPi ξ₁) / 4) ^ 2 := by
        rw [hx₀, hx₁, show (2 * Real.pi - toIcoTwoPi ξ₀ + (2 * Real.pi - toIcoTwoPi ξ₁)) / 4 =
          Real.pi - (toIcoTwoPi ξ₀ + toIcoTwoPi ξ₁) / 4 by ring, Real.tan_pi_sub, neg_sq]
      dsimp only [fputK1SymKernel]
      simp only [hF, hn₀, hn₁, h₀, h₁, ne_eq, not_false_eq_true, and_self, and_true,
        fputDispersion_neg, htan]

theorem measurable_fputK1SymKernel (β γ : ℝ) :
    Measurable (Function.uncurry (fputK1SymKernel β γ)) := by
  have hx₀ : Measurable (fun p : T × T ↦ toIcoTwoPi p.1) :=
    measurable_toIcoTwoPi.comp measurable_fst
  have hx₁ : Measurable (fun p : T × T ↦ toIcoTwoPi p.2) :=
    measurable_toIcoTwoPi.comp measurable_snd
  have hω₀ : Measurable (fun p : T × T ↦ fputDispersion p.1) :=
    measurable_fputDispersion.comp measurable_fst
  have hω₁ : Measurable (fun p : T × T ↦ fputDispersion p.2) :=
    measurable_fputDispersion.comp measurable_snd
  have hF : Measurable (fun p : T × T ↦ fputDenominatorMinus p.1 p.2) := by
    rw [show (fun p : T × T ↦ fputDenominatorMinus p.1 p.2) = fun p ↦
        (Real.cos (toIcoTwoPi p.1 / 2) + Real.cos (toIcoTwoPi p.2 / 2)) ^ 2 -
          4 * Real.sin (toIcoTwoPi p.1 / 2) * Real.sin (toIcoTwoPi p.2 / 2) from
      funext fun p ↦ fputDenominatorMinus_def p.1 p.2]
    fun_prop
  have htan : Measurable (fun p : T × T ↦ Real.tan ((toIcoTwoPi p.1 + toIcoTwoPi p.2) / 4)) := by
    have : Measurable Real.tan := by rw [funext Real.tan_eq_sin_div_cos]; fun_prop
    exact this.comp ((hx₀.add hx₁).div_const 4)
  have hm_expr : Measurable (fun p : T × T ↦
      let pval := fputDispersion p.1 * fputDispersion p.2 *
        Real.tan ((toIcoTwoPi p.1 + toIcoTwoPi p.2) / 4) ^ 2
      (2 / Real.sqrt (fputDenominatorMinus p.1 p.2)) *
        (fputDispersion p.1 * fputDispersion p.2 * pval) /
        (β ^ 2 * pval + β * γ * (fputDispersion p.1 + fputDispersion p.2) + γ ^ 2)) := by
    have hpval : Measurable (fun p : T × T ↦
        fputDispersion p.1 * fputDispersion p.2 *
          Real.tan ((toIcoTwoPi p.1 + toIcoTwoPi p.2) / 4) ^ 2) :=
      (hω₀.mul hω₁).mul (htan.pow_const 2)
    have hsqrt : Measurable (fun p : T × T ↦ Real.sqrt (fputDenominatorMinus p.1 p.2)) := hF.sqrt
    exact (((measurable_const.div hsqrt).mul ((hω₀.mul hω₁).mul hpval)).div
      (((measurable_const.mul hpval).add (measurable_const.mul (hω₀.add hω₁))).add
        measurable_const))
  have hm_set : MeasurableSet {p : T × T |
      0 < fputDenominatorMinus p.1 p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0} :=
    (measurableSet_lt measurable_const hF).inter
      (((measurable_fst (measurableSet_singleton (0 : T))).compl).inter
        (measurable_snd (measurableSet_singleton (0 : T))).compl)
  exact Measurable.ite hm_set hm_expr measurable_const

private lemma phiMinus_cos_sin_half_identity (x₀ x₁ : ℝ) :
    let a := Real.cos ((x₀ + x₁) / 4); let b := Real.sin ((x₀ + x₁) / 4)
    let u := Real.cos ((x₀ - x₁) / 4); let v := Real.sin ((x₀ - x₁) / 4)
    Real.sin (x₀ / 2) = b * u + a * v ∧ Real.sin (x₁ / 2) = b * u - a * v ∧
      phiMinus x₀ x₁ = 4 * (a ^ 2 - b ^ 2 * u ^ 2) := by
  intro a b u v
  have hs0 : Real.sin (x₀ / 2) = b * u + a * v := by
    rw [show x₀ / 2 = (x₀ + x₁) / 4 + (x₀ - x₁) / 4 by ring, Real.sin_add]
  have hs1 : Real.sin (x₁ / 2) = b * u - a * v := by
    rw [show x₁ / 2 = (x₀ + x₁) / 4 - (x₀ - x₁) / 4 by ring, Real.sin_sub]
  have hc01 : Real.cos (x₀ / 2) + Real.cos (x₁ / 2) = 2 * a * u := by
    rw [show x₀ / 2 = (x₀ + x₁) / 4 + (x₀ - x₁) / 4 by ring,
      show x₁ / 2 = (x₀ + x₁) / 4 - (x₀ - x₁) / 4 by ring, Real.cos_add, Real.cos_sub]
    ring
  have huv : u ^ 2 + v ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  refine ⟨hs0, hs1, ?_⟩
  rw [phiMinus_def, hs0, hs1, hc01]
  linear_combination 4 * a ^ 2 * huv

private lemma fput_k1_p_algebraic_bounds {ξ₀ ξ₁ : T}
    (hF : 0 < fputDenominatorMinus ξ₀ ξ₁) (_h₀ : ξ₀ ≠ 0) (_h₁ : ξ₁ ≠ 0) :
    let p := fputDispersion ξ₀ * fputDispersion ξ₁ *
      Real.tan ((toIcoTwoPi ξ₀ + toIcoTwoPi ξ₁) / 4) ^ 2
    p ≤ 1 ∧ fputDispersion ξ₁ * p ≤ 4 * fputDispersion ξ₀ ∧
      fputDispersion ξ₀ * p ≤ 4 * fputDispersion ξ₁ := by
  intro p
  set x₀ := toIcoTwoPi ξ₀; set x₁ := toIcoTwoPi ξ₁
  set a := Real.cos ((x₀ + x₁) / 4); set b := Real.sin ((x₀ + x₁) / 4)
  set u := Real.cos ((x₀ - x₁) / 4); set v := Real.sin ((x₀ - x₁) / 4)
  obtain ⟨hs0, hs1, hphi⟩ := phiMinus_cos_sin_half_identity x₀ x₁
  have hF_eq : fputDenominatorMinus ξ₀ ξ₁ = phiMinus x₀ x₁ := by
    conv_lhs => rw [← coe_toIcoTwoPi ξ₀, ← coe_toIcoTwoPi ξ₁]
    exact fputDenominatorMinus_eq_phiMinus (toIcoTwoPi_mem_Ico ξ₀) (toIcoTwoPi_mem_Ico ξ₁)
  have ha2 : b ^ 2 * u ^ 2 < a ^ 2 := by linarith
  have ha_ne : a ≠ 0 := fun h ↦ by nlinarith [sq_nonneg (b * u)]
  have hbu_abs : |b * u / a| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 ha_ne), ← sq_le_sq, mul_pow]
    exact ha2.le
  have hω₀ : fputDispersion ξ₀ = b * u + a * v := by
    rw [fputDispersion_eq_sin_half, hs0]
  have hω₁ : fputDispersion ξ₁ = b * u - a * v := by
    rw [fputDispersion_eq_sin_half, hs1]
  have hp_eq : p = b ^ 2 * ((b * u / a) ^ 2 - v ^ 2) := by
    change fputDispersion ξ₀ * fputDispersion ξ₁ * Real.tan ((x₀ + x₁) / 4) ^ 2 = _
    rw [hω₀, hω₁, Real.tan_eq_sin_div_cos]
    change (b * u + a * v) * (b * u - a * v) * (b / a) ^ 2 = _
    field_simp [ha_ne]; ring
  have hp_le : p ≤ 1 := by
    rw [hp_eq]
    have hb1 : b ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hbu2 : (b * u / a) ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hbu_abs 2).trans_eq (one_pow 2)
    have h1 : (b * u / a) ^ 2 - v ^ 2 ≤ 1 := by nlinarith [sq_nonneg v]
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg b)).trans (by nlinarith [sq_nonneg b])
  have hω₀_nn := fputDispersion_nonneg ξ₀
  have hω₁_nn := fputDispersion_nonneg ξ₁
  have h_b1 : |b| ≤ 1 := Real.abs_sin_le_one _
  have h_v1 : |v| ≤ 1 := Real.abs_sin_le_one _
  have hright : fputDispersion ξ₁ * p ≤ 4 * fputDispersion ξ₀ := by
    have h1 : |fputDispersion ξ₁ * (b / a)| ≤ 2 := by
      rw [hω₁, show (b * u - a * v) * (b / a) = b * (b * u / a) - b * v by
        field_simp [ha_ne]]
      calc |b * (b * u / a) - b * v|
          ≤ |b * (b * u / a)| + |b * v| := abs_sub _ _
        _ = |b| * |b * u / a| + |b| * |v| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 + 1 * 1 := add_le_add (mul_le_mul h_b1 hbu_abs (abs_nonneg _) zero_le_one)
            (mul_le_mul h_b1 h_v1 (abs_nonneg _) zero_le_one)
        _ = 2 := by norm_num
    have hsq : (fputDispersion ξ₁ * (b / a)) ^ 2 ≤ 4 := by
      calc (fputDispersion ξ₁ * (b / a)) ^ 2 = |fputDispersion ξ₁ * (b / a)| ^ 2 := (sq_abs _).symm
        _ ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 4 := by norm_num
    calc fputDispersion ξ₁ * p
        = fputDispersion ξ₀ * (fputDispersion ξ₁ * (b / a)) ^ 2 := by
          change fputDispersion ξ₁ * (fputDispersion ξ₀ * fputDispersion ξ₁ *
            Real.tan ((x₀ + x₁) / 4) ^ 2) = _
          rw [Real.tan_eq_sin_div_cos]; ring
      _ ≤ fputDispersion ξ₀ * 4 := mul_le_mul_of_nonneg_left hsq hω₀_nn
      _ = 4 * fputDispersion ξ₀ := by ring
  have hleft : fputDispersion ξ₀ * p ≤ 4 * fputDispersion ξ₁ := by
    have h1 : |fputDispersion ξ₀ * (b / a)| ≤ 2 := by
      rw [hω₀, show (b * u + a * v) * (b / a) = b * (b * u / a) + b * v by
        field_simp [ha_ne]]
      calc |b * (b * u / a) + b * v|
          ≤ |b * (b * u / a)| + |b * v| := abs_add_le _ _
        _ = |b| * |b * u / a| + |b| * |v| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 + 1 * 1 := add_le_add (mul_le_mul h_b1 hbu_abs (abs_nonneg _) zero_le_one)
            (mul_le_mul h_b1 h_v1 (abs_nonneg _) zero_le_one)
        _ = 2 := by norm_num
    have hsq : (fputDispersion ξ₀ * (b / a)) ^ 2 ≤ 4 := by
      calc (fputDispersion ξ₀ * (b / a)) ^ 2 = |fputDispersion ξ₀ * (b / a)| ^ 2 := (sq_abs _).symm
        _ ≤ 2 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 4 := by norm_num
    calc fputDispersion ξ₀ * p
        = fputDispersion ξ₁ * (fputDispersion ξ₀ * (b / a)) ^ 2 := by
          change fputDispersion ξ₀ * (fputDispersion ξ₀ * fputDispersion ξ₁ *
            Real.tan ((x₀ + x₁) / 4) ^ 2) = _
          rw [Real.tan_eq_sin_div_cos]; ring
      _ ≤ fputDispersion ξ₁ * 4 := mul_le_mul_of_nonneg_left hsq hω₁_nn
      _ = 4 * fputDispersion ξ₁ := by ring
  exact ⟨hp_le, hright, hleft⟩

/-- Three complementary upper bounds on `fputK1SymKernel` for $\beta \ge 0, \gamma > 0$:
(1) $\lesssim \omega_0 \omega_1 / \sqrt{F^-}$,
(2) $\lesssim \omega_0^2 / \sqrt{F^-}$,
(3) $\lesssim \omega_1^2 / \sqrt{F^-}$. -/
theorem fputK1SymKernel_bounds {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (ξ₀ ξ₁ : AddCircle (2 * Real.pi)) :
    (0 < fputDenominatorMinus ξ₀ ξ₁ ∧ ξ₀ ≠ 0 ∧ ξ₁ ≠ 0 →
      fputK1SymKernel β γ ξ₀ ξ₁ ≤
        (2 / γ ^ 2) * (fputDispersion ξ₀ * fputDispersion ξ₁) /
          Real.sqrt (fputDenominatorMinus ξ₀ ξ₁) ∧
      fputK1SymKernel β γ ξ₀ ξ₁ ≤
        (8 / γ ^ 2) * fputDispersion ξ₀ ^ 2 / Real.sqrt (fputDenominatorMinus ξ₀ ξ₁) ∧
      fputK1SymKernel β γ ξ₀ ξ₁ ≤
        (8 / γ ^ 2) * fputDispersion ξ₁ ^ 2 / Real.sqrt (fputDenominatorMinus ξ₀ ξ₁)) ∧
      (¬ (0 < fputDenominatorMinus ξ₀ ξ₁ ∧ ξ₀ ≠ 0 ∧ ξ₁ ≠ 0) →
        fputK1SymKernel β γ ξ₀ ξ₁ = 0) := by
  refine ⟨fun ⟨hF, h₀, h₁⟩ ↦ ?_, fun hn ↦ ?_⟩
  · dsimp only [fputK1SymKernel]; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hF, h₀, h₁⟩)]
    obtain ⟨hp1, hpr, hpl⟩ := fput_k1_p_algebraic_bounds hF h₀ h₁
    set ω₀ := fputDispersion ξ₀; set ω₁ := fputDispersion ξ₁
    set p := ω₀ * ω₁ * Real.tan ((toIcoTwoPi ξ₀ + toIcoTwoPi ξ₁) / 4) ^ 2
    have hω₀ := fputDispersion_nonneg ξ₀; have hω₁ := fputDispersion_nonneg ξ₁
    have hp_nn : 0 ≤ p := by positivity
    have hden_ge : γ ^ 2 ≤ β ^ 2 * p + β * γ * (ω₀ + ω₁) + γ ^ 2 := by
      have h1 : 0 ≤ β ^ 2 * p + β * γ * (ω₀ + ω₁) := by positivity
      linarith
    have hrt : 0 < Real.sqrt (fputDenominatorMinus ξ₀ ξ₁) := Real.sqrt_pos.2 hF
    have hstep : (2 / Real.sqrt (fputDenominatorMinus ξ₀ ξ₁)) * (ω₀ * ω₁ * p) /
        (β ^ 2 * p + β * γ * (ω₀ + ω₁) + γ ^ 2) ≤
        (2 / γ ^ 2) * (ω₀ * ω₁ * p) / Real.sqrt (fputDenominatorMinus ξ₀ ξ₁) := by
      have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ ω₀ * ω₁ * p) (sq_pos_of_pos hγ)
        hden_ge
      calc (2 / Real.sqrt (fputDenominatorMinus ξ₀ ξ₁)) * (ω₀ * ω₁ * p) /
            (β ^ 2 * p + β * γ * (ω₀ + ω₁) + γ ^ 2)
          = (2 / Real.sqrt (fputDenominatorMinus ξ₀ ξ₁)) *
              (ω₀ * ω₁ * p / (β ^ 2 * p + β * γ * (ω₀ + ω₁) + γ ^ 2)) := by ring
        _ ≤ (2 / Real.sqrt (fputDenominatorMinus ξ₀ ξ₁)) * (ω₀ * ω₁ * p / γ ^ 2) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (2 / γ ^ 2) * (ω₀ * ω₁ * p) / Real.sqrt (fputDenominatorMinus ξ₀ ξ₁) := by ring
    refine ⟨hstep.trans ?_, hstep.trans ?_, hstep.trans ?_⟩
    · refine div_le_div_of_nonneg_right ?_ hrt.le
      calc (2 / γ ^ 2) * (ω₀ * ω₁ * p) ≤ (2 / γ ^ 2) * (ω₀ * ω₁ * 1) := by gcongr
        _ = (2 / γ ^ 2) * (ω₀ * ω₁) := by ring
    · refine div_le_div_of_nonneg_right ?_ hrt.le
      calc (2 / γ ^ 2) * (ω₀ * ω₁ * p) = (2 / γ ^ 2) * (ω₀ * (ω₁ * p)) := by ring
        _ ≤ (2 / γ ^ 2) * (ω₀ * (4 * ω₀)) := by gcongr
        _ = (8 / γ ^ 2) * ω₀ ^ 2 := by ring
    · refine div_le_div_of_nonneg_right ?_ hrt.le
      calc (2 / γ ^ 2) * (ω₀ * ω₁ * p) = (2 / γ ^ 2) * (ω₁ * (ω₀ * p)) := by ring
        _ ≤ (2 / γ ^ 2) * (ω₁ * (4 * ω₁)) := by gcongr
        _ = (8 / γ ^ 2) * ω₁ ^ 2 := by ring
  · dsimp only [fputK1SymKernel]; rw [ite_eq_right_of_eq_false _ _ (eq_false hn)]

end KernelProperties

/-! ### 2. Exact $2$-to-$1$ Representation of `fputLinearizedK1` and Kernel Counterexample -/

section BranchRepresentation

private lemma branch_gt_continuousOn {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 (2 * Real.pi)) :
    ContinuousOn (fun x₂ ↦ fputBranchGt x₀ x₂ + 2 * Real.pi) (Icc 0 x₀) := by
  intro x₂ hx₂
  have hsub : Real.cos ((x₀ - x₂) / 4) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx₀.1, Real.pi_pos, hx₂.2],
      by linarith [hx₂.1, hx₀.2]⟩).ne'
  have htan : ContinuousAt (fun y : ℝ ↦ Real.tan ((x₀ - y) / 4)) x₂ := by
    rw [show (fun y : ℝ ↦ Real.tan ((x₀ - y) / 4)) =
        fun y ↦ Real.sin ((x₀ - y) / 4) / Real.cos ((x₀ - y) / 4) from
      funext fun y ↦ Real.tan_eq_sin_div_cos _]
    exact (Real.continuous_sin.continuousAt.comp
      (((continuousAt_const (x := x₂) (y := x₀)).sub continuousAt_id).div_const 4)).div
      (Real.continuous_cos.continuousAt.comp
        (((continuousAt_const (x := x₂) (y := x₀)).sub continuousAt_id).div_const 4)) hsub
  have hcosB : ContinuousAt (fun y : ℝ ↦ Real.cos ((x₀ + y) / 4)) x₂ :=
    ContinuousAt.comp (g := Real.cos) (f := fun y : ℝ ↦ (x₀ + y) / 4)
      Real.continuous_cos.continuousAt
      (((continuousAt_const (x := x₂) (y := x₀)).add continuousAt_id).div_const 4)
  have hbr : ContinuousAt (fputBranchGt x₀) x₂ := by
    rw [show fputBranchGt x₀ = fun y ↦ (y - x₀) / 2 +
        2 * Real.arcsin (Real.tan ((x₀ - y) / 4) * Real.cos ((x₀ + y) / 4)) from
      funext (fputBranchGt_def x₀)]
    exact ((continuousAt_id.sub (continuousAt_const (x := x₂) (y := x₀))).div_const 2).add
      (continuousAt_const.mul (Real.continuous_arcsin.continuousAt.comp (htan.mul hcosB)))
  exact (hbr.add continuousAt_const).continuousWithinAt

private lemma branch_gt_partition_images {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 (2 * Real.pi)) :
    let ξ₁ : ℝ → ℝ := fun x₂ ↦ fputBranchGt x₀ x₂ + 2 * Real.pi
    ∃ x₁' x₁'' x₂Star : ℝ,
      0 < x₁' ∧ x₁' < 2 * Real.pi - x₀ ∧ 2 * Real.pi - x₀ < x₁'' ∧ x₁'' < 2 * Real.pi ∧
      x₂Star ∈ Ioo 0 x₀ ∧
      (∀ x₂ ∈ Ioo 0 x₀, HasDerivAt ξ₁ (deriv ξ₁ x₂) x₂ ∧
        |deriv ξ₁ x₂| * Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)) =
          Real.sqrt (phiMinus x₀ (ξ₁ x₂)) ∧
        fputResonantMap (x₀ : T) (x₂ : T) = (ξ₁ x₂ : T)) ∧
      (∀ x₂ ∈ Ioo 0 x₂Star, deriv ξ₁ x₂ < 0 ∧ 0 < phiMinus x₀ (ξ₁ x₂) ∧
        ξ₁ x₂ ∈ Ioo x₁'' (2 * Real.pi)) ∧
      (∀ x₂ ∈ Ioo x₂Star x₀, 0 < deriv ξ₁ x₂ ∧ 0 < phiMinus x₀ (ξ₁ x₂) ∧
        ξ₁ x₂ ∈ Ioo x₁'' (2 * Real.pi)) ∧
      InjOn ξ₁ (Ioo 0 x₂Star) ∧ InjOn ξ₁ (Ioo x₂Star x₀) ∧
      ξ₁ '' Ioo 0 x₂Star = Ioo x₁'' (2 * Real.pi) ∧
      ξ₁ '' Ioo x₂Star x₀ = Ioo x₁'' (2 * Real.pi) ∧
      phiMinus x₀ x₁'' = 0 ∧ (∀ x₁ ∈ Ioo x₁' x₁'', phiMinus x₀ x₁ < 0) ∧
      (∀ x₁ ∈ Ioc x₁'' (2 * Real.pi), 0 < phiMinus x₀ x₁) := by
  intro ξ₁
  obtain ⟨x₁', x₁'', hx1', hx1'm, hmx1'', hx1'', _, hz1'', _, _, hneg_phi, hpos_phi2, _⟩ :=
    phiMinus_roots_and_lower_bound hx₀
  obtain ⟨x₂Star, hx₂S, hgen, hneg, hpos, hinj₁, hinj₂⟩ := branch_gt_partition hx₀
  have hcont := branch_gt_continuousOn hx₀
  have hξ0 : ξ₁ 0 = 2 * Real.pi := by
    dsimp only [ξ₁]; rw [fputBranchGt_def, zero_sub, sub_zero, add_zero, Real.tan_eq_sin_div_cos,
      div_mul_cancel₀ _ (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx₀.1, Real.pi_pos],
        by linarith [hx₀.2]⟩).ne',
      Real.arcsin_sin (by linarith [hx₀.1, Real.pi_pos]) (by linarith [hx₀.2])]
    ring
  have hξx₀ : ξ₁ x₀ = 2 * Real.pi := by dsimp only [ξ₁]; simp [fputBranchGt_def]
  have hmem_gt_m : ∀ x₂ ∈ Ioo 0 x₀, 2 * Real.pi - x₀ < ξ₁ x₂ ∧ ξ₁ x₂ < 2 * Real.pi :=
    fun x₂ hx₂ ↦ by
      have hb := fputBranchGt_bounds_on_triangle hx₂.1 hx₂.2 hx₀.2
      exact ⟨by dsimp only [ξ₁]; linarith [hb.2.1, hx₂.1], hb.1.2⟩
  have hderiv0 : deriv ξ₁ x₂Star = 0 := by
    have hhd := (hgen x₂Star hx₂S).1
    have hle0 : deriv ξ₁ x₂Star ≤ 0 := by
      have hanti : StrictAntiOn ξ₁ (Ioc 0 x₂Star) :=
        strictAntiOn_of_deriv_neg (convex_Ioc 0 x₂Star) (fun x hx ↦
          (hgen x ⟨hx.1, hx.2.trans_lt hx₂S.2⟩).1.continuousAt.continuousWithinAt)
          fun x hx ↦ (hneg x (by simpa [interior_Ioc] using hx)).1
      have hle_seq : ∀ n : ℕ, (ξ₁ (x₂Star - (x₂Star / 2) / (n + 1)) - ξ₁ x₂Star) /
          (-((x₂Star / 2) / (n + 1))) ≤ 0 := fun n ↦ by
        have hxS : 0 < x₂Star := hx₂S.1
        have hstep : 0 < (x₂Star / 2) / ((n : ℝ) + 1) := by positivity
        have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_pos n
        have hle_d : (x₂Star / 2) / (n + 1) ≤ x₂Star / 2 :=
          div_le_self (by linarith [hx₂S.1]) h1n
        have hmem : x₂Star - (x₂Star / 2) / (n + 1) ∈ Ioc 0 x₂Star :=
          ⟨by linarith [hx₂S.1], by linarith⟩
        have hgt := hanti hmem ⟨hx₂S.1, le_rfl⟩ (by linarith)
        exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have htend_nat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_mono (fun n : ℕ ↦ show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
          tendsto_natCast_atTop_atTop
      have htend : Tendsto (fun n : ℕ ↦
          (ξ₁ (x₂Star - (x₂Star / 2) / (n + 1)) - ξ₁ x₂Star) /
            (-((x₂Star / 2) / (n + 1)))) atTop (𝓝 (deriv ξ₁ x₂Star)) := by
        have hslope := hasDerivAt_iff_tendsto_slope.1 hhd
        have harg : Tendsto (fun n : ℕ ↦ x₂Star - (x₂Star / 2) / (n + 1)) atTop (𝓝[≠] x₂Star) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
            simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop htend_nat))
            (Eventually.of_forall fun n ↦ by
              have hxS : 0 < x₂Star := hx₂S.1
              have hposn : 0 < (x₂Star / 2) / ((n : ℝ) + 1) := by positivity
              exact ne_of_lt (by linarith))
        refine (hslope.comp harg).congr (fun n ↦ ?_)
        dsimp only [Function.comp_apply, ξ₁]
        rw [slope_def_field, sub_sub_cancel_left]
      exact le_of_tendsto htend (Eventually.of_forall hle_seq)
    have hge0 : 0 ≤ deriv ξ₁ x₂Star := by
      have hmono : StrictMonoOn ξ₁ (Ico x₂Star x₀) :=
        strictMonoOn_of_deriv_pos (convex_Ico x₂Star x₀) (fun x hx ↦
          (hgen x ⟨hx₂S.1.trans_le hx.1, hx.2⟩).1.continuousAt.continuousWithinAt)
          fun x hx ↦ (hpos x (by simpa [interior_Ico] using hx)).1
      have hge_seq : ∀ n : ℕ, 0 ≤ (ξ₁ (x₂Star + ((x₀ - x₂Star) / 2) / (n + 1)) - ξ₁ x₂Star) /
          (((x₀ - x₂Star) / 2) / (n + 1)) := fun n ↦ by
        have hstep : 0 < ((x₀ - x₂Star) / 2) / ((n : ℝ) + 1) := by
          have : 0 < (x₀ - x₂Star) / 2 := by linarith [hx₂S.2]
          positivity
        have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_pos n
        have hd : ((x₀ - x₂Star) / 2) / (n + 1) ≤ (x₀ - x₂Star) / 2 :=
          div_le_self (by linarith [hx₂S.2]) h1n
        have hmem : x₂Star + ((x₀ - x₂Star) / 2) / (n + 1) ∈ Ico x₂Star x₀ :=
          ⟨by linarith, by linarith [hx₂S.2]⟩
        have hgt := hmono ⟨le_rfl, hx₂S.2⟩ hmem (by linarith)
        exact div_nonneg (by linarith) hstep.le
      have htend_nat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_mono (fun n : ℕ ↦ show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
          tendsto_natCast_atTop_atTop
      have htend : Tendsto (fun n : ℕ ↦
          (ξ₁ (x₂Star + ((x₀ - x₂Star) / 2) / (n + 1)) - ξ₁ x₂Star) /
            (((x₀ - x₂Star) / 2) / (n + 1))) atTop (𝓝 (deriv ξ₁ x₂Star)) := by
        have hslope := hasDerivAt_iff_tendsto_slope.1 hhd
        have harg : Tendsto (fun n : ℕ ↦ x₂Star + ((x₀ - x₂Star) / 2) / (n + 1)) atTop
            (𝓝[≠] x₂Star) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by
            simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop htend_nat))
            (Eventually.of_forall fun n ↦ by
              have hposn : 0 < ((x₀ - x₂Star) / 2) / ((n : ℝ) + 1) := by
                have : 0 < (x₀ - x₂Star) / 2 := by linarith [hx₂S.2]
                positivity
              exact ne_of_gt (by linarith))
        refine (hslope.comp harg).congr (fun n ↦ ?_)
        dsimp only [Function.comp_apply, ξ₁]
        rw [slope_def_field, add_sub_cancel_left]
      exact ge_of_tendsto htend (Eventually.of_forall hge_seq)
    exact le_antisymm hle0 hge0
  have hξStar : ξ₁ x₂Star = x₁'' := by
    have hsqrt0 := (hgen x₂Star hx₂S).2.1
    rw [hderiv0, abs_zero, zero_mul] at hsqrt0
    have hle_phi : phiMinus x₀ (ξ₁ x₂Star) ≤ 0 := by
      by_contra hlt; push Not at hlt
      exact (Real.sqrt_pos.2 hlt).ne' hsqrt0.symm
    have hge_phi : 0 ≤ phiMinus x₀ (ξ₁ x₂Star) := by
      have hc_phi : ContinuousAt (fun x₂ ↦ phiMinus x₀ (ξ₁ x₂)) x₂Star :=
        (continuous_phiMinus x₀).continuousAt.comp (hgen x₂Star hx₂S).1.continuousAt
      have htend_nat : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_atTop_mono (fun n : ℕ ↦ show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
          tendsto_natCast_atTop_atTop
      have harg : Tendsto (fun n : ℕ ↦ x₂Star - (x₂Star / 2) / (n + 1)) atTop (𝓝 x₂Star) := by
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop htend_nat)
      refine ge_of_tendsto (hc_phi.tendsto.comp harg) (Eventually.of_forall fun n ↦ ?_)
      have hxS : 0 < x₂Star := hx₂S.1
      have hstep : 0 < (x₂Star / 2) / ((n : ℝ) + 1) := by positivity
      have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_pos n
      have hd : (x₂Star / 2) / (n + 1) ≤ x₂Star / 2 :=
        div_le_self (by linarith [hx₂S.1]) h1n
      exact (hneg _ ⟨by linarith [hx₂S.1], by linarith⟩).2.le
    have hmem_gt := hmem_gt_m x₂Star hx₂S
    rcases lt_trichotomy (ξ₁ x₂Star) x₁'' with hlt | heq | hgt
    · linarith [hneg_phi (ξ₁ x₂Star) ⟨hx1'm.trans hmem_gt.1, hlt⟩]
    · exact heq
    · linarith [hpos_phi2 (ξ₁ x₂Star) ⟨hgt, hmem_gt.2.le⟩]
  have hanti_Icc : StrictAntiOn ξ₁ (Icc 0 x₂Star) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 x₂Star)
      (hcont.mono (Icc_subset_Icc_right hx₂S.2.le)) fun x hx ↦ by
        rw [interior_Icc] at hx; exact (hneg x hx).1
  have hmono_Icc : StrictMonoOn ξ₁ (Icc x₂Star x₀) :=
    strictMonoOn_of_deriv_pos (convex_Icc x₂Star x₀)
      (hcont.mono (Icc_subset_Icc_left hx₂S.1.le)) fun x hx ↦ by
        rw [interior_Icc] at hx; exact (hpos x hx).1
  have himg₁ : ξ₁ '' Ioo 0 x₂Star = Ioo x₁'' (2 * Real.pi) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hξStar ▸ hanti_Icc ⟨hx.1.le, hx.2.le⟩ ⟨hx₂S.1.le, le_rfl⟩ hx.2,
        hξ0 ▸ hanti_Icc ⟨le_rfl, hx₂S.1.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1⟩
    · intro hy
      obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc' hx₂S.1.le
        (hcont.mono (Icc_subset_Icc_right hx₂S.2.le))
        (show y ∈ Icc (ξ₁ x₂Star) (ξ₁ 0) by rw [hξStar, hξ0]; exact ⟨hy.1.le, hy.2.le⟩)
      refine ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ ?_, lt_of_le_of_ne hx.2 fun h ↦ ?_⟩, hxy⟩
      · change ξ₁ x = y at hxy; rw [← h, hξ0] at hxy; linarith [hy.2]
      · change ξ₁ x = y at hxy; rw [h, hξStar] at hxy; linarith [hy.1]
  have himg₂ : ξ₁ '' Ioo x₂Star x₀ = Ioo x₁'' (2 * Real.pi) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hξStar ▸ hmono_Icc ⟨le_rfl, hx₂S.2.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1,
        hξx₀ ▸ hmono_Icc ⟨hx.1.le, hx.2.le⟩ ⟨hx₂S.2.le, le_rfl⟩ hx.2⟩
    · intro hy
      obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hx₂S.2.le
        (hcont.mono (Icc_subset_Icc_left hx₂S.1.le))
        (show y ∈ Icc (ξ₁ x₂Star) (ξ₁ x₀) by rw [hξStar, hξx₀]; exact ⟨hy.1.le, hy.2.le⟩)
      refine ⟨x, ⟨lt_of_le_of_ne hx.1 fun h ↦ ?_, lt_of_le_of_ne hx.2 fun h ↦ ?_⟩, hxy⟩
      · change ξ₁ x = y at hxy; rw [← h, hξStar] at hxy; linarith [hy.1]
      · change ξ₁ x = y at hxy; rw [h, hξx₀] at hxy; linarith [hy.2]
  refine ⟨x₁', x₁'', x₂Star, hx1', hx1'm, hmx1'', hx1'', hx₂S,
    fun x₂ hx₂ ↦ ⟨(hgen x₂ hx₂).1, (hgen x₂ hx₂).2.1, (hgen x₂ hx₂).2.2.2⟩,
    fun x₂ hx₂ ↦ ⟨(hneg x₂ hx₂).1, (hneg x₂ hx₂).2, himg₁ ▸ mem_image_of_mem _ hx₂⟩,
    fun x₂ hx₂ ↦ ⟨(hpos x₂ hx₂).1, (hpos x₂ hx₂).2, himg₂ ▸ mem_image_of_mem _ hx₂⟩,
    hinj₁, hinj₂, himg₁, himg₂, hz1'', hneg_phi, hpos_phi2⟩

private lemma fput_disp_mul_eq_tan_sq {x₀ x₁ x₂ x₃ : ℝ}
    (_hx₀ : x₀ ∈ Ioo 0 (2 * Real.pi)) (_hx₁ : x₁ ∈ Ioo 0 (2 * Real.pi))
    (_hx₂ : x₂ ∈ Ioo 0 (2 * Real.pi)) (_hx₃ : x₃ ∈ Ioo 0 (2 * Real.pi))
    (hmom : x₀ + x₁ = x₂ + x₃ + 2 * Real.pi)
    (hen : Real.sin (x₀ / 2) + Real.sin (x₁ / 2) = Real.sin (x₂ / 2) + Real.sin (x₃ / 2))
    (hphi : 0 < phiMinus x₀ x₁) :
    Real.sin (x₂ / 2) * Real.sin (x₃ / 2) =
      Real.sin (x₀ / 2) * Real.sin (x₁ / 2) * Real.tan ((x₀ + x₁) / 4) ^ 2 := by
  set s₀ := Real.sin (x₀ / 2); set c₀ := Real.cos (x₀ / 2)
  set s₁ := Real.sin (x₁ / 2); set c₁ := Real.cos (x₁ / 2)
  set s₂ := Real.sin (x₂ / 2); set c₂ := Real.cos (x₂ / 2)
  set s₃ := Real.sin (x₃ / 2); set c₃ := Real.cos (x₃ / 2)
  set A := (x₀ + x₁) / 4
  have hcos_sum : c₀ * c₁ - s₀ * s₁ = -(c₂ * c₃ - s₂ * s₃) := by
    have h := congrArg Real.cos (show (x₀ + x₁) / 2 = (x₂ + x₃) / 2 + Real.pi by linarith)
    rw [Real.cos_add_pi, show (x₀ + x₁) / 2 = x₀ / 2 + x₁ / 2 by ring,
      show (x₂ + x₃) / 2 = x₂ / 2 + x₃ / 2 by ring, Real.cos_add, Real.cos_add] at h
    exact h
  have hcA_ne : Real.cos A ≠ 0 := by
    obtain ⟨_, _, hp⟩ := phiMinus_cos_sin_half_identity x₀ x₁
    change phiMinus x₀ x₁ = 4 * (Real.cos A ^ 2 - Real.sin A ^ 2 *
      Real.cos ((x₀ - x₁) / 4) ^ 2) at hp
    intro h0; rw [h0, zero_pow two_ne_zero, zero_sub] at hp
    nlinarith [sq_nonneg (Real.sin A * Real.cos ((x₀ - x₁) / 4))]
  have hcos2A : c₀ * c₁ - s₀ * s₁ = Real.cos (2 * A) := by
    rw [show 2 * A = x₀ / 2 + x₁ / 2 by dsimp only [A]; ring, Real.cos_add]
  have hsc0 : s₀ ^ 2 + c₀ ^ 2 = 1 := Real.sin_sq_add_cos_sq (x₀ / 2)
  have hsc1 : s₁ ^ 2 + c₁ ^ 2 = 1 := Real.sin_sq_add_cos_sq (x₁ / 2)
  have hsc2 : s₂ ^ 2 + c₂ ^ 2 = 1 := Real.sin_sq_add_cos_sq (x₂ / 2)
  have hsc3 : s₃ ^ 2 + c₃ ^ 2 = 1 := Real.sin_sq_add_cos_sq (x₃ / 2)
  have hcos_2A_sin : 1 - Real.cos (2 * A) = 2 * Real.sin A ^ 2 := by
    rw [two_mul, Real.cos_add]; nlinarith [Real.sin_sq_add_cos_sq A]
  have hcos_2A_cos : 1 + Real.cos (2 * A) = 2 * Real.cos A ^ 2 := by
    rw [two_mul, Real.cos_add]; nlinarith [Real.sin_sq_add_cos_sq A]
  have hcc : c₂ * c₃ = s₂ * s₃ - (c₀ * c₁ - s₀ * s₁) := by linarith
  have h23 : 1 - (s₂ ^ 2 + s₃ ^ 2) + 2 * s₂ * s₃ * (c₀ * c₁ - s₀ * s₁) -
      (c₀ * c₁ - s₀ * s₁) ^ 2 = 0 := by
    have h23_sq : (1 - s₂ ^ 2) * (1 - s₃ ^ 2) = (c₂ * c₃) ^ 2 := by
      have hc2 : 1 - s₂ ^ 2 = c₂ ^ 2 := by linarith
      have hc3 : 1 - s₃ ^ 2 = c₃ ^ 2 := by linarith
      rw [hc2, hc3]; ring
    rw [hcc] at h23_sq; linarith [h23_sq]
  have h01 : 1 - (s₀ ^ 2 + s₁ ^ 2) - 2 * s₀ * s₁ * (c₀ * c₁ - s₀ * s₁) -
      (c₀ * c₁ - s₀ * s₁) ^ 2 = 0 := by
    have hsc_prod : (s₀ * c₁ + c₀ * s₁) ^ 2 + (c₀ * c₁ - s₀ * s₁) ^ 2 =
        (s₀ ^ 2 + c₀ ^ 2) * (s₁ ^ 2 + c₁ ^ 2) := by ring
    have hc0 : c₀ ^ 2 = 1 - s₀ ^ 2 := by linarith
    have hc1 : c₁ ^ 2 = 1 - s₁ ^ 2 := by linarith
    have hexp : (s₀ * c₁ + c₀ * s₁) ^ 2 =
        s₀ ^ 2 * (1 - s₁ ^ 2) + (1 - s₀ ^ 2) * s₁ ^ 2 + 2 * s₀ * s₁ * (c₀ * c₁) := by
      rw [← hc0, ← hc1]; ring
    rw [hsc0, hsc1, one_mul, hexp] at hsc_prod
    linarith [hsc_prod]
  have hsq : s₂ ^ 2 + s₃ ^ 2 - (s₀ ^ 2 + s₁ ^ 2) = 2 * s₀ * s₁ - 2 * s₂ * s₃ := by
    have h2 : (s₂ + s₃) ^ 2 = (s₀ + s₁) ^ 2 := by rw [hen]
    linarith [h2]
  have hrel' : (1 + Real.cos (2 * A)) * (s₂ * s₃) = (1 - Real.cos (2 * A)) * (s₀ * s₁) := by
    rw [← hcos2A]; linarith
  rw [hcos_2A_cos, hcos_2A_sin] at hrel'
  rw [Real.tan_eq_sin_div_cos, div_pow]
  field_simp [hcA_ne]
  linarith

private lemma integrableOn_inv_sqrt_sub_left {a b : ℝ} (hab : a ≤ b) :
    IntegrableOn (fun x : ℝ ↦ (b - x) ^ (-(1 / 2 : ℝ))) (Ioo a b) volume := by
  have hi : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  have hic := hi.comp_sub_left b
  rw [sub_zero, sub_sub_cancel] at hic
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hic.symm).mono_set
    Ioo_subset_Ioc_self

private lemma integrableOn_inv_sqrt_sub_right {a b : ℝ} (hab : a ≤ b) :
    IntegrableOn (fun x : ℝ ↦ (x - a) ^ (-(1 / 2 : ℝ))) (Ioo a b) volume := by
  have hi : IntervalIntegrable (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ))) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
  have hic := hi.comp_sub_right a
  rw [zero_add, sub_add_cancel] at hic
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hic).mono_set Ioo_subset_Ioc_self

private lemma integrableOn_fputK1SymKernel_mul_Ioo {β γ C : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    {g : T → ℝ} (hgm : Measurable g) (hgb : ∀ ξ, |g ξ| ≤ C)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 (2 * Real.pi)) :
    IntegrableOn (fun x₁ : ℝ ↦ fputK1SymKernel β γ (x₀ : T) (x₁ : T) * g (x₁ : T))
      (Ioo 0 (2 * Real.pi)) volume := by
  obtain ⟨x₁', x₁'', hx1', hx1'm, hmx1'', hx1'', _, _, hlb1, _, hneg_phi, _, hlb2⟩ :=
    phiMinus_roots_and_lower_bound hx₀
  have hm_all : Measurable (fun x₁ : ℝ ↦ fputK1SymKernel β γ (x₀ : T) (x₁ : T) * g (x₁ : T)) :=
    ((measurable_fputK1SymKernel β γ).comp
      (measurable_const.prodMk QuotientAddGroup.continuous_mk.measurable)).mul
      (hgm.comp QuotientAddGroup.continuous_mk.measurable)
  have hC0 : 0 ≤ C := (abs_nonneg (g 0)).trans (hgb 0)
  have hsin_pos : 0 < 2 * Real.sin (x₀ / 2) := by
    have := Real.sin_pos_of_pos_of_lt_pi (x := x₀ / 2) (by linarith [hx₀.1]) (by linarith [hx₀.2])
    positivity
  let M : ℝ := (8 / γ ^ 2) / Real.sqrt (2 * Real.sin (x₀ / 2)) * C
  have hM0 : 0 ≤ M := by positivity
  have hleft : IntegrableOn (fun x₁ : ℝ ↦ fputK1SymKernel β γ (x₀ : T) (x₁ : T) * g (x₁ : T))
      (Ioo 0 x₁') volume := by
    refine ((integrableOn_inv_sqrt_sub_left hx1'.le).const_mul M).mono'
      hm_all.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono fun x₁ hx₁ ↦ ?_)
    have hx₁_mem : x₁ ∈ Ioo 0 (2 * Real.pi) := ⟨hx₁.1, hx₁.2.trans (by linarith)⟩
    have hx₀_ne : (x₀ : T) ≠ 0 := by
      rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hx₀.1.le, hx₀.2⟩]; exact hx₀.1
    have hx₁_ne : (x₁ : T) ≠ 0 := by
      rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hx₁_mem.1.le, hx₁_mem.2⟩]; exact hx₁_mem.1
    have hF_eq : fputDenominatorMinus (x₀ : T) (x₁ : T) = phiMinus x₀ x₁ :=
      fputDenominatorMinus_eq_phiMinus ⟨hx₀.1.le, hx₀.2⟩ ⟨hx₁_mem.1.le, hx₁_mem.2⟩
    have hphi_lb := hlb1 x₁ ⟨hx₁.1.le, hx₁.2.le⟩
    have hphi_pos : 0 < phiMinus x₀ x₁ :=
      (mul_pos hsin_pos (sub_pos.mpr hx₁.2)).trans_le hphi_lb
    have hbd := ((fputK1SymKernel_bounds hβ hγ (x₀ : T) (x₁ : T)).1
      ⟨hF_eq ▸ hphi_pos, hx₀_ne, hx₁_ne⟩).2.1
    have hK_le : fputK1SymKernel β γ (x₀ : T) (x₁ : T) ≤
        ((8 / γ ^ 2) / Real.sqrt (2 * Real.sin (x₀ / 2))) * (x₁' - x₁) ^ (-(1 / 2 : ℝ)) := by
      calc fputK1SymKernel β γ (x₀ : T) (x₁ : T)
          ≤ (8 / γ ^ 2) * fputDispersion (x₀ : T) ^ 2 / Real.sqrt (phiMinus x₀ x₁) := by
              rwa [hF_eq] at hbd
        _ ≤ (8 / γ ^ 2) * 1 ^ 2 / Real.sqrt (2 * Real.sin (x₀ / 2) * (x₁' - x₁)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fputDispersion_nonneg _)
                (fputDispersion_le_one _) 2) (by positivity))
              (Real.sqrt_pos.2 (mul_pos hsin_pos (sub_pos.mpr hx₁.2)))
              (Real.sqrt_le_sqrt hphi_lb)
        _ = ((8 / γ ^ 2) / Real.sqrt (2 * Real.sin (x₀ / 2))) *
              (x₁' - x₁) ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_mul hsin_pos.le]
            simp_rw [Real.sqrt_eq_rpow]
            rw [Real.rpow_neg (sub_pos.mpr hx₁.2).le]
            ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fputK1SymKernel_nonneg hβ hγ _ _)]
    calc fputK1SymKernel β γ (x₀ : T) (x₁ : T) * |g (x₁ : T)|
        ≤ (((8 / γ ^ 2) / Real.sqrt (2 * Real.sin (x₀ / 2))) * (x₁' - x₁) ^ (-(1 / 2 : ℝ))) * C :=
          mul_le_mul hK_le (hgb _) (abs_nonneg _) (mul_nonneg (by positivity)
            (Real.rpow_nonneg (sub_pos.mpr hx₁.2).le _))
      _ = M * (x₁' - x₁) ^ (-(1 / 2 : ℝ)) := by dsimp [M]; ring
  have hright : IntegrableOn (fun x₁ : ℝ ↦ fputK1SymKernel β γ (x₀ : T) (x₁ : T) * g (x₁ : T))
      (Ioo x₁'' (2 * Real.pi)) volume := by
    refine ((integrableOn_inv_sqrt_sub_right hx1''.le).const_mul M).mono'
      hm_all.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono fun x₁ hx₁ ↦ ?_)
    have hx₁_mem : x₁ ∈ Ioo 0 (2 * Real.pi) :=
      ⟨(hx1'.trans hx1'm).trans (hmx1''.trans hx₁.1), hx₁.2⟩
    have hx₀_ne : (x₀ : T) ≠ 0 := by
      rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hx₀.1.le, hx₀.2⟩]; exact hx₀.1
    have hx₁_ne : (x₁ : T) ≠ 0 := by
      rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hx₁_mem.1.le, hx₁_mem.2⟩]; exact hx₁_mem.1
    have hF_eq : fputDenominatorMinus (x₀ : T) (x₁ : T) = phiMinus x₀ x₁ :=
      fputDenominatorMinus_eq_phiMinus ⟨hx₀.1.le, hx₀.2⟩ ⟨hx₁_mem.1.le, hx₁_mem.2⟩
    have hphi_lb := hlb2 x₁ ⟨hx₁.1.le, hx₁.2.le⟩
    have hphi_pos : 0 < phiMinus x₀ x₁ :=
      (mul_pos hsin_pos (sub_pos.mpr hx₁.1)).trans_le hphi_lb
    have hbd := ((fputK1SymKernel_bounds hβ hγ (x₀ : T) (x₁ : T)).1
      ⟨hF_eq ▸ hphi_pos, hx₀_ne, hx₁_ne⟩).2.1
    have hK_le : fputK1SymKernel β γ (x₀ : T) (x₁ : T) ≤
        ((8 / γ ^ 2) / Real.sqrt (2 * Real.sin (x₀ / 2))) * (x₁ - x₁'') ^ (-(1 / 2 : ℝ)) := by
      calc fputK1SymKernel β γ (x₀ : T) (x₁ : T)
          ≤ (8 / γ ^ 2) * fputDispersion (x₀ : T) ^ 2 / Real.sqrt (phiMinus x₀ x₁) := by
              rwa [hF_eq] at hbd
        _ ≤ (8 / γ ^ 2) * 1 ^ 2 / Real.sqrt (2 * Real.sin (x₀ / 2) * (x₁ - x₁'')) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (fputDispersion_nonneg _)
                (fputDispersion_le_one _) 2) (by positivity))
              (Real.sqrt_pos.2 (mul_pos hsin_pos (sub_pos.mpr hx₁.1)))
              (Real.sqrt_le_sqrt hphi_lb)
        _ = ((8 / γ ^ 2) / Real.sqrt (2 * Real.sin (x₀ / 2))) *
              (x₁ - x₁'') ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_mul hsin_pos.le]
            simp_rw [Real.sqrt_eq_rpow]
            rw [Real.rpow_neg (sub_pos.mpr hx₁.1).le]
            ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fputK1SymKernel_nonneg hβ hγ _ _)]
    calc fputK1SymKernel β γ (x₀ : T) (x₁ : T) * |g (x₁ : T)|
        ≤ (((8 / γ ^ 2) / Real.sqrt (2 * Real.sin (x₀ / 2))) * (x₁ - x₁'') ^ (-(1 / 2 : ℝ))) * C :=
          mul_le_mul hK_le (hgb _) (abs_nonneg _) (mul_nonneg (by positivity)
            (Real.rpow_nonneg (sub_pos.mpr hx₁.1).le _))
      _ = M * (x₁ - x₁'') ^ (-(1 / 2 : ℝ)) := by dsimp [M]; ring
  have hmid : IntegrableOn (fun x₁ : ℝ ↦ fputK1SymKernel β γ (x₀ : T) (x₁ : T) * g (x₁ : T))
      (Ioo x₁' x₁'') volume := by
    refine (integrableOn_zero (μ := volume) (s := Ioo x₁' x₁'')).congr_fun (fun x₁ hx₁ ↦ ?_)
      measurableSet_Ioo
    have hx₁_mem : x₁ ∈ Ioo 0 (2 * Real.pi) := ⟨hx1'.trans hx₁.1, hx₁.2.trans hx1''⟩
    have hF_eq : fputDenominatorMinus (x₀ : T) (x₁ : T) = phiMinus x₀ x₁ :=
      fputDenominatorMinus_eq_phiMinus ⟨hx₀.1.le, hx₀.2⟩ ⟨hx₁_mem.1.le, hx₁_mem.2⟩
    have hnot : ¬ (0 < fputDenominatorMinus (x₀ : T) (x₁ : T) ∧ (x₀ : T) ≠ 0 ∧ (x₁ : T) ≠ 0) :=
      fun h ↦ by linarith [hF_eq ▸ h.1, hneg_phi x₁ hx₁]
    rw [(fputK1SymKernel_bounds hβ hγ (x₀ : T) (x₁ : T)).2 hnot, zero_mul]
  have hsplit : (Ioo 0 x₁' ∪ Ioo x₁' x₁'') ∪ Ioo x₁'' (2 * Real.pi) =ᵐ[volume]
      Ioo 0 (2 * Real.pi) := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · refine measure_mono_null (fun x ⟨hx, hnot⟩ ↦ ?_) measure_empty
      rcases hx with (h | h) | h
      · exact absurd ⟨h.1, h.2.trans (hx1'm.trans (hmx1''.trans hx1''))⟩ hnot
      · exact absurd ⟨hx1'.trans h.1, h.2.trans hx1''⟩ hnot
      · exact absurd ⟨((hx1'.trans hx1'm).trans hmx1'').trans h.1, h.2⟩ hnot
    · refine measure_mono_null (fun x ⟨⟨h1, h2⟩, hnot⟩ ↦ ?_)
        (measure_union_null (Real.volume_singleton (a := x₁')) (Real.volume_singleton (a := x₁'')))
      rcases lt_trichotomy x x₁' with hlt1 | rfl | hgt1
      · exact absurd (Or.inl (Or.inl ⟨h1, hlt1⟩)) hnot
      · exact Or.inl rfl
      · rcases lt_trichotomy x x₁'' with hlt2 | rfl | hgt2
        · exact absurd (Or.inl (Or.inr ⟨hgt1, hlt2⟩)) hnot
        · exact Or.inr rfl
        · exact absurd (Or.inr ⟨hgt2, h2⟩) hnot
  exact ((hleft.union hmid).union hright).congr_set_ae hsplit.symm

private lemma integrableOn_fputK1_H_Ioo_lt {β γ C : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    {g : T → ℝ} (hgm : Measurable g) (hgb : ∀ ξ, |g ξ| ≤ C)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 (2 * Real.pi)) :
    let f := rayleighJeans fputDispersion β γ
    IntegrableOn (fun x₂ : ℝ ↦ fputResonantWeight (x₀ : T) (x₂ : T) *
        (f (x₂ : T) * f (fputFourthFreq (x₀ : T) (x₂ : T))) *
        g (fputResonantMap (x₀ : T) (x₂ : T))) (Ioo 0 x₀) volume := by
  intro f
  obtain ⟨x₁', x₁'', x₂Star, hx1', hx1'm, hmx1'', hx1'', hx₂S, hgen, hneg, hpos, hinj₁, hinj₂,
    himg₁, himg₂, _, _, _⟩ := branch_gt_partition_images hx₀
  let ξ₁ : ℝ → ℝ := fun x₂ ↦ fputBranchGt x₀ x₂ + 2 * Real.pi
  let ξ₃ : ℝ → ℝ := fun x₂ ↦ x₀ + fputBranchGt x₀ x₂ - x₂
  have hmx0 : 0 < 2 * Real.pi - x₀ := sub_pos.mpr hx₀.2
  let K_sym : ℝ → ℝ := fun x₁ ↦ (1 / 2 : ℝ) * fputK1SymKernel β γ (x₀ : T) (x₁ : T) * g (x₁ : T)
  let H : ℝ → ℝ := fun x₂ ↦ fputResonantWeight (x₀ : T) (x₂ : T) *
    (f (x₂ : T) * f (fputFourthFreq (x₀ : T) (x₂ : T))) * g (fputResonantMap (x₀ : T) (x₂ : T))
  have hpt : ∀ x₂ ∈ Ioo 0 x₂Star ∪ Ioo x₂Star x₀,
      H x₂ = |deriv ξ₁ x₂| * K_sym (ξ₁ x₂) := by
    intro x₂ hx₂_u
    have hx₂ : x₂ ∈ Ioo 0 x₀ := by
      rcases hx₂_u with h | h
      · exact ⟨h.1, h.2.trans hx₂S.2⟩
      · exact ⟨hx₂S.1.trans h.1, h.2⟩
    have hphi_pos : 0 < phiMinus x₀ (ξ₁ x₂) := by
      rcases hx₂_u with h | h
      · exact (hneg x₂ h).2.1
      · exact (hpos x₂ h).2.1
    have hmem₁ : ξ₁ x₂ ∈ Ioo 0 (2 * Real.pi) := by
      rcases hx₂_u with h | h
      · exact ⟨(hmx0.trans hmx1'').trans (hneg x₂ h).2.2.1, (hneg x₂ h).2.2.2⟩
      · exact ⟨(hmx0.trans hmx1'').trans (hpos x₂ h).2.2.1, (hpos x₂ h).2.2.2⟩
    have hb := fputBranchGt_bounds_on_triangle hx₂.1 hx₂.2 hx₀.2
    have hmem₂ : x₂ ∈ Ioo 0 (2 * Real.pi) := ⟨hx₂.1, hx₂.2.trans hx₀.2⟩
    have hmem₃ : ξ₃ x₂ ∈ Ioo 0 (2 * Real.pi) := ⟨hb.2.1, hb.2.2.trans hx₀.2⟩
    have hres_coe := (hgen x₂ hx₂).2.2
    have h3_coe : fputFourthFreq (x₀ : T) (x₂ : T) = (ξ₃ x₂ : T) := by
      rw [fputFourthFreq_def, hres_coe]; dsimp only [ξ₁, ξ₃]
      rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero,
        QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add]
    have hx₀_ne : (x₀ : T) ≠ 0 := by
      rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hx₀.1.le, hx₀.2⟩]; exact hx₀.1
    have hx₁_ne : (ξ₁ x₂ : T) ≠ 0 := by
      rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hmem₁.1.le, hmem₁.2⟩]; exact hmem₁.1
    have hF_eq : fputDenominatorMinus (x₀ : T) (ξ₁ x₂ : T) = phiMinus x₀ (ξ₁ x₂) :=
      fputDenominatorMinus_eq_phiMinus ⟨hx₀.1.le, hx₀.2⟩ ⟨hmem₁.1.le, hmem₁.2⟩
    have hen := fputResonantMap_energy_conservation (x₀ : T) (x₂ : T)
    rw [hres_coe, h3_coe, fputDispersion_coe_Ioo hx₀, fputDispersion_coe_Ioo hmem₁,
      fputDispersion_coe_Ioo hmem₂, fputDispersion_coe_Ioo hmem₃] at hen
    have hp_eq := fput_disp_mul_eq_tan_sq hx₀ hmem₁ hmem₂ hmem₃
      (by dsimp only [ξ₁, ξ₃]; ring) hen hphi_pos
    have hω_eq : fputDispersion (x₀ : T) * fputDispersion (ξ₁ x₂ : T) *
        fputDispersion (x₂ : T) * fputDispersion (ξ₃ x₂ : T) =
        fputDispersion (x₀ : T) * fputDispersion (ξ₁ x₂ : T) *
          (fputDispersion (x₀ : T) * fputDispersion (ξ₁ x₂ : T) *
            Real.tan ((toIcoTwoPi (x₀ : T) + toIcoTwoPi (ξ₁ x₂ : T)) / 4) ^ 2) := by
      rw [fputDispersion_coe_Ioo hx₀, fputDispersion_coe_Ioo hmem₁, fputDispersion_coe_Ioo hmem₂,
        fputDispersion_coe_Ioo hmem₃, toIcoTwoPi_coe_of_mem ⟨hx₀.1.le, hx₀.2⟩,
        toIcoTwoPi_coe_of_mem ⟨hmem₁.1.le, hmem₁.2⟩, mul_assoc _ (Real.sin (x₂ / 2)), hp_eq]
    have hden_eq : (β * fputDispersion (x₂ : T) + γ) * (β * fputDispersion (ξ₃ x₂ : T) + γ) =
        β ^ 2 * (fputDispersion (x₀ : T) * fputDispersion (ξ₁ x₂ : T) *
            Real.tan ((toIcoTwoPi (x₀ : T) + toIcoTwoPi (ξ₁ x₂ : T)) / 4) ^ 2) +
          β * γ * (fputDispersion (x₀ : T) + fputDispersion (ξ₁ x₂ : T)) + γ ^ 2 := by
      rw [fputDispersion_coe_Ioo hx₀, fputDispersion_coe_Ioo hmem₁, fputDispersion_coe_Ioo hmem₂,
        fputDispersion_coe_Ioo hmem₃, toIcoTwoPi_coe_of_mem ⟨hx₀.1.le, hx₀.2⟩,
        toIcoTwoPi_coe_of_mem ⟨hmem₁.1.le, hmem₁.2⟩]
      linear_combination β ^ 2 * hp_eq - β * γ * hen
    have hf23_eq : f (x₂ : T) * f (ξ₃ x₂ : T) =
        (β ^ 2 * (fputDispersion (x₀ : T) * fputDispersion (ξ₁ x₂ : T) *
            Real.tan ((toIcoTwoPi (x₀ : T) + toIcoTwoPi (ξ₁ x₂ : T)) / 4) ^ 2) +
          β * γ * (fputDispersion (x₀ : T) + fputDispersion (ξ₁ x₂ : T)) + γ ^ 2)⁻¹ := by
      dsimp only [f]; rw [rayleighJeans_def, rayleighJeans_def, ← mul_inv, hden_eq]
    have hjac := (hgen x₂ hx₂).2.1
    have hFp_pos : 0 < Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)) :=
      Real.sqrt_pos.2 (fputDenominatorPlus_pos _ _)
    have hFm_pos : 0 < Real.sqrt (phiMinus x₀ (ξ₁ x₂)) := Real.sqrt_pos.2 hphi_pos
    have hinv_Fp : (Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)))⁻¹ =
        |deriv ξ₁ x₂| / Real.sqrt (phiMinus x₀ (ξ₁ x₂)) := by
      rw [eq_div_iff hFm_pos.ne', inv_mul_eq_iff_eq_mul₀ hFp_pos.ne', mul_comm _ |deriv ξ₁ x₂|,
        hjac]
    dsimp only [H, K_sym]
    rw [hres_coe, h3_coe, fputResonantWeight_def, hres_coe, h3_coe, div_eq_mul_inv, hinv_Fp,
      hω_eq, hf23_eq]
    dsimp only [fputK1SymKernel]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hF_eq ▸ hphi_pos, hx₀_ne, hx₁_ne⟩), hF_eq,
      div_eq_mul_inv]
    ring
  have hsplit_dom : (Ioo 0 x₂Star ∪ Ioo x₂Star x₀ : Set ℝ) =ᵐ[volume] Ioo 0 x₀ := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · refine measure_mono_null (fun x ⟨hx, hnot⟩ ↦ ?_) measure_empty
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        [exact absurd ⟨h1, h2.trans hx₂S.2⟩ hnot; exact absurd ⟨hx₂S.1.trans h1, h2⟩ hnot]
    · refine measure_mono_null (fun x ⟨⟨h1, h2⟩, hnot⟩ ↦ ?_) (Real.volume_singleton (a := x₂Star))
      rcases lt_trichotomy x x₂Star with hlt | rfl | hgt
      · exact absurd (Or.inl ⟨h1, hlt⟩) hnot
      · rfl
      · exact absurd (Or.inr ⟨hgt, h2⟩) hnot
  have hint_full := integrableOn_fputK1SymKernel_mul_Ioo hβ hγ hgm hgb hx₀
  have hIoo_sub : Ioo x₁'' (2 * Real.pi) ⊆ Ioo 0 (2 * Real.pi) :=
    fun _ hx ↦ ⟨(hmx0.trans hmx1'').trans hx.1, hx.2⟩
  have hint_K : IntegrableOn K_sym (Ioo x₁'' (2 * Real.pi)) volume :=
    ((hint_full.mono_set hIoo_sub).const_mul (1 / 2 : ℝ)).congr
      (Eventually.of_forall fun x₁ ↦ by dsimp [K_sym]; ring)
  have hlin_cov₁ := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun x₂ hx₂ ↦ (hgen x₂ ⟨hx₂.1, hx₂.2.trans hx₂S.2⟩).1.hasDerivWithinAt) hinj₁
    (fun x₁ ↦ ‖K_sym x₁‖ₑ)
  have hlin_cov₂ := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun x₂ hx₂ ↦ (hgen x₂ ⟨hx₂S.1.trans hx₂.1, hx₂.2⟩).1.hasDerivWithinAt) hinj₂
    (fun x₁ ↦ ‖K_sym x₁‖ₑ)
  rw [himg₁] at hlin_cov₁; rw [himg₂] at hlin_cov₂
  have hm_H : Measurable H := by
    have hm_coe : Measurable (fun x₂ : ℝ ↦ (x₂ : T)) := QuotientAddGroup.continuous_mk.measurable
    have hm_wt := (measurable_fputResonantWeight_fst (x₀ : T)).comp hm_coe
    have hm_rm := (measurable_fputResonantMap_fst (x₀ : T)).comp hm_coe
    have hm_ff : Measurable (fun x₂ : ℝ ↦ fputFourthFreq (x₀ : T) (x₂ : T)) := by
      rw [show (fun x₂ : ℝ ↦ fputFourthFreq (x₀ : T) (x₂ : T)) = fun x₂ : ℝ ↦
          (x₀ : T) + fputResonantMap (x₀ : T) (x₂ : T) - (x₂ : T) from
        funext fun x₂ ↦ fputFourthFreq_def _ _]
      exact (measurable_const.add hm_rm).sub hm_coe
    have hm_f : Measurable f := by
      rw [show f = fun ξ ↦ (β * fputDispersion ξ + γ)⁻¹ from funext (rayleighJeans_def _ _ _)]
      exact ((measurable_const.mul measurable_fputDispersion).add measurable_const).inv
    exact (hm_wt.mul ((hm_f.comp hm_coe).mul (hm_f.comp hm_ff))).mul (hgm.comp hm_rm)
  have hint_H1 : IntegrableOn H (Ioo 0 x₂Star) volume := by
    refine ⟨hm_H.aestronglyMeasurable.restrict, ?_⟩
    have heq : ∫⁻ x₂ in Ioo 0 x₂Star, ‖H x₂‖ₑ ∂volume =
        ∫⁻ x₂ in Ioo 0 x₂Star, ENNReal.ofReal |deriv ξ₁ x₂| * ‖K_sym (ξ₁ x₂)‖ₑ ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x₂ hx₂ ↦ ?_
      rw [hpt x₂ (Or.inl hx₂), eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_abs]
    rw [HasFiniteIntegral, heq, ← hlin_cov₁]
    exact hint_K.2
  have hint_H2 : IntegrableOn H (Ioo x₂Star x₀) volume := by
    refine ⟨hm_H.aestronglyMeasurable.restrict, ?_⟩
    have heq : ∫⁻ x₂ in Ioo x₂Star x₀, ‖H x₂‖ₑ ∂volume =
        ∫⁻ x₂ in Ioo x₂Star x₀, ENNReal.ofReal |deriv ξ₁ x₂| * ‖K_sym (ξ₁ x₂)‖ₑ ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x₂ hx₂ ↦ ?_
      rw [hpt x₂ (Or.inr hx₂), eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_abs]
    rw [HasFiniteIntegral, heq, ← hlin_cov₂]
    exact hint_K.2
  exact (hint_H1.union hint_H2).congr_set_ae hsplit_dom.symm

private lemma fputLinearizedK1_Ioo_lt_eq {β γ C : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    {g : T → ℝ} (hgm : Measurable g) (hgb : ∀ ξ, |g ξ| ≤ C)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 (2 * Real.pi)) :
    let f := rayleighJeans fputDispersion β γ
    ∫ x₂ in Ioo 0 x₀, fputResonantWeight (x₀ : T) (x₂ : T) *
        (f (x₂ : T) * f (fputFourthFreq (x₀ : T) (x₂ : T))) *
        g (fputResonantMap (x₀ : T) (x₂ : T)) =
      ∫ x₁ in {x₁ ∈ Ioo (2 * Real.pi - x₀) (2 * Real.pi) | 0 < phiMinus x₀ x₁},
        fputK1SymKernel β γ (x₀ : T) (x₁ : T) * g (x₁ : T) := by
  intro f
  obtain ⟨x₁', x₁'', x₂Star, hx1', hx1'm, hmx1'', hx1'', hx₂S, hgen, hneg, hpos, hinj₁, hinj₂,
    himg₁, himg₂, hz1'', hneg_phi, hpos_phi2⟩ := branch_gt_partition_images hx₀
  let ξ₁ : ℝ → ℝ := fun x₂ ↦ fputBranchGt x₀ x₂ + 2 * Real.pi
  let ξ₃ : ℝ → ℝ := fun x₂ ↦ x₀ + fputBranchGt x₀ x₂ - x₂
  have hS_eq : {x₁ ∈ Ioo (2 * Real.pi - x₀) (2 * Real.pi) | 0 < phiMinus x₀ x₁} =
      Ioo x₁'' (2 * Real.pi) := by
    ext x₁; refine ⟨fun ⟨hx, hphi⟩ ↦ ?_, fun hx ↦ ⟨⟨hmx1''.trans hx.1, hx.2⟩,
      hpos_phi2 x₁ ⟨hx.1, hx.2.le⟩⟩⟩
    rcases lt_trichotomy x₁ x₁'' with hlt | rfl | hgt
    · exfalso; linarith [hneg_phi x₁ ⟨hx1'm.trans hx.1, hlt⟩]
    · exfalso; linarith [hz1'', hphi]
    · exact ⟨hgt, hx.2⟩
  have hmx0 : 0 < 2 * Real.pi - x₀ := sub_pos.mpr hx₀.2
  have hpt : ∀ x₂ ∈ Ioo 0 x₂Star ∪ Ioo x₂Star x₀,
      fputResonantWeight (x₀ : T) (x₂ : T) * (f (x₂ : T) * f (fputFourthFreq (x₀ : T) (x₂ : T))) *
          g (fputResonantMap (x₀ : T) (x₂ : T)) =
        |deriv ξ₁ x₂| * ((1 / 2 : ℝ) * fputK1SymKernel β γ (x₀ : T) (ξ₁ x₂ : T) *
          g (ξ₁ x₂ : T)) := by
    intro x₂ hx₂_u
    have hx₂ : x₂ ∈ Ioo 0 x₀ := by
      rcases hx₂_u with h | h
      · exact ⟨h.1, h.2.trans hx₂S.2⟩
      · exact ⟨hx₂S.1.trans h.1, h.2⟩
    have hphi_pos : 0 < phiMinus x₀ (ξ₁ x₂) := by
      rcases hx₂_u with h | h
      · exact (hneg x₂ h).2.1
      · exact (hpos x₂ h).2.1
    have hmem₁ : ξ₁ x₂ ∈ Ioo 0 (2 * Real.pi) := by
      rcases hx₂_u with h | h
      · exact ⟨(hmx0.trans hmx1'').trans (hneg x₂ h).2.2.1, (hneg x₂ h).2.2.2⟩
      · exact ⟨(hmx0.trans hmx1'').trans (hpos x₂ h).2.2.1, (hpos x₂ h).2.2.2⟩
    have hb := fputBranchGt_bounds_on_triangle hx₂.1 hx₂.2 hx₀.2
    have hmem₂ : x₂ ∈ Ioo 0 (2 * Real.pi) := ⟨hx₂.1, hx₂.2.trans hx₀.2⟩
    have hmem₃ : ξ₃ x₂ ∈ Ioo 0 (2 * Real.pi) := ⟨hb.2.1, hb.2.2.trans hx₀.2⟩
    have hres_coe := (hgen x₂ hx₂).2.2
    have h3_coe : fputFourthFreq (x₀ : T) (x₂ : T) = (ξ₃ x₂ : T) := by
      rw [fputFourthFreq_def, hres_coe]; dsimp only [ξ₁, ξ₃]
      rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero,
        QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add]
    have hx₀_ne : (x₀ : T) ≠ 0 := by
      rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hx₀.1.le, hx₀.2⟩]; exact hx₀.1
    have hx₁_ne : (ξ₁ x₂ : T) ≠ 0 := by
      rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hmem₁.1.le, hmem₁.2⟩]; exact hmem₁.1
    have hF_eq : fputDenominatorMinus (x₀ : T) (ξ₁ x₂ : T) = phiMinus x₀ (ξ₁ x₂) :=
      fputDenominatorMinus_eq_phiMinus ⟨hx₀.1.le, hx₀.2⟩ ⟨hmem₁.1.le, hmem₁.2⟩
    have hen := fputResonantMap_energy_conservation (x₀ : T) (x₂ : T)
    rw [hres_coe, h3_coe, fputDispersion_coe_Ioo hx₀, fputDispersion_coe_Ioo hmem₁,
      fputDispersion_coe_Ioo hmem₂, fputDispersion_coe_Ioo hmem₃] at hen
    have hp_eq := fput_disp_mul_eq_tan_sq hx₀ hmem₁ hmem₂ hmem₃
      (by dsimp only [ξ₁, ξ₃]; ring) hen hphi_pos
    have hω_eq : fputDispersion (x₀ : T) * fputDispersion (ξ₁ x₂ : T) *
        fputDispersion (x₂ : T) * fputDispersion (ξ₃ x₂ : T) =
        fputDispersion (x₀ : T) * fputDispersion (ξ₁ x₂ : T) *
          (fputDispersion (x₀ : T) * fputDispersion (ξ₁ x₂ : T) *
            Real.tan ((toIcoTwoPi (x₀ : T) + toIcoTwoPi (ξ₁ x₂ : T)) / 4) ^ 2) := by
      rw [fputDispersion_coe_Ioo hx₀, fputDispersion_coe_Ioo hmem₁, fputDispersion_coe_Ioo hmem₂,
        fputDispersion_coe_Ioo hmem₃, toIcoTwoPi_coe_of_mem ⟨hx₀.1.le, hx₀.2⟩,
        toIcoTwoPi_coe_of_mem ⟨hmem₁.1.le, hmem₁.2⟩, mul_assoc _ (Real.sin (x₂ / 2)), hp_eq]
    have hden_eq : (β * fputDispersion (x₂ : T) + γ) * (β * fputDispersion (ξ₃ x₂ : T) + γ) =
        β ^ 2 * (fputDispersion (x₀ : T) * fputDispersion (ξ₁ x₂ : T) *
            Real.tan ((toIcoTwoPi (x₀ : T) + toIcoTwoPi (ξ₁ x₂ : T)) / 4) ^ 2) +
          β * γ * (fputDispersion (x₀ : T) + fputDispersion (ξ₁ x₂ : T)) + γ ^ 2 := by
      rw [fputDispersion_coe_Ioo hx₀, fputDispersion_coe_Ioo hmem₁, fputDispersion_coe_Ioo hmem₂,
        fputDispersion_coe_Ioo hmem₃, toIcoTwoPi_coe_of_mem ⟨hx₀.1.le, hx₀.2⟩,
        toIcoTwoPi_coe_of_mem ⟨hmem₁.1.le, hmem₁.2⟩]
      linear_combination β ^ 2 * hp_eq - β * γ * hen
    have hf23_eq : f (x₂ : T) * f (ξ₃ x₂ : T) =
        (β ^ 2 * (fputDispersion (x₀ : T) * fputDispersion (ξ₁ x₂ : T) *
            Real.tan ((toIcoTwoPi (x₀ : T) + toIcoTwoPi (ξ₁ x₂ : T)) / 4) ^ 2) +
          β * γ * (fputDispersion (x₀ : T) + fputDispersion (ξ₁ x₂ : T)) + γ ^ 2)⁻¹ := by
      dsimp only [f]; rw [rayleighJeans_def, rayleighJeans_def, ← mul_inv, hden_eq]
    have hjac := (hgen x₂ hx₂).2.1
    have hFp_pos : 0 < Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)) :=
      Real.sqrt_pos.2 (fputDenominatorPlus_pos _ _)
    have hFm_pos : 0 < Real.sqrt (phiMinus x₀ (ξ₁ x₂)) := Real.sqrt_pos.2 hphi_pos
    have hinv_Fp : (Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T)))⁻¹ =
        |deriv ξ₁ x₂| / Real.sqrt (phiMinus x₀ (ξ₁ x₂)) := by
      rw [eq_div_iff hFm_pos.ne', inv_mul_eq_iff_eq_mul₀ hFp_pos.ne', mul_comm _ |deriv ξ₁ x₂|,
        hjac]
    rw [hres_coe, h3_coe, fputResonantWeight_def, hres_coe, h3_coe, div_eq_mul_inv, hinv_Fp,
      hω_eq, hf23_eq]
    dsimp only [fputK1SymKernel]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hF_eq ▸ hphi_pos, hx₀_ne, hx₁_ne⟩), hF_eq,
      div_eq_mul_inv]
    ring
  let K_sym : ℝ → ℝ := fun x₁ ↦ (1 / 2 : ℝ) * fputK1SymKernel β γ (x₀ : T) (x₁ : T) * g (x₁ : T)
  have hcov₁ := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x₂ hx₂ ↦ (hgen x₂ ⟨hx₂.1, hx₂.2.trans hx₂S.2⟩).1.hasDerivWithinAt) hinj₁ K_sym
  have hcov₂ := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun x₂ hx₂ ↦ (hgen x₂ ⟨hx₂S.1.trans hx₂.1, hx₂.2⟩).1.hasDerivWithinAt) hinj₂ K_sym
  rw [himg₁] at hcov₁; rw [himg₂] at hcov₂
  have hsplit_dom : (Ioo 0 x₀ : Set ℝ) =ᵐ[volume] Ioo 0 x₂Star ∪ Ioo x₂Star x₀ := by
    refine ae_eq_set.mpr ⟨?_, measure_mono_null (fun x ⟨hx, hnot⟩ ↦ ?_) measure_empty⟩
    · refine measure_mono_null (fun x ⟨⟨h1, h2⟩, hnot⟩ ↦ ?_) (Real.volume_singleton (a := x₂Star))
      rcases lt_trichotomy x x₂Star with hlt | rfl | hgt
      · exact absurd (Or.inl ⟨h1, hlt⟩) hnot
      · rfl
      · exact absurd (Or.inr ⟨hgt, h2⟩) hnot
    · rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        [exact absurd ⟨h1, h2.trans hx₂S.2⟩ hnot; exact absurd ⟨hx₂S.1.trans h1, h2⟩ hnot]
  have hdisj : Disjoint (Ioo 0 x₂Star) (Ioo x₂Star x₀) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.1
  let H : ℝ → ℝ := fun x₂ ↦ fputResonantWeight (x₀ : T) (x₂ : T) *
    (f (x₂ : T) * f (fputFourthFreq (x₀ : T) (x₂ : T))) * g (fputResonantMap (x₀ : T) (x₂ : T))
  have hint_H : IntegrableOn H (Ioo 0 x₀) volume :=
    integrableOn_fputK1_H_Ioo_lt hβ hγ hgm hgb hx₀
  have hsub1 : Ioo 0 x₂Star ⊆ Ioo 0 x₀ := fun _ hx ↦ ⟨hx.1, hx.2.trans hx₂S.2⟩
  have hsub2 : Ioo x₂Star x₀ ⊆ Ioo 0 x₀ := fun _ hx ↦ ⟨hx₂S.1.trans hx.1, hx.2⟩
  rw [hS_eq]
  calc ∫ x₂ in Ioo 0 x₀, H x₂
      = ∫ x₂ in Ioo 0 x₂Star ∪ Ioo x₂Star x₀, H x₂ := setIntegral_congr_set hsplit_dom
    _ = (∫ x₂ in Ioo 0 x₂Star, H x₂) + (∫ x₂ in Ioo x₂Star x₀, H x₂) :=
        setIntegral_union hdisj measurableSet_Ioo (hint_H.mono_set hsub1) (hint_H.mono_set hsub2)
    _ = (∫ x₂ in Ioo 0 x₂Star, |deriv ξ₁ x₂| • K_sym (ξ₁ x₂)) +
          (∫ x₂ in Ioo x₂Star x₀, |deriv ξ₁ x₂| • K_sym (ξ₁ x₂)) := by
        congr 1
        · refine setIntegral_congr_fun measurableSet_Ioo fun x₂ hx₂ ↦ ?_
          rw [smul_eq_mul]; exact hpt x₂ (Or.inl hx₂)
        · refine setIntegral_congr_fun measurableSet_Ioo fun x₂ hx₂ ↦ ?_
          rw [smul_eq_mul]; exact hpt x₂ (Or.inr hx₂)
    _ = (∫ x₁ in Ioo x₁'' (2 * Real.pi), K_sym x₁) +
          (∫ x₁ in Ioo x₁'' (2 * Real.pi), K_sym x₁) := by
        dsimp only [ξ₁]; rw [← hcov₁, ← hcov₂]
    _ = ∫ x₁ in Ioo x₁'' (2 * Real.pi), (2 : ℝ) * K_sym x₁ := by
        rw [← two_mul, integral_const_mul]
    _ = ∫ x₁ in Ioo x₁'' (2 * Real.pi), fputK1SymKernel β γ (x₀ : T) (x₁ : T) * g (x₁ : T) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun x₁ _ ↦ ?_
        dsimp [K_sym]; ring

/-- Exact $2$-to-$1$ symmetric kernel identity for `fputLinearizedK1` on bounded measurable
functions: $(K_1 g)(\xi_0) = \int_{\mathbb{T}} K_1^{\mathrm{sym}}(\xi_0, \xi_1) g(\xi_1)
\,\mathrm{d}\xi_1$ for all $\xi_0 \ne 0$, $\beta \ge 0$, $\gamma > 0$. -/
theorem fputLinearizedK1_eq_integral_symKernel {β γ C : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    {g : AddCircle (2 * Real.pi) → ℝ} (hgm : Measurable g) (hgb : ∀ ξ, |g ξ| ≤ C)
    {ξ₀ : AddCircle (2 * Real.pi)} (hξ₀ : ξ₀ ≠ 0) :
    fputLinearizedK1 β γ g ξ₀ =
      ∫ ξ₁, fputK1SymKernel β γ ξ₀ ξ₁ * g ξ₁ ∂brillouinMeasure := by
  set x₀ := toIcoTwoPi ξ₀
  have hx₀ : x₀ ∈ Ioo 0 (2 * Real.pi) :=
    ⟨(toIcoTwoPi_pos_iff ξ₀).2 hξ₀, toIcoTwoPi_lt_two_pi ξ₀⟩
  have hcoe : (x₀ : T) = ξ₀ := coe_toIcoTwoPi ξ₀
  rw [← hcoe, fputLinearizedK1_def,
    integral_brillouinMeasure_eq_intervalIntegral _ 0, zero_add,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo,
    integral_brillouinMeasure_eq_intervalIntegral _ 0, zero_add,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
  let f := rayleighJeans fputDispersion β γ
  let H : ℝ → ℝ := fun x₂ ↦ fputResonantWeight (x₀ : T) (x₂ : T) *
    (f (x₂ : T) * f (fputFourthFreq (x₀ : T) (x₂ : T))) * g (fputResonantMap (x₀ : T) (x₂ : T))
  have hH_eq : ∀ x₂ : ℝ, (fputDispersion (x₀ : T) *
      fputDispersion (fputResonantMap (x₀ : T) (x₂ : T)) *
      fputDispersion (x₂ : T) * fputDispersion (fputFourthFreq (x₀ : T) (x₂ : T)) /
      Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T))) *
      (f (x₂ : T) * f (fputFourthFreq (x₀ : T) (x₂ : T))) *
      g (fputResonantMap (x₀ : T) (x₂ : T)) = H x₂ := fun x₂ ↦ by
    dsimp only [H]; rw [← fputResonantWeight_def]
  change ∫ x₂ in Ioo 0 (2 * Real.pi), (fputDispersion (x₀ : T) *
      fputDispersion (fputResonantMap (x₀ : T) (x₂ : T)) *
      fputDispersion (x₂ : T) * fputDispersion (fputFourthFreq (x₀ : T) (x₂ : T)) /
      Real.sqrt (fputDenominatorPlus (x₀ : T) (x₂ : T))) *
      (f (x₂ : T) * f (fputFourthFreq (x₀ : T) (x₂ : T))) *
      g (fputResonantMap (x₀ : T) (x₂ : T)) = _
  rw [setIntegral_congr_fun measurableSet_Ioo fun x₂ _ ↦ hH_eq x₂]
  set y₀ := 2 * Real.pi - x₀
  have hy₀ : y₀ ∈ Ioo 0 (2 * Real.pi) := ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩
  have hy₀_coe : (y₀ : T) = -(x₀ : T) := by
    dsimp only [y₀]; rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub]
  have hx₀_ne : (x₀ : T) ≠ 0 := by rw [hcoe]; exact hξ₀
  have hy₀_ne : (y₀ : T) ≠ 0 := by rw [hy₀_coe]; exact neg_ne_zero.2 hx₀_ne
  have hgm_neg : Measurable (fun ξ ↦ g (-ξ)) := hgm.comp measurable_neg
  have hgb_neg : ∀ ξ, |g (-ξ)| ≤ C := fun ξ ↦ hgb (-ξ)
  have hleft := fputLinearizedK1_Ioo_lt_eq hβ hγ hgm hgb hx₀
  have hright_lt := fputLinearizedK1_Ioo_lt_eq hβ hγ hgm_neg hgb_neg hy₀
  have href_map : ∀ s : Set ℝ, MeasurableSet s → ∀ F : ℝ → ℝ,
      ∫ x in (fun y : ℝ ↦ 2 * Real.pi - y) '' s, F x = ∫ y in s, F (2 * Real.pi - y) := by
    intro s hs F
    have hcov := integral_image_eq_integral_abs_deriv_smul (f := fun y : ℝ ↦ 2 * Real.pi - y)
      (f' := fun _ ↦ (-1 : ℝ)) hs
      (fun y _ ↦ ((hasDerivAt_const y (2 * Real.pi)).sub (hasDerivAt_id y)).congr_deriv
        (by norm_num) |>.hasDerivWithinAt)
      (fun a _ b _ hab ↦ by dsimp only at hab; linarith) F
    simpa only [abs_neg, abs_one, one_smul] using hcov
  have himg_dom : (fun y : ℝ ↦ 2 * Real.pi - y) '' Ioo 0 y₀ = Ioo x₀ (2 * Real.pi) := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨by dsimp [y₀] at hy; linarith [hy.2], by linarith [hy.1]⟩
    · intro hx; refine ⟨2 * Real.pi - x, ⟨by linarith [hx.2], by dsimp [y₀]; linarith [hx.1]⟩,
        by ring⟩
  have hright_congr : ∀ y₂ ∈ Ioo 0 y₀, H (2 * Real.pi - y₂) =
      fputResonantWeight (y₀ : T) (y₂ : T) *
        (f (y₂ : T) * f (fputFourthFreq (y₀ : T) (y₂ : T))) *
        g (-fputResonantMap (y₀ : T) (y₂ : T)) := fun y₂ hy₂ ↦ by
    have hy₂_ne : (y₂ : T) ≠ 0 := by
      rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hy₂.1.le, hy₂.2.trans hy₀.2⟩]
      exact hy₂.1
    have h2pi_y₂ : ((2 * Real.pi - y₂ : ℝ) : T) = -(y₂ : T) := by
      rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub]
    have hfx₀ : (x₀ : T) = -(y₀ : T) := by rw [hy₀_coe, neg_neg]
    dsimp only [H]
    rw [h2pi_y₂, hfx₀, fputResonantWeight_neg, fputResonantMap_neg hy₀_ne hy₂_ne,
      fputFourthFreq_neg hy₀_ne hy₂_ne]
    simp only [f, rayleighJeans_fput_neg]
  have hright : ∫ x₂ in Ioo x₀ (2 * Real.pi), H x₂ =
      ∫ x₁ in {x₁ ∈ Ioo 0 (2 * Real.pi - x₀) | 0 < phiMinus x₀ x₁},
        fputK1SymKernel β γ (x₀ : T) (x₁ : T) * g (x₁ : T) := by
    have himg_S : (fun y : ℝ ↦ 2 * Real.pi - y) ''
          {y₁ ∈ Ioo (2 * Real.pi - y₀) (2 * Real.pi) | 0 < phiMinus y₀ y₁} =
        {x₁ ∈ Ioo 0 (2 * Real.pi - x₀) | 0 < phiMinus x₀ x₁} := by
      ext x₁; constructor
      · rintro ⟨y₁, ⟨⟨h1, h2⟩, hp⟩, rfl⟩
        refine ⟨⟨by linarith, by dsimp [y₀] at h1; linarith⟩, ?_⟩
        change 0 < phiMinus x₀ (2 * Real.pi - y₁)
        rwa [← phiMinus_reflect x₀ (2 * Real.pi - y₁), sub_sub_cancel]
      · rintro ⟨⟨h1, h2⟩, hp⟩
        refine ⟨2 * Real.pi - x₁, ⟨⟨by dsimp [y₀]; linarith, by linarith⟩, ?_⟩, by ring⟩
        rwa [show y₀ = 2 * Real.pi - x₀ from rfl, phiMinus_reflect]
    have hS_y₀_m : MeasurableSet
        {y₁ ∈ Ioo (2 * Real.pi - y₀) (2 * Real.pi) | 0 < phiMinus y₀ y₁} :=
      measurableSet_Ioo.inter
        (measurableSet_lt measurable_const (continuous_phiMinus y₀).measurable)
    rw [← himg_dom, href_map _ measurableSet_Ioo H, ← himg_S, href_map _ hS_y₀_m]
    calc ∫ y₂ in Ioo 0 y₀, H (2 * Real.pi - y₂)
        = ∫ y₂ in Ioo 0 y₀, fputResonantWeight (y₀ : T) (y₂ : T) *
            (f (y₂ : T) * f (fputFourthFreq (y₀ : T) (y₂ : T))) *
            g (-fputResonantMap (y₀ : T) (y₂ : T)) :=
          setIntegral_congr_fun measurableSet_Ioo hright_congr
      _ = ∫ y₁ in {y₁ ∈ Ioo (2 * Real.pi - y₀) (2 * Real.pi) | 0 < phiMinus y₀ y₁},
            fputK1SymKernel β γ (y₀ : T) (y₁ : T) * g (-(y₁ : T)) := hright_lt
      _ = ∫ y₁ in {y₁ ∈ Ioo (2 * Real.pi - y₀) (2 * Real.pi) | 0 < phiMinus y₀ y₁},
            fputK1SymKernel β γ (x₀ : T) ((2 * Real.pi - y₁ : ℝ) : T) *
              g ((2 * Real.pi - y₁ : ℝ) : T) := by
          refine setIntegral_congr_fun hS_y₀_m fun y₁ _ ↦ ?_
          have h2pi_y₁ : ((2 * Real.pi - y₁ : ℝ) : T) = -(y₁ : T) := by
            rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub]
          rw [h2pi_y₁, hy₀_coe]
          conv_lhs => arg 1; rw [← neg_neg (y₁ : T), fputK1SymKernel_neg]
  have hm_H : Measurable H := by
    have hm_coe : Measurable (fun x₂ : ℝ ↦ (x₂ : T)) := QuotientAddGroup.continuous_mk.measurable
    have hm_wt := (measurable_fputResonantWeight_fst (x₀ : T)).comp hm_coe
    have hm_rm := (measurable_fputResonantMap_fst (x₀ : T)).comp hm_coe
    have hm_ff : Measurable (fun x₂ : ℝ ↦ fputFourthFreq (x₀ : T) (x₂ : T)) := by
      rw [show (fun x₂ : ℝ ↦ fputFourthFreq (x₀ : T) (x₂ : T)) = fun x₂ : ℝ ↦
          (x₀ : T) + fputResonantMap (x₀ : T) (x₂ : T) - (x₂ : T) from
        funext fun x₂ ↦ fputFourthFreq_def _ _]
      exact (measurable_const.add hm_rm).sub hm_coe
    have hm_f : Measurable f := by
      rw [show f = fun ξ ↦ (β * fputDispersion ξ + γ)⁻¹ from funext (rayleighJeans_def _ _ _)]
      exact ((measurable_const.mul measurable_fputDispersion).add measurable_const).inv
    exact (hm_wt.mul ((hm_f.comp hm_coe).mul (hm_f.comp hm_ff))).mul (hgm.comp hm_rm)
  have hH_int1 : IntegrableOn H (Ioo 0 x₀) volume :=
    integrableOn_fputK1_H_Ioo_lt hβ hγ hgm hgb hx₀
  have hH_int2 : IntegrableOn H (Ioo x₀ (2 * Real.pi)) volume := by
    refine ⟨hm_H.aestronglyMeasurable.restrict, ?_⟩
    have hH_y0 := integrableOn_fputK1_H_Ioo_lt hβ hγ hgm_neg hgb_neg hy₀
    have hlin_ref := lintegral_image_eq_lintegral_abs_deriv_mul
      (f := fun y : ℝ ↦ 2 * Real.pi - y) (f' := fun _ ↦ (-1 : ℝ))
      (measurableSet_Ioo : MeasurableSet (Ioo 0 y₀))
      (fun y _ ↦ ((hasDerivAt_const y (2 * Real.pi)).sub (hasDerivAt_id y)).congr_deriv
        (by norm_num) |>.hasDerivWithinAt)
      (fun a _ b _ hab ↦ by dsimp only at hab; linarith) (fun x ↦ ‖H x‖ₑ)
    rw [himg_dom] at hlin_ref
    rw [HasFiniteIntegral, hlin_ref]
    calc ∫⁻ y₂ in Ioo 0 y₀, ENNReal.ofReal |(-1 : ℝ)| * ‖H (2 * Real.pi - y₂)‖ₑ ∂volume
        = ∫⁻ y₂ in Ioo 0 y₀, ‖fputResonantWeight (y₀ : T) (y₂ : T) *
            (f (y₂ : T) * f (fputFourthFreq (y₀ : T) (y₂ : T))) *
            g (-fputResonantMap (y₀ : T) (y₂ : T))‖ₑ ∂volume := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun y₂ hy₂ ↦ ?_
          rw [abs_neg, abs_one, ENNReal.ofReal_one, one_mul, hright_congr y₂ hy₂]
      _ < ⊤ := hH_y0.2
  have hint_full := integrableOn_fputK1SymKernel_mul_Ioo hβ hγ hgm hgb hx₀
  let S₁ := {x₁ ∈ Ioo 0 (2 * Real.pi - x₀) | 0 < phiMinus x₀ x₁}
  let S₂ := {x₁ ∈ Ioo (2 * Real.pi - x₀) (2 * Real.pi) | 0 < phiMinus x₀ x₁}
  let S_pos := {x₁ ∈ Ioo 0 (2 * Real.pi) | 0 < phiMinus x₀ x₁}
  let S_zero := {x₁ ∈ Ioo 0 (2 * Real.pi) | phiMinus x₀ x₁ ≤ 0}
  have hS1_m : MeasurableSet S₁ :=
    measurableSet_Ioo.inter (measurableSet_lt measurable_const (continuous_phiMinus x₀).measurable)
  have hS2_m : MeasurableSet S₂ :=
    measurableSet_Ioo.inter (measurableSet_lt measurable_const (continuous_phiMinus x₀).measurable)
  have hS_pos_m : MeasurableSet S_pos :=
    measurableSet_Ioo.inter (measurableSet_lt measurable_const (continuous_phiMinus x₀).measurable)
  have hS_zero_m : MeasurableSet S_zero :=
    measurableSet_Ioo.inter (measurableSet_le (continuous_phiMinus x₀).measurable measurable_const)
  have hsplit_dom : (Ioo 0 (2 * Real.pi) : Set ℝ) =ᵐ[volume] Ioo 0 x₀ ∪ Ioo x₀ (2 * Real.pi) := by
    refine ae_eq_set.mpr ⟨?_, measure_mono_null (fun x ⟨hx, hnot⟩ ↦ ?_) measure_empty⟩
    · refine measure_mono_null (fun x ⟨⟨h1, h2⟩, hnot⟩ ↦ ?_) (Real.volume_singleton (a := x₀))
      rcases lt_trichotomy x x₀ with hlt | rfl | hgt
      · exact absurd (Or.inl ⟨h1, hlt⟩) hnot
      · rfl
      · exact absurd (Or.inr ⟨hgt, h2⟩) hnot
    · rcases hx with h | h
      · exact absurd ⟨h.1, h.2.trans hx₀.2⟩ hnot
      · exact absurd ⟨hx₀.1.trans h.1, h.2⟩ hnot
  have hdisj_dom : Disjoint (Ioo 0 x₀) (Ioo x₀ (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.1
  have hsplit_S : S_pos =ᵐ[volume] S₁ ∪ S₂ := by
    refine ae_eq_set.mpr ⟨?_, measure_mono_null (fun x ⟨hx, hnot⟩ ↦ ?_) measure_empty⟩
    · refine measure_mono_null (fun x ⟨⟨⟨h1, h2⟩, hp⟩, hnot⟩ ↦ ?_)
        (Real.volume_singleton (a := 2 * Real.pi - x₀))
      rcases lt_trichotomy x (2 * Real.pi - x₀) with hlt | heq | hgt
      · exact absurd (Or.inl ⟨⟨h1, hlt⟩, hp⟩) hnot
      · exact heq
      · exact absurd (Or.inr ⟨⟨hgt, h2⟩, hp⟩) hnot
    · rcases hx with ⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩
      · exact absurd ⟨⟨h1, h2.trans (by linarith [hx₀.1])⟩, hp⟩ hnot
      · exact absurd ⟨⟨(sub_pos.mpr hx₀.2).trans h1, h2⟩, hp⟩ hnot
  have hdisj_S : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.1.2 h2.1.1
  have hS1_sub : S₁ ⊆ Ioo 0 (2 * Real.pi) :=
    fun _ hx ↦ ⟨hx.1.1, hx.1.2.trans (by linarith [hx₀.1])⟩
  have hS2_sub : S₂ ⊆ Ioo 0 (2 * Real.pi) :=
    fun _ hx ↦ ⟨(sub_pos.mpr hx₀.2).trans hx.1.1, hx.1.2⟩
  have hS_pos_sub : S_pos ⊆ Ioo 0 (2 * Real.pi) := fun _ hx ↦ hx.1
  have hS_zero_sub : S_zero ⊆ Ioo 0 (2 * Real.pi) := fun _ hx ↦ hx.1
  have hS_union : Ioo 0 (2 * Real.pi) = S_pos ∪ S_zero := by
    ext x₁; constructor
    · intro hx
      rcases lt_or_ge 0 (phiMinus x₀ x₁) with hp | hp
      · exact Or.inl ⟨hx, hp⟩
      · exact Or.inr ⟨hx, hp⟩
    · rintro (hx | hx) <;> exact hx.1
  have hS_disj : Disjoint S_pos S_zero :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2.2
  have hzero_int : ∫ x₁ in S_zero, fputK1SymKernel β γ (x₀ : T) (x₁ : T) * g (x₁ : T) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x₁ hx₁ ↦ ?_
    have hF_eq : fputDenominatorMinus (x₀ : T) (x₁ : T) = phiMinus x₀ x₁ :=
      fputDenominatorMinus_eq_phiMinus ⟨hx₀.1.le, hx₀.2⟩ ⟨hx₁.1.1.le, hx₁.1.2⟩
    have hnot : ¬ (0 < fputDenominatorMinus (x₀ : T) (x₁ : T) ∧ (x₀ : T) ≠ 0 ∧ (x₁ : T) ≠ 0) :=
      fun h ↦ by linarith [hF_eq ▸ h.1, hx₁.2]
    rw [(fputK1SymKernel_bounds hβ hγ (x₀ : T) (x₁ : T)).2 hnot, zero_mul]
  calc ∫ x₂ in Ioo 0 (2 * Real.pi), H x₂
      = ∫ x₂ in Ioo 0 x₀ ∪ Ioo x₀ (2 * Real.pi), H x₂ := setIntegral_congr_set hsplit_dom
    _ = (∫ x₂ in Ioo 0 x₀, H x₂) + (∫ x₂ in Ioo x₀ (2 * Real.pi), H x₂) :=
        setIntegral_union hdisj_dom measurableSet_Ioo hH_int1 hH_int2
    _ = (∫ x₁ in S₁, fputK1SymKernel β γ (x₀ : T) (x₁ : T) * g (x₁ : T)) +
          (∫ x₁ in S₂, fputK1SymKernel β γ (x₀ : T) (x₁ : T) * g (x₁ : T)) := by
        rw [hleft, hright, add_comm]
    _ = ∫ x₁ in S₁ ∪ S₂, fputK1SymKernel β γ (x₀ : T) (x₁ : T) * g (x₁ : T) :=
        (setIntegral_union hdisj_S hS2_m (hint_full.mono_set hS1_sub)
          (hint_full.mono_set hS2_sub)).symm
    _ = ∫ x₁ in S_pos, fputK1SymKernel β γ (x₀ : T) (x₁ : T) * g (x₁ : T) :=
        setIntegral_congr_set hsplit_S.symm
    _ = (∫ x₁ in S_pos, fputK1SymKernel β γ (x₀ : T) (x₁ : T) * g (x₁ : T)) +
          (∫ x₁ in S_zero, fputK1SymKernel β γ (x₀ : T) (x₁ : T) * g (x₁ : T)) := by
        rw [hzero_int, add_zero]
    _ = ∫ x₁ in S_pos ∪ S_zero, fputK1SymKernel β γ (x₀ : T) (x₁ : T) * g (x₁ : T) :=
        (setIntegral_union hS_disj hS_zero_m (hint_full.mono_set hS_pos_sub)
          (hint_full.mono_set hS_zero_sub)).symm
    _ = ∫ x₁ in Ioo 0 (2 * Real.pi), fputK1SymKernel β γ (x₀ : T) (x₁ : T) * g (x₁ : T) := by
        rw [← hS_union]

/-- Printed $K_1$ kernel from `\eqref{chardonneret}` (`arXiv:2606.01358v1`, Section 8.3,
line 2744), which omits the factor of $2$ from the $2$-to-$1$ branch parameterization. -/
def fputPrintedK1Kernel (β γ : ℝ) (ξ₀ ξ₁ : AddCircle (2 * Real.pi)) : ℝ :=
  let x₀ := toIcoTwoPi ξ₀; let x₁ := toIcoTwoPi ξ₁
  let ω₀ := fputDispersion ξ₀; let ω₁ := fputDispersion ξ₁
  let F := fputDenominatorMinus ξ₀ ξ₁
  if 0 < F ∧ ξ₀ ≠ 0 ∧ ξ₁ ≠ 0 then
    let p := ω₀ * ω₁ * Real.tan ((x₀ + x₁) / 4) ^ 2
    (1 / Real.sqrt F) * (ω₀ * ω₁ * p) / (β ^ 2 * p + β * γ * (ω₀ + ω₁) + γ ^ 2)
  else 0

theorem fputPrintedK1Kernel_eq_half (β γ : ℝ) (ξ₀ ξ₁ : AddCircle (2 * Real.pi)) :
    fputPrintedK1Kernel β γ ξ₀ ξ₁ = (1 / 2 : ℝ) * fputK1SymKernel β γ ξ₀ ξ₁ := by
  dsimp only [fputPrintedK1Kernel, fputK1SymKernel]
  split_ifs <;> ring

/-- **Symmetric Kernel Counterexample** (`arXiv:2606.01358v1`, Section 8.3, `\eqref{chardonneret}`,
line 2744): the printed kernel formula for $K_1$ is strictly half of the actual integral
operator `fputLinearizedK1`, failing on `g = 1` at `β = 0, γ = 1, ξ₀ = π`. -/
theorem counterexample_printed_fputK1Kernel_factor :
    let ξ₀ : AddCircle (2 * Real.pi) := (Real.pi : AddCircle (2 * Real.pi))
    let g : AddCircle (2 * Real.pi) → ℝ := fun _ ↦ 1
    0 < fputLinearizedK1 0 1 g ξ₀ ∧
      ∫ ξ₁, fputPrintedK1Kernel 0 1 ξ₀ ξ₁ * g ξ₁ ∂brillouinMeasure =
        (1 / 2 : ℝ) * fputLinearizedK1 0 1 g ξ₀ ∧
      ∫ ξ₁, fputPrintedK1Kernel 0 1 ξ₀ ξ₁ * g ξ₁ ∂brillouinMeasure ≠
        fputLinearizedK1 0 1 g ξ₀ := by
  intro ξ₀ g
  have hx₀ : Real.pi ∈ Ioo 0 (2 * Real.pi) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hξ₀_ne : ξ₀ ≠ 0 := by
    rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩]
    exact Real.pi_pos
  have hsym := fputLinearizedK1_eq_integral_symKernel (β := 0) (γ := 1) (C := 1) (g := g)
    le_rfl one_pos measurable_const (fun _ ↦ by dsimp [g]; norm_num) hξ₀_ne
  have hhalf : ∫ ξ₁, fputPrintedK1Kernel 0 1 ξ₀ ξ₁ * g ξ₁ ∂brillouinMeasure =
      (1 / 2 : ℝ) * fputLinearizedK1 0 1 g ξ₀ := by
    rw [hsym]
    calc ∫ ξ₁, fputPrintedK1Kernel 0 1 ξ₀ ξ₁ * g ξ₁ ∂brillouinMeasure
        = ∫ ξ₁, (1 / 2 : ℝ) * (fputK1SymKernel 0 1 ξ₀ ξ₁ * g ξ₁) ∂brillouinMeasure := by
          refine integral_congr_ae (Eventually.of_forall fun ξ₁ ↦ ?_)
          dsimp only
          rw [fputPrintedK1Kernel_eq_half]; ring
      _ = (1 / 2 : ℝ) * ∫ ξ₁, fputK1SymKernel 0 1 ξ₀ ξ₁ * g ξ₁ ∂brillouinMeasure :=
          integral_const_mul _ _
  have hpos_K : 0 < fputLinearizedK1 0 1 g ξ₀ := by
    rw [hsym, integral_brillouinMeasure_eq_intervalIntegral _ 0, zero_add,
      intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo]
    obtain ⟨_, x₁'', _, _, hmx1'', hx1'', _, _, _, _, _, hpos_phi2, _⟩ :=
      phiMinus_roots_and_lower_bound hx₀
    have hint := integrableOn_fputK1SymKernel_mul_Ioo (β := 0) (γ := 1) (C := 1) (g := g)
      le_rfl one_pos measurable_const (fun _ ↦ by dsimp [g]; norm_num) hx₀
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun x₁ ↦
        mul_nonneg (fputK1SymKernel_nonneg le_rfl one_pos _ _) zero_le_one) hint]
    have hsub : Ioo x₁'' (2 * Real.pi) ⊆
        Function.support (fun x₁ ↦ fputK1SymKernel 0 1 ξ₀ (x₁ : T) * g (x₁ : T)) ∩
          Ioo 0 (2 * Real.pi) := by
      intro x₁ hx₁
      have hx₁_mem : x₁ ∈ Ioo 0 (2 * Real.pi) :=
        ⟨(by linarith [Real.pi_pos] : 0 < 2 * Real.pi - Real.pi).trans (hmx1''.trans hx₁.1),
          hx₁.2⟩
      refine ⟨?_, hx₁_mem⟩
      have hx₁_ne : (x₁ : T) ≠ 0 := by
        rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hx₁_mem.1.le, hx₁_mem.2⟩]
        exact hx₁_mem.1
      have hphi_pos : 0 < phiMinus Real.pi x₁ := hpos_phi2 x₁ ⟨hx₁.1, hx₁.2.le⟩
      have hF_eq : fputDenominatorMinus ξ₀ (x₁ : T) = phiMinus Real.pi x₁ :=
        fputDenominatorMinus_eq_phiMinus ⟨hx₀.1.le, hx₀.2⟩ ⟨hx₁_mem.1.le, hx₁_mem.2⟩
      have harg_mem : (toIcoTwoPi ξ₀ + toIcoTwoPi (x₁ : T)) / 4 ∈
          Ioo (Real.pi / 2) (3 * Real.pi / 4) := by
        rw [toIcoTwoPi_coe_of_mem ⟨hx₀.1.le, hx₀.2⟩,
          toIcoTwoPi_coe_of_mem ⟨hx₁_mem.1.le, hx₁_mem.2⟩]
        have hx1_gt : Real.pi < x₁ := by linarith [hx₁.1]
        exact ⟨by linarith, by linarith [hx₁.2]⟩
      have hsin_pos : 0 < Real.sin ((toIcoTwoPi ξ₀ + toIcoTwoPi (x₁ : T)) / 4) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith [harg_mem.1, Real.pi_pos])
          (by linarith [harg_mem.2, Real.pi_pos])
      have hcos_neg : Real.cos ((toIcoTwoPi ξ₀ + toIcoTwoPi (x₁ : T)) / 4) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt harg_mem.1 (by linarith [harg_mem.2, Real.pi_pos])
      have htan_sq_pos : 0 < Real.tan ((toIcoTwoPi ξ₀ + toIcoTwoPi (x₁ : T)) / 4) ^ 2 := by
        rw [Real.tan_eq_sin_div_cos]
        exact sq_pos_of_ne_zero (div_ne_zero hsin_pos.ne' hcos_neg.ne)
      have hω₀_pos : 0 < fputDispersion ξ₀ := (fputDispersion_pos_iff ξ₀).2 hξ₀_ne
      have hω₁_pos : 0 < fputDispersion (x₁ : T) := (fputDispersion_pos_iff (x₁ : T)).2 hx₁_ne
      rw [Function.mem_support]; dsimp only [fputK1SymKernel, g]
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hF_eq ▸ hphi_pos, hξ₀_ne, hx₁_ne⟩)]
      simp only [zero_pow two_ne_zero, zero_mul, add_zero, zero_add, one_pow, div_one, mul_one]
      have hpos_val : 0 < (2 / Real.sqrt (fputDenominatorMinus ξ₀ (x₁ : T))) *
          (fputDispersion ξ₀ * fputDispersion (x₁ : T) *
            (fputDispersion ξ₀ * fputDispersion (x₁ : T) *
              Real.tan ((toIcoTwoPi ξ₀ + toIcoTwoPi (x₁ : T)) / 4) ^ 2)) := by
        have hF_pos : 0 < fputDenominatorMinus ξ₀ (x₁ : T) := hF_eq ▸ hphi_pos
        positivity
      exact hpos_val.ne'
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Real.volume_Ioo, ENNReal.ofReal_pos]
    linarith
  exact ⟨hpos_K, hhalf, by linarith⟩

end BranchRepresentation

end Papers.arxiv_2606_01358

end
end
