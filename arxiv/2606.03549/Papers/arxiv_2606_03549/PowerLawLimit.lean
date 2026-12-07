module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim A. Porvatov, Andrey A. Dukhovny, and Andrey M. Lange, "How Many Trees in a Random Forest?
A Revisited Approach With Plateau Search and Optuna Integration", arXiv:2606.03549 (v2),
https://arxiv.org/abs/2606.03549 (IEEE Access 14, 2026, pp. 93670-93693, DOI:
10.1109/ACCESS.2026.3705574). Original paper copyright (c) 2026 the authors, licensed under CC BY
4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2606_03549.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Power-Law Score Tail and Limiting Score Gap Bounds (Proposition 1)

This module formalizes Proposition 1 and the limiting tolerance relation `ε_∞ = ε / (1 - sf^(-γ))`
from Section 3.3 and the Appendix of Porvatov, Dukhovny, and Lange, *How Many Trees in a Random
Forest? A Revisited Approach With Plateau Search and Optuna Integration* (`arXiv:2606.03549v2`).

## Main declarations

- `Papers.«arxiv-2606.03549».HasPowerLawTail`: power-law residual score trajectory
  `S(T) = S_∞ + c * T^(-γ) + o(T^(-γ))` as `T → ∞`.
- `Papers.«arxiv-2606.03549».epsInf`: effective relative tolerance to the infinite-forest limit,
  `ε_∞ = ε / (1 - sf^(-γ))`.
- `Papers.«arxiv-2606.03549».plateau_limit_alpha_signed_equiv`: signed asymptotic equivalence
  `S(B) - S_∞ ~ (S(B) - S(R(B))) / (1 - sf^(-γ))` for any `R(B)` with `R(B) / (sf * B) → 1`.
- `Papers.«arxiv-2606.03549».plateau_limit_alpha_equiv`: Proposition 1 Part 1
  (`eq:ratio_limit_plateau`), `|S_∞ - S(B)| ~ |S(R(B)) - S(B)| / (1 - sf^(-γ))` as `B → ∞` (with
  specializations to exact `R(B) = sf * B` and rounded integer `R(B) = ⌊sf * B + 1/2⌋`).
- `Papers.«arxiv-2606.03549».plateau_limit_alpha_rel_bound`,
  `Papers.«arxiv-2606.03549».plateau_limit_alpha_rel_bound_mul`: Proposition 1 Part 2
  (`eq:plateau_limit_alpha_rel`), `|(S_∞ - S(B)) / S(B)| ≤ ε / (1 - sf^(-γ)) + o(1)` whenever
  `|(S(R(B)) - S(B)) / S(B)| ≤ ε` (both for general `R(B) / (sf * B) → 1` and exact
  `R(B) = sf * B`).
- `Papers.«arxiv-2606.03549».plateau_limit_alpha_upper_of_neg`,
  `Papers.«arxiv-2606.03549».plateau_limit_alpha_lower_of_pos`: signed one-sided asymptotic bounds
  for greater-is-better scores (`c < 0`) and error-like scores (`c > 0`).
- `Papers.«arxiv-2606.03549».nat_plateau_limit_alpha_equiv`,
  `Papers.«arxiv-2606.03549».nat_plateau_limit_alpha_rel_bound`: discrete sequence (`ℕ → ℝ`)
  versions with nearest-integer tree-count updates.

## Source correspondence

- `main.tex`:
  - Section 3.3 (`\eqref{eq:score_tail_alpha}`, `\label{prop:plateau_limit_alpha}`,
    `\eqref{eq:ratio_limit_plateau}`–`\eqref{eq:eps_inf}`, lines 952–1024) and Appendix
    (lines 1679–1714).
-/

@[expose] public section

noncomputable section

open Asymptotics Filter Real
open scoped Topology

namespace Papers.arxiv_2606_03549

/-- Power-law residual tail condition `S(T) = S_∞ + c * T^(-γ) + o(T^(-γ))` as `T → ∞`. -/
def HasPowerLawTail (S : ℝ → ℝ) (S_inf c γ : ℝ) : Prop :=
  (fun T : ℝ ↦ S T - (S_inf + c * T ^ (-γ))) =o[atTop] (fun T : ℝ ↦ T ^ (-γ))

/-- Unfolding formula for `HasPowerLawTail`. -/
theorem hasPowerLawTail_def (S : ℝ → ℝ) (S_inf c γ : ℝ) :
    HasPowerLawTail S S_inf c γ ↔
      (fun T : ℝ ↦ S T - (S_inf + c * T ^ (-γ))) =o[atTop] (fun T : ℝ ↦ T ^ (-γ)) :=
  Iff.rfl

/-- Effective limiting tolerance `ε_∞ = ε / (1 - sf^(-γ))`. -/
def epsInf (ε sf γ : ℝ) : ℝ :=
  ε / (1 - sf ^ (-γ))

/-- Unfolding formula for `epsInf`. -/
theorem epsInf_def (ε sf γ : ℝ) : epsInf ε sf γ = ε / (1 - sf ^ (-γ)) :=
  rfl

/-- For `1 < sf` and `0 < γ`, the denominator factor `1 - sf^(-γ)` is strictly positive
(and `< 1`). -/
private theorem one_sub_rpow_neg_pos {sf γ : ℝ} (hsf : 1 < sf) (hγ : 0 < γ) :
    0 < 1 - sf ^ (-γ) := by
  have hlt : sf ^ (-γ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hsf (neg_neg_of_pos hγ)
  linarith

/-- Helper: under `HasPowerLawTail S S_inf c γ` (`c ≠ 0`), `S(B) - S_∞ ~ c * B^(-γ)` as
`B → ∞`. -/
private theorem hasPowerLawTail_sub_isEquivalent {S : ℝ → ℝ} {S_inf c γ : ℝ}
    (hTail : HasPowerLawTail S S_inf c γ) (hc : c ≠ 0) :
    (fun B : ℝ ↦ S B - S_inf) ~[atTop] (fun B : ℝ ↦ c * B ^ (-γ)) := by
  rw [IsEquivalent]
  convert ((hasPowerLawTail_def S S_inf c γ).mp hTail).trans_isBigO
    (isBigO_refl _ _ |>.const_mul_right hc) using 2 with B
  simp only [Pi.sub_apply]
  ring

/-- Helper: under `HasPowerLawTail S S_inf c γ` (`c ≠ 0`, `γ > 0`), `S(B) → S_∞` as `B → ∞`. -/
private theorem tendsto_of_hasPowerLawTail {S : ℝ → ℝ} {S_inf c γ : ℝ}
    (hTail : HasPowerLawTail S S_inf c γ) (hγ : 0 < γ) :
    Tendsto S atTop (nhds S_inf) := by
  have h1 : Tendsto (fun T : ℝ ↦ S T - (S_inf + c * T ^ (-γ))) atTop (nhds 0) :=
    ((hasPowerLawTail_def S S_inf c γ).mp hTail).trans_tendsto (tendsto_rpow_neg_atTop hγ)
  have h2 : Tendsto (fun T : ℝ ↦ S_inf + c * T ^ (-γ)) atTop (nhds S_inf) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add ((tendsto_rpow_neg_atTop hγ).const_mul c)
  have hsum : (fun T : ℝ ↦ (S T - (S_inf + c * T ^ (-γ))) + (S_inf + c * T ^ (-γ))) = S := by
    ext T
    ring
  simpa only [zero_add, hsum] using h1.add h2

/-- Helper: under `HasPowerLawTail S S_inf c γ` (`c ≠ 0`, `γ > 0`), eventually `S(B) ≠ 0`. -/
private theorem eventually_ne_zero_of_hasPowerLawTail {S : ℝ → ℝ} {S_inf c γ : ℝ}
    (hTail : HasPowerLawTail S S_inf c γ) (hc : c ≠ 0) (hγ : 0 < γ) :
    ∀ᶠ B : ℝ in atTop, S B ≠ 0 := by
  by_cases hS : S_inf = 0
  · subst hS
    obtain ⟨φ, hφ, hmul⟩ := (hasPowerLawTail_sub_isEquivalent hTail hc).exists_eq_mul
    filter_upwards [hmul, hφ.eventually_ne one_ne_zero, eventually_gt_atTop 0] with
      B hB hφB hB_pos
    simp only [Pi.mul_apply, sub_zero] at hB
    rw [hB]
    exact mul_ne_zero hφB (mul_ne_zero hc (Real.rpow_pos_of_pos hB_pos _).ne')
  · exact (tendsto_of_hasPowerLawTail hTail hγ).eventually_ne hS

/-- Helper: if `R(B) / (sf * B) → 1` (`sf > 0`), then `R(B) → ∞` as `B → ∞`. -/
private theorem tendsto_atTop_of_div_mul_tendsto_one {R : ℝ → ℝ} {sf : ℝ} (hsf : 0 < sf)
    (hR : Tendsto (fun B : ℝ ↦ R B / (sf * B)) atTop (nhds 1)) :
    Tendsto R atTop atTop := by
  have h1 : Tendsto (fun B : ℝ ↦ (R B / (sf * B)) * (sf * B)) atTop atTop :=
    Filter.Tendsto.pos_mul_atTop zero_lt_one hR (tendsto_id.const_mul_atTop hsf)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with B hB
  have hne : sf * B ≠ 0 := mul_ne_zero hsf.ne' hB.ne'
  exact div_mul_cancel₀ _ hne

/-- Helper: if `R(B) / (sf * B) → 1` (`sf > 0`), then `R(B)^(-γ) ~ sf^(-γ) * B^(-γ)` as
`B → ∞`. -/
private theorem rpow_neg_comp_isEquivalent {R : ℝ → ℝ} {sf γ : ℝ} (hsf : 0 < sf)
    (hR : Tendsto (fun B : ℝ ↦ R B / (sf * B)) atTop (nhds 1)) :
    (fun B : ℝ ↦ (R B) ^ (-γ)) ~[atTop] (fun B : ℝ ↦ sf ^ (-γ) * B ^ (-γ)) := by
  have hRat : Tendsto (fun B : ℝ ↦ (R B / (sf * B)) ^ (-γ)) atTop (nhds ((1 : ℝ) ^ (-γ))) :=
    (Real.continuousAt_rpow_const 1 (-γ) (Or.inl one_ne_zero)).tendsto.comp hR
  rw [Real.one_rpow] at hRat
  have hev : (fun B : ℝ ↦ (R B) ^ (-γ)) =ᶠ[atTop]
      fun B : ℝ ↦ (R B / (sf * B)) ^ (-γ) * (sf ^ (-γ) * B ^ (-γ)) := by
    have hR_top := tendsto_atTop_of_div_mul_tendsto_one hsf hR
    filter_upwards [eventually_gt_atTop 0, hR_top.eventually_gt_atTop 0] with B hB hRB
    have h1 : R B = (R B / (sf * B)) * (sf * B) :=
      (div_mul_cancel₀ _ (mul_ne_zero hsf.ne' hB.ne')).symm
    conv_lhs =>
      rw [h1, Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hsf.le hB.le]
  exact isEquivalent_iff_exists_eq_mul.mpr ⟨fun B ↦ (R B / (sf * B)) ^ (-γ), hRat, hev⟩

/-- Signed asymptotic equivalence: under `S(T) = S_∞ + c * T^(-γ) + o(T^(-γ))`
(`c ≠ 0`, `γ > 0`) and `R(B) / (sf * B) → 1` (`sf > 1`),
`S(B) - S_∞ ~ (S(B) - S(R(B))) / (1 - sf^(-γ))` as `B → ∞`. -/
theorem plateau_limit_alpha_signed_equiv {S R : ℝ → ℝ} {S_inf c γ sf : ℝ}
    (hTail : HasPowerLawTail S S_inf c γ) (hc : c ≠ 0) (hγ : 0 < γ) (hsf : 1 < sf)
    (hR : Tendsto (fun B : ℝ ↦ R B / (sf * B)) atTop (nhds 1)) :
    (fun B : ℝ ↦ S B - S_inf) ~[atTop]
      (fun B : ℝ ↦ (S B - S (R B)) / (1 - sf ^ (-γ))) := by
  have hsf_pos : 0 < sf := lt_trans zero_lt_one hsf
  have hden_pos : 0 < 1 - sf ^ (-γ) := one_sub_rpow_neg_pos hsf hγ
  have hR_top : Tendsto R atTop atTop := tendsto_atTop_of_div_mul_tendsto_one hsf_pos hR
  have hB_equiv := hasPowerLawTail_sub_isEquivalent hTail hc
  have hR_tail : (fun B : ℝ ↦ S (R B) - (S_inf + c * (R B) ^ (-γ))) =o[atTop]
      (fun B : ℝ ↦ B ^ (-γ)) := by
    have hcomp := ((hasPowerLawTail_def S S_inf c γ).mp hTail).comp_tendsto hR_top
    have hrpow : (fun B : ℝ ↦ (R B) ^ (-γ)) =O[atTop] (fun B : ℝ ↦ B ^ (-γ)) :=
      (rpow_neg_comp_isEquivalent hsf_pos hR).isBigO.trans
        (isBigO_const_mul_self (sf ^ (-γ)) (fun B : ℝ ↦ B ^ (-γ)) atTop)
    exact hcomp.trans_isBigO hrpow
  have hR_equiv : (fun B : ℝ ↦ S (R B) - S_inf) ~[atTop]
      (fun B : ℝ ↦ c * sf ^ (-γ) * B ^ (-γ)) := by
    have h1 : (fun B : ℝ ↦ S (R B) - S_inf) ~[atTop] (fun B : ℝ ↦ c * (R B) ^ (-γ)) := by
      rw [IsEquivalent]
      have hrpow_symm : (fun B : ℝ ↦ B ^ (-γ)) =O[atTop] (fun B : ℝ ↦ (R B) ^ (-γ)) :=
        (isBigO_self_const_mul (c := sf ^ (-γ)) (Real.rpow_pos_of_pos hsf_pos _).ne'
          (fun B : ℝ ↦ B ^ (-γ)) atTop).trans
          (rpow_neg_comp_isEquivalent hsf_pos hR).isBigO_symm
      convert hR_tail.trans_isBigO (hrpow_symm.const_mul_right hc) using 2 with B
      simp only [Pi.sub_apply]
      ring
    have h2 : (fun B : ℝ ↦ c * (R B) ^ (-γ)) ~[atTop]
        (fun B : ℝ ↦ c * (sf ^ (-γ) * B ^ (-γ))) :=
      (IsEquivalent.refl (u := fun _ : ℝ ↦ c)).mul (rpow_neg_comp_isEquivalent hsf_pos hR)
    simpa only [mul_assoc] using h1.trans h2
  have hdiff_equiv : (fun B : ℝ ↦ S B - S (R B)) ~[atTop]
      (fun B : ℝ ↦ c * (1 - sf ^ (-γ)) * B ^ (-γ)) := by
    rw [IsEquivalent]
    have h1 : (fun B : ℝ ↦ S B - (S_inf + c * B ^ (-γ))) =o[atTop]
        (fun B : ℝ ↦ c * (1 - sf ^ (-γ)) * B ^ (-γ)) :=
      ((hasPowerLawTail_def S S_inf c γ).mp hTail).trans_isBigO
        (isBigO_refl _ _ |>.const_mul_right (mul_ne_zero hc hden_pos.ne'))
    have h2 : (fun B : ℝ ↦ S (R B) - (S_inf + c * sf ^ (-γ) * B ^ (-γ))) =o[atTop]
        (fun B : ℝ ↦ c * (1 - sf ^ (-γ)) * B ^ (-γ)) := by
      have h2' := hR_equiv.isLittleO.trans_isBigO
        (isBigO_const_mul_self (c * sf ^ (-γ)) _ atTop |>.trans
          (isBigO_refl _ _ |>.const_mul_right (mul_ne_zero hc hden_pos.ne')))
      convert h2' using 2 with B
      simp only [Pi.sub_apply]
      ring
    convert h1.sub h2 using 2 with B
    simp only [Pi.sub_apply]
    ring
  have hdiv_equiv : (fun B : ℝ ↦ (S B - S (R B)) / (1 - sf ^ (-γ))) ~[atTop]
      (fun B : ℝ ↦ c * B ^ (-γ)) := by
    have h1 := hdiff_equiv.div (IsEquivalent.refl (u := fun _ : ℝ ↦ 1 - sf ^ (-γ)))
    have heq : (fun B : ℝ ↦ (c * (1 - sf ^ (-γ)) * B ^ (-γ)) / (1 - sf ^ (-γ))) =
        fun B : ℝ ↦ c * B ^ (-γ) := by
      ext B
      field_simp [hden_pos.ne']
    exact h1.congr_right (EventuallyEq.of_eq heq)
  exact hB_equiv.trans hdiv_equiv.symm

/-- Asymptotic equivalence of the limiting gap: under `S(T) = S_∞ + c * T^(-γ) + o(T^(-γ))`
(`c ≠ 0`, `γ > 0`) and `R(B) / (sf * B) → 1` (`sf > 1`),
`|S_∞ - S(B)| ~ |S(R(B)) - S(B)| / (1 - sf^(-γ))` as `B → ∞`. -/
theorem plateau_limit_alpha_equiv {S R : ℝ → ℝ} {S_inf c γ sf : ℝ}
    (hTail : HasPowerLawTail S S_inf c γ) (hc : c ≠ 0) (hγ : 0 < γ) (hsf : 1 < sf)
    (hR : Tendsto (fun B : ℝ ↦ R B / (sf * B)) atTop (nhds 1)) :
    (fun B : ℝ ↦ |S_inf - S B|) ~[atTop]
      (fun B : ℝ ↦ |S (R B) - S B| / (1 - sf ^ (-γ))) := by
  have hden_pos : 0 < 1 - sf ^ (-γ) := one_sub_rpow_neg_pos hsf hγ
  have hs := plateau_limit_alpha_signed_equiv hTail hc hγ hsf hR
  obtain ⟨φ, hφ, heq⟩ := hs.exists_eq_mul
  refine isEquivalent_iff_exists_eq_mul.mpr ⟨fun B ↦ |φ B|, by simpa using hφ.abs, ?_⟩
  filter_upwards [heq] with B hB
  simp only [Pi.mul_apply] at hB ⊢
  rw [abs_sub_comm S_inf (S B), hB, abs_mul, abs_div, abs_sub_comm (S (R B)) (S B),
    abs_of_pos hden_pos]

/-- Specialization of the limiting-gap equivalence to exact multiplicative `R(B) = sf * B`. -/
theorem plateau_limit_alpha_equiv_mul {S : ℝ → ℝ} {S_inf c γ sf : ℝ}
    (hTail : HasPowerLawTail S S_inf c γ) (hc : c ≠ 0) (hγ : 0 < γ) (hsf : 1 < sf) :
    (fun B : ℝ ↦ |S_inf - S B|) ~[atTop]
      (fun B : ℝ ↦ |S (sf * B) - S B| / (1 - sf ^ (-γ))) := by
  refine plateau_limit_alpha_equiv hTail hc hγ hsf ?_
  have hev : (fun B : ℝ ↦ (sf * B) / (sf * B)) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with B hB
    exact div_self (mul_ne_zero (lt_trans zero_lt_one hsf).ne' hB.ne')
  exact tendsto_const_nhds.congr' hev.symm

/-- Asymptotic relative-gap bound: if in addition `|(S_R - S_B) / S_B| ≤ ε`
as `B → ∞`, then `|(S_∞ - S_B) / S_B| ≤ ε / (1 - sf^(-γ)) + r(B)` with `r(B) → 0`. -/
theorem plateau_limit_alpha_rel_bound {S R : ℝ → ℝ} {S_inf c γ sf ε : ℝ}
    (hTail : HasPowerLawTail S S_inf c γ) (hc : c ≠ 0) (hγ : 0 < γ) (hsf : 1 < sf)
    (hR : Tendsto (fun B : ℝ ↦ R B / (sf * B)) atTop (nhds 1))
    (hPlat : ∀ᶠ B : ℝ in atTop, |S (R B) - S B| / |S B| ≤ ε) :
    ∃ r : ℝ → ℝ, Tendsto r atTop (nhds 0) ∧
      ∀ᶠ B : ℝ in atTop, |S_inf - S B| / |S B| ≤ epsInf ε sf γ + r B := by
  have hden_pos : 0 < 1 - sf ^ (-γ) := one_sub_rpow_neg_pos hsf hγ
  have heq := plateau_limit_alpha_equiv hTail hc hγ hsf hR
  obtain ⟨φ, hφ, hmul⟩ := heq.exists_eq_mul
  refine ⟨fun B ↦ ε * |(φ B - 1) / (1 - sf ^ (-γ))|, ?_, ?_⟩
  · have hsub : Tendsto (fun B : ℝ ↦ (φ B - 1) / (1 - sf ^ (-γ))) atTop (nhds 0) := by
      simpa using (hφ.sub_const (1 : ℝ)).div_const (1 - sf ^ (-γ))
    simpa using hsub.abs.const_mul ε
  · filter_upwards [hmul, hPlat] with B hB hPB
    simp only [Pi.mul_apply] at hB
    have hsplit : |S_inf - S B| / |S B| =
        (|S (R B) - S B| / |S B|) / (1 - sf ^ (-γ)) +
          ((φ B - 1) / (1 - sf ^ (-γ))) * (|S (R B) - S B| / |S B|) := by
      rw [hB]
      ring
    have hterm1 : (|S (R B) - S B| / |S B|) / (1 - sf ^ (-γ)) ≤ epsInf ε sf γ := by
      rw [epsInf_def]
      exact div_le_div_of_nonneg_right hPB hden_pos.le
    have hterm2 : ((φ B - 1) / (1 - sf ^ (-γ))) * (|S (R B) - S B| / |S B|) ≤
        ε * |(φ B - 1) / (1 - sf ^ (-γ))| := by
      calc
        ((φ B - 1) / (1 - sf ^ (-γ))) * (|S (R B) - S B| / |S B|)
          ≤ |((φ B - 1) / (1 - sf ^ (-γ))) * (|S (R B) - S B| / |S B|)| := le_abs_self _
        _ = |(φ B - 1) / (1 - sf ^ (-γ))| * (|S (R B) - S B| / |S B|) := by
            simp only [abs_mul, abs_div, abs_abs]
        _ ≤ |(φ B - 1) / (1 - sf ^ (-γ))| * ε :=
            mul_le_mul_of_nonneg_left hPB (abs_nonneg _)
        _ = ε * |(φ B - 1) / (1 - sf ^ (-γ))| := mul_comm _ _
    linarith

/-- Specialization of the relative-gap bound to exact multiplicative `R(B) = sf * B`: if
`|(S(sf * B) - S(B)) / S(B)| ≤ ε` eventually as `B → ∞`, then
`|(S_∞ - S(B)) / S(B)| ≤ ε / (1 - sf^(-γ)) + r(B)` with `r(B) → 0`. -/
theorem plateau_limit_alpha_rel_bound_mul {S : ℝ → ℝ} {S_inf c γ sf ε : ℝ}
    (hTail : HasPowerLawTail S S_inf c γ) (hc : c ≠ 0) (hγ : 0 < γ) (hsf : 1 < sf)
    (hPlat : ∀ᶠ B : ℝ in atTop, |S (sf * B) - S B| / |S B| ≤ ε) :
    ∃ r : ℝ → ℝ, Tendsto r atTop (nhds 0) ∧
      ∀ᶠ B : ℝ in atTop, |S_inf - S B| / |S B| ≤ epsInf ε sf γ + r B := by
  refine plateau_limit_alpha_rel_bound hTail hc hγ hsf ?_ hPlat
  have hev : (fun B : ℝ ↦ (sf * B) / (sf * B)) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with B hB
    exact div_self (mul_ne_zero (lt_trans zero_lt_one hsf).ne' hB.ne')
  exact tendsto_const_nhds.congr' hev.symm

/-- Signed upper bound for greater-is-better scores (`c < 0`): eventually `S_B < S_∞` and
`S_∞ ≤ S_B + |S_B| * (ε_∞ + r(B))` with `r(B) → 0`. -/
theorem plateau_limit_alpha_upper_of_neg {S R : ℝ → ℝ} {S_inf c γ sf ε : ℝ}
    (hTail : HasPowerLawTail S S_inf c γ) (hc : c < 0) (hγ : 0 < γ) (hsf : 1 < sf)
    (hR : Tendsto (fun B : ℝ ↦ R B / (sf * B)) atTop (nhds 1))
    (hPlat : ∀ᶠ B : ℝ in atTop, |S (R B) - S B| / |S B| ≤ ε) :
    ∃ r : ℝ → ℝ, Tendsto r atTop (nhds 0) ∧
      ∀ᶠ B : ℝ in atTop, S B < S_inf ∧ S_inf ≤ S B + |S B| * (epsInf ε sf γ + r B) := by
  obtain ⟨r, hr_lim, hr_bound⟩ :=
    plateau_limit_alpha_rel_bound hTail hc.ne hγ hsf hR hPlat
  obtain ⟨φ, hφ, hmul⟩ := (hasPowerLawTail_sub_isEquivalent hTail hc.ne).exists_eq_mul
  have hneg_ev : ∀ᶠ B : ℝ in atTop, S B - S_inf < 0 := by
    filter_upwards [hmul, hφ.eventually (lt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with
      B hB hφB hB_pos
    simp only [Pi.mul_apply] at hB
    rw [hB]
    exact mul_neg_of_pos_of_neg hφB (mul_neg_of_neg_of_pos hc (Real.rpow_pos_of_pos hB_pos _))
  have hne_ev := eventually_ne_zero_of_hasPowerLawTail hTail hc.ne hγ
  refine ⟨r, hr_lim, ?_⟩
  filter_upwards [hneg_ev, hr_bound, hne_ev] with B hlt hrel hSB0
  have hSB_lt : S B < S_inf := sub_neg.mp hlt
  have habs_pos : 0 < |S B| := abs_pos.mpr hSB0
  refine ⟨hSB_lt, ?_⟩
  have hmul' : |S_inf - S B| ≤ |S B| * (epsInf ε sf γ + r B) := by
    calc
      |S_inf - S B| = (|S_inf - S B| / |S B|) * |S B| := (div_mul_cancel₀ _ habs_pos.ne').symm
      _ ≤ (epsInf ε sf γ + r B) * |S B| := mul_le_mul_of_nonneg_right hrel habs_pos.le
      _ = |S B| * (epsInf ε sf γ + r B) := mul_comm _ _
  rw [abs_of_pos (sub_pos.mpr hSB_lt)] at hmul'
  linarith

/-- Positive-limit specialization for greater-is-better scores (`c < 0`, `S_∞ > 0`):
eventually `0 < S_B < S_∞ ≤ S_B * (1 + ε_∞ + r(B))` with `r(B) → 0`. -/
theorem plateau_limit_alpha_upper_of_neg_of_pos {S R : ℝ → ℝ} {S_inf c γ sf ε : ℝ}
    (hTail : HasPowerLawTail S S_inf c γ) (hS_pos : 0 < S_inf) (hc : c < 0) (hγ : 0 < γ)
    (hsf : 1 < sf) (hR : Tendsto (fun B : ℝ ↦ R B / (sf * B)) atTop (nhds 1))
    (hPlat : ∀ᶠ B : ℝ in atTop, |S (R B) - S B| / |S B| ≤ ε) :
    ∃ r : ℝ → ℝ, Tendsto r atTop (nhds 0) ∧
      ∀ᶠ B : ℝ in atTop,
        0 < S B ∧ S B < S_inf ∧ S_inf ≤ S B * (1 + epsInf ε sf γ + r B) := by
  obtain ⟨r, hr_lim, hr_ev⟩ :=
    plateau_limit_alpha_upper_of_neg hTail hc hγ hsf hR hPlat
  have hS_lim := tendsto_of_hasPowerLawTail hTail hγ
  refine ⟨r, hr_lim, ?_⟩
  filter_upwards [hr_ev, hS_lim.eventually (lt_mem_nhds hS_pos)] with B ⟨hlt, hle⟩ hB_pos
  refine ⟨hB_pos, hlt, ?_⟩
  rw [abs_of_pos hB_pos] at hle
  linarith

/-- Signed lower bound for error-like scores (`c > 0`): eventually `S_∞ < S_B` and
`S_B - |S_B| * (ε_∞ + r(B)) ≤ S_∞` with `r(B) → 0`. -/
theorem plateau_limit_alpha_lower_of_pos {S R : ℝ → ℝ} {S_inf c γ sf ε : ℝ}
    (hTail : HasPowerLawTail S S_inf c γ) (hc : 0 < c) (hγ : 0 < γ) (hsf : 1 < sf)
    (hR : Tendsto (fun B : ℝ ↦ R B / (sf * B)) atTop (nhds 1))
    (hPlat : ∀ᶠ B : ℝ in atTop, |S (R B) - S B| / |S B| ≤ ε) :
    ∃ r : ℝ → ℝ, Tendsto r atTop (nhds 0) ∧
      ∀ᶠ B : ℝ in atTop, S_inf < S B ∧ S B - |S B| * (epsInf ε sf γ + r B) ≤ S_inf := by
  obtain ⟨r, hr_lim, hr_bound⟩ :=
    plateau_limit_alpha_rel_bound hTail hc.ne' hγ hsf hR hPlat
  obtain ⟨φ, hφ, hmul⟩ := (hasPowerLawTail_sub_isEquivalent hTail hc.ne').exists_eq_mul
  have hpos_ev : ∀ᶠ B : ℝ in atTop, 0 < S B - S_inf := by
    filter_upwards [hmul, hφ.eventually (lt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with
      B hB hφB hB_pos
    simp only [Pi.mul_apply] at hB
    rw [hB]
    exact mul_pos hφB (mul_pos hc (Real.rpow_pos_of_pos hB_pos _))
  have hne_ev := eventually_ne_zero_of_hasPowerLawTail hTail hc.ne' hγ
  refine ⟨r, hr_lim, ?_⟩
  filter_upwards [hpos_ev, hr_bound, hne_ev] with B hgt hrel hSB0
  have hSB_gt : S_inf < S B := sub_pos.mp hgt
  have habs_pos : 0 < |S B| := abs_pos.mpr hSB0
  refine ⟨hSB_gt, ?_⟩
  have hmul' : |S_inf - S B| ≤ |S B| * (epsInf ε sf γ + r B) := by
    calc
      |S_inf - S B| = (|S_inf - S B| / |S B|) * |S B| := (div_mul_cancel₀ _ habs_pos.ne').symm
      _ ≤ (epsInf ε sf γ + r B) * |S B| := mul_le_mul_of_nonneg_right hrel habs_pos.le
      _ = |S B| * (epsInf ε sf γ + r B) := mul_comm _ _
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hSB_gt)] at hmul'
  linarith

/-- Positive-limit specialization for error-like scores (`c > 0`, `S_∞ > 0`):
eventually `S_B * (1 - epsInf ε sf γ - r(B)) ≤ S_∞ < S_B` with `r(B) → 0`. -/
theorem plateau_limit_alpha_lower_of_pos_of_pos {S R : ℝ → ℝ} {S_inf c γ sf ε : ℝ}
    (hTail : HasPowerLawTail S S_inf c γ) (hS_pos : 0 < S_inf) (hc : 0 < c) (hγ : 0 < γ)
    (hsf : 1 < sf) (hR : Tendsto (fun B : ℝ ↦ R B / (sf * B)) atTop (nhds 1))
    (hPlat : ∀ᶠ B : ℝ in atTop, |S (R B) - S B| / |S B| ≤ ε) :
    ∃ r : ℝ → ℝ, Tendsto r atTop (nhds 0) ∧
      ∀ᶠ B : ℝ in atTop,
        S B * (1 - epsInf ε sf γ - r B) ≤ S_inf ∧ S_inf < S B := by
  obtain ⟨r, hr_lim, hr_ev⟩ :=
    plateau_limit_alpha_lower_of_pos hTail hc hγ hsf hR hPlat
  refine ⟨r, hr_lim, ?_⟩
  filter_upwards [hr_ev] with B ⟨hgt, hle⟩
  have hB_pos : 0 < S B := lt_trans hS_pos hgt
  rw [abs_of_pos hB_pos] at hle
  refine ⟨?_, hgt⟩
  linarith

/-- Helper: extending a discrete `R : ℕ → ℕ` with `R(B) / (sf * B) → 1` to `fun x ↦ R ⌊x⌋₊`
preserves `Rreal(x) / (sf * x) → 1`. -/
private theorem tendsto_nat_floor_ratio_div {R : ℕ → ℕ} {sf : ℝ} (hsf : 1 < sf)
    (hR : Tendsto (fun B : ℕ ↦ (R B : ℝ) / (sf * (B : ℝ))) atTop (nhds 1)) :
    Tendsto (fun x : ℝ ↦ (R (Nat.floor x) : ℝ) / (sf * x)) atTop (nhds 1) := by
  have hcomp : Tendsto (fun x : ℝ ↦ (R (Nat.floor x) : ℝ) / (sf * (Nat.floor x : ℝ)))
      atTop (nhds 1) :=
    hR.comp tendsto_nat_floor_atTop
  have hfloor_ratio : Tendsto (fun x : ℝ ↦ (Nat.floor x : ℝ) / x) atTop (nhds 1) := by
    have hlo : (fun x : ℝ ↦ 1 - 1 / x) ≤ᶠ[atTop] fun x : ℝ ↦ (Nat.floor x : ℝ) / x := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      have h1 : x - 1 < (Nat.floor x : ℝ) := Nat.sub_one_lt_floor x
      rw [one_sub_div hx.ne']
      exact div_le_div_of_nonneg_right h1.le hx.le
    have hhi : (fun x : ℝ ↦ (Nat.floor x : ℝ) / x) ≤ᶠ[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      exact (div_le_one hx).mpr (Nat.floor_le hx.le)
    have hlim_lo : Tendsto (fun x : ℝ ↦ 1 - 1 / x) atTop (nhds 1) := by
      simpa only [sub_zero, one_div] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hlo hhi
  have hev : (fun x : ℝ ↦ (R (Nat.floor x) : ℝ) / (sf * x)) =ᶠ[atTop]
      fun x : ℝ ↦ ((R (Nat.floor x) : ℝ) / (sf * (Nat.floor x : ℝ))) *
        ((Nat.floor x : ℝ) / x) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hfl_pos : (0 : ℝ) < (Nat.floor x : ℝ) :=
      Nat.cast_pos.mpr (Nat.floor_pos.mpr hx)
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx
    have hsf_pos : 0 < sf := lt_trans zero_lt_one hsf
    field_simp [hsf_pos.ne', hfl_pos.ne', hx_pos.ne']
  simpa only [mul_one] using (hcomp.mul hfloor_ratio).congr' hev.symm

/-- Discrete `ℕ`-indexed limiting-gap equivalence for integer tree counts `B : ℕ`. -/
theorem nat_plateau_limit_alpha_equiv {S : ℝ → ℝ} {R : ℕ → ℕ} {S_inf c γ sf : ℝ}
    (hTail : HasPowerLawTail S S_inf c γ) (hc : c ≠ 0) (hγ : 0 < γ) (hsf : 1 < sf)
    (hR : Tendsto (fun B : ℕ ↦ (R B : ℝ) / (sf * (B : ℝ))) atTop (nhds 1)) :
    (fun B : ℕ ↦ |S_inf - S (B : ℝ)|) ~[atTop]
      (fun B : ℕ ↦ |S ((R B : ℝ)) - S (B : ℝ)| / (1 - sf ^ (-γ))) := by
  have hcont := (plateau_limit_alpha_equiv hTail hc hγ hsf
    (tendsto_nat_floor_ratio_div hsf hR)).comp_tendsto tendsto_natCast_atTop_atTop
  refine hcont.congr_right ?_
  filter_upwards with B
  simp

/-- Discrete `ℕ`-indexed relative-gap bound for integer tree counts `B : ℕ`. -/
theorem nat_plateau_limit_alpha_rel_bound {S : ℝ → ℝ} {R : ℕ → ℕ} {S_inf c γ sf ε : ℝ}
    (hTail : HasPowerLawTail S S_inf c γ) (hc : c ≠ 0) (hγ : 0 < γ) (hsf : 1 < sf)
    (hR : Tendsto (fun B : ℕ ↦ (R B : ℝ) / (sf * (B : ℝ))) atTop (nhds 1))
    (hPlat : ∀ᶠ B : ℕ in atTop, |S ((R B : ℝ)) - S (B : ℝ)| / |S (B : ℝ)| ≤ ε) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (nhds 0) ∧
      ∀ᶠ B : ℕ in atTop, |S_inf - S (B : ℝ)| / |S (B : ℝ)| ≤ epsInf ε sf γ + r B := by
  have hden_pos : 0 < 1 - sf ^ (-γ) := one_sub_rpow_neg_pos hsf hγ
  have heq := nat_plateau_limit_alpha_equiv hTail hc hγ hsf hR
  obtain ⟨φ, hφ, hmul⟩ := heq.exists_eq_mul
  refine ⟨fun B ↦ ε * |(φ B - 1) / (1 - sf ^ (-γ))|, ?_, ?_⟩
  · have hsub : Tendsto (fun B : ℕ ↦ (φ B - 1) / (1 - sf ^ (-γ))) atTop (nhds 0) := by
      simpa using (hφ.sub_const (1 : ℝ)).div_const (1 - sf ^ (-γ))
    simpa using hsub.abs.const_mul ε
  · filter_upwards [hmul, hPlat] with B hB hPB
    simp only [Pi.mul_apply] at hB
    have hsplit : |S_inf - S (B : ℝ)| / |S (B : ℝ)| =
        (|S ((R B : ℝ)) - S (B : ℝ)| / |S (B : ℝ)|) / (1 - sf ^ (-γ)) +
          ((φ B - 1) / (1 - sf ^ (-γ))) * (|S ((R B : ℝ)) - S (B : ℝ)| / |S (B : ℝ)|) := by
      rw [hB]
      ring
    have hterm1 : (|S ((R B : ℝ)) - S (B : ℝ)| / |S (B : ℝ)|) / (1 - sf ^ (-γ)) ≤
        epsInf ε sf γ := by
      rw [epsInf_def]
      exact div_le_div_of_nonneg_right hPB hden_pos.le
    have hterm2 : ((φ B - 1) / (1 - sf ^ (-γ))) * (|S ((R B : ℝ)) - S (B : ℝ)| / |S (B : ℝ)|) ≤
        ε * |(φ B - 1) / (1 - sf ^ (-γ))| := by
      calc
        ((φ B - 1) / (1 - sf ^ (-γ))) * (|S ((R B : ℝ)) - S (B : ℝ)| / |S (B : ℝ)|)
          ≤ |((φ B - 1) / (1 - sf ^ (-γ))) * (|S ((R B : ℝ)) - S (B : ℝ)| / |S (B : ℝ)|)| :=
            le_abs_self _
        _ = |(φ B - 1) / (1 - sf ^ (-γ))| * (|S ((R B : ℝ)) - S (B : ℝ)| / |S (B : ℝ)|) := by
            simp only [abs_mul, abs_div, abs_abs]
        _ ≤ |(φ B - 1) / (1 - sf ^ (-γ))| * ε :=
            mul_le_mul_of_nonneg_left hPB (abs_nonneg _)
        _ = ε * |(φ B - 1) / (1 - sf ^ (-γ))| := mul_comm _ _
    linarith

/-- Concrete non-vacuity witness: the canonical power-law curve `S(T) = S_∞ + c * T^(-γ)`
satisfies `HasPowerLawTail S S_inf c γ`. -/
theorem hasPowerLawTail_canonical (S_inf c γ : ℝ) :
    HasPowerLawTail (fun T : ℝ ↦ S_inf + c * T ^ (-γ)) S_inf c γ := by
  rw [hasPowerLawTail_def]
  have hzero : (fun T : ℝ ↦ (S_inf + c * T ^ (-γ)) - (S_inf + c * T ^ (-γ))) = fun _ ↦ 0 := by
    ext T
    ring
  rw [hzero]
  exact isLittleO_zero _ _

end Papers.arxiv_2606_03549
