module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, "Heath-Brown identities for
   fractional powers of $\zeta$", arXiv:2608.07198, https://arxiv.org/abs/2608.07198. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Papers.arxiv_2608_07198.DivisorTools

/-!
# Exponential Sum Estimates and Dirichlet Rational Approximation

Formalizes Section 2.5 (`lem:geom`, `lem:typeI`, `lem:typeII`, `lem:minsq`) and `lem:dirichlet`
of Nicolas Robles, "Heath-Brown identities for fractional powers of $\zeta$" (`arXiv:2608.07198`).

## Main declarations

- `expMinBound`: guarded geometric-series cap $\min(Y, (2\|\beta\|)^{-1})$, compared with
  canonical `Real.expSumCap`.
- `norm_sum_Ico_stdExp_le`, `norm_sum_Icc_stdExp_le`, `norm_sum_Ioc_stdExp_le` (`lem:geom`).
- `sum_typeI_le_explicit`, `exists_sum_typeI_le` (`lem:typeI`).
- `norm_sum_conv_stdExp_le_explicit`, `exists_norm_sum_conv_stdExp_le` (`lem:typeII`).
- `exists_sum_minsq_le` (`lem:minsq`), `exists_coprime_rat_approx` (`lem:dirichlet`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07198

open Finset

/-! ### Guarded geometric-series and reciprocal caps -/

/-- Guarded geometric-series cap $\min(Y, (2\|\beta\|)^{-1})$, equal to $Y$ when $\|\beta\| = 0$. -/
noncomputable def expMinBound (Y β : ℝ) : ℝ :=
  if Real.distInt β = 0 then Y else min Y (1 / (2 * Real.distInt β))

/-- Definitional equality for `expMinBound`. -/
theorem expMinBound_def (Y β : ℝ) :
    expMinBound Y β = if Real.distInt β = 0 then Y else min Y (1 / (2 * Real.distInt β)) := by rfl

/-- Evaluation of `expMinBound` when $\|\beta\| = 0$. -/
@[simp] theorem expMinBound_of_distInt_eq_zero {Y β : ℝ} (h : Real.distInt β = 0) :
    expMinBound Y β = Y := by simp [expMinBound_def, h]

/-- Evaluation of `expMinBound` when $\|\beta\| > 0$. -/
theorem expMinBound_of_distInt_pos {Y β : ℝ} (h : 0 < Real.distInt β) :
    expMinBound Y β = min Y (1 / (2 * Real.distInt β)) := by simp [expMinBound_def, h.ne']

/-- Nonnegativity of `expMinBound` for $Y \ge 0$. -/
theorem expMinBound_nonneg {Y : ℝ} (hY : 0 ≤ Y) (β : ℝ) : 0 ≤ expMinBound Y β := by
  by_cases h : Real.distInt β = 0
  · simp [h, hY]
  · simp only [expMinBound_def, h, ↓reduceIte, le_min_iff]
    exact ⟨hY, div_nonneg zero_le_one (mul_nonneg zero_le_two (Real.distInt_nonneg β))⟩

/-- `expMinBound Y β` never exceeds $Y$. -/
theorem expMinBound_le_left (Y β : ℝ) : expMinBound Y β ≤ Y := by
  by_cases h : Real.distInt β = 0 <;> simp [expMinBound_def, h]

/-- When $\|\beta\| > 0$, `expMinBound Y β` is at most $(2\|\beta\|)^{-1}$. -/
theorem expMinBound_le_inv {Y β : ℝ} (h : 0 < Real.distInt β) :
    expMinBound Y β ≤ 1 / (2 * Real.distInt β) := by
  rw [expMinBound_of_distInt_pos h]; exact min_le_right _ _

/-- Monotonicity of `expMinBound` in the cap parameter $Y$. -/
theorem expMinBound_mono_left {Y₁ Y₂ : ℝ} (h : Y₁ ≤ Y₂) (β : ℝ) :
    expMinBound Y₁ β ≤ expMinBound Y₂ β := by
  by_cases hβ : Real.distInt β = 0
  · simp [hβ, h]
  · simp only [expMinBound_def, hβ, ↓reduceIte]; exact min_le_min_right _ h

/-- Comparison `expMinBound Y β ≤ Real.expSumCap Y β`. -/
theorem expMinBound_le_expSumCap (Y β : ℝ) : expMinBound Y β ≤ Real.expSumCap Y β := by
  by_cases hβ : Real.distInt β = 0
  · simp [hβ]
  · have hpos : 0 < Real.distInt β := lt_of_le_of_ne (Real.distInt_nonneg β) (Ne.symm hβ)
    simp only [expMinBound_def, Real.expSumCap_def, hβ, ↓reduceIte, ← one_div]
    exact min_le_min_left Y ((one_div_le_one_div (by positivity) hpos).mpr (by linarith))

/-- Factor-of-two comparison `Real.expSumCap Y β ≤ 2 * expMinBound Y β` for $Y \ge 0$. -/
theorem expSumCap_le_two_mul_expMinBound {Y : ℝ} (hY : 0 ≤ Y) (β : ℝ) :
    Real.expSumCap Y β ≤ 2 * expMinBound Y β := by
  by_cases hβ : Real.distInt β = 0
  · simp [hβ]; linarith
  · have hpos : 0 < Real.distInt β := lt_of_le_of_ne (Real.distInt_nonneg β) (Ne.symm hβ)
    simp only [expMinBound_def, Real.expSumCap_def, hβ, ↓reduceIte, ← one_div]
    rw [mul_min_of_nonneg Y (1 / (2 * Real.distInt β)) (by norm_num : (0 : ℝ) ≤ 2),
      show 2 * (1 / (2 * Real.distInt β)) = 1 / Real.distInt β by field_simp [hpos.ne']]
    exact min_le_min_right _ (by linarith)

/-! ### Geometric series bound (`lem:geom`) -/

/-- Geometric series bound over $N$ consecutive integers (`lem:geom`):
$\bigl|\sum_{j = 0}^{N - 1} e((n_0 + j)\beta)\bigr| \le \min(N, (2\|\beta\|)^{-1})$. -/
theorem norm_sum_Ico_stdExp_le (β : ℝ) (n₀ : ℤ) (N : ℕ) :
    ‖∑ j ∈ Finset.range N, CircleMethod.stdExp (((n₀ + (j : ℤ) : ℤ) : ℝ) * β)‖ ≤
      expMinBound (N : ℝ) β := by
  have htriv : ‖∑ j ∈ Finset.range N, CircleMethod.stdExp (((n₀ + (j : ℤ) : ℤ) : ℝ) * β)‖ ≤
      (N : ℝ) := (norm_sum_le _ _).trans (by simp)
  by_cases h0 : Real.distInt β = 0
  · rwa [expMinBound_of_distInt_eq_zero h0]
  · have hpos : 0 < Real.distInt β := lt_of_le_of_ne (Real.distInt_nonneg β) (Ne.symm h0)
    rw [expMinBound_of_distInt_pos hpos]; refine le_min htriv ?_
    have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one β
    have hne1 : CircleMethod.stdExp β ≠ 1 := fun h ↦ by rw [h, sub_self, norm_zero] at h4; linarith
    have hfac : ∑ j ∈ Finset.range N, CircleMethod.stdExp (((n₀ + (j : ℤ) : ℤ) : ℝ) * β) =
        CircleMethod.stdExp ((n₀ : ℝ) * β) * ∑ j ∈ Finset.range N, CircleMethod.stdExp β ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← CircleMethod.stdExp_nat_mul, ← CircleMethod.stdExp_add]; congr 1; push_cast; ring
    rw [hfac, geom_sum_eq hne1, norm_mul, CircleMethod.norm_stdExp, one_mul, norm_div]
    have hnum : ‖CircleMethod.stdExp β ^ N - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by norm_num [norm_pow])
    exact (div_le_div₀ zero_le_two hnum (by positivity) h4).trans_eq
      (by field_simp [hpos.ne']; ring)

/-- Natural-number closed-interval geometric series bound (`lem:geom`). -/
theorem norm_sum_Icc_stdExp_le (β : ℝ) (a b : ℕ) :
    ‖∑ n ∈ Finset.Icc a b, CircleMethod.stdExp ((n : ℝ) * β)‖ ≤
      expMinBound ((Finset.Icc a b).card : ℝ) β := by
  by_cases hab : a ≤ b
  · have hbij : ∑ n ∈ Finset.Icc a b, CircleMethod.stdExp ((n : ℝ) * β) =
        ∑ j ∈ Finset.range (b + 1 - a),
          CircleMethod.stdExp ((((a : ℤ) + (j : ℤ) : ℤ) : ℝ) * β) := by
      refine Finset.sum_nbij' (· - a) (a + ·)
        (fun n hn ↦ by simp only [mem_Icc, mem_range] at hn ⊢; omega)
        (fun j hj ↦ by simp only [mem_Icc, mem_range] at hj ⊢; omega)
        (fun n hn ↦ by simp only [mem_Icc] at hn; omega) (fun _ _ ↦ by omega) fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      rw [show (n : ℝ) = (((a : ℤ) + ((n - a : ℕ) : ℤ) : ℤ) : ℝ) by
        exact_mod_cast (show (n : ℤ) = (a : ℤ) + ((n - a : ℕ) : ℤ) by omega)]
    rw [hbij, Nat.card_Icc]; exact norm_sum_Ico_stdExp_le β (a : ℤ) (b + 1 - a)
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty, norm_zero, Finset.card_empty, Nat.cast_zero]
    exact expMinBound_nonneg le_rfl β

/-- Natural-number half-open-interval geometric series bound (`lem:geom`). -/
theorem norm_sum_Ioc_stdExp_le (β : ℝ) (a b : ℕ) :
    ‖∑ n ∈ Finset.Ioc a b, CircleMethod.stdExp ((n : ℝ) * β)‖ ≤
      expMinBound ((Finset.Ioc a b).card : ℝ) β := by
  rw [show Finset.Ioc a b = Finset.Icc (a + 1) b by ext n; simp only [mem_Ioc, mem_Icc]; omega]
  exact norm_sum_Icc_stdExp_le β (a + 1) b

/-! ### Type I reciprocal sum estimate (`lem:typeI`) -/

private lemma one_add_log_le_two_mul_log_two_mul {Y : ℝ} (hY : 1 ≤ Y) :
    1 + Real.log Y ≤ 2 * Real.log (2 * Y) := by
  have := Real.log_nonneg hY
  rw [Real.log_mul two_ne_zero (by linarith)]; linarith [Real.log_two_gt_d9]

private lemma distInt_int_mul_ge_half_inv {q : ℕ} {r h : ℤ} {α : ℝ}
    (hq : 2 ≤ q) (hcop : IsCoprime r (q : ℤ))
    (hα : |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hh1 : 1 ≤ h.natAbs) (hh2 : h.natAbs ≤ q / 2) :
    1 / (2 * (q : ℝ)) ≤ Real.distInt ((h : ℝ) * α) := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hnot_dvd : ¬ ((q : ℤ) ∣ h * r) := fun hdvd ↦ by
    have hdvd_h : (q : ℤ) ∣ h := hcop.symm.dvd_of_dvd_mul_left (mul_comm h r ▸ hdvd)
    have hnat : q ∣ h.natAbs := by
      simpa [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdvd_h
    have := Nat.le_of_dvd hh1 hnat; omega
  have hrat_lb : 1 / (q : ℝ) ≤ Real.distInt (((h * r : ℤ) : ℝ) / q) := by
    obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq (((h * r : ℤ) : ℝ) / q)
    rw [hk, show ((h * r : ℤ) : ℝ) / q - k = ((h * r - k * q : ℤ) : ℝ) / q by
      field_simp; push_cast; ring, abs_div, abs_of_pos hq_pos]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast Int.one_le_abs (fun heq ↦ hnot_dvd ⟨k, by linarith⟩)) hq_pos.le
  have herr_ub : |(h : ℝ) * (α - (r : ℝ) / q)| ≤ 1 / (2 * (q : ℝ)) := by
    have hh_abs : |(h : ℝ)| ≤ (q : ℝ) / 2 := by
      have h2R : 2 * (h.natAbs : ℝ) ≤ q := by exact_mod_cast (show 2 * h.natAbs ≤ q by omega)
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]; linarith
    rw [abs_mul]
    calc |(h : ℝ)| * |α - (r : ℝ) / q|
        ≤ ((q : ℝ) / 2) * (1 / (q : ℝ) ^ 2) := mul_le_mul hh_abs hα (abs_nonneg _) (by positivity)
      _ = 1 / (2 * (q : ℝ)) := by field_simp
  have htri : Real.distInt (((h * r : ℤ) : ℝ) / q) ≤
      Real.distInt ((h : ℝ) * α) + |(h : ℝ) * (α - (r : ℝ) / q)| := by
    rw [show ((h * r : ℤ) : ℝ) / q = (h : ℝ) * α + (-((h : ℝ) * (α - (r : ℝ) / q))) by
      push_cast; field_simp; ring]
    refine (Real.distInt_add_le _ _).trans ?_
    rw [Real.distInt_neg]; gcongr
    simpa using Real.distInt_le_abs_sub_int ((h : ℝ) * (α - (r : ℝ) / q)) 0
  linarith [show 1 / (q : ℝ) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) by field_simp; ring]

private lemma sum_le_of_dist_bucket {S : Finset ℕ} {q : ℕ} {u : ℕ → ℝ} {X : ℕ → ℝ} {Y α : ℝ}
    (hq : 1 ≤ q) (hY : 0 ≤ Y) (hu_nn : ∀ t ∈ S, 0 ≤ u t) (hu_le : ∀ t ∈ S, u t ≤ 1 / 2)
    (hu_dist : ∀ t ∈ S, u t = Real.distInt ((t : ℝ) * α))
    (hsp : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 / (2 * (q : ℝ)) ≤ |u t₁ - u t₂|)
    (hb0 : ∀ t ∈ S, ⌊u t * (2 * (q : ℝ))⌋₊ = 0 → Real.expSumCap (X t) ((t : ℝ) * α) ≤ Y) :
    ∑ t ∈ S, Real.expSumCap (X t) ((t : ℝ) * α) ≤ Y + 2 * (q : ℝ) * (1 + Real.log q) := by
  have h2q : (0 : ℝ) < 2 * q := by positivity
  let b : ℕ → ℕ := fun t ↦ ⌊u t * (2 * (q : ℝ))⌋₊
  let g : ℕ → ℝ := fun k ↦ if k = 0 then Y else (2 * (q : ℝ)) / (k : ℝ)
  have hinj : Set.InjOn b S := by
    intro t₁ ht₁ t₂ ht₂ heq; by_contra hne; rw [Finset.mem_coe] at ht₁ ht₂
    have heqR : (b t₁ : ℝ) = b t₂ := by exact_mod_cast heq
    have h1 := Nat.floor_le (mul_nonneg (hu_nn t₁ ht₁) h2q.le)
    have h2 := Nat.lt_floor_add_one (u t₁ * (2 * (q : ℝ)))
    have h3 := Nat.floor_le (mul_nonneg (hu_nn t₂ ht₂) h2q.le)
    have h4 := Nat.lt_floor_add_one (u t₂ * (2 * (q : ℝ)))
    have hlt : |u t₁ - u t₂| < 1 / (2 * (q : ℝ)) := by
      rw [lt_div_iff₀ h2q, ← abs_of_pos h2q, ← abs_mul, sub_mul, abs_lt]
      exact ⟨by linarith, by linarith⟩
    linarith [hsp t₁ ht₁ t₂ ht₂ hne]
  have hpt : ∀ t ∈ S, Real.expSumCap (X t) ((t : ℝ) * α) ≤ g (b t) := fun t ht ↦ by
    dsimp only [g]; by_cases h0 : b t = 0
    · simp only [h0, ↓reduceIte]; exact hb0 t ht h0
    · simp only [h0, ↓reduceIte]
      have hpos : (0 : ℝ) < (b t : ℝ) / (2 * q) := by have := Nat.pos_of_ne_zero h0; positivity
      have hlb : (b t : ℝ) / (2 * q) ≤ Real.distInt ((t : ℝ) * α) := by
        rw [← hu_dist t ht, div_le_iff₀ h2q]; exact Nat.floor_le (mul_nonneg (hu_nn t ht) h2q.le)
      refine (Real.expSumCap_le_inv_distInt (hpos.trans_le hlb)).trans ?_
      rw [← one_div, ← one_div_div (b t : ℝ) (2 * (q : ℝ))]
      exact one_div_le_one_div_of_le hpos hlb
  have hsub : S.image b ⊆ insert 0 (Finset.Icc 1 q) := fun k hk ↦ by
    rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
    have : b t ≤ q := Nat.floor_le_of_le (by nlinarith [hu_le t ht])
    rw [Finset.mem_insert, Finset.mem_Icc]; omega
  calc _ ≤ ∑ t ∈ S, g (b t) := Finset.sum_le_sum hpt
    _ = ∑ k ∈ S.image b, g k := (Finset.sum_image hinj).symm
    _ ≤ ∑ k ∈ insert 0 (Finset.Icc 1 q), g k := Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ _ _ ↦ by dsimp [g]; split_ifs <;> positivity
    _ = Y + 2 * (q : ℝ) * (harmonic q : ℝ) := by
        rw [Finset.sum_insert (by simp), show g 0 = Y by simp [g],
          harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        simp [g, hk0, div_eq_mul_inv]
    _ ≤ Y + 2 * (q : ℝ) * (1 + Real.log q) := by
        linarith [mul_le_mul_of_nonneg_left (harmonic_le_one_add_log q)
          (by positivity : (0 : ℝ) ≤ 2 * q)]

private lemma sum_block_expSumCap_le {q A : ℕ} {r : ℤ} {α Y : ℝ} {X : ℕ → ℝ}
    (hq : 2 ≤ q) (hY : 0 ≤ Y) (hcop : IsCoprime r (q : ℤ))
    (hα : |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hb0 : ∀ t ∈ Finset.Ico A (A + q / 2), Real.distInt ((t : ℝ) * α) < 1 / (2 * (q : ℝ)) →
      Real.expSumCap (X t) ((t : ℝ) * α) ≤ Y) :
    ∑ t ∈ Finset.Ico A (A + q / 2), Real.expSumCap (X t) ((t : ℝ) * α) ≤
      2 * Y + 4 * (q : ℝ) * (1 + Real.log q) := by
  set S := Finset.Ico A (A + q / 2); let fr : ℕ → ℝ := fun t ↦ Int.fract ((t : ℝ) * α)
  have h2q : (0 : ℝ) < 2 * q := by positivity
  have hsp : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ → 1 / (2 * (q : ℝ)) ≤ |fr t₁ - fr t₂| := fun t₁ ht₁ t₂ ht₂
      hne ↦ by
    rw [Finset.mem_Ico] at ht₁ ht₂
    have hh1 : 1 ≤ ((t₁ : ℤ) - t₂).natAbs := Int.natAbs_pos.mpr (by omega)
    have hh2 : ((t₁ : ℤ) - t₂).natAbs ≤ q / 2 := by
      rcases Int.natAbs_eq ((t₁ : ℤ) - t₂) with h | h <;> omega
    have hlb : 1 / (2 * (q : ℝ)) ≤ Real.distInt (((t₁ : ℝ) - t₂) * α) := by
      simpa [Int.cast_sub] using distInt_int_mul_ge_half_inv (h := (t₁ : ℤ) - t₂) hq hcop hα hh1 hh2
    have hsplit : ((t₁ : ℝ) - t₂) * α =
        (fr t₁ - fr t₂) + ((⌊(t₁ : ℝ) * α⌋ - ⌊(t₂ : ℝ) * α⌋ : ℤ) : ℝ) := by
      push_cast; linarith [Int.fract_add_floor ((t₁ : ℝ) * α), Int.fract_add_floor ((t₂ : ℝ) * α)]
    have hle : Real.distInt (((t₁ : ℝ) - t₂) * α) ≤ |fr t₁ - fr t₂| := by
      rw [hsplit, Real.distInt_add_intCast]
      simpa using Real.distInt_le_abs_sub_int (fr t₁ - fr t₂) 0
    linarith
  have hfl0 : ∀ v : ℝ, ⌊v * (2 * (q : ℝ))⌋₊ = 0 → v < 1 / (2 * (q : ℝ)) := fun v h0 ↦ by
    have hlt := (lt_div_iff₀ h2q).mpr (Nat.lt_floor_add_one (v * (2 * q)))
    rwa [h0, Nat.cast_zero, zero_add] at hlt
  rw [← Finset.sum_filter_add_sum_filter_not S (fun t : ℕ ↦ fr t < 1 / 2)]
  have hpos_half : ∑ t ∈ S.filter (fun t : ℕ ↦ fr t < 1 / 2),
        Real.expSumCap (X t) ((t : ℝ) * α) ≤ Y + 2 * (q : ℝ) * (1 + Real.log q) := by
    have hd : ∀ t ∈ S.filter (fun t : ℕ ↦ fr t < 1 / 2), fr t = Real.distInt ((t : ℝ) * α) :=
      fun t ht ↦ by
        rw [Real.distInt_def, abs_sub_round_eq_min,
          min_eq_left (by linarith [(Finset.mem_filter.mp ht).2])]
    exact sum_le_of_dist_bucket (u := fr) (by omega) hY (fun _ _ ↦ Int.fract_nonneg _)
      (fun _ ht ↦ (Finset.mem_filter.mp ht).2.le) hd (fun t₁ h₁ t₂ h₂ hne ↦
        hsp t₁ (Finset.mem_filter.mp h₁).1 t₂ (Finset.mem_filter.mp h₂).1 hne)
      (fun t ht h0 ↦ hb0 t (Finset.mem_filter.mp ht).1 (hd t ht ▸ hfl0 _ h0))
  have hneg_half : ∑ t ∈ S.filter (fun t : ℕ ↦ ¬ fr t < 1 / 2),
        Real.expSumCap (X t) ((t : ℝ) * α) ≤ Y + 2 * (q : ℝ) * (1 + Real.log q) := by
    have hd : ∀ t ∈ S.filter (fun t : ℕ ↦ ¬ fr t < 1 / 2),
        1 - fr t = Real.distInt ((t : ℝ) * α) := fun t ht ↦ by
      rw [Real.distInt_def, abs_sub_round_eq_min,
        min_eq_right (by linarith [not_lt.mp (Finset.mem_filter.mp ht).2])]
    exact sum_le_of_dist_bucket (u := fun t ↦ 1 - fr t) (by omega) hY
      (fun t _ ↦ by linarith [Int.fract_lt_one ((t : ℝ) * α)])
      (fun t ht ↦ by linarith [not_lt.mp (Finset.mem_filter.mp ht).2]) hd
      (fun t₁ h₁ t₂ h₂ hne ↦ by
        rw [show (1 - fr t₁) - (1 - fr t₂) = -(fr t₁ - fr t₂) by ring, abs_neg]
        exact hsp t₁ (Finset.mem_filter.mp h₁).1 t₂ (Finset.mem_filter.mp h₂).1 hne)
      (fun t ht h0 ↦ hb0 t (Finset.mem_filter.mp ht).1 (hd t ht ▸ hfl0 _ h0))
  linarith

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    linarith [Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f),
      Finset.sum_nonneg (s := t i ∩ s.biUnion t) fun x _ ↦ hf x]

/-- Explicit Type I reciprocal sum estimate (`lem:typeI`) with single logarithmic factor
$\log(2Tq)$, valid for all $q \ge 1$, $N \ge 0$, and $T \ge 1$. -/
theorem sum_typeI_le_explicit {α N T : ℝ} {r : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hcop : IsCoprime r (q : ℤ))
    (hα : |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (hN : 0 ≤ N) (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 ⌊T⌋₊, Real.expSumCap (N / (t : ℝ)) ((t : ℝ) * α) ≤
      24 * (N / (q : ℝ) + T + (q : ℝ)) * Real.log (2 * T * (q : ℝ)) := by
  let F : ℕ → ℝ := fun t ↦ Real.expSumCap (N / (t : ℝ)) ((t : ℝ) * α)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlogT : 1 + Real.log T ≤ 2 * Real.log (2 * T * (q : ℝ)) :=
    (one_add_log_le_two_mul_log_two_mul hT).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by nlinarith)) zero_le_two)
  have hlogq : 1 + Real.log q ≤ 2 * Real.log (2 * T * (q : ℝ)) :=
    (one_add_log_le_two_mul_log_two_mul hqR).trans
      (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by nlinarith)) zero_le_two)
  have hlog2Tq_nn : 0 ≤ Real.log (2 * T * (q : ℝ)) := Real.log_nonneg (by nlinarith)
  by_cases hq1 : q = 1
  · subst hq1
    have hharm : ∑ t ∈ Finset.Icc 1 ⌊T⌋₊, (t : ℝ)⁻¹ ≤ 1 + Real.log T := by
      simpa [harmonic_eq_sum_Icc] using harmonic_floor_le_one_add_log T hT
    calc ∑ t ∈ Finset.Icc 1 ⌊T⌋₊, F t
        ≤ ∑ t ∈ Finset.Icc 1 ⌊T⌋₊, N / (t : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ Real.expSumCap_le_left _ _
      _ = N * ∑ t ∈ Finset.Icc 1 ⌊T⌋₊, (t : ℝ)⁻¹ := by simp [div_eq_mul_inv, ← Finset.mul_sum]
      _ ≤ N * (2 * Real.log (2 * T * (1 : ℕ))) := mul_le_mul_of_nonneg_left (hharm.trans hlogT) hN
      _ ≤ 24 * (N / (1 : ℕ) + T + (1 : ℕ)) * Real.log (2 * T * (1 : ℕ)) := by
          simp only [Nat.cast_one, div_one, mul_one] at hlog2Tq_nn ⊢; nlinarith
  · have hq2 : 2 ≤ q := by omega
    set M : ℕ := ⌊T⌋₊; set L : ℕ := q / 2; set B : ℕ := (M - 1) / L
    let blk : ℕ → Finset ℕ := fun k ↦ Finset.Ico (1 + k * L) (1 + k * L + L)
    have hMT : (M : ℝ) ≤ T := Nat.floor_le (by linarith)
    have hL : 1 ≤ L := by omega
    have hq3L : q ≤ 3 * L := by omega
    have hcov : Finset.Icc 1 M ⊆ (Finset.range (B + 1)).biUnion blk := fun t ht ↦ by
      rw [Finset.mem_Icc] at ht; rw [Finset.mem_biUnion]
      refine ⟨(t - 1) / L,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))), ?_⟩
      rw [Finset.mem_Ico]
      have := Nat.div_mul_le_self (t - 1) L; have := Nat.lt_div_mul_add (a := t - 1) hL; omega
    have hblk0 : ∑ t ∈ blk 0, F t ≤ 4 * (q : ℝ) * (1 + Real.log q) := by
      simpa [blk, F] using sum_block_expSumCap_le (A := 1) (Y := 0) (X := fun t ↦ N / (t : ℝ))
        hq2 le_rfl hcop hα fun t ht hlt ↦ by
          rw [Finset.mem_Ico] at ht
          have hlb : 1 / (2 * (q : ℝ)) ≤ Real.distInt ((t : ℝ) * α) := by
            simpa using distInt_int_mul_ge_half_inv (h := (t : ℤ)) hq2 hcop hα (by omega) (by omega)
          linarith
    have hblkk : ∀ k : ℕ, ∑ t ∈ blk (k + 1), F t ≤
        6 * (N / (q : ℝ)) * ((k + 1 : ℕ) : ℝ)⁻¹ + 4 * (q : ℝ) * (1 + Real.log q) := fun k ↦ by
      set Y : ℝ := 3 * N / (((k + 1 : ℕ) : ℝ) * q)
      refine (sum_block_expSumCap_le (A := 1 + (k + 1) * L) (Y := Y)
        (X := fun t ↦ N / (t : ℝ)) hq2 (by positivity) hcop hα fun t ht _ ↦ ?_).trans_eq
          (by dsimp [Y]; field_simp; ring)
      rw [Finset.mem_Ico] at ht
      have ht_ge : ((k + 1 : ℕ) : ℝ) * (L : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast (show (k + 1) * L ≤ t by omega)
      have hq3LR : (q : ℝ) ≤ 3 * (L : ℝ) := by exact_mod_cast hq3L
      refine (Real.expSumCap_le_left _ _).trans
        ((div_le_div_of_nonneg_left hN (by positivity) ht_ge).trans ?_)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ N * ((k + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    have hharmB : ∑ k ∈ Finset.range B, ((k + 1 : ℕ) : ℝ)⁻¹ ≤ 1 + Real.log T := by
      rw [show ∑ k ∈ Finset.range B, ((k + 1 : ℕ) : ℝ)⁻¹ = (harmonic B : ℝ) by
        rw [harmonic_eq_sum_Icc, Rat.cast_sum]
        refine Finset.sum_nbij' (· + 1) (· - 1)
          (fun k hk ↦ by simp only [mem_range, mem_Icc] at hk ⊢; omega)
          (fun k hk ↦ by simp only [mem_range, mem_Icc] at hk ⊢; omega)
          (fun _ _ ↦ by omega) (fun k hk ↦ by simp only [mem_Icc] at hk; omega)
          (fun _ _ ↦ by simp)]
      by_cases hB0 : B = 0
      · rw [hB0]; simp only [harmonic_zero, Rat.cast_zero]; linarith [Real.log_nonneg hT]
      · have hB_le : (B : ℝ) ≤ T :=
          (Nat.cast_le.mpr ((Nat.div_le_self (M - 1) L).trans (by omega))).trans hMT
        linarith [harmonic_le_one_add_log B,
          Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB0)) hB_le]
    have hBq : (B : ℝ) * (q : ℝ) ≤ 3 * T := by
      have hBL : B * L ≤ M := (Nat.div_mul_le_self (M - 1) L).trans (by omega)
      have hBq_nat : B * q ≤ 3 * M := (Nat.mul_le_mul_left B hq3L).trans (by linarith)
      linarith [show (B : ℝ) * (q : ℝ) ≤ 3 * (M : ℝ) by exact_mod_cast hBq_nat]
    have hF_nn : ∀ t, 0 ≤ F t := fun t ↦ Real.expSumCap_nonneg (div_nonneg hN (Nat.cast_nonneg t)) _
    have htot : ∑ t ∈ Finset.Icc 1 M, F t ≤
        4 * (q : ℝ) * (1 + Real.log q) + 6 * (N / (q : ℝ)) * (1 + Real.log T) +
          12 * T * (1 + Real.log q) := by
      calc ∑ t ∈ Finset.Icc 1 M, F t
          ≤ ∑ t ∈ (Finset.range (B + 1)).biUnion blk, F t :=
            Finset.sum_le_sum_of_subset_of_nonneg hcov fun t _ _ ↦ hF_nn t
        _ ≤ ∑ k ∈ Finset.range (B + 1), ∑ t ∈ blk k, F t := sum_biUnion_le_of_nonneg _ _ _ hF_nn
        _ = (∑ t ∈ blk 0, F t) + ∑ k ∈ Finset.range B, ∑ t ∈ blk (k + 1), F t := by
            rw [Finset.sum_range_succ', add_comm]
        _ ≤ 4 * (q : ℝ) * (1 + Real.log q) + ∑ k ∈ Finset.range B,
              (6 * (N / (q : ℝ)) * ((k + 1 : ℕ) : ℝ)⁻¹ + 4 * (q : ℝ) * (1 + Real.log q)) :=
            add_le_add hblk0 (Finset.sum_le_sum fun k _ ↦ hblkk k)
        _ = 4 * (q : ℝ) * (1 + Real.log q) + 6 * (N / (q : ℝ)) *
              (∑ k ∈ Finset.range B, ((k + 1 : ℕ) : ℝ)⁻¹) +
              4 * ((B : ℝ) * (q : ℝ)) * (1 + Real.log q) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]; ring
        _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left hharmB (by positivity : 0 ≤ 6 * (N / (q : ℝ)))
            have : 0 ≤ 1 + Real.log q := by linarith [Real.log_nonneg hqR]
            nlinarith
    have hNq_nn : 0 ≤ N / (q : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlogq (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ)),
      mul_le_mul_of_nonneg_left hlogT (by positivity : (0 : ℝ) ≤ 6 * (N / (q : ℝ))),
      mul_le_mul_of_nonneg_left hlogq (by positivity : (0 : ℝ) ≤ 12 * T)]

/-- Type I estimate (`lem:typeI`): for a reduced approximation $|\alpha - r/q| \le q^{-2}$,
$\sum_{1 \le t \le T} \min(N/t, \|t\alpha\|^{-1}) \ll (N/q + T + q)\log(2Tq)$. -/
theorem exists_sum_typeI_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (r : ℤ) (q : ℕ), 1 ≤ q → IsCoprime r (q : ℤ) →
      |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 → ∀ (N T : ℝ), 2 ≤ N → 1 ≤ T →
        ∑ t ∈ Finset.Icc 1 ⌊T⌋₊, Real.expSumCap (N / (t : ℝ)) ((t : ℝ) * α) ≤
          C * (N / (q : ℝ) + T + (q : ℝ)) * Real.log (2 * T * (q : ℝ)) :=
  ⟨24, by norm_num, fun _ _ _ hq hcop hα _ _ hN hT ↦
    sum_typeI_le_explicit hq hcop hα (by linarith) hT⟩

/-! ### Type II bilinear convolution estimate (`lem:typeII`) -/

private lemma sum_Icc_sum_Icc_mul_expSumCap_sub_le (K : ℕ) (w : ℕ → ℝ) {Y : ℝ}
    (hY : 0 ≤ Y) (α : ℝ) :
    ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K,
        w k₁ * w k₂ * Real.expSumCap Y (((k₁ : ℝ) - (k₂ : ℝ)) * α) ≤
      (∑ k ∈ Finset.Icc 1 K, w k ^ 2) *
        (Y + 2 * ∑ h ∈ Finset.Icc 1 K, Real.expSumCap Y ((h : ℝ) * α)) := by
  set S : Finset ℕ := Finset.Icc 1 K
  let cap : ℕ → ℝ := fun h ↦ Real.expSumCap Y ((h : ℝ) * α)
  have hrow : ∀ k₁ ∈ S,
      ∑ k₂ ∈ S, Real.expSumCap Y (((k₁ : ℝ) - (k₂ : ℝ)) * α) ≤ Y + 2 * ∑ h ∈ S, cap h := by
    intro k₁ hk₁
    rw [← Finset.add_sum_erase _ _ hk₁,
      ← Finset.sum_filter_add_sum_filter_not (S.erase k₁) (· < k₁)]
    have hdiag : Real.expSumCap Y (((k₁ : ℝ) - (k₁ : ℝ)) * α) = Y := by simp
    have hleft : ∑ k₂ ∈ (S.erase k₁).filter (· < k₁),
          Real.expSumCap Y (((k₁ : ℝ) - (k₂ : ℝ)) * α) ≤ ∑ h ∈ S, cap h := by
      rw [Finset.sum_congr rfl (g := fun k₂ ↦ cap (k₁ - k₂)) fun k₂ hk₂ ↦ by
          dsimp [cap]; rw [Nat.cast_sub (mem_filter.mp hk₂).2.le],
        ← Finset.sum_image (f := cap) (g := fun k₂ ↦ k₁ - k₂) (fun a ha b hb h ↦ by
          dsimp only at h; simp only [mem_coe, mem_filter] at ha hb; omega)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh ↦ ?_)
        (fun _ _ _ ↦ Real.expSumCap_nonneg hY _)
      rcases Finset.mem_image.mp hh with ⟨k₂, hk₂, rfl⟩
      simp only [mem_filter, mem_erase, S, mem_Icc] at hk₂ hk₁ ⊢; omega
    have hright : ∑ k₂ ∈ (S.erase k₁).filter (fun k₂ ↦ ¬ k₂ < k₁),
          Real.expSumCap Y (((k₁ : ℝ) - (k₂ : ℝ)) * α) ≤ ∑ h ∈ S, cap h := by
      rw [Finset.sum_congr rfl (g := fun k₂ ↦ cap (k₂ - k₁)) fun k₂ hk₂ ↦ by
          have hle : k₁ ≤ k₂ := Nat.le_of_not_lt (mem_filter.mp hk₂).2
          dsimp [cap]; rw [show ((k₁ : ℝ) - (k₂ : ℝ)) * α = -((((k₂ - k₁ : ℕ) : ℝ)) * α) by
            rw [Nat.cast_sub hle]; ring, Real.expSumCap_neg_right],
        ← Finset.sum_image (f := cap) (g := fun k₂ ↦ k₂ - k₁) (fun a ha b hb h ↦ by
          dsimp only at h; simp only [mem_coe, mem_filter] at ha hb; omega)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh ↦ ?_)
        (fun _ _ _ ↦ Real.expSumCap_nonneg hY _)
      rcases Finset.mem_image.mp hh with ⟨k₂, hk₂, rfl⟩
      simp only [mem_filter, mem_erase, S, mem_Icc] at hk₂ hk₁ ⊢; omega
    linarith
  have hamgm : ∑ k₁ ∈ S, ∑ k₂ ∈ S,
        w k₁ * w k₂ * Real.expSumCap Y (((k₁ : ℝ) - (k₂ : ℝ)) * α) ≤
      ∑ k₁ ∈ S, w k₁ ^ 2 * ∑ k₂ ∈ S, Real.expSumCap Y (((k₁ : ℝ) - (k₂ : ℝ)) * α) := by
    have hstep : ∑ k₁ ∈ S, ∑ k₂ ∈ S, w k₁ * w k₂ * Real.expSumCap Y (((k₁ : ℝ) - (k₂ : ℝ)) * α) ≤
        ∑ k₁ ∈ S, ∑ k₂ ∈ S, ((1 / 2 : ℝ) * w k₁ ^ 2 + (1 / 2 : ℝ) * w k₂ ^ 2) *
          Real.expSumCap Y (((k₁ : ℝ) - (k₂ : ℝ)) * α) :=
      Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun k₂ _ ↦
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (w k₁ - w k₂)])
          (Real.expSumCap_nonneg hY _)
    have hsymm : ∑ k₁ ∈ S, ∑ k₂ ∈ S,
          (1 / 2 : ℝ) * w k₂ ^ 2 * Real.expSumCap Y (((k₁ : ℝ) - (k₂ : ℝ)) * α) =
        ∑ k₁ ∈ S, ∑ k₂ ∈ S,
          (1 / 2 : ℝ) * w k₁ ^ 2 * Real.expSumCap Y (((k₁ : ℝ) - (k₂ : ℝ)) * α) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ by
        rw [show ((k₁ : ℝ) - (k₂ : ℝ)) * α = -(((k₂ : ℝ) - (k₁ : ℝ)) * α) by ring,
          Real.expSumCap_neg_right]
    refine hstep.trans_eq ?_
    simp_rw [add_mul, Finset.sum_add_distrib]; rw [hsymm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  calc _ ≤ ∑ k₁ ∈ S, w k₁ ^ 2 * ∑ k₂ ∈ S, Real.expSumCap Y (((k₁ : ℝ) - (k₂ : ℝ)) * α) := hamgm
    _ ≤ ∑ k₁ ∈ S, w k₁ ^ 2 * (Y + 2 * ∑ h ∈ S, cap h) :=
        Finset.sum_le_sum fun k₁ hk₁ ↦ mul_le_mul_of_nonneg_left (hrow k₁ hk₁) (sq_nonneg _)
    _ = (∑ k ∈ S, w k ^ 2) * (Y + 2 * ∑ h ∈ S, cap h) := (Finset.sum_mul _ _ _).symm

private lemma sum_conv_stdExp_eq_iterated (f g : ArithmeticFunction ℂ) (y z x : ℝ)
    (hf : ∀ n : ℕ, y < (n : ℝ) → f n = 0) (hg : ∀ n : ℕ, z < (n : ℝ) → g n = 0) (α : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f * g) n * CircleMethod.stdExp ((n : ℝ) * α) =
      ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, f m *
        ∑ k ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun k ↦ m * k ≤ ⌊x⌋₊),
          g k * CircleMethod.stdExp (((m * k : ℕ) : ℝ) * α) := by
  set M := ⌊y⌋₊; set K := ⌊z⌋₊; set X := ⌊x⌋₊
  have hlhs : ∑ n ∈ Finset.Icc 1 X, (f * g) n * CircleMethod.stdExp ((n : ℝ) * α) =
      ∑ p ∈ (Finset.Icc 1 X).sigma
          (fun n ↦ n.divisorsAntidiagonal.filter (fun p ↦ p.1 ≤ M ∧ p.2 ≤ K)),
        f p.2.1 * g p.2.2 * CircleMethod.stdExp (((p.2.1 * p.2.2 : ℕ) : ℝ) * α) := by
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [ArithmeticFunction.mul_apply, Finset.sum_mul,
      Finset.sum_congr rfl (g := fun p ↦ f p.1 * g p.2 *
        CircleMethod.stdExp (((p.1 * p.2 : ℕ) : ℝ) * α)) fun p hp ↦ by
        rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]]
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
    rcases not_and_or.mp (fun h ↦ hnot (Finset.mem_filter.mpr ⟨hp, h⟩)) with h1 | h2
    · simp [hf p.1 ((Nat.lt_floor_add_one y).trans_le (by exact_mod_cast Nat.lt_of_not_ge h1))]
    · simp [hg p.2 ((Nat.lt_floor_add_one z).trans_le (by exact_mod_cast Nat.lt_of_not_ge h2))]
  have hrhs : ∑ m ∈ Finset.Icc 1 M, f m *
        ∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ m * k ≤ X),
          g k * CircleMethod.stdExp (((m * k : ℕ) : ℝ) * α) =
      ∑ q ∈ (Finset.Icc 1 M).sigma (fun m ↦ (Finset.Icc 1 K).filter (fun k ↦ m * k ≤ X)),
        f q.1 * g q.2 * CircleMethod.stdExp (((q.1 * q.2 : ℕ) : ℝ) * α) := by
    rw [Finset.sum_sigma]; exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, hrhs]
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2.1, p.2.2⟩) (fun q ↦ ⟨q.1 * q.2, (q.1, q.2)⟩)
    ?_ ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  · rintro ⟨n, ⟨m, k⟩⟩ hp
    simp only [mem_sigma, mem_Icc, mem_filter, Nat.mem_divisorsAntidiagonal] at hp ⊢
    rcases hp with ⟨⟨hn1, hnX⟩, ⟨⟨hmk, _⟩, hmM, hkK⟩⟩
    exact ⟨⟨Nat.pos_of_ne_zero (by rintro rfl; omega), hmM⟩,
      ⟨Nat.pos_of_ne_zero (by rintro rfl; omega), hkK⟩, by omega⟩
  · rintro ⟨m, k⟩ hq
    simp only [mem_sigma, mem_Icc, mem_filter, Nat.mem_divisorsAntidiagonal] at hq ⊢
    rcases hq with ⟨⟨hm1, hmM⟩, ⟨hk1, hkK⟩, hmkX⟩
    have := Nat.mul_pos hm1 hk1; exact ⟨⟨this, hmkX⟩, ⟨trivial, by omega⟩, hmM, hkK⟩
  · rintro ⟨n, ⟨m, k⟩⟩ hp
    simp only [mem_sigma, mem_filter, Nat.mem_divisorsAntidiagonal] at hp
    ext <;> simp [hp.2.1.1]

private lemma sum_Icc_norm_sq_inner_conv_le (g : ArithmeticFunction ℂ) {y z x : ℝ}
    (hy : 1 ≤ y) (α : ℝ) :
    ∑ m ∈ Finset.Icc 1 ⌊y⌋₊,
        ‖∑ k ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun k ↦ m * k ≤ ⌊x⌋₊),
          g k * CircleMethod.stdExp (((m * k : ℕ) : ℝ) * α)‖ ^ 2 ≤
      (∑ k ∈ Finset.Icc 1 ⌊z⌋₊, ‖g k‖ ^ 2) *
        (y + 2 * ∑ h ∈ Finset.Icc 1 ⌊z⌋₊, Real.expSumCap y ((h : ℝ) * α)) := by
  set M := ⌊y⌋₊; set K := ⌊z⌋₊; set X := ⌊x⌋₊; have hy0 : 0 ≤ y := by linarith
  have hterm : ∀ m ∈ Finset.Icc 1 M,
      ‖∑ k ∈ (Finset.Icc 1 K).filter (fun k ↦ m * k ≤ X),
        g k * CircleMethod.stdExp (((m * k : ℕ) : ℝ) * α)‖ ^ 2 =
        ∑ k₁ ∈ Finset.Icc 1 K, ∑ k₂ ∈ Finset.Icc 1 K,
          if m * k₁ ≤ X ∧ m * k₂ ≤ X then
            (g k₁ * star (g k₂) *
              CircleMethod.stdExp ((m : ℝ) * (((k₁ : ℝ) - (k₂ : ℝ)) * α))).re else 0 := by
    intro m _
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, ← Complex.star_def, Finset.sum_filter, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]; rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    by_cases h1 : m * k₁ ≤ X
    · by_cases h2 : m * k₂ ≤ X
      · simp only [h1, h2, and_self, ↓reduceIte, star_mul', CircleMethod.star_stdExp]; congr 1
        rw [show CircleMethod.stdExp ((m : ℝ) * (((k₁ : ℝ) - (k₂ : ℝ)) * α)) =
          CircleMethod.stdExp (((m * k₁ : ℕ) : ℝ) * α) *
            CircleMethod.stdExp (-(((m * k₂ : ℕ) : ℝ) * α)) by
          rw [← CircleMethod.stdExp_add]; congr 1; push_cast; ring]; ring
      · simp [h1, h2]
    · simp [h1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hswap : ∀ k₁ ∈ Finset.Icc 1 K,
      ∑ m ∈ Finset.Icc 1 M, ∑ k₂ ∈ Finset.Icc 1 K,
          (if m * k₁ ≤ X ∧ m * k₂ ≤ X then
            (g k₁ * star (g k₂) *
              CircleMethod.stdExp ((m : ℝ) * (((k₁ : ℝ) - (k₂ : ℝ)) * α))).re else 0) ≤
        ∑ k₂ ∈ Finset.Icc 1 K,
          ‖g k₁‖ * ‖g k₂‖ * Real.expSumCap y (((k₁ : ℝ) - (k₂ : ℝ)) * α) := by
    intro k₁ hk₁; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k₂ hk₂ ↦ ?_; rw [← Finset.sum_filter]
    set U := min M (min (X / k₁) (X / k₂))
    rw [show (Finset.Icc 1 M).filter (fun m ↦ m * k₁ ≤ X ∧ m * k₂ ≤ X) = Finset.Icc 1 U by
      ext m; simp only [U, mem_filter, mem_Icc, le_min_iff,
        Nat.le_div_iff_mul_le (mem_Icc.mp hk₁).1, Nat.le_div_iff_mul_le (mem_Icc.mp hk₂).1]; tauto,
      ← Complex.re_sum, ← Finset.mul_sum]
    have hcard : (Finset.Icc 1 U).card ≤ M := by
      rw [Nat.card_Icc]; have := min_le_left M (min (X / k₁) (X / k₂)); omega
    have hU_le : ((Finset.Icc 1 U).card : ℝ) ≤ y := (Nat.cast_le.mpr hcard).trans (Nat.floor_le hy0)
    have hsum_le :
        ‖∑ m ∈ Finset.Icc 1 U, CircleMethod.stdExp ((m : ℝ) * (((k₁ : ℝ) - (k₂ : ℝ)) * α))‖ ≤
          Real.expSumCap y (((k₁ : ℝ) - (k₂ : ℝ)) * α) :=
      ((norm_sum_Icc_stdExp_le _ 1 U).trans (expMinBound_le_expSumCap _ _)).trans
        (Real.expSumCap_mono_left hU_le _)
    calc _ ≤ ‖g k₁ * star (g k₂) * ∑ m ∈ Finset.Icc 1 U,
            CircleMethod.stdExp ((m : ℝ) * (((k₁ : ℝ) - (k₂ : ℝ)) * α))‖ := Complex.re_le_norm _
      _ = ‖g k₁‖ * ‖g k₂‖ * ‖∑ m ∈ Finset.Icc 1 U,
            CircleMethod.stdExp ((m : ℝ) * (((k₁ : ℝ) - (k₂ : ℝ)) * α))‖ := by
          rw [norm_mul, norm_mul, norm_star]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum_le (by positivity)
  exact (Finset.sum_le_sum hswap).trans
    (sum_Icc_sum_Icc_mul_expSumCap_sub_le K (fun k ↦ ‖g k‖) hy0 α)

/-- Explicit Type II bilinear convolution exponential sum bound (`lem:typeII`) with constant $7$. -/
theorem norm_sum_conv_stdExp_le_explicit (f g : ArithmeticFunction ℂ) {y z x : ℝ}
    (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hf : ∀ n : ℕ, y < (n : ℝ) → f n = 0) (hg : ∀ n : ℕ, z < (n : ℝ) → g n = 0)
    {α : ℝ} {r : ℤ} {q : ℕ} (hq : 1 ≤ q) (hcop : IsCoprime r (q : ℤ))
    (hα : |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f * g) n * CircleMethod.stdExp ((n : ℝ) * α)‖ ≤
      7 * Real.sqrt ((q : ℝ) + y + z + y * z / (q : ℝ)) *
        Real.sqrt (Real.log (2 * (q : ℝ))) *
        Real.sqrt (∑ m ∈ Finset.Icc 1 ⌊y⌋₊, ‖f m‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc 1 ⌊z⌋₊, ‖g n‖ ^ 2) := by
  have hy0 : 0 ≤ y := by linarith
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < q := by positivity
  set S_lhs := ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f * g) n * CircleMethod.stdExp ((n : ℝ) * α)‖
  set F2 := ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, ‖f m‖ ^ 2
  set G2 := ∑ n ∈ Finset.Icc 1 ⌊z⌋₊, ‖g n‖ ^ 2
  set P := (q : ℝ) + y + z + y * z / (q : ℝ)
  have hF2_nn : 0 ≤ F2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hG2_nn : 0 ≤ G2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hP_nn : 0 ≤ P := by positivity
  have hlog2q_nn : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
  have hcs : S_lhs ^ 2 ≤ F2 *
      (G2 * (y + 2 * ∑ h ∈ Finset.Icc 1 ⌊z⌋₊, Real.expSumCap y ((h : ℝ) * α))) := by
    let B : ℕ → ℂ := fun m ↦ ∑ k ∈ (Finset.Icc 1 ⌊z⌋₊).filter (fun k ↦ m * k ≤ ⌊x⌋₊),
      g k * CircleMethod.stdExp (((m * k : ℕ) : ℝ) * α)
    have htri : S_lhs ≤ ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, ‖f m‖ * ‖B m‖ := by
      dsimp only [S_lhs, B]; rw [sum_conv_stdExp_eq_iterated f g y z x hf hg α]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_mul])
    calc S_lhs ^ 2 ≤ (∑ m ∈ Finset.Icc 1 ⌊y⌋₊, ‖f m‖ * ‖B m‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ F2 * ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, ‖B m‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_Icc_norm_sq_inner_conv_le g hy α) hF2_nn
  have hfactor : y + 2 * ∑ h ∈ Finset.Icc 1 ⌊z⌋₊, Real.expSumCap y ((h : ℝ) * α) ≤
      49 * P * Real.log (2 * (q : ℝ)) := by
    have hconst := CircleMethod.sum_Icc_expSumCap_const_le hq (Nat.floor_pos.mpr hz) hy0 hcop hα
    have hlog_q := one_add_log_le_two_mul_log_two_mul hqR
    have h1_le_log : 1 ≤ 2 * Real.log (2 * (q : ℝ)) := by linarith [Real.log_nonneg hqR]
    have hlogq_nn : 0 ≤ 1 + Real.log q := by linarith [Real.log_nonneg hqR]
    have hKz : (⌊z⌋₊ : ℝ) ≤ z := Nat.floor_le (by linarith)
    have hstep1 : y + 2 * ∑ h ∈ Finset.Icc 1 ⌊z⌋₊, Real.expSumCap y ((h : ℝ) * α) ≤
        y + 2 * (3 * z / (q : ℝ) + 1) * (2 * y + 4 * (q : ℝ) * (1 + Real.log q)) := by
      have hKz_div : 3 * (⌊z⌋₊ : ℝ) / (q : ℝ) + 1 ≤ 3 * z / (q : ℝ) + 1 := by gcongr
      have := mul_le_mul_of_nonneg_right hKz_div
        (by positivity : 0 ≤ 2 * y + 4 * (q : ℝ) * (1 + Real.log q)); linarith
    rw [show y + 2 * (3 * z / (q : ℝ) + 1) * (2 * y + 4 * (q : ℝ) * (1 + Real.log q)) =
      5 * y + 12 * (y * z / (q : ℝ)) + (24 * z + 8 * (q : ℝ)) * (1 + Real.log q) by
      field_simp; ring] at hstep1
    have hyz_nn : 0 ≤ y * z / (q : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left hlog_q (by positivity : 0 ≤ 24 * z + 8 * (q : ℝ))
    dsimp only [P]; nlinarith
  have hsq : S_lhs ^ 2 ≤ (49 * P * Real.log (2 * (q : ℝ))) * F2 * G2 := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfactor hG2_nn) hF2_nn
    exact (hcs.trans h1).trans_eq (by ring)
  calc S_lhs = Real.sqrt (S_lhs ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((49 * P * Real.log (2 * (q : ℝ))) * F2 * G2) := Real.sqrt_le_sqrt hsq
    _ = 7 * Real.sqrt P * Real.sqrt (Real.log (2 * (q : ℝ))) * Real.sqrt F2 * Real.sqrt G2 := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Type II estimate (`lem:typeII`): for arithmetic functions $f, g$ supported on $[1, y]$ and
$[1, z]$ respectively and a reduced rational approximation $|\alpha - r/q| \le q^{-2}$,
$\bigl|\sum_{n \le x} (f * g)(n) e(n\alpha)\bigr| \ll (q + y + z + yz/q)^{1/2} \sqrt{\log 2q}\,
\|f\|_2 \|g\|_2$. -/
theorem exists_norm_sum_conv_stdExp_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (f g : ArithmeticFunction ℂ) (y z x : ℝ),
      1 ≤ y → 1 ≤ z → 1 ≤ x →
      (∀ n : ℕ, y < (n : ℝ) → f n = 0) → (∀ n : ℕ, z < (n : ℝ) → g n = 0) →
      ∀ (α : ℝ) (r : ℤ) (q : ℕ), 1 ≤ q → IsCoprime r (q : ℤ) →
        |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f * g) n * CircleMethod.stdExp ((n : ℝ) * α)‖ ≤
          C * Real.sqrt ((q : ℝ) + y + z + y * z / (q : ℝ)) *
            Real.sqrt (Real.log (2 * (q : ℝ))) *
            Real.sqrt (∑ m ∈ Finset.Icc 1 ⌊y⌋₊, ‖f m‖ ^ 2) *
            Real.sqrt (∑ n ∈ Finset.Icc 1 ⌊z⌋₊, ‖g n‖ ^ 2) :=
  ⟨7, by norm_num, fun f g _ _ _ hy hz _ hf hg _ _ _ hq hcop hα ↦
    norm_sum_conv_stdExp_le_explicit f g hy hz hf hg hq hcop hα⟩

/-! ### Squared minimum sum over a dyadic window (`lem:minsq`) -/

/-- Squared minimum sum bound (`lem:minsq`): for fixed $\kappa \ge 1$, $x \ge 2$, $T \ge 1$,
and $|\alpha - r/q| \le q^{-2}$,
$\sum_{T < k \le 2^\kappa T} \min(x/k, \|k\alpha\|^{-1})^2 \ll_\kappa
(x/T)(x/q + T + q)\log(2Tq)$. -/
theorem exists_sum_minsq_le (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (r : ℤ) (q : ℕ), 1 ≤ q → IsCoprime r (q : ℤ) →
      |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 → ∀ (x T : ℝ), 2 ≤ x → 1 ≤ T →
        ∑ k ∈ Finset.Ioc ⌊T⌋₊ ⌊(2 : ℝ) ^ κ * T⌋₊,
            (Real.expSumCap (x / (k : ℝ)) ((k : ℝ) * α)) ^ 2 ≤
          C * (x / T) * (x / (q : ℝ) + T + (q : ℝ)) * Real.log (2 * T * (q : ℝ)) := by
  have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ κ := Real.one_le_rpow one_le_two (by linarith)
  refine ⟨24 * (2 : ℝ) ^ κ * (κ + 1), by positivity, fun α r q hq hcop hα x T hx hT ↦ ?_⟩
  let f : ℕ → ℝ := fun k ↦ Real.expSumCap (x / (k : ℝ)) ((k : ℝ) * α)
  have hx0 : 0 ≤ x := by linarith
  have hT_pos : 0 < T := by linarith
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h2kT : 1 ≤ (2 : ℝ) ^ κ * T := by nlinarith
  have hstep1 : ∑ k ∈ Finset.Ioc ⌊T⌋₊ ⌊(2 : ℝ) ^ κ * T⌋₊, f k ^ 2 ≤
      (x / T) * ∑ k ∈ Finset.Icc 1 ⌊(2 : ℝ) ^ κ * T⌋₊, f k := by
    calc _ ≤ ∑ k ∈ Finset.Ioc ⌊T⌋₊ ⌊(2 : ℝ) ^ κ * T⌋₊, (x / T) * f k :=
          Finset.sum_le_sum fun k hk ↦ by
            have hkT : T < (k : ℝ) :=
              (Nat.lt_floor_add_one T).trans_le (by exact_mod_cast (Finset.mem_Ioc.mp hk).1)
            rw [sq]; exact mul_le_mul_of_nonneg_right
              ((Real.expSumCap_le_left _ _).trans (div_le_div_of_nonneg_left hx0 hT_pos hkT.le))
              (Real.expSumCap_nonneg (by positivity) _)
      _ = (x / T) * ∑ k ∈ Finset.Ioc ⌊T⌋₊ ⌊(2 : ℝ) ^ κ * T⌋₊, f k := (Finset.mul_sum _ _ _).symm
      _ ≤ (x / T) * ∑ k ∈ Finset.Icc 1 ⌊(2 : ℝ) ^ κ * T⌋₊, f k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
            rw [mem_Ioc] at hk; have := Nat.floor_pos.mpr hT; exact mem_Icc.mpr ⟨by omega, hk.2⟩)
            (fun _ _ _ ↦ Real.expSumCap_nonneg (by positivity) _)) (by positivity)
  have hterm_le : x / (q : ℝ) + (2 : ℝ) ^ κ * T + (q : ℝ) ≤
      (2 : ℝ) ^ κ * (x / (q : ℝ) + T + (q : ℝ)) := by
    nlinarith [div_nonneg hx0 (Nat.cast_nonneg q)]
  have hlog_le : Real.log (2 * ((2 : ℝ) ^ κ * T) * (q : ℝ)) ≤
      (κ + 1) * Real.log (2 * T * (q : ℝ)) := by
    rw [show 2 * ((2 : ℝ) ^ κ * T) * (q : ℝ) = (2 : ℝ) ^ κ * (2 * T * (q : ℝ)) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_rpow zero_lt_two]
    nlinarith [Real.log_le_log zero_lt_two (by nlinarith : (2 : ℝ) ≤ 2 * T * (q : ℝ))]
  calc _ ≤ (x / T) * (24 * (x / (q : ℝ) + (2 : ℝ) ^ κ * T + (q : ℝ)) *
          Real.log (2 * ((2 : ℝ) ^ κ * T) * (q : ℝ))) :=
        hstep1.trans (mul_le_mul_of_nonneg_left (sum_typeI_le_explicit hq hcop hα hx0 h2kT)
          (by positivity))
    _ ≤ (x / T) * (24 * ((2 : ℝ) ^ κ * (x / (q : ℝ) + T + (q : ℝ))) *
          ((κ + 1) * Real.log (2 * T * (q : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hterm_le (by norm_num))
          hlog_le (Real.log_nonneg (by nlinarith)) (by positivity)) (by positivity)
    _ = 24 * (2 : ℝ) ^ κ * (κ + 1) * (x / T) * (x / (q : ℝ) + T + (q : ℝ)) *
          Real.log (2 * T * (q : ℝ)) := by ring

/-! ### Dirichlet's rational approximation theorem (`lem:dirichlet`) -/

/-- Dirichlet's approximation theorem (`lem:dirichlet`): for every $\alpha \in \mathbb{R}$ and
$Q \ge 1$, there exists a reduced fraction $r / q$ with $1 \le q \le Q$ and
$|\alpha - r / q| \le (q Q)^{-1} \le q^{-2}$. -/
theorem exists_coprime_rat_approx (α : ℝ) {Q : ℝ} (hQ : 1 ≤ Q) :
    ∃ (r : ℤ) (q : ℕ), 1 ≤ q ∧ (q : ℝ) ≤ Q ∧ IsCoprime r (q : ℤ) ∧
      |α - (r : ℝ) / q| ≤ 1 / ((q : ℝ) * Q) ∧ |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
  obtain ⟨rat, hrat_approx, hrat_den⟩ :=
    Real.exists_rat_abs_sub_le_and_den_le α (Nat.floor_pos.mpr hQ)
  set q : ℕ := rat.den; set r : ℤ := rat.num
  have hq1 : 1 ≤ q := rat.pos
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hqQ : (q : ℝ) ≤ Q := (Nat.cast_le.mpr hrat_den).trans (Nat.floor_le (by linarith))
  have hcop : IsCoprime r (q : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (Int.natAbs_natCast q ▸ rat.reduced)
  have happrox1 : |α - (r : ℝ) / q| ≤ 1 / ((q : ℝ) * Q) := by
    rw [show (r : ℝ) / q = (rat : ℝ) by exact_mod_cast Rat.num_div_den rat]
    refine hrat_approx.trans (one_div_le_one_div_of_le (mul_pos hq_pos (by linarith)) ?_)
    nlinarith [(Nat.lt_floor_add_one Q).le]
  have happrox2 : |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    refine happrox1.trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [sq]; exact mul_le_mul_of_nonneg_left hqQ hq_pos.le
  exact ⟨r, q, hq1, hqQ, hcop, happrox1, happrox2⟩

end Papers.arxiv_2608_07198
