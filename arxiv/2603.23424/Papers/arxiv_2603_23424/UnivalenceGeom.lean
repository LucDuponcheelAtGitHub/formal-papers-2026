module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Alekseev, "Spectral Structure of the
   Mixed Hessian of the Dispersionless Toda $τ$-Function", arXiv:2603.23424 (v2),
   https://arxiv.org/abs/2603.23424. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23424.InverseMap
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card

/-!
# Geometric Univalence Threshold and Strict Separation from the Analytic Threshold

This module formalizes Subsections `\ref{subsec:univ-geom}` and `\ref{subsec:separation}` from
Section `\ref{sec:univalence}` (`sections/univalence.tex`) of Oleg Alekseev, *Spectral Structure of
the Mixed Hessian of the Dispersionless Toda $\tau$-Function* (`arXiv:2603.23424v2`):

* Exact derivative formula `hasDerivAt_conformalMap` and `deriv_conformalMap` for
  `conformalMap r a s w = r * w + a * w ^ (1 - (s : ℤ))` away from `w = 0`.
* Proposition `\ref{prop:univ-threshold}` (`prop_univ_threshold`): characterization of the
  geometric univalence threshold `\zeta_{\mathrm{univ}} = \frac{1}{s-1}`:
  1. if `\zeta < \zeta_{\mathrm{univ}}`, then `f` is injective on `{w : ℂ | 1 < ‖w‖}` and extends
     injectively to `{w : ℂ | 1 ≤ ‖w‖}` (with `deriv f w ≠ 0` there);
  2. if `\zeta > \zeta_{\mathrm{univ}}`, then `f` fails to be injective on `{w : ℂ | 1 < ‖w‖}`
     and admits critical points in `{w : ℂ | 1 < ‖w‖}`;
  3. if `\zeta = \zeta_{\mathrm{univ}}`, then `deriv f w = 0` on `w ≠ 0` iff `w ^ s = 1`
     (precisely the `s` roots of unity on the unit circle `{w : ℂ | ‖w‖ = 1}`).
* Proposition `\ref{prop:separation}` (`prop_separation`): exact ratio identity
  `\zeta_c / \zeta_{\mathrm{univ}} = ((s - 1)/s)^s < 1` and strict inequality
  `\zeta_c < \zeta_{\mathrm{univ}}`.
-/

@[expose] public section

open Filter Topology
open scoped Real

namespace Papers.arxiv_2603_23424

section GeometricThreshold

private lemma sub_pow_eq_mul_geom_sum {R : Type*} [CommRing R] (x y : R) :
    ∀ n : ℕ, x ^ n - y ^ n = (x - y) * ∑ k ∈ Finset.range n, x ^ k * y ^ (n - 1 - k)
  | 0 => by simp
  | n + 1 => by
    let f : ℕ → R := fun k ↦ x ^ k * y ^ (n + 1 - k)
    have htel : ∑ k ∈ Finset.range (n + 1), (f (k + 1) - f k) = f (n + 1) - f 0 :=
      Finset.sum_range_sub f (n + 1)
    have hf0 : f 0 = y ^ (n + 1) := by simp [f]
    have hfn : f (n + 1) = x ^ (n + 1) := by simp [f]
    rw [hf0, hfn] at htel
    rw [← htel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < n + 1 := Finset.mem_range.mp hk
    have hsub1 : n + 1 - (k + 1) = n - k := by omega
    have hsub2 : n + 1 - k = n - k + 1 := by omega
    have hsub3 : n + 1 - 1 - k = n - k := by omega
    dsimp only [f]
    rw [hsub1, hsub2, hsub3, pow_succ, pow_succ]
    ring

/-- Complex derivative of `conformalMap r a s` at any `w ≠ 0`. -/
theorem hasDerivAt_conformalMap (r a : ℂ) (s : ℕ) {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (conformalMap r a s) (r - ((s : ℂ) - 1) * a * w ^ (-(s : ℤ))) w := by
  have h1 : HasDerivAt (fun z : ℂ ↦ r * z) r w := by
    simpa only [mul_one] using (hasDerivAt_id' w).const_mul r
  have hzpow : HasDerivAt (fun z : ℂ ↦ z ^ (1 - (s : ℤ)))
      (((1 - (s : ℤ) : ℤ) : ℂ) * w ^ (1 - (s : ℤ) - 1)) w :=
    hasDerivAt_zpow (1 - (s : ℤ)) w (Or.inl hw)
  have h2 : HasDerivAt (fun z : ℂ ↦ a * z ^ (1 - (s : ℤ)))
      (a * (((1 - (s : ℤ) : ℤ) : ℂ) * w ^ (1 - (s : ℤ) - 1))) w :=
    hzpow.const_mul a
  have hfun : (fun z : ℂ ↦ r * z + a * z ^ (1 - (s : ℤ))) = conformalMap r a s :=
    funext fun z ↦ (conformalMap_def r a s z).symm
  have hsum := h1.fun_add h2
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  have hexp : (1 - (s : ℤ) : ℤ) - 1 = -(s : ℤ) := by omega
  have hcoef : ((1 - (s : ℤ) : ℤ) : ℂ) = -((s : ℂ) - 1) := by push_cast; ring
  rw [hexp, hcoef]
  ring

/-- Derivative formula `deriv (conformalMap r a s) w` at `w ≠ 0`. -/
theorem deriv_conformalMap (r a : ℂ) (s : ℕ) {w : ℂ} (hw : w ≠ 0) :
    deriv (conformalMap r a s) w = r - ((s : ℂ) - 1) * a * w ^ (-(s : ℤ)) :=
  (hasDerivAt_conformalMap r a s hw).deriv

/-- Factored derivative formula for `r ≠ 0`, `w ≠ 0`:
`f'(w) = r * (1 - (s - 1) * (a / r) * w ^ (-s))`. -/
theorem deriv_conformalMap_factored {r : ℂ} (hr : r ≠ 0) (a : ℂ) (s : ℕ)
    {w : ℂ} (hw : w ≠ 0) :
    deriv (conformalMap r a s) w =
      r * (1 - ((s : ℂ) - 1) * (a / r) * w ^ (-(s : ℤ))) := by
  rw [deriv_conformalMap r a s hw]
  field_simp [hr]

/-- Critical point equation `deriv (conformalMap r a s) w = 0 ↔ w ^ s = (s - 1) * (a / r)`
for `r ≠ 0`, `w ≠ 0`. -/
theorem deriv_conformalMap_eq_zero_iff {r : ℂ} (hr : r ≠ 0) (a : ℂ) (s : ℕ)
    {w : ℂ} (hw : w ≠ 0) :
    deriv (conformalMap r a s) w = 0 ↔ w ^ s = ((s : ℂ) - 1) * (a / r) := by
  rw [deriv_conformalMap_factored hr a s hw, mul_eq_zero, or_iff_right hr, sub_eq_zero,
    zpow_neg, zpow_natCast]
  have hws : w ^ s ≠ 0 := pow_ne_zero s hw
  constructor <;> intro h
  · have h1 := congrArg (· * w ^ s) h
    rw [one_mul, mul_assoc, inv_mul_cancel₀ hws, mul_one] at h1
    exact h1
  · rw [← h, mul_inv_cancel₀ hws]

/-- Closed exterior univalence: if `2 ≤ s`, `r ≠ 0`, and `‖a / r‖ < zetaUniv s`, then
`conformalMap r a s` is injective on the closed exterior `{w : ℂ | 1 ≤ ‖w‖}`. -/
theorem conformalMap_injOn_ge_one {r : ℂ} (hr : r ≠ 0) (a : ℂ) {s : ℕ} (hs : 2 ≤ s)
    (hζ : ‖a / r‖ < zetaUniv s) :
    Set.InjOn (conformalMap r a s) {w : ℂ | 1 ≤ ‖w‖} := by
  intro w₁ hw₁ w₂ hw₂ hfeq
  by_contra hne
  have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ by
    have hle : (1 : ℝ) ≤ ‖w₁‖ := hw₁
    rw [h0, norm_zero] at hle
    linarith
  have hw₂_ne : w₂ ≠ 0 := fun h0 ↦ by
    have hle : (1 : ℝ) ≤ ‖w₂‖ := hw₂
    rw [h0, norm_zero] at hle
    linarith
  rw [conformalMap_def, conformalMap_def] at hfeq
  have hdiff : w₁ - w₂ = (a / r) * (w₂ ^ (1 - (s : ℤ)) - w₁ ^ (1 - (s : ℤ))) := by
    have h1 : r * (w₁ - w₂) = a * (w₂ ^ (1 - (s : ℤ)) - w₁ ^ (1 - (s : ℤ))) := by
      linear_combination hfeq
    apply mul_left_cancel₀ hr
    calc
      r * (w₁ - w₂) = a * (w₂ ^ (1 - (s : ℤ)) - w₁ ^ (1 - (s : ℤ))) := h1
      _ = r * ((a / r) * (w₂ ^ (1 - (s : ℤ)) - w₁ ^ (1 - (s : ℤ)))) := by field_simp [hr]
  have hexp : 1 - (s : ℤ) = -((s - 1 : ℕ) : ℤ) := by omega
  have hpow1_ne : w₁ ^ (s - 1) ≠ 0 := pow_ne_zero _ hw₁_ne
  have hpow2_ne : w₂ ^ (s - 1) ≠ 0 := pow_ne_zero _ hw₂_ne
  have hdiff_inv :
      w₂ ^ (1 - (s : ℤ)) - w₁ ^ (1 - (s : ℤ)) =
        (w₁ - w₂) * ∑ k ∈ Finset.range (s - 1),
          (w₁⁻¹) ^ (s - 1 - k) * (w₂⁻¹) ^ (k + 1) := by
    rw [hexp, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have hinv_sub :
        (w₂ ^ (s - 1))⁻¹ - (w₁ ^ (s - 1))⁻¹ =
          (w₁ ^ (s - 1) - w₂ ^ (s - 1)) / (w₁ ^ (s - 1) * w₂ ^ (s - 1)) := by
      field_simp [hpow1_ne, hpow2_ne]
    rw [hinv_sub, sub_pow_eq_mul_geom_sum w₁ w₂ (s - 1), mul_div_assoc, div_eq_mul_inv,
      Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt : k < s - 1 := Finset.mem_range.mp hk
    have hadd1 : k + (s - 1 - k) = s - 1 := by omega
    have hadd2 : (s - 1 - 1 - k) + (k + 1) = s - 1 := by omega
    have hw1_fac : w₁ ^ (s - 1) = w₁ ^ k * w₁ ^ (s - 1 - k) := by
      rw [← pow_add, hadd1]
    have hw2_fac : w₂ ^ (s - 1) = w₂ ^ (s - 1 - 1 - k) * w₂ ^ (k + 1) := by
      rw [← pow_add, hadd2]
    rw [inv_pow, inv_pow, hw1_fac, hw2_fac]
    have h1a : w₁ ^ k ≠ 0 := pow_ne_zero _ hw₁_ne
    have h1b : w₁ ^ (s - 1 - k) ≠ 0 := pow_ne_zero _ hw₁_ne
    have h2a : w₂ ^ (s - 1 - 1 - k) ≠ 0 := pow_ne_zero _ hw₂_ne
    have h2b : w₂ ^ (k + 1) ≠ 0 := pow_ne_zero _ hw₂_ne
    field_simp [h1a, h1b, h2a, h2b]
  rw [hdiff_inv] at hdiff
  have hone :
      (1 : ℂ) = (a / r) * ∑ k ∈ Finset.range (s - 1),
        (w₁⁻¹) ^ (s - 1 - k) * (w₂⁻¹) ^ (k + 1) := by
    have hmul : (w₁ - w₂) * 1 =
        (w₁ - w₂) * ((a / r) * ∑ k ∈ Finset.range (s - 1),
          (w₁⁻¹) ^ (s - 1 - k) * (w₂⁻¹) ^ (k + 1)) := by
      calc
        (w₁ - w₂) * 1 = w₁ - w₂ := mul_one _
        _ = (a / r) * ((w₁ - w₂) * ∑ k ∈ Finset.range (s - 1),
              (w₁⁻¹) ^ (s - 1 - k) * (w₂⁻¹) ^ (k + 1)) := hdiff
        _ = (w₁ - w₂) * ((a / r) * ∑ k ∈ Finset.range (s - 1),
              (w₁⁻¹) ^ (s - 1 - k) * (w₂⁻¹) ^ (k + 1)) := by ring
    exact mul_left_cancel₀ (sub_ne_zero.mpr hne) hmul
  have hw₁_inv : ‖w₁⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hw₁
  have hw₂_inv : ‖w₂⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hw₂
  have hnorm_le : (1 : ℝ) ≤ ‖a / r‖ * ((s - 1 : ℕ) : ℝ) := by
    calc
      (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖(a / r) * ∑ k ∈ Finset.range (s - 1),
            (w₁⁻¹) ^ (s - 1 - k) * (w₂⁻¹) ^ (k + 1)‖ := congrArg norm hone
      _ = ‖a / r‖ * ‖∑ k ∈ Finset.range (s - 1),
            (w₁⁻¹) ^ (s - 1 - k) * (w₂⁻¹) ^ (k + 1)‖ := norm_mul _ _
      _ ≤ ‖a / r‖ * ∑ k ∈ Finset.range (s - 1),
            ‖(w₁⁻¹) ^ (s - 1 - k) * (w₂⁻¹) ^ (k + 1)‖ := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ ‖a / r‖ * ∑ _k ∈ Finset.range (s - 1), (1 : ℝ) := by
          gcongr with k
          rw [norm_mul, norm_pow, norm_pow]
          calc
            ‖w₁⁻¹‖ ^ (s - 1 - k) * ‖w₂⁻¹‖ ^ (k + 1)
              ≤ 1 * 1 := mul_le_mul (pow_le_one₀ (norm_nonneg _) hw₁_inv)
                  (pow_le_one₀ (norm_nonneg _) hw₂_inv) (by positivity) zero_le_one
            _ = 1 := one_mul 1
      _ = ‖a / r‖ * ((s - 1 : ℕ) : ℝ) := by simp
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hnorm_le
  rw [zetaUniv_def] at hζ
  have hlt1 : ‖a / r‖ * ((s : ℝ) - 1) < 1 := by
    calc
      ‖a / r‖ * ((s : ℝ) - 1) < (1 / ((s : ℝ) - 1)) * ((s : ℝ) - 1) := by gcongr
      _ = 1 := one_div_mul_cancel hs1.ne'
  linarith

private lemma unitRootsMap_injective (s : ℕ) (hs : 1 ≤ s) :
    Function.Injective
      (fun k : Fin s ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (s : ℂ))) := by
  intro i j hij
  dsimp only at hij
  have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv : Complex.exp (2 * Real.pi * Complex.I * ((i : ℂ) - (j : ℂ)) / (s : ℂ)) = 1 := by
    have harg : 2 * Real.pi * Complex.I * ((i : ℂ) - (j : ℂ)) / (s : ℂ) =
        2 * Real.pi * Complex.I * (i : ℂ) / (s : ℂ) -
          2 * Real.pi * Complex.I * (j : ℂ) / (s : ℂ) := by ring
    rw [harg, Complex.exp_sub, hij, div_self (Complex.exp_ne_zero _)]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hdiv
  have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hC : ((i : ℂ) - (j : ℂ)) = (m : ℂ) * (s : ℂ) := by
    apply mul_left_cancel₀ h2piI
    calc
      (2 * Real.pi * Complex.I) * ((i : ℂ) - (j : ℂ))
        = (2 * Real.pi * Complex.I * ((i : ℂ) - (j : ℂ)) / (s : ℂ)) * (s : ℂ) := by
            field_simp [hs_ne]
      _ = (m * (2 * Real.pi * Complex.I)) * (s : ℂ) := by rw [hm]
      _ = (2 * Real.pi * Complex.I) * ((m : ℂ) * (s : ℂ)) := by ring
  have hZ : (i : ℤ) - (j : ℤ) = m * (s : ℤ) := by exact_mod_cast hC
  have hi : (i : ℤ) < (s : ℤ) := Int.ofNat_lt.mpr i.isLt
  have hj : (j : ℤ) < (s : ℤ) := Int.ofNat_lt.mpr j.isLt
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · have hle : m ≤ -1 := by omega
      nlinarith
    · rfl
    · have hge : 1 ≤ m := by omega
      nlinarith
  rw [hm0, zero_mul] at hZ
  exact Fin.ext (by omega)

private lemma set_unit_roots_eq_range (s : ℕ) (hs : 1 ≤ s) :
    {w : ℂ | w ^ s = 1} =
      Set.range (fun k : Fin s ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (s : ℂ))) := by
  let roots : Finset ℂ := Finset.univ.image
    (fun k : Fin s ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (s : ℂ)))
  have hs_ne : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinj := unitRootsMap_injective s hs
  have hsub_roots : (roots : Set ℂ) ⊆ {w : ℂ | w ^ s = 1} := by
    intro w hw
    rw [Finset.mem_coe, Finset.mem_image] at hw
    obtain ⟨k, _, rfl⟩ := hw
    rw [Set.mem_ofPred_eq, ← Complex.exp_nat_mul]
    have hmul : (s : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (s : ℂ)) =
        (k : ℕ) * (2 * Real.pi * Complex.I) := by
      field_simp [hs_ne]
    rw [hmul, Complex.exp_nat_mul_two_pi_mul_I]
  have hcard : roots.card = s := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let P : Polynomial ℂ := Polynomial.X ^ s - 1
  have hP_ne : P ≠ 0 := by
    intro h0
    have hval := congrArg (Polynomial.eval (0 : ℂ)) h0
    have hs0 : s ≠ 0 := by omega
    simp [P, zero_pow hs0] at hval
  have hP_deg : P.natDegree ≤ s :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le s) (by simp))
  have hsub_P : ∀ w ∈ {w : ℂ | w ^ s = 1}, w ∈ P.roots := by
    intro w hw
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot, Polynomial.eval_sub,
      Polynomial.eval_X_pow, Polynomial.eval_one, hw, sub_self]
  have hroots_sub : ∀ w : ℂ, w ^ s = 1 → w ∈ roots := by
    intro w hw
    by_contra hnot
    have hcard_le : (insert w roots).card ≤ P.roots.card := by
      have hss : insert w roots ⊆ P.roots.toFinset := by
        intro z hz
        rw [Multiset.mem_toFinset]
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hsub_P z hw
        · exact hsub_P z (hsub_roots hz')
      exact (Finset.card_le_card hss).trans (Multiset.toFinset_card_le P.roots)
    rw [Finset.card_insert_of_notMem hnot, hcard] at hcard_le
    have := Polynomial.card_roots' P
    omega
  ext w
  constructor
  · intro hw
    have hw' := hroots_sub w hw
    rw [Finset.mem_image] at hw'
    obtain ⟨k, _, rfl⟩ := hw'
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact hsub_roots (by simp [roots])

/-- **Proposition (`\label{prop:univ-threshold}`, Geometric threshold):**
for `f(w) = r w + a w^{1-s} = r(w + \zeta w^{1-s})` with `2 ≤ s`, `r > 0`, `a > 0`, and
`\zeta = a / r`, the univalence threshold on `{w : ℂ | 1 < ‖w‖}` is `\zeta_{\mathrm{univ}} =
\frac{1}{s-1}`:
1. If `\zeta < \zeta_{\mathrm{univ}}`, then `f` is injective on `{w : ℂ | 1 < ‖w‖}`, extends
   injectively to `{w : ℂ | 1 ≤ ‖w‖}`, and satisfies `deriv f w ≠ 0` on `{w : ℂ | 1 ≤ ‖w‖}`.
2. If `\zeta > \zeta_{\mathrm{univ}}`, then `f` is not injective on `{w : ℂ | 1 < ‖w‖}` (and
   has critical points in `{w : ℂ | 1 < ‖w‖}`).
3. If `\zeta = \zeta_{\mathrm{univ}}`, then `deriv f w = 0` on `w ≠ 0` iff `w ^ s = 1`, which
   consists of precisely `s` points on the unit circle `‖w‖ = 1`. -/
theorem prop_univ_threshold {s : ℕ} (hs : 2 ≤ s) {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    (a / r < zetaUniv s →
      Set.InjOn (conformalMap (r : ℂ) (a : ℂ) s) {w : ℂ | 1 < ‖w‖} ∧
      Set.InjOn (conformalMap (r : ℂ) (a : ℂ) s) {w : ℂ | 1 ≤ ‖w‖} ∧
      ∀ w : ℂ, 1 ≤ ‖w‖ → deriv (conformalMap (r : ℂ) (a : ℂ) s) w ≠ 0) ∧
    (zetaUniv s < a / r →
      ¬ Set.InjOn (conformalMap (r : ℂ) (a : ℂ) s) {w : ℂ | 1 < ‖w‖} ∧
      ∃ w : ℂ, 1 < ‖w‖ ∧ deriv (conformalMap (r : ℂ) (a : ℂ) s) w = 0) ∧
    (a / r = zetaUniv s →
      (∀ w : ℂ, w ≠ 0 → (deriv (conformalMap (r : ℂ) (a : ℂ) s) w = 0 ↔ w ^ s = 1)) ∧
      (∀ w : ℂ, w ^ s = 1 → ‖w‖ = 1) ∧
      {w : ℂ | w ^ s = 1}.ncard = s) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  have hζ_pos : 0 < a / r := div_pos ha hr
  have hζ_norm : ‖((a : ℂ) / (r : ℂ))‖ = a / r := by
    rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg hζ_pos.le]
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hinj_cl := conformalMap_injOn_ge_one hrC (a : ℂ) hs (hζ_norm ▸ hlt)
    refine ⟨hinj_cl.mono fun _ hw ↦ (show 1 < ‖_‖ from hw).le, hinj_cl, fun w hw hder ↦ ?_⟩
    have hw0 : w ≠ 0 := fun h0 ↦ by
      have hle : (1 : ℝ) ≤ ‖w‖ := hw
      rw [h0, norm_zero] at hle
      linarith
    have hws := (deriv_conformalMap_eq_zero_iff hrC (a : ℂ) s hw0).mp hder
    have hnorm : (1 : ℝ) ≤ ((s : ℝ) - 1) * (a / r) := by
      have hw_pow : (1 : ℝ) ≤ ‖w ^ s‖ := by
        rw [norm_pow]
        exact one_le_pow₀ hw
      rw [hws, ← Complex.ofReal_div,
        show ((s : ℂ) - 1) = (((s : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hs1_pos.le hζ_pos.le)] at hw_pow
      exact hw_pow
    rw [zetaUniv_def] at hlt
    have hlt1 : ((s : ℝ) - 1) * (a / r) < 1 := by
      calc
        ((s : ℝ) - 1) * (a / r) < ((s : ℝ) - 1) * (1 / ((s : ℝ) - 1)) := by gcongr
        _ = 1 := mul_one_div_cancel hs1_pos.ne'
    linarith
  · intro hgt
    let ζ : ℝ := a / r
    have hc_gt1 : 1 < ((s : ℝ) - 1) * ζ := by
      rw [zetaUniv_def] at hgt
      calc
        1 = ((s : ℝ) - 1) * (1 / ((s : ℝ) - 1)) := (mul_one_div_cancel hs1_pos.ne').symm
        _ < ((s : ℝ) - 1) * ζ := by gcongr
    let t₀ : ℝ := (((s : ℝ) - 1) * ζ) ^ (1 / (s : ℝ))
    have ht₀_gt1 : 1 < t₀ := by
      dsimp only [t₀]
      exact Real.one_lt_rpow hc_gt1 (by positivity)
    have ht₀_nn : 0 ≤ t₀ := by linarith
    have ht₀_pow : t₀ ^ s = ((s : ℝ) - 1) * ζ := by
      dsimp only [t₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hs0 : (s : ℝ) ≠ 0 := by positivity
      simp [hs0]
    have ht₀_crit : deriv (conformalMap (r : ℂ) (a : ℂ) s) (t₀ : ℂ) = 0 := by
      have ht₀C : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      rw [deriv_conformalMap_eq_zero_iff hrC (a : ℂ) s ht₀C]
      rw [← Complex.ofReal_pow, ht₀_pow, ← Complex.ofReal_div]
      dsimp only [ζ]
      push_cast
      rfl
    have ht₀_mem : (t₀ : ℂ) ∈ {w : ℂ | 1 < ‖w‖} := by
      rw [Set.mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg ht₀_nn]
      exact ht₀_gt1
    refine ⟨?_, ⟨(t₀ : ℂ), ht₀_mem, ht₀_crit⟩⟩
    intro hinj
    let g : ℝ → ℝ := fun t ↦ t + ζ * t ^ (1 - (s : ℤ))
    have hg_map : ∀ t : ℝ, 0 < t →
        conformalMap (r : ℂ) (a : ℂ) s (t : ℂ) = ((r * g t : ℝ) : ℂ) := by
      intro t ht
      have hzt : ((t : ℝ) : ℂ) ^ (1 - (s : ℤ)) = ((t ^ (1 - (s : ℤ)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [conformalMap_def, hzt]
      have ha_eq : a = r * ζ := by dsimp only [ζ]; field_simp [hr.ne']
      dsimp only [g]
      rw [ha_eq]
      push_cast
      ring
    have hg_deriv : ∀ t : ℝ, 0 < t →
        HasDerivAt g (1 - ((s : ℝ) - 1) * ζ * t ^ (-(s : ℤ))) t := by
      intro t ht
      have hzpow : HasDerivAt (fun x : ℝ ↦ x ^ (1 - (s : ℤ)))
          (((1 - (s : ℤ) : ℤ) : ℝ) * t ^ (1 - (s : ℤ) - 1)) t :=
        hasDerivAt_zpow (1 - (s : ℤ)) t (Or.inl ht.ne')
      have hd := (hasDerivAt_id' t).fun_add (hzpow.const_mul ζ)
      refine hd.congr_deriv ?_
      have hexp : (1 - (s : ℤ) : ℤ) - 1 = -(s : ℤ) := by omega
      have hcoef : ((1 - (s : ℤ) : ℤ) : ℝ) = -((s : ℝ) - 1) := by push_cast; ring
      rw [hexp, hcoef]
      ring
    let t₁ : ℝ := (1 + t₀) / 2
    have ht₁_gt1 : 1 < t₁ := by dsimp [t₁]; linarith
    have ht₁_lt_t₀ : t₁ < t₀ := by dsimp [t₁]; linarith
    have hg_anti : StrictAntiOn g (Set.Icc t₁ t₀) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc t₁ t₀) ?_ ?_
      · intro t ht
        exact (hg_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt
      · rw [interior_Icc]
        intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        rw [(hg_deriv t ht0).deriv, sub_neg]
        have hpow_lt : t ^ s < t₀ ^ s := pow_lt_pow_left₀ ht.2 ht0.le (by omega)
        have hpow_pos : 0 < t ^ s := pow_pos ht0 s
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, lt_div_iff₀ hpow_pos, one_mul, ← ht₀_pow]
        exact hpow_lt
    have hgt_t₀ : g t₀ < g t₁ := hg_anti ⟨le_rfl, ht₁_lt_t₀.le⟩ ⟨ht₁_lt_t₀.le, le_rfl⟩ ht₁_lt_t₀
    let T : ℝ := max (t₀ + 1) (g t₁ + 1)
    have ht₀_lt_T : t₀ < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hgT_gt : g t₁ < g T := by
      have hT_pos : 0 < T := by linarith
      have hterm : 0 < ζ * T ^ (1 - (s : ℤ)) := mul_pos hζ_pos (zpow_pos hT_pos _)
      have hT_gt : g t₁ + 1 ≤ T := le_max_right _ _
      dsimp only [g]
      linarith
    have hg_cont : ContinuousOn g (Set.Icc t₀ T) := fun t ht ↦
      (hg_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt
    obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := intermediate_value_Icc ht₀_lt_T.le hg_cont
      ⟨hgt_t₀.le, hgT_gt.le⟩
    have ht₂_ne_t₀ : t₂ ≠ t₀ := fun h ↦ by linarith [h ▸ ht₂_eq]
    have ht₂_gt_t₀ : t₀ < t₂ := lt_of_le_of_ne ht₂_mem.1 ht₂_ne_t₀.symm
    have ht₁_gt0 : 0 < t₁ := by linarith
    have ht₂_gt0 : 0 < t₂ := by linarith
    have hm₁ : (t₁ : ℂ) ∈ {w : ℂ | 1 < ‖w‖} := by
      rw [Set.mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg ht₁_gt0.le]
      exact ht₁_gt1
    have hm₂ : (t₂ : ℂ) ∈ {w : ℂ | 1 < ‖w‖} := by
      rw [Set.mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg ht₂_gt0.le]
      exact ht₀_gt1.trans ht₂_gt_t₀
    have hfeq : conformalMap (r : ℂ) (a : ℂ) s (t₁ : ℂ) =
        conformalMap (r : ℂ) (a : ℂ) s (t₂ : ℂ) := by
      rw [hg_map t₁ ht₁_gt0, hg_map t₂ ht₂_gt0, ht₂_eq]
    have hce : (t₁ : ℂ) = (t₂ : ℂ) := hinj hm₁ hm₂ hfeq
    have hre := Complex.ofReal_injective hce
    linarith
  · intro heq
    have harC : ((s : ℂ) - 1) * ((a : ℂ) / (r : ℂ)) = 1 := by
      rw [← Complex.ofReal_div, heq, zetaUniv_def]
      have : ((s : ℂ) - 1) * ((1 / ((s : ℝ) - 1) : ℝ) : ℂ) =
          ((((s : ℝ) - 1) * (1 / ((s : ℝ) - 1)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [this, mul_one_div_cancel hs1_pos.ne', Complex.ofReal_one]
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_, ?_⟩
    · rw [deriv_conformalMap_eq_zero_iff hrC (a : ℂ) s hw, harC]
    · have hpow : ‖w‖ ^ s = 1 := by
        rw [← norm_pow, hw, norm_one]
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
      · have := pow_lt_one₀ (norm_nonneg w) hlt1 (by omega : s ≠ 0)
        linarith
      · have := one_lt_pow₀ hgt1 (by omega : s ≠ 0)
        linarith
    · rw [set_unit_roots_eq_range s (by omega),
        Set.ncard_range_of_injective (unitRootsMap_injective s (by omega)),
        Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Proposition (`\label{prop:separation}`, Separation of thresholds):**
for every `s ≥ 2`, `\zeta_c / \zeta_{\mathrm{univ}} = ((s - 1)/s)^s < 1`, and in particular
`\zeta_c < \zeta_{\mathrm{univ}}`. -/
theorem prop_separation {s : ℕ} (hs : 2 ≤ s) :
    zetaC s / zetaUniv s = (((s : ℝ) - 1) / (s : ℝ)) ^ s ∧
    zetaC s / zetaUniv s < 1 ∧
    zetaC s < zetaUniv s := by
  have hs0 : (0 : ℝ) < s := by positivity
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs
    linarith
  have hpow : ((s : ℝ) - 1) ^ s = ((s : ℝ) - 1) * ((s : ℝ) - 1) ^ (s - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hrat : zetaC s / zetaUniv s = (((s : ℝ) - 1) / (s : ℝ)) ^ s := by
    rw [zetaC_def, zetaUniv_def, div_pow, hpow]
    field_simp [hs0.ne', hs1.ne']
  have hbase_nn : 0 ≤ ((s : ℝ) - 1) / (s : ℝ) := div_nonneg hs1.le hs0.le
  have hbase_lt : ((s : ℝ) - 1) / (s : ℝ) < 1 := by
    rw [div_lt_one hs0]
    linarith
  have hlt1 : zetaC s / zetaUniv s < 1 := by
    rw [hrat]
    exact pow_lt_one₀ hbase_nn hbase_lt (by omega)
  have hlt_zeta : zetaC s < zetaUniv s :=
    (div_lt_one (zetaUniv_pos hs)).mp hlt1
  exact ⟨hrat, hlt1, hlt_zeta⟩

end GeometricThreshold

end Papers.arxiv_2603_23424
