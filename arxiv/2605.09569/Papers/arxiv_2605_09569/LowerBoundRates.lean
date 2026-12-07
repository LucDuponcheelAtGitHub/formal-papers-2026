module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parker Knight, Julien Chhor, "Minimax
   optimal submatrix detection: Sharp non-asymptotic rates", arXiv:2605.09569,
   https://arxiv.org/abs/2605.09569. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09569.LowerBoundCore
public import Papers.arxiv_2605_09569.LowerBoundMGF
public import Papers.arxiv_2605_09569.Model

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic Helpers and Dense-Regime Rate Simplification

Logarithmic and calculus helper lemmas and the Appendix A.3.1 dense-regime rate simplification
and `mainRate`-controlled tail MGF bound (`lem_simplify_dense_allrates`) of `arXiv:2605.09569v2`.

## Main declarations

- Logarithmic and calculus helpers: `log_rpow_le_div`, `log_div_ge_half_log`,
  `log_mul_ge_half_log`, `log_one_add_le_two_mul_log`, `log_le_half_self`, `sparse_ratio_facts`,
  `log_prod_sub_mul_log_div_nonneg`.
- Dense all-rates simplification (`\ref{lem_simplify_dense_allrates}`):
  `lem_simplify_dense_allrates_rates`, `lem_simplify_dense_allrates_of_ge`,
  `lem_simplify_dense_allrates`.

## Source correspondence

Corresponds to `arxiv-May182026.tex`: Appendix A.3.1
(`lem_simplify_dense_allrates`).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2605_09569

/-! ### Elementary Logarithmic and Calculus Helpers -/
section LogHelpers

lemma log_rpow_le_div {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    Real.log t ≤ t ^ r / r := by
  have h1 : Real.log (t ^ r) ≤ t ^ r - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht r)
  rw [Real.log_rpow ht] at h1
  exact (le_div_iff₀' hr).mpr (by linarith)

lemma log_div_ge_half_log {x a : ℝ} (ha : 1 ≤ a) (hx : a ^ 2 ≤ x) :
    Real.log x / 2 ≤ Real.log (x / a) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hx0 : 0 < x := lt_of_lt_of_le (sq_pos_of_pos ha0) hx
  rw [Real.log_div hx0.ne' ha0.ne']
  have hlog : 2 * Real.log a ≤ Real.log x := by
    simpa [Real.log_pow] using Real.log_le_log (sq_pos_of_pos ha0) hx
  linarith

lemma log_mul_ge_half_log {c x : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hx : c⁻¹ ^ 2 ≤ x) :
    Real.log x / 2 ≤ Real.log (c * x) := by
  simpa [div_eq_mul_inv, inv_inv, mul_comm] using
    log_div_ge_half_log (one_le_inv₀ hc0 |>.mpr hc1) hx

lemma log_one_add_le_two_mul_log {x : ℝ} (hx : 2 ≤ x) :
    Real.log (1 + x) ≤ 2 * Real.log x := by
  have h1 : 1 + x ≤ x ^ 2 := by nlinarith
  simpa [Real.log_pow] using Real.log_le_log (by linarith) h1

lemma log_le_half_self {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have h1 : Real.log √x ≤ √x - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  have h2 : Real.log x = 2 * Real.log √x := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]; norm_num
  have h3 : 0 ≤ (√x - 2) ^ 2 := sq_nonneg _
  nlinarith [Real.sq_sqrt hx.le]

lemma sparse_ratio_facts {bar_c : ℝ} {s₁ s₂ d₁ : ℕ}
    (hbar0 : 0 < bar_c) (hbar1 : bar_c ≤ (2 * Real.exp 1) ^ (-4 : ℝ))
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hsparse : (s₁ : ℝ) ^ 2 ≤ bar_c * d₁ * s₂) :
    (2 * Real.exp 1) ^ (4 : ℕ) ≤ (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 ∧
      4 * Real.log (2 * Real.exp 1) ≤ Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) ∧
      Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) / 4 ≤
        Real.log ((d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 *
          Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2))) := by
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hinv : (2 * Real.exp 1) ^ (4 : ℕ) ≤ bar_c⁻¹ := by
    have hpow : ((2 * Real.exp 1) ^ (4 : ℕ))⁻¹ = (2 * Real.exp 1) ^ (-4 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]; norm_num
    rw [← inv_inv ((2 * Real.exp 1) ^ (4 : ℕ)), hpow]
    exact inv_anti₀ hbar0 hbar1
  have hge : (2 * Real.exp 1) ^ (4 : ℕ) ≤ (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 := by
    refine hinv.trans ((le_div_iff₀ (sq_pos_of_pos hs₁p)).mpr ?_)
    have hm := mul_le_mul_of_nonneg_left hsparse (inv_nonneg.mpr hbar0.le)
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hbar0.ne', one_mul] at hm
    nlinarith
  have h4log : 4 * Real.log (2 * Real.exp 1) ≤ Real.log ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hge
  set z : ℝ := (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2
  set L : ℝ := Real.log z
  have hlog2e : 1 < Real.log (2 * Real.exp 1) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (2 * Real.exp 1) :=
          Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_pos 1])
  have hL_pos : 0 < L := by linarith
  have hz_pos : 0 < z := lt_of_lt_of_le (by positivity) hge
  have hdiv_eq : (d₁ : ℝ) * s₂ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2 * L) =
      z / (2 * Real.exp 1 * L) := by dsimp [z]; ring
  have hsplit : Real.log (z / (2 * Real.exp 1 * L)) =
      L - (Real.log (2 * Real.exp 1) + Real.log L) := by
    rw [Real.log_div hz_pos.ne' (by positivity), Real.log_mul (by positivity) hL_pos.ne']
  have hhalf := log_le_half_self hL_pos
  exact ⟨hge, h4log, by rw [hdiv_eq, hsplit]; linarith⟩

private lemma deriv_log_antitoneOn :
    AntitoneOn (fun x : ℝ ↦ x⁻¹ + Real.log x) (Set.Ioc 0 1) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx.1
  have hy0 : 0 < y := hy.1
  have hy1 : y ≤ 1 := hy.2
  have hlog : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
  rw [Real.log_div hy0.ne' hx0.ne'] at hlog
  have hdiff : 0 ≤ x⁻¹ - y⁻¹ := sub_nonneg.mpr (inv_anti₀ hx0 hxy)
  have halg : y / x - 1 = y * (x⁻¹ - y⁻¹) := by field_simp [hx0.ne', hy0.ne']
  have hmul : y * (x⁻¹ - y⁻¹) ≤ 1 * (x⁻¹ - y⁻¹) := mul_le_mul_of_nonneg_right hy1 hdiff
  linarith

lemma log_prod_sub_mul_log_div_nonneg {a₁ a₂ l u x : ℝ}
    (ha₁ : 1 < a₁) (ha₂ : 1 < a₂) (hl0 : 0 < l) (hu1 : u ≤ 1) (hlx : l ≤ x) (hxu : x ≤ u)
    (hfl : 0 ≤ Real.log (a₁ * l * Real.log a₂) - l * Real.log (a₂ * Real.log a₁ / l))
    (hfu : 0 ≤ Real.log (a₁ * u * Real.log a₂) - u * Real.log (a₂ * Real.log a₁ / u)) :
    0 ≤ Real.log (a₁ * x * Real.log a₂) - x * Real.log (a₂ * Real.log a₁ / x) := by
  have ha₁0 : 0 < a₁ := zero_lt_one.trans ha₁
  have hla₁ : 0 < Real.log a₁ := Real.log_pos ha₁
  have hla₂ : 0 < Real.log a₂ := Real.log_pos ha₂
  let c₁ : ℝ := a₁ * Real.log a₂
  let c₂ : ℝ := a₂ * Real.log a₁
  have hc₁ : 0 < c₁ := mul_pos ha₁0 hla₂
  have hc₂ : 0 < c₂ := mul_pos (zero_lt_one.trans ha₂) hla₁
  let f : ℝ → ℝ := fun t ↦ Real.log (a₁ * t * Real.log a₂) - t * Real.log (a₂ * Real.log a₁ / t)
  let g : ℝ → ℝ := fun t ↦ t⁻¹ + Real.log t - (Real.log c₂ - 1)
  have hderiv : ∀ t ∈ Set.Icc l u, HasDerivAt f (g t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hl0 ht.1
    have ht_ne : t ≠ 0 := ht0.ne'
    have hlog1 : HasDerivAt (fun s ↦ Real.log (a₁ * s * Real.log a₂)) t⁻¹ t := by
      have hlin : HasDerivAt (fun s ↦ a₁ * s * Real.log a₂) c₁ t := by
        simpa [c₁, mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_id t).const_mul a₁).mul_const (Real.log a₂)
      have hlog := hlin.log (by positivity : a₁ * t * Real.log a₂ ≠ 0)
      have hc_eq : c₁ / (a₁ * t * Real.log a₂) = t⁻¹ := by
        dsimp [c₁]; field_simp [ha₁0.ne', hla₂.ne', ht_ne]
      exact hc_eq ▸ hlog
    have hlog2 : HasDerivAt (fun s ↦ Real.log (a₂ * Real.log a₁ / s)) (-t⁻¹) t := by
      have hinv : HasDerivAt (fun s ↦ a₂ * Real.log a₁ / s) (-c₂ / t ^ 2) t := by
        simpa [c₂, div_eq_mul_inv, neg_div] using (hasDerivAt_inv ht_ne).const_mul c₂
      have hlog := hinv.log (by positivity : a₂ * Real.log a₁ / t ≠ 0)
      have hc_eq : -c₂ / t ^ 2 / (a₂ * Real.log a₁ / t) = -t⁻¹ := by
        dsimp [c₂]; field_simp [ht_ne, hc₂.ne']
      exact hc_eq ▸ hlog
    have hmul : HasDerivAt (fun s ↦ s * Real.log (a₂ * Real.log a₁ / s))
        (1 * Real.log (a₂ * Real.log a₁ / t) + t * (-t⁻¹)) t :=
      (hasDerivAt_id t).mul hlog2
    have hval : t⁻¹ - (1 * Real.log (a₂ * Real.log a₁ / t) + t * (-t⁻¹)) = g t := by
      dsimp [g, c₂]
      rw [one_mul, mul_neg, mul_inv_cancel₀ ht_ne, Real.log_div hc₂.ne' ht_ne]
      ring
    exact hval ▸ hlog1.sub hmul
  have hg_ant : AntitoneOn g (Set.Ioc 0 1) := by
    intro a ha b hb hab
    have hsub := deriv_log_antitoneOn ha hb hab
    dsimp [g]; linarith
  rcases le_total 0 (g x) with hgx | hgx
  · have hmono : MonotoneOn f (Set.Icc l x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc l x)
        (fun t ht ↦ (hderiv t ⟨ht.1, ht.2.trans hxu⟩).continuousAt.continuousWithinAt)
        (fun t ht ↦ ?_) fun t ht ↦ ?_
      · rw [interior_Icc] at ht
        exact (hderiv t ⟨ht.1.le, ht.2.le.trans hxu⟩).hasDerivWithinAt
      · rw [interior_Icc] at ht
        have ht_ioc : t ∈ Set.Ioc 0 1 := ⟨hl0.trans ht.1, ht.2.le.trans (hxu.trans hu1)⟩
        have hx_ioc : x ∈ Set.Ioc 0 1 := ⟨hl0.trans_le hlx, hxu.trans hu1⟩
        exact hgx.trans (hg_ant ht_ioc hx_ioc ht.2.le)
    exact hfl.trans (hmono ⟨le_rfl, hlx⟩ ⟨hlx, le_rfl⟩ hlx)
  · have hant : AntitoneOn f (Set.Icc x u) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc x u)
        (fun t ht ↦ (hderiv t ⟨hlx.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
        (fun t ht ↦ ?_) fun t ht ↦ ?_
      · rw [interior_Icc] at ht
        exact (hderiv t ⟨hlx.trans ht.1.le, ht.2.le⟩).hasDerivWithinAt
      · rw [interior_Icc] at ht
        have ht_ioc : t ∈ Set.Ioc 0 1 := ⟨hl0.trans (hlx.trans_lt ht.1), ht.2.le.trans hu1⟩
        have hx_ioc : x ∈ Set.Ioc 0 1 := ⟨hl0.trans_le hlx, hxu.trans hu1⟩
        exact (hg_ant hx_ioc ht_ioc ht.1.le).trans hgx
    exact hfu.trans (hant ⟨le_rfl, hxu⟩ ⟨hxu, le_rfl⟩ hxu)

end LogHelpers


/-! ### Dense-Regime Rate Simplification and Tail MGF Bound (`lem_simplify_dense_allrates`) -/
section DenseSimplification

private lemma dense_subcase_small_d2_ratio {s₁ s₂ d₁ d₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hs₂d : s₂ ≤ d₂) (hd₂s₂ : (2 : ℝ) ≤ (d₂ : ℝ) / s₂)
    (hsmall : (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) ≤ 1) :
    phi s₁ s₂ d₁ d₂ ≤ 2 / Real.log 2 * psi s₂ s₁ d₂ d₁ := by
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hlog_d₂_nn : 0 ≤ Real.log ((d₂ : ℝ) / s₂) :=
    Real.log_nonneg ((one_le_div hs₂p).mpr (Nat.cast_le.mpr hs₂d))
  have hprod_nn : 0 ≤ (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) := by positivity
  have hconc := mul_log_one_add_le_log_one_add_mul (x := (1 : ℝ)) zero_le_one hprod_nn hsmall
  have hconc' : (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) * Real.log 2 ≤
      Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)) := by
    simpa [show (1 + 1 : ℝ) = 2 by norm_num, mul_one] using hconc
  have hpsi_lb : Real.log 2 * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)) ≤
      psi s₂ s₁ d₂ d₁ := by
    have h1 := mul_le_mul_of_nonneg_left hconc' (inv_nonneg.mpr hs₂p.le)
    have h2 : (s₂ : ℝ)⁻¹ * ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) *
        Real.log 2) =
        Real.log 2 * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)) := by
      field_simp [hs₂p.ne', hs₁p.ne']
    exact (h2 ▸ h1).trans (psiAsymp_def s₂ s₁ d₂ d₁ ▸ psiAsymp_le_psi hs₂ hs₂d)
  have hsq_le : 1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 ≤ ((d₂ : ℝ) / s₂) ^ 2 := by
    have hs₂1 : (1 : ℝ) ≤ s₂ := by exact_mod_cast hs₂
    have hdiv_le : (d₂ : ℝ) / (s₂ : ℝ) ^ 2 ≤ (d₂ : ℝ) / s₂ := by
      rw [sq, div_mul_eq_div_div]; exact div_le_self (by positivity) hs₂1
    nlinarith
  have hlog_phi : Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) ≤ 2 * Real.log ((d₂ : ℝ) / s₂) := by
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hsq_le
  have hphi_le : phi s₁ s₂ d₁ d₂ ≤ 2 * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)) := by
    rw [phi_def]
    calc (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2)
        ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * (2 * Real.log ((d₂ : ℝ) / s₂)) := by gcongr
      _ = 2 * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)) := by ring
  calc phi s₁ s₂ d₁ d₂
      ≤ 2 * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)) := hphi_le
    _ = (2 / Real.log 2) *
          (Real.log 2 * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂))) := by
        field_simp [hlog2.ne']
    _ ≤ 2 / Real.log 2 * psi s₂ s₁ d₂ d₁ := by gcongr

private lemma dense_subcase_s1_le_d1_div_log {s₁ s₂ d₁ d₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hs₂d : s₂ ≤ d₂) (hd₁_big : (10 ^ 11 : ℝ) ≤ d₁)
    (hd2_gt : 1 < (d₂ : ℝ) / (s₂ : ℝ) ^ 2)
    (hbig : 1 < (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂))
    (he12 : Real.exp 1 * Real.log ((d₂ : ℝ) / s₂) ≤ (d₁ : ℝ) / s₁) :
    (s₁ : ℝ) ≤ (d₁ : ℝ) / Real.log d₁ := by
  by_contra hlt
  push Not at hlt
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₁p : (0 : ℝ) < d₁ := lt_of_lt_of_le (by norm_num) hd₁_big
  have hd₂p : (0 : ℝ) < d₂ := Nat.cast_pos.mpr (hs₂.trans hs₂d)
  have hlogd₁_gt : 1 < Real.log d₁ := by
    have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    simpa using Real.log_lt_log (Real.exp_pos 1) (by linarith)
  have hs₂_lt_sqrt : (s₂ : ℝ) < √(d₂ : ℝ) := by
    have hs2_lt_d2 : (s₂ : ℝ) ^ 2 < d₂ := (one_lt_div (sq_pos_of_pos hs₂p)).mp hd2_gt
    exact (Real.lt_sqrt hs₂p.le).mpr hs2_lt_d2
  have hd₂s₂_gt_sqrt : √(d₂ : ℝ) < (d₂ : ℝ) / s₂ := by
    rw [lt_div_iff₀ hs₂p]
    calc √(d₂ : ℝ) * s₂ < √(d₂ : ℝ) * √(d₂ : ℝ) := by gcongr
      _ = d₂ := Real.mul_self_sqrt hd₂p.le
  have hlog_d₂_lt : Real.exp 1 * (Real.log d₂ / 2) < Real.log d₁ := by
    have hlog_sqrt : Real.log d₂ / 2 < Real.log ((d₂ : ℝ) / s₂) := by
      have := Real.log_lt_log (Real.sqrt_pos.mpr hd₂p) hd₂s₂_gt_sqrt
      rwa [Real.log_sqrt hd₂p.le] at this
    have h1 : Real.log ((d₁ : ℝ) / s₁) ≤ Real.log d₁ :=
      Real.log_le_log (by positivity) (div_le_self hd₁p.le (by exact_mod_cast hs₁))
    have h2 : Real.exp 1 * (Real.log d₂ / 2) < Real.exp 1 * Real.log ((d₂ : ℝ) / s₂) := by gcongr
    have h3 : (d₁ : ℝ) / s₁ ≤ Real.log d₁ := by
      rw [div_le_iff₀ hs₁p]
      calc (d₁ : ℝ) = ((d₁ : ℝ) / Real.log d₁) * Real.log d₁ :=
            (div_mul_cancel₀ _ (zero_lt_one.trans hlogd₁_gt).ne').symm
        _ ≤ s₁ * Real.log d₁ := by gcongr
        _ = Real.log d₁ * s₁ := mul_comm _ _
    linarith
  have hlogd₂_lt_rpow : Real.log d₂ < 2 / Real.exp 1 * Real.log d₁ := by
    have he0 := Real.exp_pos 1
    calc Real.log d₂ = (Real.exp 1 * (Real.log d₂ / 2)) * (2 / Real.exp 1) := by
          field_simp [he0.ne']
      _ < Real.log d₁ * (2 / Real.exp 1) := by gcongr
      _ = 2 / Real.exp 1 * Real.log d₁ := by ring
  have hd₂_rpow : (d₂ : ℝ) < (d₁ : ℝ) ^ (2 / Real.exp 1) := by
    have hmul : Real.log d₂ < Real.log ((d₁ : ℝ) ^ (2 / Real.exp 1)) := by
      rwa [Real.log_rpow hd₁p]
    exact (Real.log_lt_log_iff hd₂p (Real.rpow_pos_of_pos hd₁p _)).mp hmul
  have hs₂_rpow : (s₂ : ℝ) < (d₁ : ℝ) ^ (1 / Real.exp 1) := by
    have hrpow_sqrt : √((d₁ : ℝ) ^ (2 / Real.exp 1)) = (d₁ : ℝ) ^ (1 / Real.exp 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd₁p.le]; congr 1; ring
    exact hs₂_lt_sqrt.trans ((Real.sqrt_lt_sqrt hd₂p.le hd₂_rpow).trans_eq hrpow_sqrt)
  have hs₁_gt_div : (d₁ : ℝ) ^ 2 / Real.log d₁ ^ 2 < (s₁ : ℝ) ^ 2 := by
    simpa [div_pow] using sq_lt_sq' (by linarith [div_pos hd₁p (zero_lt_one.trans hlogd₁_gt)]) hlt
  have hlog_d₂s₂_lt : Real.log ((d₂ : ℝ) / s₂) < (2 / Real.exp 1) * Real.log d₁ := by
    have h1 : Real.log ((d₂ : ℝ) / s₂) ≤ Real.log d₂ :=
      Real.log_le_log (by positivity) (div_le_self hd₂p.le (by exact_mod_cast hs₂))
    exact h1.trans_lt hlogd₂_lt_rpow
  have hprod_lt : (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) <
      (2 / Real.exp 1) * (d₁ : ℝ) ^ (1 / Real.exp 1 - 1) * Real.log d₁ ^ 3 := by
    have hnum : (d₁ : ℝ) * s₂ < d₁ * (d₁ : ℝ) ^ (1 / Real.exp 1) := by gcongr
    have hfrac : (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 <
        (d₁ * (d₁ : ℝ) ^ (1 / Real.exp 1)) / ((d₁ : ℝ) ^ 2 / Real.log d₁ ^ 2) :=
      calc (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2
          < (d₁ * (d₁ : ℝ) ^ (1 / Real.exp 1)) / (s₁ : ℝ) ^ 2 := by gcongr
        _ < (d₁ * (d₁ : ℝ) ^ (1 / Real.exp 1)) / ((d₁ : ℝ) ^ 2 / Real.log d₁ ^ 2) :=
            div_lt_div_of_pos_left (by positivity) (by positivity) hs₁_gt_div
    have hfrac_eq : (d₁ * (d₁ : ℝ) ^ (1 / Real.exp 1)) / ((d₁ : ℝ) ^ 2 / Real.log d₁ ^ 2) =
        (d₁ : ℝ) ^ (1 / Real.exp 1 - 1) * Real.log d₁ ^ 2 := by
      rw [div_div_eq_mul_div, sub_eq_add_neg, Real.rpow_add hd₁p, Real.rpow_neg hd₁p.le,
        Real.rpow_one]
      field_simp [hd₁p.ne']
    have hlog_nn : 0 ≤ Real.log ((d₂ : ℝ) / s₂) :=
      Real.log_nonneg ((one_le_div hs₂p).mpr (Nat.cast_le.mpr hs₂d))
    calc (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)
        < ((d₁ : ℝ) ^ (1 / Real.exp 1 - 1) * Real.log d₁ ^ 2) *
            ((2 / Real.exp 1) * Real.log d₁) :=
          mul_lt_mul' (hfrac.trans_eq hfrac_eq).le hlog_d₂s₂_lt hlog_nn (by positivity)
      _ = (2 / Real.exp 1) * (d₁ : ℝ) ^ (1 / Real.exp 1 - 1) * Real.log d₁ ^ 3 := by ring
  have hlog3 : Real.log d₁ ^ 3 ≤ 1000 * (d₁ : ℝ) ^ (3 / 10 : ℝ) := by
    have h1 := log_rpow_le_div hd₁p (by norm_num : (0 : ℝ) < 1 / 10)
    have h2 : Real.log d₁ ≤ 10 * (d₁ : ℝ) ^ (1 / 10 : ℝ) := by linarith
    calc Real.log d₁ ^ 3 ≤ (10 * (d₁ : ℝ) ^ (1 / 10 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (zero_lt_one.trans hlogd₁_gt).le h2 3
      _ = 1000 * ((d₁ : ℝ) ^ (1 / 10 : ℝ)) ^ 3 := by ring
      _ = 1000 * (d₁ : ℝ) ^ (3 / 10 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd₁p.le]; norm_num
  have hexp_gt : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hcomb : (2 / Real.exp 1) * (d₁ : ℝ) ^ (1 / Real.exp 1 - 1) * Real.log d₁ ^ 3 ≤
      1000 * (d₁ : ℝ) ^ (-3 / 10 : ℝ) := by
    have hrpow_le : (d₁ : ℝ) ^ (1 / Real.exp 1 - 1) * (d₁ : ℝ) ^ (3 / 10 : ℝ) ≤
        (d₁ : ℝ) ^ (-3 / 10 : ℝ) := by
      rw [← Real.rpow_add hd₁p]
      refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
      have : 1 / Real.exp 1 < 2 / 5 := by
        rw [div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)]; linarith
      linarith
    have h2e_le : 2 / Real.exp 1 ≤ 1 := (div_le_one (Real.exp_pos 1)).mpr (by linarith)
    calc (2 / Real.exp 1) * (d₁ : ℝ) ^ (1 / Real.exp 1 - 1) * Real.log d₁ ^ 3
        ≤ 1 * (d₁ : ℝ) ^ (1 / Real.exp 1 - 1) * (1000 * (d₁ : ℝ) ^ (3 / 10 : ℝ)) := by gcongr
      _ = 1000 * ((d₁ : ℝ) ^ (1 / Real.exp 1 - 1) * (d₁ : ℝ) ^ (3 / 10 : ℝ)) := by ring
      _ ≤ 1000 * (d₁ : ℝ) ^ (-3 / 10 : ℝ) := by gcongr
  have h1000 : (1000 : ℝ) * (d₁ : ℝ) ^ (-3 / 10 : ℝ) ≤ 1 := by
    have hd1_rpow : (1000 : ℝ) ≤ (d₁ : ℝ) ^ (3 / 10 : ℝ) := by
      have h1000_eq : (1000 : ℝ) = (10 ^ 10 : ℝ) ^ (3 / 10 : ℝ) := by
        rw [show (10 ^ 10 : ℝ) = (10 : ℝ) ^ (10 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h1000_eq]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    rw [show (-3 / 10 : ℝ) = -(3 / 10) by norm_num, Real.rpow_neg hd₁p.le, ← div_eq_mul_inv,
      div_le_one (Real.rpow_pos_of_pos hd₁p _)]
    exact hd1_rpow
  linarith

private lemma inv_s1_le_dense {bar_c : ℝ} {s₁ s₂ d₁ : ℕ} (hbar : 0 < bar_c) (hs₁ : 1 ≤ s₁)
    (hs₂ : 1 ≤ s₂) (hd₁ : 1 ≤ d₁) (hdense : bar_c * d₁ * s₂ ≤ (s₁ : ℝ) ^ 2) :
    (s₁ : ℝ)⁻¹ ≤ (bar_c * s₂)⁻¹ * ((s₁ : ℝ) / d₁) := by
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₁p : (0 : ℝ) < d₁ := Nat.cast_pos.mpr hd₁
  rw [inv_le_iff_one_le_mul₀ hs₁p]
  have h1 : (1 : ℝ) ≤ (s₁ : ℝ) ^ 2 / (bar_c * d₁ * s₂) := (one_le_div (by positivity)).mpr hdense
  refine h1.trans_eq ?_
  field_simp [hbar.ne', hs₂p.ne', hd₁p.ne']

/-- Rate simplification in the dense regime $s_1^2 \ge \bar{c} d_1 s_2$
(`lem_simplify_dense_allrates` Part 1). -/
theorem lem_simplify_dense_allrates_rates {bar_c : ℝ} (hbar : 0 < bar_c) :
    ∃ C_rate ≥ (1 : ℝ), ∃ c' > (0 : ℝ), c' ≤ 1 / 2 ∧
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → 1 ≤ s₂ →
        (s₁ : ℝ) ≤ c' * d₁ → (s₂ : ℝ) ≤ c' * d₂ →
        bar_c * d₁ * s₂ ≤ (s₁ : ℝ) ^ 2 →
        Real.exp 1 * Real.log ((d₂ : ℝ) / s₂) ≤ (d₁ : ℝ) / s₁ →
        min (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) ≤
          C_rate * min (psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) ∧
        min (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂) (phi s₁ s₂ d₁ d₂) ≤
          C_rate * min (psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C₀ : ℝ := max (2 / Real.log 2) (3 * (bar_c⁻¹ * (2 + 1 / Real.exp 1) / Real.log 2))
  let C_rate : ℝ := 1 + C₀
  refine ⟨C_rate, by linarith [show 0 ≤ C₀ by positivity], 10 ^ (-11 : ℤ), by norm_num,
    by norm_num, fun {s₁ s₂ d₁ d₂} hs₁ hs₂ hs₁c hs₂c hdense he12 ↦ ?_⟩
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₁_big : (10 ^ 11 : ℝ) ≤ d₁ := by
    have hs₁1 : (1 : ℝ) ≤ s₁ := by exact_mod_cast hs₁
    have hmul := mul_le_mul_of_nonneg_left hs₁c (by norm_num : (0 : ℝ) ≤ 10 ^ 11)
    rw [← mul_assoc, show (10 ^ 11 : ℝ) * 10 ^ (-11 : ℤ) = 1 by norm_num, one_mul] at hmul
    linarith
  have hd₂_big : (10 ^ 11 : ℝ) ≤ d₂ := by
    have hs₂1 : (1 : ℝ) ≤ s₂ := by exact_mod_cast hs₂
    have hmul := mul_le_mul_of_nonneg_left hs₂c (by norm_num : (0 : ℝ) ≤ 10 ^ 11)
    rw [← mul_assoc, show (10 ^ 11 : ℝ) * 10 ^ (-11 : ℤ) = 1 by norm_num, one_mul] at hmul
    linarith
  have hs₁d : s₁ ≤ d₁ := by
    exact_mod_cast (by
      have hmul := mul_le_mul_of_nonneg_left hs₁c (by norm_num : (0 : ℝ) ≤ 10 ^ 11)
      rw [← mul_assoc, show (10 ^ 11 : ℝ) * 10 ^ (-11 : ℤ) = 1 by norm_num, one_mul] at hmul
      linarith : (s₁ : ℝ) ≤ d₁)
  have hs₂d : s₂ ≤ d₂ := by
    exact_mod_cast (by
      have hmul := mul_le_mul_of_nonneg_left hs₂c (by norm_num : (0 : ℝ) ≤ 10 ^ 11)
      rw [← mul_assoc, show (10 ^ 11 : ℝ) * 10 ^ (-11 : ℤ) = 1 by norm_num, one_mul] at hmul
      linarith : (s₂ : ℝ) ≤ d₂)
  have hd₁s₁ : Real.exp 1 * s₁ ≤ d₁ := by
    have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    have hmul := mul_le_mul_of_nonneg_left hs₁c (by norm_num : (0 : ℝ) ≤ 10 ^ 11)
    rw [← mul_assoc, show (10 ^ 11 : ℝ) * 10 ^ (-11 : ℤ) = 1 by norm_num, one_mul] at hmul
    nlinarith
  have hd₂s₂ : (2 : ℝ) ≤ (d₂ : ℝ) / s₂ := by
    rw [le_div_iff₀ hs₂p]
    have hmul := mul_le_mul_of_nonneg_left hs₂c (by norm_num : (0 : ℝ) ≤ 10 ^ 11)
    rw [← mul_assoc, show (10 ^ 11 : ℝ) * 10 ^ (-11 : ℤ) = 1 by norm_num, one_mul] at hmul
    nlinarith
  have hd₁ : 1 ≤ d₁ := hs₁.trans hs₁d
  have of_phi_le : phi s₁ s₂ d₁ d₂ ≤ C_rate * psi s₂ s₁ d₂ d₁ →
      min (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) ≤
        C_rate * min (psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) ∧
      min (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂) (phi s₁ s₂ d₁ d₂) ≤
        C_rate * min (psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) := by
    intro hphi
    have hphi_min : phi s₁ s₂ d₁ d₂ ≤ C_rate * min (psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) := by
      rcases min_cases (psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rwa [hm]
      · rw [hm]
        exact le_mul_of_one_le_left (phi_nonneg _ _ _ _) (by linarith [show 0 ≤ C₀ by positivity])
    exact ⟨(min_le_right _ _).trans hphi_min, (min_le_right _ _).trans hphi_min⟩
  have of_psi_beta_le : psi s₁ s₂ d₁ d₂ ≤ C₀ * psi s₂ s₁ d₂ d₁ →
      beta s₁ s₂ d₁ d₂ ≤ C₀ * psi s₂ s₁ d₂ d₁ →
      min (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) ≤
        C_rate * min (psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) ∧
      min (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂) (phi s₁ s₂ d₁ d₂) ≤
        C_rate * min (psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) := by
    intro hpsi hbeta
    have hC1 : (1 : ℝ) ≤ C_rate := by linarith [show 0 ≤ C₀ by positivity]
    have hleft1 : min (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) ≤
        C_rate * min (psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) := by
      rcases min_cases (psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; exact (min_le_left _ _).trans (by dsimp [C_rate]; linarith)
      · rw [hm]; exact (min_le_right _ _).trans (le_mul_of_one_le_left (phi_nonneg _ _ _ _) hC1)
    have hleft2 : min (psi s₂ s₁ d₂ d₁ + beta s₁ s₂ d₁ d₂) (phi s₁ s₂ d₁ d₂) ≤
        C_rate * min (psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) := by
      rcases min_cases (psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; exact (min_le_left _ _).trans (by dsimp [C_rate]; linarith)
      · rw [hm]; exact (min_le_right _ _).trans (le_mul_of_one_le_left (phi_nonneg _ _ _ _) hC1)
    exact ⟨hleft1, hleft2⟩
  by_cases hsmall : (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) ≤ 1
  · refine of_phi_le ((dense_subcase_small_d2_ratio hs₁ hs₂ hs₂d hd₂s₂ hsmall).trans ?_)
    have hle : 2 / Real.log 2 ≤ C_rate := by
      have : 2 / Real.log 2 ≤ C₀ := le_max_left _ _
      linarith
    exact mul_le_mul_of_nonneg_right hle (psi_nonneg _ _ _ _)
  · push Not at hsmall
    have hpsi21_lb : Real.log 2 / s₂ ≤ psi s₂ s₁ d₂ d₁ := by
      have h1 : Real.log 2 ≤ Real.log (1 + ((d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2) *
          Real.log ((d₂ : ℝ) / s₂)) := Real.log_le_log zero_lt_two (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hs₂p.le)
      calc Real.log 2 / s₂ = (s₂ : ℝ)⁻¹ * Real.log 2 := by ring
        _ ≤ psiAsymp s₂ s₁ d₂ d₁ := by rwa [psiAsymp_def]
        _ ≤ psi s₂ s₁ d₂ d₁ := psiAsymp_le_psi hs₂ hs₂d
    by_cases hd2_le : (d₂ : ℝ) / (s₂ : ℝ) ^ 2 ≤ 1
    · refine of_phi_le ?_
      have hlog_le : Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) ≤ 1 :=
        (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have hinv_s1 : (d₁ : ℝ) / (s₁ : ℝ) ^ 2 ≤ (bar_c * s₂)⁻¹ := by
        rw [div_le_iff₀ (sq_pos_of_pos hs₁p)]
        have h1 := mul_le_mul_of_nonneg_left hdense (inv_nonneg.mpr (mul_pos hbar hs₂p).le)
        calc (d₁ : ℝ) = (bar_c * s₂)⁻¹ * (bar_c * d₁ * s₂) := by field_simp [hbar.ne', hs₂p.ne']
          _ ≤ (bar_c * s₂)⁻¹ * (s₁ : ℝ) ^ 2 := h1
      have hphi_le : phi s₁ s₂ d₁ d₂ ≤ bar_c⁻¹ * (Real.log 2)⁻¹ * (Real.log 2 / s₂) := by
        rw [phi_def]
        calc (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2)
            ≤ (d₁ : ℝ) / (s₁ : ℝ) ^ 2 * 1 := by gcongr
          _ ≤ (bar_c * s₂)⁻¹ := by linarith
          _ = bar_c⁻¹ * (Real.log 2)⁻¹ * (Real.log 2 / s₂) := by
              rw [mul_inv]; field_simp [hbar.ne', hlog2.ne', hs₂p.ne']
      have hC_ge : bar_c⁻¹ * (Real.log 2)⁻¹ ≤ C_rate := by
        have hnum : bar_c⁻¹ ≤ 3 * (bar_c⁻¹ * (2 + 1 / Real.exp 1)) := by
          have : 0 < 1 / Real.exp 1 := by positivity
          nlinarith [show 0 ≤ bar_c⁻¹ by positivity]
        have h1 : bar_c⁻¹ * (Real.log 2)⁻¹ ≤
            3 * (bar_c⁻¹ * (2 + 1 / Real.exp 1) / Real.log 2) :=
          calc bar_c⁻¹ * (Real.log 2)⁻¹ = bar_c⁻¹ / Real.log 2 := by ring
            _ ≤ (3 * (bar_c⁻¹ * (2 + 1 / Real.exp 1))) / Real.log 2 := by gcongr
            _ = 3 * (bar_c⁻¹ * (2 + 1 / Real.exp 1) / Real.log 2) := by ring
        have h2 : 3 * (bar_c⁻¹ * (2 + 1 / Real.exp 1) / Real.log 2) ≤ C₀ := le_max_right _ _
        linarith
      exact hphi_le.trans (mul_le_mul hC_ge hpsi21_lb (by positivity) (by positivity))
    · push Not at hd2_le
      have hs1_le := dense_subcase_s1_le_d1_div_log hs₁ hs₂ hs₂d hd₁_big hd2_le hsmall he12
      have hpsi12_le : psi s₁ s₂ d₁ d₂ ≤ C₀ * psi s₂ s₁ d₂ d₁ := by
        have hpsi_3 := psi_le_three_mul_psiAsymp (s₂ := s₂) (d₂ := d₂) hs₁ hd₁s₁
        have hlogd₁_pos : 0 < Real.log d₁ := Real.log_pos (by linarith)
        have hlogd₁_ge1 : 1 ≤ Real.log ((d₁ : ℝ) / s₁) := by
          simpa using Real.log_le_log (Real.exp_pos 1) ((le_div_iff₀ hs₁p).mpr hd₁s₁)
        have hinner_gt1 : 1 < (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) := by
          have hs₁_ge1 : (1 : ℝ) ≤ s₁ := by exact_mod_cast hs₁
          calc (1 : ℝ) < (d₂ : ℝ) / (s₂ : ℝ) ^ 2 := hd2_le
            _ = (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * 1 * 1 := by ring
            _ ≤ (d₂ : ℝ) / (s₂ : ℝ) ^ 2 * s₁ * Real.log ((d₁ : ℝ) / s₁) := by gcongr
            _ = (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) := by ring
        have harg_le : 1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) ≤
            (d₂ : ℝ) / s₂ * (d₁ : ℝ) ^ 2 := by
          have hs₂_ge1 : (1 : ℝ) ≤ s₂ := by exact_mod_cast hs₂
          have hlog_d1s1 : Real.log ((d₁ : ℝ) / s₁) ≤ Real.log d₁ :=
            Real.log_le_log (by positivity) (div_le_self (by positivity) (by exact_mod_cast hs₁))
          have hs1_log : (s₁ : ℝ) * Real.log ((d₁ : ℝ) / s₁) ≤ d₁ := by
            have := mul_le_mul_of_nonneg_left hlog_d1s1 hs₁p.le
            calc (s₁ : ℝ) * Real.log ((d₁ : ℝ) / s₁) ≤ s₁ * Real.log d₁ := this
              _ ≤ ((d₁ : ℝ) / Real.log d₁) * Real.log d₁ := by gcongr
              _ = d₁ := div_mul_cancel₀ _ hlogd₁_pos.ne'
          have hd₂s₂_inv : (d₂ : ℝ) / (s₂ : ℝ) ^ 2 ≤ (d₂ : ℝ) / s₂ := by
            rw [sq, div_mul_eq_div_div]; exact div_le_self (by positivity) hs₂_ge1
          have hterm1 : (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁) ≤
              (d₂ : ℝ) / s₂ * d₁ := by
            calc (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁)
                = ((d₂ : ℝ) / (s₂ : ℝ) ^ 2) * (s₁ * Real.log ((d₁ : ℝ) / s₁)) := by ring
              _ ≤ ((d₂ : ℝ) / s₂) * d₁ :=
                  mul_le_mul hd₂s₂_inv hs1_log (by positivity) (by positivity)
          have hd₁_ge2 : (2 : ℝ) ≤ d₁ := by linarith
          nlinarith [show (1 : ℝ) ≤ (d₂ : ℝ) / s₂ * d₁ by nlinarith]
        have hlog_psi12 : Real.log (1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁)) ≤
            Real.log ((d₂ : ℝ) / s₂) + 2 * Real.log d₁ := by
          have h := Real.log_le_log (by positivity) harg_le
          rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at h
        have hs1_div_d1_log : (s₁ : ℝ) / d₁ * Real.log d₁ ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_one (by positivity)]
          exact (le_div_iff₀ hlogd₁_pos).mp hs1_le
        have hs1_div_d1_d2 : (s₁ : ℝ) / d₁ * Real.log ((d₂ : ℝ) / s₂) ≤ 1 / Real.exp 1 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (Real.exp_pos 1)]
          have hmul := mul_le_mul_of_nonneg_left he12 hs₁p.le
          rw [mul_div_cancel₀ _ hs₁p.ne'] at hmul; linarith
        have hs1_inv := inv_s1_le_dense hbar hs₁ hs₂ hd₁ hdense
        have hstep : psiAsymp s₁ s₂ d₁ d₂ ≤ (bar_c * s₂)⁻¹ * (2 + 1 / Real.exp 1) := by
          rw [psiAsymp_def]
          calc (s₁ : ℝ)⁻¹ * Real.log (1 + (d₂ : ℝ) * s₁ / (s₂ : ℝ) ^ 2 * Real.log ((d₁ : ℝ) / s₁))
              ≤ ((bar_c * s₂)⁻¹ * ((s₁ : ℝ) / d₁)) *
                  (Real.log ((d₂ : ℝ) / s₂) + 2 * Real.log d₁) :=
                mul_le_mul hs1_inv hlog_psi12 (Real.log_nonneg (by linarith)) (by positivity)
            _ = (bar_c * s₂)⁻¹ * (((s₁ : ℝ) / d₁) * Real.log ((d₂ : ℝ) / s₂) +
                  2 * (((s₁ : ℝ) / d₁) * Real.log d₁)) := by ring
            _ ≤ (bar_c * s₂)⁻¹ * (1 / Real.exp 1 + 2 * 1) := by gcongr
            _ = (bar_c * s₂)⁻¹ * (2 + 1 / Real.exp 1) := by ring
        have hstep3 : psi s₁ s₂ d₁ d₂ ≤
            (3 * (bar_c⁻¹ * (2 + 1 / Real.exp 1) / Real.log 2)) * (Real.log 2 / s₂) := by
          calc psi s₁ s₂ d₁ d₂ ≤ 3 * psiAsymp s₁ s₂ d₁ d₂ := hpsi_3
            _ ≤ 3 * ((bar_c * s₂)⁻¹ * (2 + 1 / Real.exp 1)) := by gcongr
            _ = (3 * (bar_c⁻¹ * (2 + 1 / Real.exp 1) / Real.log 2)) * (Real.log 2 / s₂) := by
                rw [mul_inv]; field_simp [hbar.ne', hs₂p.ne', hlog2.ne']
        exact hstep3.trans (mul_le_mul (le_max_right _ _) hpsi21_lb (by positivity) (by positivity))
      have hbeta12_le : beta s₁ s₂ d₁ d₂ ≤ C₀ * psi s₂ s₁ d₂ d₁ := by
        have hd₂s₂_exp : Real.exp 1 * s₂ ≤ d₂ := by
          have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
          have hmul := mul_le_mul_of_nonneg_left hs₂c (by norm_num : (0 : ℝ) ≤ 10 ^ 11)
          rw [← mul_assoc, show (10 ^ 11 : ℝ) * 10 ^ (-11 : ℤ) = 1 by norm_num, one_mul] at hmul
          nlinarith
        have hb := beta_le_two_mul_inv_log (s₁ := s₁) (d₁ := d₁) hs₂ hd₂s₂_exp
        have hs1_inv := inv_s1_le_dense hbar hs₁ hs₂ hd₁ hdense
        have hstep : 2 * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂)) ≤
            (2 / (bar_c * Real.exp 1 * Real.log 2)) * (Real.log 2 / s₂) := by
          have hs1_d1 : (s₁ : ℝ) / d₁ * Real.log ((d₂ : ℝ) / s₂) ≤ 1 / Real.exp 1 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (Real.exp_pos 1)]
            have hmul := mul_le_mul_of_nonneg_left he12 hs₁p.le
            rw [mul_div_cancel₀ _ hs₁p.ne'] at hmul; linarith
          calc 2 * ((s₁ : ℝ)⁻¹ * Real.log ((d₂ : ℝ) / s₂))
              ≤ 2 * ((bar_c * s₂)⁻¹ * ((s₁ : ℝ) / d₁) * Real.log ((d₂ : ℝ) / s₂)) := by
                gcongr; exact Real.log_nonneg ((one_le_div hs₂p).mpr (Nat.cast_le.mpr hs₂d))
            _ = 2 * (bar_c * s₂)⁻¹ * ((s₁ : ℝ) / d₁ * Real.log ((d₂ : ℝ) / s₂)) := by ring
            _ ≤ 2 * (bar_c * s₂)⁻¹ * (1 / Real.exp 1) := by gcongr
            _ = (2 / (bar_c * Real.exp 1 * Real.log 2)) * (Real.log 2 / s₂) := by
                rw [mul_inv]; field_simp [hbar.ne', (Real.exp_pos 1).ne', hlog2.ne', hs₂p.ne']
        have hC_ge : 2 / (bar_c * Real.exp 1 * Real.log 2) ≤ C₀ := by
          refine le_trans ?_ (le_max_right _ _)
          have h1 : 2 / (bar_c * Real.exp 1 * Real.log 2) ≤ 2 * 3 * (bar_c⁻¹ / Real.log 2) := by
            have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
            calc 2 / (bar_c * Real.exp 1 * Real.log 2)
                = 2 * (bar_c⁻¹ / Real.log 2) * (Real.exp 1)⁻¹ := by
                  field_simp [hbar.ne', (Real.exp_pos 1).ne', hlog2.ne']
              _ ≤ 2 * (bar_c⁻¹ / Real.log 2) * 1 := by
                  gcongr; exact inv_le_one_of_one_le₀ he1
              _ ≤ 2 * 3 * (bar_c⁻¹ / Real.log 2) := by
                  nlinarith [show 0 ≤ bar_c⁻¹ / Real.log 2 by positivity]
          have he_pos : (0 : ℝ) < 1 / Real.exp 1 := by positivity
          calc 2 / (bar_c * Real.exp 1 * Real.log 2) ≤ 2 * 3 * (bar_c⁻¹ / Real.log 2) := h1
            _ = 3 * (bar_c⁻¹ * 2 / Real.log 2) := by ring
            _ ≤ 3 * (bar_c⁻¹ * (2 + 1 / Real.exp 1) / Real.log 2) := by gcongr; linarith
        exact hb.trans (hstep.trans (mul_le_mul hC_ge hpsi21_lb (by positivity) (by positivity)))
      exact of_psi_beta_le hpsi12_le hbeta12_le

/-- Parameterized dense-regime tail MGF lower bound in terms of `mainRate`
(`lem_simplify_dense_allrates` Part 2, holding for every $C_* \ge C_0$). -/
theorem lem_simplify_dense_allrates_of_ge {α : ℝ} (hα : 0 < α) :
    ∃ C₀ ≥ (1 : ℝ), 10 * Real.exp 1 ^ 2 ≤ C₀ ∧
      ∀ {C_star : ℝ}, C₀ ≤ C_star → ∃ c_μ > (0 : ℝ), ∃ c' > (0 : ℝ),
        ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * s₁ ≤ d₁), 1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂),
          (s₁ : ℝ) ≤ c' * d₁ → (s₂ : ℝ) ≤ c' * d₂ →
          (2 * Real.exp 1) ^ (-4 : ℝ) * d₁ * s₂ ≤ (s₁ : ℝ) ^ 2 →
          Real.exp 1 * Real.log ((d₂ : ℝ) / s₂) ≤ (d₁ : ℝ) / s₁ →
          ∀ {μ : ℝ},
            μ ^ 2 ≤ c_μ * mainRate s₁ s₂ d₁ d₂ →
            binomProdSum s₁ s₂ d₁ d₂
              (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
              ((Finset.Icc 1 s₁).filter
                fun k : ℕ ↦ C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) < α := by
  obtain ⟨C_raw, hCraw1, c_dense, hc_d0, _, hc_d1, hgen⟩ := lem_lb_dense_allrates_of_ge hα
  obtain ⟨C_rate, hCrate1, c'_rate, hc'r0, _, hrate⟩ :=
    lem_simplify_dense_allrates_rates (bar_c := (2 * Real.exp 1) ^ (-4 : ℝ)) (by positivity)
  let C₀ : ℝ := max C_raw (10 * Real.exp 1 ^ 2)
  refine ⟨C₀, hCraw1.trans (le_max_left _ _), le_max_right _ _, ?_⟩
  intro C_star hC
  have hC_raw : C_raw ≤ C_star := (le_max_left _ _).trans hC
  have hC_10e2 : 10 * Real.exp 1 ^ 2 ≤ C_star := (le_max_right _ _).trans hC
  let c : ℝ := 1 - Real.exp (-c_dense * C_star * (2 * Real.exp 1) ^ (-4 : ℝ) *
    Real.log (C_star / (2 * Real.exp 1)))
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hC_gt_2e : 2 * Real.exp 1 < C_star := by
    have : 2 * Real.exp 1 < 10 * Real.exp 1 ^ 2 := by nlinarith only [he1]
    exact this.trans_le hC_10e2
  have hC_pos : 0 < C_star := lt_trans (by positivity) hC_gt_2e
  have hlogC : 0 < Real.log (C_star / (2 * Real.exp 1)) :=
    Real.log_pos ((one_lt_div (by positivity)).mpr hC_gt_2e)
  have hc_pos : 0 < c := by
    dsimp [c]; rw [sub_pos, Real.exp_lt_one_iff]
    have hpos : 0 < c_dense * C_star * (2 * Real.exp 1) ^ (-4 : ℝ) *
        Real.log (C_star / (2 * Real.exp 1)) := by positivity
    linarith
  have hc_le1 : c ≤ 1 := by
    dsimp [c]
    linarith [Real.exp_pos (-c_dense * C_star * (2 * Real.exp 1) ^ (-4 : ℝ) *
      Real.log (C_star / (2 * Real.exp 1)))]
  let c_μ : ℝ := min (1 / (4 * C_star)) (c_dense / (6 * C_rate))
  let c' : ℝ := min c'_rate (min (c ^ 2) (1 / (2 * Real.exp 1 * (1 + 32 * Real.exp 1 ^ 4))))
  have hc_μ_pos : 0 < c_μ := lt_min (by positivity) (by positivity)
  have hc'_pos : 0 < c' := lt_min hc'r0 (lt_min (sq_pos_of_pos hc_pos) (by positivity))
  refine ⟨c_μ, hc_μ_pos, c', hc'_pos, ?_⟩
  intro s₁ s₂ d₁ d₂ hs₁ hs₁d hs₂ hs₂d hs₁c hs₂c hdense he12 μ hμ
  have hs₁p : (0 : ℝ) < s₁ := Nat.cast_pos.mpr hs₁
  have hs₂p : (0 : ℝ) < s₂ := Nat.cast_pos.mpr hs₂
  have hd₁p : (0 : ℝ) < d₁ := Nat.cast_pos.mpr (hs₁.trans
    (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d))
  have hs₁c_r : (s₁ : ℝ) ≤ c'_rate * d₁ :=
    hs₁c.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hs₂c_r : (s₂ : ℝ) ≤ c'_rate * d₂ :=
    hs₂c.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hmain_psi21 : mainRate s₁ s₂ d₁ d₂ ≤ C_rate * psi s₂ s₁ d₂ d₁ := by
    have h1 : mainRate s₁ s₂ d₁ d₂ ≤ min (psi s₁ s₂ d₁ d₂ + psi s₂ s₁ d₂ d₁) (phi s₁ s₂ d₁ d₂) := by
      rw [mainRate_def]
      exact min_le_min le_rfl (min_le_left _ _)
    exact h1.trans ((hrate hs₁ hs₂ hs₁c_r hs₂c_r hdense he12).1.trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)))
  have hc'_u : c' ≤ 1 / (2 * Real.exp 1 * (1 + 32 * Real.exp 1 ^ 4)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hd₁s₁_u : 1 + 32 * Real.exp 1 ^ 4 ≤ (d₁ : ℝ) / (2 * Real.exp 1 * s₁) := by
    have h1 : (s₁ : ℝ) ≤ 1 / (2 * Real.exp 1 * (1 + 32 * Real.exp 1 ^ 4)) * d₁ :=
      hs₁c.trans (mul_le_mul_of_nonneg_right hc'_u (by positivity))
    rw [le_div_iff₀ (by positivity)]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * Real.exp 1 * (1 + 32 * Real.exp 1 ^ 4) by
      positivity)
    rw [← mul_assoc, mul_one_div_cancel (by positivity :
      2 * Real.exp 1 * (1 + 32 * Real.exp 1 ^ 4) ≠ 0), one_mul] at h2
    linarith
  have hd₂s₂_c2 : c⁻¹ ^ 2 ≤ (d₂ : ℝ) / s₂ := by
    have h1 : (s₂ : ℝ) ≤ c ^ 2 * d₂ :=
      hs₂c.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
        (by positivity))
    rw [inv_pow, ← one_div, div_le_div_iff₀ (sq_pos_of_pos hc_pos) hs₂p]; linarith
  have hd₂s₂_ge_e : Real.exp 1 ≤ (d₂ : ℝ) / s₂ := by
    have hc'le : c' ≤ 1 / Real.exp 1 := by
      refine hc'_u.trans (div_le_div_of_nonneg_left zero_le_one (Real.exp_pos 1) ?_)
      have hexp1 : 1 ≤ Real.exp 1 := he1.le
      nlinarith only [hexp1, pow_nonneg (Real.exp_pos 1).le 4]
    have h2 : (s₂ : ℝ) ≤ 1 / Real.exp 1 * d₂ :=
      hs₂c.trans (mul_le_mul_of_nonneg_right hc'le (by positivity))
    rw [le_div_iff₀ hs₂p]
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos 1).le
    rw [← mul_assoc, mul_one_div_cancel (Real.exp_pos 1).ne', one_mul] at h3; exact h3
  have hcd₂_pos : 1 ≤ c * ((d₂ : ℝ) / s₂) := by
    have hc_inv_le : c⁻¹ ≤ (d₂ : ℝ) / s₂ := by
      have hc1 : 1 ≤ c⁻¹ := one_le_inv₀ hc_pos |>.mpr hc_le1
      calc c⁻¹ = c⁻¹ * 1 := (mul_one _).symm
        _ ≤ c⁻¹ * c⁻¹ := mul_le_mul_of_nonneg_left hc1 (inv_nonneg.mpr hc_pos.le)
        _ = c⁻¹ ^ 2 := (sq _).symm
        _ ≤ (d₂ : ℝ) / s₂ := hd₂s₂_c2
    have h := mul_le_mul_of_nonneg_left hc_inv_le hc_pos.le
    rwa [mul_inv_cancel₀ hc_pos.ne'] at h
  have hlog_cd₂_nn : 0 ≤ Real.log (c * ((d₂ : ℝ) / s₂)) := Real.log_nonneg hcd₂_pos
  have hlog_half : Real.log ((d₂ : ℝ) / s₂) / 2 ≤ Real.log (c * ((d₂ : ℝ) / s₂)) :=
    log_mul_ge_half_log hc_pos hc_le1 hd₂s₂_c2
  have he_s2 : Real.exp 1 * s₂ ≤ d₂ := by
    rw [← le_div_iff₀ hs₂p]; exact hd₂s₂_ge_e
  have hlog_d₂_nn : 0 ≤ Real.log ((d₂ : ℝ) / s₂) :=
    Real.log_nonneg ((one_le_div hs₂p).mpr (Nat.cast_le.mpr hs₂d))
  have hgen_inst := hgen hC_raw hs₁ hs₁d hs₂ hs₂d hdense (μ := μ)
  rcases le_or_gt (c_dense⁻¹ * s₂ * Real.log (c * ((d₂ : ℝ) / s₂)))
      (C_star * (s₁ : ℝ) ^ 2 / d₁) with h1 | h1
  · refine hgen_inst.1 h1 ?_
    have hmain_phi : mainRate s₁ s₂ d₁ d₂ ≤ phi s₁ s₂ d₁ d₂ := by
      rw [mainRate_def]; exact (min_le_right _ _).trans (min_le_left _ _)
    have hsq_le : 1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2 ≤ ((d₂ : ℝ) / s₂) ^ 2 := by
      have hs₂1 : (1 : ℝ) ≤ s₂ := by exact_mod_cast hs₂
      have hdiv_le : (d₂ : ℝ) / (s₂ : ℝ) ^ 2 ≤ (d₂ : ℝ) / s₂ := by
        rw [sq, div_mul_eq_div_div]; exact div_le_self (by positivity) hs₂1
      have : (2 : ℝ) ≤ (d₂ : ℝ) / s₂ := by linarith only [Real.exp_one_gt_d9, hd₂s₂_ge_e]
      nlinarith only [hdiv_le, this]
    have hlog_phi :
        Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) ≤ 4 * Real.log (c * ((d₂ : ℝ) / s₂)) := by
      have h := Real.log_le_log (by positivity) hsq_le
      rw [Real.log_pow, Nat.cast_ofNat] at h
      linarith only [h, hlog_half]
    have hmu1 : μ ^ 2 ≤ (1 / (4 * C_star)) * mainRate s₁ s₂ d₁ d₂ :=
      hμ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (mainRate_nonneg _ _ _ _))
    have hlogC_nn : 0 ≤ c_dense / s₂ * Real.log (C_star / (2 * Real.exp 1)) := by positivity
    calc μ ^ 2 ≤ (1 / (4 * C_star)) * phi s₁ s₂ d₁ d₂ :=
          hmu1.trans (mul_le_mul_of_nonneg_left hmain_phi (by positivity))
      _ = C_star⁻¹ * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2) * (Real.log (1 + (d₂ : ℝ) / (s₂ : ℝ) ^ 2) / 4) := by
          rw [phi_def]; ring
      _ ≤ C_star⁻¹ * ((d₁ : ℝ) / (s₁ : ℝ) ^ 2) * Real.log (c * ((d₂ : ℝ) / s₂)) := by
          gcongr; linarith only [hlog_phi]
      _ ≤ _ := le_add_of_nonneg_right hlogC_nn
  · have hmu2 : μ ^ 2 ≤ (c_dense / (6 * C_rate)) * mainRate s₁ s₂ d₁ d₂ :=
      hμ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (mainRate_nonneg _ _ _ _))
    have hmu_psi : μ ^ 2 ≤ (c_dense / 2) * psiAsymp s₂ s₁ d₂ d₁ := by
      have h3 := psi_le_three_mul_psiAsymp (s₂ := s₁) (d₂ := d₁) hs₂ he_s2
      have hCr0 : C_rate ≠ 0 := by linarith only [hCrate1]
      calc μ ^ 2 ≤ (c_dense / (6 * C_rate)) * (C_rate * psi s₂ s₁ d₂ d₁) :=
            hmu2.trans (mul_le_mul_of_nonneg_left hmain_psi21 (by positivity))
        _ ≤ (c_dense / (6 * C_rate)) * (C_rate * (3 * psiAsymp s₂ s₁ d₂ d₁)) := by gcongr
        _ = (c_dense / 2) * psiAsymp s₂ s₁ d₂ d₁ := by field_simp [hCr0]; ring
    rcases le_or_gt (c_dense⁻¹ * s₂ * Real.log (c * ((d₂ : ℝ) / s₂))) s₁ with h2 | h2
    · refine hgen_inst.2.1 h1 h2 ?_
      set X : ℝ := (s₂ : ℝ) * d₁ * Real.log (c * ((d₂ : ℝ) / s₂)) /
        (c_dense * 2 * Real.exp 1 * (s₁ : ℝ) ^ 2)
      have hX_ge : 5 * Real.exp 1 ≤ X := by
        have hmul : C_star / (2 * Real.exp 1) < X := by
          have hmul1 :
              C_star * (s₁ : ℝ) ^ 2 / d₁ * (c_dense * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) <
              (c_dense⁻¹ * s₂ * Real.log (c * ((d₂ : ℝ) / s₂))) *
                (c_dense * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) :=
            mul_lt_mul_of_pos_right h1 (by positivity)
          have hl : C_star * (s₁ : ℝ) ^ 2 / d₁ * (c_dense * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) =
              c_dense * (C_star / (2 * Real.exp 1)) := by
            field_simp [hs₁p.ne', hd₁p.ne']
          have hr : (c_dense⁻¹ * s₂ * Real.log (c * ((d₂ : ℝ) / s₂))) *
              (c_dense * d₁ / (2 * Real.exp 1 * (s₁ : ℝ) ^ 2)) = c_dense * X := by
            dsimp [X]; field_simp [hc_d0.ne', hs₁p.ne']
          rw [hl, hr] at hmul1
          exact (mul_lt_mul_iff_right₀ hc_d0).mp hmul1
        have h5e : 5 * Real.exp 1 ≤ C_star / (2 * Real.exp 1) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith only [hC_10e2]
        exact h5e.trans hmul.le
      have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_ge
      have harg_sq : 1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) ≤ X ^ 2 := by
        have hprod_eq : (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * (2 * Real.log (c * ((d₂ : ℝ) / s₂))) =
            4 * Real.exp 1 * c_dense * X := by
          dsimp [X]; field_simp [hs₁p.ne', hc_d0.ne', Real.exp_ne_zero]; ring
        have h1_le : 1 ≤ X / (5 * Real.exp 1) := (one_le_div (by positivity)).mpr hX_ge
        have hterm1 : (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) ≤
            4 * Real.exp 1 * X := by
          calc (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)
              ≤ (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * (2 * Real.log (c * ((d₂ : ℝ) / s₂))) := by
                gcongr; linarith only [hlog_half]
            _ = 4 * Real.exp 1 * c_dense * X := hprod_eq
            _ ≤ 4 * Real.exp 1 * 1 * X := by gcongr
            _ = 4 * Real.exp 1 * X := by ring
        have hcoef : 1 / (5 * Real.exp 1) + 4 * Real.exp 1 ≤ 5 * Real.exp 1 := by
          have h5e2 : 1 ≤ 5 * Real.exp 1 ^ 2 := by nlinarith only [he1]
          have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
          rw [← sub_nonneg, show 5 * Real.exp 1 - (1 / (5 * Real.exp 1) + 4 * Real.exp 1) =
            (5 * Real.exp 1 ^ 2 - 1) / (5 * Real.exp 1) by field_simp [he_pos.ne']; ring]
          exact div_nonneg (sub_nonneg.mpr h5e2) (by positivity)
        calc 1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)
            ≤ X / (5 * Real.exp 1) + 4 * Real.exp 1 * X := add_le_add h1_le hterm1
          _ = (1 / (5 * Real.exp 1) + 4 * Real.exp 1) * X := by ring
          _ ≤ (5 * Real.exp 1) * X := mul_le_mul_of_nonneg_right hcoef hX_pos.le
          _ ≤ X * X := mul_le_mul_of_nonneg_right hX_ge hX_pos.le
          _ = X ^ 2 := (sq X).symm
      have hpsi_le : psiAsymp s₂ s₁ d₂ d₁ ≤ 2 / s₂ * Real.log X := by
        rw [psiAsymp_def]
        have hlog := Real.log_le_log (by positivity) harg_sq
        rw [Real.log_pow, Nat.cast_ofNat] at hlog
        calc (s₂ : ℝ)⁻¹ * Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂))
            ≤ (s₂ : ℝ)⁻¹ * (2 * Real.log X) := by gcongr
          _ = 2 / s₂ * Real.log X := by ring
      calc μ ^ 2 ≤ (c_dense / 2) * (2 / s₂ * Real.log X) :=
            hmu_psi.trans (mul_le_mul_of_nonneg_left hpsi_le (by positivity))
        _ = c_dense / s₂ * Real.log X := by ring
    · refine hgen_inst.2.2 h2 ?_
      set u : ℝ := (d₁ : ℝ) / (2 * Real.exp 1 * s₁)
      have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hd₁s₁_u
      have harg_sq : 1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) ≤ u ^ 2 := by
        have hd₁s₂_bound : (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 ≤ (2 * Real.exp 1) ^ 4 := by
          rw [div_le_iff₀ (sq_pos_of_pos hs₁p)]
          have hpow_neg : ((2 * Real.exp 1) ^ 4)⁻¹ = (2 * Real.exp 1) ^ (-4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]; norm_num
          have hmul := mul_le_mul_of_nonneg_left hdense
            (by positivity : 0 ≤ (2 * Real.exp 1) ^ (4 : ℕ))
          rw [← mul_assoc, ← mul_assoc, ← hpow_neg, mul_inv_cancel₀ (by positivity), one_mul]
            at hmul
          linarith only [hmul]
        have hlog_bound : Real.log ((d₂ : ℝ) / s₂) ≤ (d₁ : ℝ) / (Real.exp 1 * s₁) := by
          rw [le_div_iff₀ (mul_pos (Real.exp_pos 1) hs₁p)]
          have hm := mul_le_mul_of_nonneg_left he12 hs₁p.le
          rw [mul_div_cancel₀ _ hs₁p.ne'] at hm; linarith only [hm]
        have hprod_le : (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂) ≤
            32 * Real.exp 1 ^ 4 * u := by
          calc (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂)
              ≤ (2 * Real.exp 1) ^ 4 * ((d₁ : ℝ) / (Real.exp 1 * s₁)) :=
                mul_le_mul hd₁s₂_bound hlog_bound hlog_d₂_nn (by positivity)
            _ = 32 * Real.exp 1 ^ 4 * u := by dsimp [u]; ring
        have h1u : (1 : ℝ) ≤ u := by
          nlinarith only [hd₁s₁_u, pow_nonneg (Real.exp_pos 1).le 4]
        nlinarith only [hd₁s₁_u, hprod_le, h1u]
      have hpsi_le : psiAsymp s₂ s₁ d₂ d₁ ≤ 2 / s₂ * Real.log u := by
        rw [psiAsymp_def]
        have hlog := Real.log_le_log (by positivity) harg_sq
        rw [Real.log_pow, Nat.cast_ofNat] at hlog
        calc (s₂ : ℝ)⁻¹ * Real.log (1 + (d₁ : ℝ) * s₂ / (s₁ : ℝ) ^ 2 * Real.log ((d₂ : ℝ) / s₂))
            ≤ (s₂ : ℝ)⁻¹ * (2 * Real.log u) := by gcongr
          _ = 2 / s₂ * Real.log u := by ring
      have hs1_term_nn : 0 ≤ (s₁ : ℝ)⁻¹ * Real.log (c * ((d₂ : ℝ) / s₂)) := by positivity
      calc μ ^ 2 ≤ (c_dense / 2) * (2 / s₂ * Real.log u) :=
            hmu_psi.trans (mul_le_mul_of_nonneg_left hpsi_le (by positivity))
        _ = c_dense / s₂ * Real.log u := by ring
        _ ≤ (s₁ : ℝ)⁻¹ * Real.log (c * ((d₂ : ℝ) / s₂)) + c_dense / s₂ * Real.log u :=
            le_add_of_nonneg_left hs1_term_nn

/-- Dense-regime tail MGF lower bound in terms of `mainRate`
(`lem_simplify_dense_allrates` Part 2). -/
theorem lem_simplify_dense_allrates {α : ℝ} (hα : 0 < α) :
    ∃ C_star ≥ (1 : ℝ), ∃ c_μ > (0 : ℝ), ∃ c' > (0 : ℝ),
      ∀ {s₁ s₂ d₁ d₂ : ℕ}, 1 ≤ s₁ → ∀ (hs₁d : 2 * s₁ ≤ d₁), 1 ≤ s₂ → ∀ (hs₂d : s₂ ≤ d₂),
        (s₁ : ℝ) ≤ c' * d₁ → (s₂ : ℝ) ≤ c' * d₂ →
        (2 * Real.exp 1) ^ (-4 : ℝ) * d₁ * s₂ ≤ (s₁ : ℝ) ^ 2 →
        Real.exp 1 * Real.log ((d₂ : ℝ) / s₂) ≤ (d₁ : ℝ) / s₁ →
        ∀ {μ : ℝ},
          μ ^ 2 ≤ c_μ * mainRate s₁ s₂ d₁ d₂ →
          binomProdSum s₁ s₂ d₁ d₂
            (Nat.le_trans (Nat.le_mul_of_pos_left s₁ Nat.zero_lt_two) hs₁d) hs₂d μ
            ((Finset.Icc 1 s₁).filter
              fun k : ℕ ↦ C_star * (s₁ : ℝ) ^ 2 / d₁ ≤ (k : ℝ)) < α := by
  obtain ⟨C₀, hC₀1, _, hgen⟩ := lem_simplify_dense_allrates_of_ge hα
  obtain ⟨c_μ, hcμ0, c', hc'0, hbound⟩ := hgen (C_star := C₀) le_rfl
  exact ⟨C₀, hC₀1, c_μ, hcμ0, c', hc'0, fun hs₁ hs₁d hs₂ hs₂d hs₁c hs₂c hdense he12 ↦
    hbound hs₁ hs₁d hs₂ hs₂d hs₁c hs₂c hdense he12⟩

end DenseSimplification

end Papers.arxiv_2605_09569
