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

public import Papers.arxiv_2608_07198.ArithAppTools

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import PaperLib.Dynamics.NilfactorGowers.PerronContour
import PaperLib.Dynamics.NilfactorGowers.SiegelTheorem
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Papers.arxiv_2608_07198.SiegelWalfiszLogBound
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula

/-!
# Siegel–Walfisz Bound for Character Twists of $d_z$

Formalizes Section 5.1 and Appendix A of Nicolas Robles,
"Heath-Brown identities for fractional powers of $\zeta$" (`arXiv:2608.07198`), under standard
Lean axioms, building on `SiegelWalfiszLogBound.lean`.

## Main declarations

- `prop_SW_of_abs_le_one`: Siegel–Walfisz bound for $\sum_{1 \le n \le x} d_z(n)\chi(n)$ valid
  for all real $|z| \le 1$.
- `prop_SW`: Proposition 5.2 (`prop:SW`) for real $0 < |z| \le 1$, $A, B > 0$,
  $q \le (\log x)^B$, and nonprincipal $\chi \bmod q$.
- `prop_SW_charTwistedSum`: Proposition 5.2 (`prop:SW`) stated directly in terms of
  `charTwistedSum`.
-/

public section

namespace Papers.arxiv_2608_07198

open Complex Finset Filter MeasureTheory Metric Real Set Topology

/-! ### Part 1: Truncated Perron error bound for bounded arithmetic functions -/

private lemma abs_log_div_ge_of_near {y t : ℝ} (hy : 0 < y) (ht : 0 < t) (ht_hi : t < 2 * y) :
    |t - y| / (2 * y) ≤ |Real.log (y / t)| := by
  by_cases hty : t ≤ y
  · have h1 : 1 - t / y ≤ Real.log (y / t) := by
      have := Real.one_sub_inv_le_log_of_pos (div_pos hy ht)
      rwa [inv_div] at this
    rw [abs_of_nonneg (Real.log_nonneg ((one_le_div ht).mpr hty)),
      abs_of_nonpos (sub_nonpos.mpr hty), neg_sub]
    have h2 : (y - t) / (2 * y) ≤ (y - t) / y :=
      div_le_div_of_nonneg_left (by linarith) hy (by linarith)
    have h3 : (y - t) / y = 1 - t / y := by field_simp
    linarith
  · push Not at hty
    have h1 : 1 - y / t ≤ Real.log (t / y) := by
      have := Real.one_sub_inv_le_log_of_pos (div_pos ht hy)
      rwa [inv_div] at this
    have hlog_neg : Real.log (y / t) = -Real.log (t / y) := by
      rw [Real.log_div hy.ne' ht.ne', Real.log_div ht.ne' hy.ne']; ring
    rw [hlog_neg, abs_neg, abs_of_nonneg (Real.log_nonneg ((one_le_div hy).mpr hty.le)),
      abs_of_pos (sub_pos.mpr hty)]
    have h2 : (t - y) / (2 * y) ≤ (t - y) / t :=
      div_le_div_of_nonneg_left (by linarith) ht ht_hi.le
    have h3 : (t - y) / t = 1 - y / t := by field_simp
    linarith

private lemma sum_near_inv_sub_half_le (N : ℕ) (hN : 3 ≤ N) :
    ∑ n ∈ Finset.Icc 1 (2 * N + 1), |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹ ≤
      4 * (1 + Real.log ((N : ℝ) + 1)) := by
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (2 * N + 1)) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  have hunion : Finset.Icc 1 (2 * N + 1) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N + 1) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hunion, Finset.sum_union hdisj]
  have hleft : ∑ n ∈ Finset.Icc 1 N, |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹ ≤ 2 * (harmonic N : ℝ) := by
    calc ∑ n ∈ Finset.Icc 1 N, |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹
        ≤ ∑ n ∈ Finset.Icc 1 N, (2 : ℝ) * ((N + 1 - n : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hnN := (Finset.mem_Icc.mp hn).2
          have hcast : ((N + 1 - n : ℕ) : ℝ) = (N : ℝ) + 1 - (n : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
          have hnle : (n : ℝ) ≤ N := Nat.cast_le.mpr hnN
          rw [abs_of_neg (by linarith), neg_sub, hcast,
            show (2 : ℝ) * ((N : ℝ) + 1 - n)⁻¹ = (((N : ℝ) + 1 - n) / 2)⁻¹ by field_simp]
          exact inv_anti₀ (by linarith) (by linarith)
      _ = 2 * ∑ n ∈ Finset.Icc 1 N, ((N + 1 - n : ℕ) : ℝ)⁻¹ := by rw [← Finset.mul_sum]
      _ = 2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ := by
          congr 1
          refine Finset.sum_nbij (fun n ↦ N + 1 - n) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
          · intro n₁ hn₁ n₂ hn₂ heq
            simp only [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂; dsimp only at heq; omega
          · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk
            exact ⟨N + 1 - k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
              by dsimp only; omega⟩
      _ = 2 * (harmonic N : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp only [Rat.cast_inv, Rat.cast_natCast]
  have hright : ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹ ≤
      2 * (harmonic (N + 1) : ℝ) := by
    calc ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), |(n : ℝ) - ((N : ℝ) + 1 / 2)|⁻¹
        ≤ ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), (2 : ℝ) * ((n - N : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn1 := (Finset.mem_Icc.mp hn).1
          have hcast : ((n - N : ℕ) : ℝ) = (n : ℝ) - (N : ℝ) := Nat.cast_sub (by omega)
          have hnge : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn1
          rw [abs_of_pos (by linarith), hcast,
            show (2 : ℝ) * ((n : ℝ) - N)⁻¹ = (((n : ℝ) - N) / 2)⁻¹ by field_simp]
          exact inv_anti₀ (by linarith) (by linarith)
      _ = 2 * ∑ n ∈ Finset.Icc (N + 1) (2 * N + 1), ((n - N : ℕ) : ℝ)⁻¹ := by rw [← Finset.mul_sum]
      _ = 2 * ∑ k ∈ Finset.Icc 1 (N + 1), (k : ℝ)⁻¹ := by
          congr 1
          refine Finset.sum_nbij (fun n ↦ n - N) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
          · intro n₁ hn₁ n₂ hn₂ heq
            simp only [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂; dsimp only at heq; omega
          · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk
            exact ⟨N + k, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
              by dsimp only; omega⟩
      _ = 2 * (harmonic (N + 1) : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp only [Rat.cast_inv, Rat.cast_natCast]
  have hh1 : (harmonic N : ℝ) ≤ 1 + Real.log ((N : ℝ) + 1) := by
    have h1 : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    linarith [harmonic_le_one_add_log N]
  have hh2 : (harmonic (N + 1) : ℝ) ≤ 1 + Real.log ((N : ℝ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using harmonic_le_one_add_log (N + 1)
  linarith

private lemma tsum_nat_rpow_inv_le {c : ℝ} (hc : 1 < c) :
    ∑' n : ℕ, ((n : ℝ) ^ c)⁻¹ ≤ 1 / (c - 1) + 2 := by
  have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) ^ c)⁻¹) := Real.summable_nat_rpow_inv.mpr hc
  have hzeta_eq : (riemannZeta (c : ℂ)).re = ∑' n : ℕ, ((n : ℝ) ^ c)⁻¹ := by
    have hc_sum : Summable (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1) ^ (c : ℂ)) := by
      refine Summable.of_norm ?_
      have h1 : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ c)⁻¹) :=
        (summable_nat_add_iff 1).mpr hsum
      refine h1.congr fun n ↦ ?_
      rw [← Nat.cast_succ (R := ℂ), norm_div, norm_one,
        Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), Complex.ofReal_re, one_div]
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hc), Complex.re_tsum hc_sum,
      hsum.tsum_eq_zero_add, Nat.cast_zero, Real.zero_rpow (by linarith), inv_zero, zero_add]
    refine tsum_congr fun n ↦ ?_
    rw [← Nat.cast_succ (R := ℂ), ← Complex.ofReal_natCast,
      ← Complex.ofReal_cpow (Nat.cast_nonneg _), one_div, ← Complex.ofReal_inv, Complex.ofReal_re]
  rw [← hzeta_eq, riemannZeta_eq_inv_sub_add (by exact_mod_cast hc.ne' : (c : ℂ) ≠ 1),
    Complex.add_re]
  have hinv_re : (((c : ℂ) - 1)⁻¹).re = 1 / (c - 1) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
      Complex.ofReal_re, one_div]
  have hζ0 : ‖riemannZeta₀ (c : ℂ)‖ ≤ 2 := by
    have h := MeasureTheory.PolynomialSiegelWalfisz.norm_riemannZeta₀_le
      (s := (c : ℂ)) (by simpa using zero_lt_one.trans hc)
    have hdiv : ‖(c : ℂ)‖ / (c : ℂ).re = 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (zero_lt_one.trans hc).le,
        Complex.ofReal_re, div_self (zero_lt_one.trans hc).ne']
    linarith
  linarith [le_abs_self (riemannZeta₀ (c : ℂ)).re, Complex.abs_re_le_norm (riemannZeta₀ (c : ℂ))]

private lemma norm_truncatedPerron_bounded_error {N : ℕ} {T : ℝ} {f : ℕ → ℂ}
    (hN : 3 ≤ N) (hT : 2 ≤ T) (hf : ∀ n : ℕ, ‖f n‖ ≤ 1) :
    let y : ℝ := (N : ℝ) + 1 / 2
    let c : ℝ := 1 + 1 / Real.log y
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t in (-T)..T, LSeries f ((c : ℂ) + t * Complex.I) * TauCeti.perronIntegrand y c t) -
        ∑ n ∈ Finset.Icc 1 N, f n‖ ≤
      40 * y * Real.log y / T := by
  dsimp only
  set y : ℝ := (N : ℝ) + 1 / 2
  have hy3 : (3 : ℝ) ≤ y := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp only [y]; linarith
  have hy_pos : 0 < y := by linarith
  have hlogy_gt1 : 1 < Real.log y := by
    have h2 : Real.exp 1 < y := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h2
  have hlogy_pos : 0 < Real.log y := zero_lt_one.trans hlogy_gt1
  set c : ℝ := 1 + 1 / Real.log y
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos zero_lt_one hlogy_pos]
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt1
  have hc_le2 : c ≤ 2 := by
    have : 1 / Real.log y ≤ 1 := (div_le_one hlogy_pos).mpr hlogy_gt1.le
    dsimp only [c]; linarith
  have hy_ne_nat : ∀ n : ℕ, y ≠ (n : ℝ) := fun n hyn ↦ by
    have h2 : (2 * N + 1 : ℕ) = 2 * n := by
      have : ((2 * N + 1 : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) := by
        push_cast; dsimp only [y] at hyn; linarith
      exact_mod_cast this
    omega
  have hIco_eq : Finset.Ico 1 ⌈y⌉₊ = Finset.Icc 1 N := by
    have hceil : ⌈y⌉₊ = N + 1 := by
      rw [Nat.ceil_eq_iff (Nat.succ_ne_zero N)]
      push_cast; dsimp only [y]; constructor <;> linarith
    rw [hceil]; ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hsumf : LSeriesSummable f (c : ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ ↦ hf n) (by simpa using hc_gt1)
  have hperron := TauCeti.norm_truncatedPerron_LSeries_sub_sum_le (T := T) hy_pos hc_pos
    (by linarith) (fun n _ ↦ hy_ne_nat n) hsumf
  rw [hIco_eq] at hperron
  refine hperron.trans ?_
  let near : Finset ℕ := (Finset.Icc 1 (2 * N + 1)).filter
    (fun n ↦ y / 2 < (n : ℝ) ∧ (n : ℝ) < 2 * y)
  let gFar : ℕ → ℝ := fun n ↦ (y ^ c / (Real.pi * T * Real.log 2)) * ((n : ℝ) ^ c)⁻¹
  let gNear : ℕ → ℝ := fun n ↦ if n ∈ near then (8 * y / (Real.pi * T)) * |(n : ℝ) - y|⁻¹ else 0
  have hsum_inv : Summable (fun n : ℕ ↦ ((n : ℝ) ^ c)⁻¹) := Real.summable_nat_rpow_inv.mpr hc_gt1
  have hsum_gFar : Summable gFar := hsum_inv.mul_left _
  have hsum_gNear : Summable gNear :=
    summable_of_ne_finset_zero (s := near) fun n hn ↦ by simp [gNear, hn]
  have hterm_le : ∀ n : ℕ,
      ‖f n‖ * ((y / (n : ℝ)) ^ c / (Real.pi * T * |Real.log (y / (n : ℝ))|)) ≤
        gFar n + gNear n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [Nat.cast_zero, div_zero, Real.zero_rpow hc_pos.ne', zero_div, mul_zero]
      exact add_nonneg (by dsimp only [gFar]; positivity)
        (by dsimp only [gNear]; split_ifs <;> positivity)
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      by_cases hmem : n ∈ near
      · refine le_add_of_nonneg_of_le (by dsimp only [gFar]; positivity) ?_
        dsimp only [gNear]; simp only [hmem, ↓reduceIte]
        have ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hmem
        have hratio_le : (y / (n : ℝ)) ^ c ≤ 4 := by
          have h1 : y / (n : ℝ) ≤ 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
          calc (y / (n : ℝ)) ^ c ≤ (2 : ℝ) ^ c :=
                Real.rpow_le_rpow (by positivity) h1 hc_pos.le
            _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hc_le2
            _ = 4 := by norm_num
        have hlog_ge : |(n : ℝ) - y| / (2 * y) ≤ |Real.log (y / (n : ℝ))| :=
          abs_log_div_ge_of_near hy_pos hn_pos hhi
        have habs_pos : 0 < |(n : ℝ) - y| := abs_pos.mpr (sub_ne_zero.mpr (hy_ne_nat n).symm)
        have hden_le : (Real.pi * T * |Real.log (y / (n : ℝ))|)⁻¹ ≤
            (Real.pi * T * (|(n : ℝ) - y| / (2 * y)))⁻¹ :=
          inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hlog_ge (by positivity))
        calc ‖f n‖ * ((y / (n : ℝ)) ^ c / (Real.pi * T * |Real.log (y / (n : ℝ))|))
            ≤ 1 * (4 * (Real.pi * T * (|(n : ℝ) - y| / (2 * y)))⁻¹) := by
              rw [div_eq_mul_inv]
              exact mul_le_mul (hf n)
                (mul_le_mul hratio_le hden_le (by positivity) (by norm_num))
                (by positivity) zero_le_one
          _ = (8 * y / (Real.pi * T)) * |(n : ℝ) - y|⁻¹ := by field_simp; ring
      · refine le_add_of_le_of_nonneg ?_ (by dsimp only [gNear]; simp [hmem])
        have hfar : (n : ℝ) ≤ y / 2 ∨ 2 * y ≤ (n : ℝ) := by
          by_contra hcon; push Not at hcon; apply hmem
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, ?_⟩, hcon⟩
          have h2y : 2 * y = (2 * N + 1 : ℕ) := by dsimp only [y]; push_cast; ring
          exact Nat.le_of_lt (Nat.cast_lt.mp (by linarith : (n : ℝ) < (2 * N + 1 : ℕ)))
        have hlog_ge : Real.log 2 ≤ |Real.log (y / (n : ℝ))| := by
          rcases hfar with hlo | hhi
          · exact (Real.log_le_log zero_lt_two ((le_div_iff₀ hn_pos).mpr (by linarith))).trans
              (le_abs_self _)
          · rw [show Real.log (y / (n : ℝ)) = -Real.log ((n : ℝ) / y) by
                rw [Real.log_div hy_pos.ne' hn_pos.ne', Real.log_div hn_pos.ne' hy_pos.ne']; ring,
              abs_neg]
            exact (Real.log_le_log zero_lt_two ((le_div_iff₀ hy_pos).mpr (by linarith))).trans
              (le_abs_self _)
        dsimp only [gFar]
        rw [Real.div_rpow hy_pos.le hn_pos.le]
        have hstep1 : ‖f n‖ * (y ^ c / (n : ℝ) ^ c / (Real.pi * T * |Real.log (y / (n : ℝ))|)) ≤
            1 * (y ^ c / (n : ℝ) ^ c / (Real.pi * T * Real.log 2)) := by
          refine mul_le_mul (hf n) ?_ (by positivity) zero_le_one
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hlog_ge (by positivity))
        exact hstep1.trans_eq (by ring)
  have htsum_orig : Summable fun n : ℕ ↦
      ‖f n‖ * ((y / (n : ℝ)) ^ c / (Real.pi * T * |Real.log (y / (n : ℝ))|)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le (hsum_gFar.add hsum_gNear)
  have hsplit_le :
      (∑' n : ℕ, ‖f n‖ * ((y / (n : ℝ)) ^ c / (Real.pi * T * |Real.log (y / (n : ℝ))|))) ≤
        (∑' n : ℕ, gFar n) + ∑' n : ℕ, gNear n := by
    rw [← hsum_gFar.tsum_add hsum_gNear]
    exact htsum_orig.tsum_le_tsum hterm_le (hsum_gFar.add hsum_gNear)
  have hyc_le : y ^ c ≤ 3 * y := by
    dsimp only [c]
    rw [Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_def_of_pos hy_pos,
      mul_one_div_cancel hlogy_pos.ne']
    nlinarith [Real.exp_one_lt_d9]
  have hpi_log2 : (2 : ℝ) ≤ Real.pi * Real.log 2 := by
    have h1 := Real.pi_gt_three
    have h2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have hfar_bd : ∑' n : ℕ, gFar n ≤ 8 * y * Real.log y / T := by
    dsimp only [gFar]; rw [tsum_mul_left]
    have h1 : y ^ c / (Real.pi * T * Real.log 2) ≤ (3 * y) / (2 * T) :=
      div_le_div₀ (by positivity) hyc_le (by positivity) (by nlinarith)
    have h2 : ∑' n : ℕ, ((n : ℝ) ^ c)⁻¹ ≤ 3 * Real.log y := by
      have hz := tsum_nat_rpow_inv_le hc_gt1
      have hsub : 1 / (c - 1) = Real.log y := by dsimp only [c]; field_simp; ring
      linarith
    calc y ^ c / (Real.pi * T * Real.log 2) * ∑' n : ℕ, ((n : ℝ) ^ c)⁻¹
        ≤ ((3 * y) / (2 * T)) * (3 * Real.log y) :=
          mul_le_mul h1 h2 (tsum_nonneg fun _ ↦ by positivity) (by positivity)
      _ = (9 / 2) * y * Real.log y / T := by ring
      _ ≤ 8 * y * Real.log y / T :=
          div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hnear_bd : ∑' n : ℕ, gNear n ≤ 32 * y * Real.log y / T := by
    rw [tsum_eq_sum (s := near) (fun n hn ↦ by simp [gNear, hn])]
    have hsum_eq : ∑ n ∈ near, gNear n =
        (8 * y / (Real.pi * T)) * ∑ n ∈ near, |(n : ℝ) - y|⁻¹ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n hn ↦ by simp [gNear, hn]
    rw [hsum_eq]
    have hsub_le : ∑ n ∈ near, |(n : ℝ) - y|⁻¹ ≤ 4 * (1 + Real.log ((N : ℝ) + 1)) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ by positivity)).trans (sum_near_inv_sub_half_le N hN)
    have hlogN1 : 1 + Real.log ((N : ℝ) + 1) ≤ 3 * Real.log y := by
      have h2 : Real.log ((N : ℝ) + 1) ≤ Real.log (2 * y) :=
        Real.log_le_log (by positivity) (by dsimp only [y]; linarith)
      rw [Real.log_mul two_ne_zero hy_pos.ne'] at h2
      have h3 : Real.log 2 ≤ Real.log y := Real.log_le_log zero_lt_two (by linarith)
      linarith
    have hpi3 : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    calc (8 * y / (Real.pi * T)) * ∑ n ∈ near, |(n : ℝ) - y|⁻¹
        ≤ (8 * y / (3 * T)) * (12 * Real.log y) := by
          refine mul_le_mul ?_ (by linarith) (Finset.sum_nonneg fun _ _ ↦ by positivity)
            (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      _ = 32 * y * Real.log y / T := by ring
  exact hsplit_le.trans ((add_le_add hfar_bd hnear_bd).trans_eq (by ring))

/-! ### Part 2: Contour shift and Proposition `prop:SW` -/

private lemma norm_inv_le_two_div_one_add_abs {a t : ℝ} (ha : 3 / 4 ≤ a) :
    ‖((a : ℂ) + (t : ℂ) * Complex.I)‖⁻¹ ≤ 2 / (1 + |t|) := by
  have h1 : (1 + |t|) / 2 ≤ ‖(a : ℂ) + (t : ℂ) * Complex.I‖ := by
    have hsq : ((1 + |t|) / 2) ^ 2 ≤ a ^ 2 + t ^ 2 := by
      have hsq_abs : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith [sq_nonneg (|t| - 1), hsq_abs]
    have hnorm_sq : ‖(a : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by linarith)
  rw [show (2 : ℝ) / (1 + |t|) = ((1 + |t|) / 2)⁻¹ by field_simp]
  exact inv_anti₀ (by positivity) h1

private lemma norm_sum_generalizedDivisor_mul_char_large {z c₀ B : ℝ} {N q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hz : |z| ≤ 1) (hc₀ : 0 < c₀) (hB : 0 < B) (hχ : χ ≠ 1)
    (hN : 3 ≤ N)
    (hzf : ∀ s : ℂ,
      1 - min (c₀ / (Real.log ((q : ℝ) * (|s.im| + 3)) + 2))
        (c₀ * (q : ℝ) ^ (-(1 / (4 * B)))) ≤ s.re → χ.LFunction s ≠ 0)
    (hq : (q : ℝ) ≤ (2 * Real.log ((N : ℝ) + 1 / 2)) ^ B)
    (hu_ge : (swThreshold c₀ B) ^ 4 ≤ Real.log ((N : ℝ) + 1 / 2)) :
    let y : ℝ := (N : ℝ) + 1 / 2
    let u : ℝ := Real.log y
    let c₂ : ℝ := swParamC2 c₀
    ‖∑ n ∈ Finset.Icc 1 N, generalizedDivisor (z : ℂ) n * χ n‖ ≤
      48 * y * u * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) := by
  dsimp only
  set y : ℝ := (N : ℝ) + 1 / 2
  set u : ℝ := Real.log y
  set c₂ : ℝ := swParamC2 c₀
  set T : ℝ := Real.exp (c₂ * Real.sqrt u)
  set δ : ℝ := (2 / 25) * c₂ / Real.sqrt u
  set κ : ℝ := 1 + 1 / u
  set σ₁ : ℝ := 1 - 25 * c₂ / Real.sqrt u
  have hy_pos : 0 < y := by dsimp only [y]; positivity
  have hc₂_pos : 0 < c₂ := swParamC2_pos hc₀
  have hc₂_le : c₂ ≤ 1 / 16 := swParamC2_le c₀
  have hw₀_ge2 : 2 ≤ swThreshold c₀ B := two_le_swThreshold c₀ B
  have hu_ge16 : 16 ≤ u := by
    have h16 : (16 : ℝ) ≤ (swThreshold c₀ B) ^ 4 := by
      have h := pow_le_pow_left₀ zero_le_two hw₀_ge2 4
      norm_num at h; exact h
    exact h16.trans hu_ge
  have hu_pos : 0 < u := by linarith
  have hsqrt_u_ge4 : 4 ≤ Real.sqrt u := by
    rw [show (4 : ℝ) = Real.sqrt (4 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsqrt_u_pos : 0 < Real.sqrt u := by linarith
  obtain ⟨hzf_rect, hlog_bd⟩ := norm_logLRect_le_borelCaratheodory hχ hc₀ hB hzf hq hu_ge
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_lt_quarter : δ < 1 / 4 := by
    dsimp only [δ]; rw [div_lt_iff₀ hsqrt_u_pos]; nlinarith
  have hσ₁_lt_1subδ : σ₁ < 1 - δ := by
    have h1 : (2 / 25 : ℝ) * c₂ / Real.sqrt u < 25 * c₂ / Real.sqrt u :=
      div_lt_div_of_pos_right (by linarith) hsqrt_u_pos
    dsimp only [σ₁, δ]; linarith
  have hσ₁_lt1 : σ₁ < 1 := by linarith
  have hκ_gt1 : 1 < κ := by dsimp only [κ]; linarith [div_pos zero_lt_one hu_pos]
  have hw_sq_le : (swThreshold c₀ B) ^ 2 ≤ Real.sqrt u := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (swThreshold c₀ B) ^ 2)]
    have hsq4 : ((swThreshold c₀ B) ^ 2) ^ 2 = (swThreshold c₀ B) ^ 4 := by ring
    exact Real.sqrt_le_sqrt (by linarith)
  have h25_le : 25 / (2 * c₂) ≤ Real.sqrt u := by
    have h1 : 25 / (2 * c₂) ≤ swThreshold c₀ B := div_two_swParamC2_le_swThreshold c₀ B
    nlinarith
  have hκ_le : κ ≤ 1 + δ := by
    have hmul : 25 ≤ Real.sqrt u * (2 * c₂) := (div_le_iff₀ (by positivity)).mp h25_le
    have h1 : 1 / u ≤ (2 / 25) * c₂ / Real.sqrt u := by
      rw [div_le_div_iff₀ hu_pos hsqrt_u_pos]
      have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
      nlinarith
    dsimp only [κ, δ]; linarith
  have hT_ge4 : 4 ≤ T := by
    have hmul : 25 ≤ Real.sqrt u * (2 * c₂) := (div_le_iff₀ (by positivity)).mp h25_le
    have h3 : 2 ≤ c₂ * Real.sqrt u := by linarith
    have he2 : (4 : ℝ) ≤ Real.exp 2 := by
      have he := Real.exp_one_gt_d9
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    exact he2.trans (Real.exp_le_exp.mpr h3)
  let a : ℕ → ℂ := fun n ↦ generalizedDivisor (z : ℂ) n * χ n
  have ha_le : ∀ n : ℕ, ‖a n‖ ≤ 1 := fun n ↦ by
    dsimp only [a]; rw [norm_mul]
    exact (mul_le_mul (norm_generalizedDivisor_le_one hz n) (χ.norm_le_one n)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hperron := norm_truncatedPerron_bounded_error (f := a) hN (by linarith : 2 ≤ T) ha_le
  let H : ℂ → ℂ := fun s ↦ Complex.exp ((z : ℂ) * logLRect χ s) * ((y : ℂ) ^ s / s)
  have hrect_sub : Set.uIcc (1 - δ) κ ×ℂ Set.uIcc (-T) T ⊆
      {s : ℂ | σ₁ < s.re ∧ |s.im| < T + 1} := by
    intro s hs
    have hre := hs.1; rw [Set.uIcc_of_le (by linarith)] at hre
    have him := hs.2; rw [Set.uIcc_of_le (by linarith)] at him
    exact ⟨by linarith [hre.1], by linarith [abs_le.mpr him]⟩
  have hH_diff : DifferentiableOn ℂ H (Set.uIcc (1 - δ) κ ×ℂ Set.uIcc (-T) T) := by
    have hlog_d := (differentiableOn_logLRect hχ hσ₁_lt1 (by linarith : 0 < T + 1) hzf_rect).mono
      hrect_sub
    have hexp_d : DifferentiableOn ℂ (fun s : ℂ ↦ Complex.exp ((z : ℂ) * logLRect χ s))
        (Set.uIcc (1 - δ) κ ×ℂ Set.uIcc (-T) T) := (hlog_d.const_mul (z : ℂ)).cexp
    have hpow_d : DifferentiableOn ℂ (fun s : ℂ ↦ (y : ℂ) ^ s)
        (Set.uIcc (1 - δ) κ ×ℂ Set.uIcc (-T) T) := fun s _ ↦
      (differentiableAt_id.const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hy_pos.ne'))).differentiableWithinAt
    refine hexp_d.mul (hpow_d.div differentiableOn_id fun s hs h0 ↦ ?_)
    have hre := hs.1; rw [Set.uIcc_of_le (by linarith)] at hre
    have : s.re = 0 := by rw [h0, Complex.zero_re]
    linarith [hre.1]
  have hF_bd : ∀ s : ℂ, 1 - δ ≤ s.re → s.re ≤ 1 + δ → |s.im| ≤ T →
      ‖Complex.exp ((z : ℂ) * logLRect χ s)‖ ≤ Real.exp ((1 / 25) * c₂ * Real.sqrt u) := by
    intro s hlo hhi him
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    calc ((z : ℂ) * logLRect χ s).re ≤ ‖(z : ℂ) * logLRect χ s‖ := Complex.re_le_norm _
      _ = |z| * ‖logLRect χ s‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 * ((1 / 25) * c₂ * Real.sqrt u) :=
        mul_le_mul hz (hlog_bd s hlo hhi him) (norm_nonneg _) zero_le_one
      _ = (1 / 25) * c₂ * Real.sqrt u := one_mul _
  have hy_sub_δ : y ^ (1 - δ) = y * Real.exp (-(2 / 25) * c₂ * Real.sqrt u) := by
    rw [Real.rpow_sub hy_pos, Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hy_pos.le,
      Real.rpow_def_of_pos hy_pos, show Real.log y = u from rfl]
    congr 2; dsimp only [δ]
    have hdiv : u / Real.sqrt u = Real.sqrt u := Real.div_sqrt
    calc u * -((2 / 25) * c₂ / Real.sqrt u) = -(2 / 25) * c₂ * (u / Real.sqrt u) := by ring
      _ = -(2 / 25) * c₂ * Real.sqrt u := by rw [hdiv]
  have hleft_bd : ∀ t ∈ Set.Icc (-T) T,
      ‖H (((1 - δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (2 * y * Real.exp (-(1 / 25) * c₂ * Real.sqrt u)) / (1 + |t|) := by
    intro t ht
    set s : ℂ := ((1 - δ : ℝ) : ℂ) + (t : ℂ) * Complex.I
    have hF := hF_bd s (by simp [s]) (by simp [s]; linarith) (by simpa [s] using abs_le.mpr ht)
    have hpow : ‖(y : ℂ) ^ s‖ = y ^ (1 - δ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]; simp [s]
    have hinv : ‖s‖⁻¹ ≤ 2 / (1 + |t|) := norm_inv_le_two_div_one_add_abs (by linarith)
    dsimp only [H]
    rw [norm_mul, norm_div, hpow, div_eq_mul_inv, hy_sub_δ]
    calc ‖Complex.exp ((z : ℂ) * logLRect χ s)‖ *
          (y * Real.exp (-(2 / 25) * c₂ * Real.sqrt u) * ‖s‖⁻¹)
        ≤ Real.exp ((1 / 25) * c₂ * Real.sqrt u) *
            (y * Real.exp (-(2 / 25) * c₂ * Real.sqrt u) * (2 / (1 + |t|))) :=
          mul_le_mul hF (mul_le_mul_of_nonneg_left hinv (by positivity))
            (by positivity) (Real.exp_pos _).le
      _ = (2 * y * (Real.exp ((1 / 25) * c₂ * Real.sqrt u) *
            Real.exp (-(2 / 25) * c₂ * Real.sqrt u))) / (1 + |t|) := by ring
      _ = (2 * y * Real.exp (-(1 / 25) * c₂ * Real.sqrt u)) / (1 + |t|) := by
          rw [← Real.exp_add]; congr 3; ring
  have hhoriz_bd : ∀ (v : ℝ), |v| = T → ∀ σ ∈ Set.Icc (1 - δ) κ,
      ‖H ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        3 * y * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) := by
    intro v hv σ hσ
    set s : ℂ := (σ : ℂ) + (v : ℂ) * Complex.I
    have hF := hF_bd s (by simp [s, hσ.1]) (by simp [s]; linarith [hσ.2]) (by simp [s, hv])
    have hpow : ‖(y : ℂ) ^ s‖ ≤ 3 * y := by
      have hy1 : (1 : ℝ) ≤ y := by
        have : (3 : ℝ) ≤ N := by exact_mod_cast hN
        dsimp only [y]; linarith
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, show s.re = σ by simp [s]]
      have h1 : y ^ σ ≤ y ^ κ := Real.rpow_le_rpow_of_exponent_le hy1 hσ.2
      have h2 : y ^ κ ≤ 3 * y := by
        dsimp only [κ]
        rw [Real.rpow_add hy_pos, Real.rpow_one, Real.rpow_def_of_pos hy_pos,
          show Real.log y = u from rfl, mul_one_div_cancel hu_pos.ne']
        nlinarith [Real.exp_one_lt_d9]
      linarith
    have hns : T ≤ ‖s‖ := by rw [← hv, show v = s.im by simp [s]]; exact Complex.abs_im_le_norm s
    dsimp only [H]
    rw [norm_mul, norm_div]
    calc ‖Complex.exp ((z : ℂ) * logLRect χ s)‖ * (‖(y : ℂ) ^ s‖ / ‖s‖)
        ≤ Real.exp ((1 / 25) * c₂ * Real.sqrt u) * (3 * y / T) :=
          mul_le_mul hF (div_le_div₀ (by positivity) hpow (by linarith) hns)
            (by positivity) (Real.exp_pos _).le
      _ = 3 * y * Real.exp (-(24 / 25) * c₂ * Real.sqrt u) := by
          dsimp only [T]
          rw [show Real.exp ((1 / 25) * c₂ * Real.sqrt u) *
                (3 * y / Real.exp (c₂ * Real.sqrt u)) =
              3 * y * (Real.exp ((1 / 25) * c₂ * Real.sqrt u) *
                (Real.exp (c₂ * Real.sqrt u))⁻¹) by ring,
            ← Real.exp_neg, ← Real.exp_add]
          congr 2; ring
      _ ≤ 3 * y * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have hpos : 0 ≤ c₂ * Real.sqrt u := by positivity
          linarith
  have hshift := MeasureTheory.PolynomialSiegelWalfisz.norm_vertical_integral_shift_simple_pole_one
    (H := H) (G := H) (R := 0) hδ_pos hκ_gt1 (by linarith : 0 < T) hH_diff (by simp)
    hleft_bd (hhoriz_bd T (abs_of_pos (by linarith)))
    (hhoriz_bd (-T) (by rw [abs_neg, abs_of_pos (by linarith)]))
  rw [sub_zero] at hshift
  have hint_eq :
      ∫ t in (-T)..T, LSeries a ((κ : ℂ) + t * Complex.I) * TauCeti.perronIntegrand y κ t =
        ∫ t in (-T)..T, H ((κ : ℂ) + t * Complex.I) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    dsimp only [H, a]
    rw [TauCeti.perronIntegrand_def, LSeries_generalizedDivisor_mul_char hz χ (by simp [hκ_gt1]),
      logLRect_eq_LSeries_eulerLogCoeff hχ hσ₁_lt1 (by linarith : 0 < T + 1) hzf_rect
        (by simp [hκ_gt1]) (by simp; linarith [abs_le.mpr ht])]
  change ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ t in (-T)..T, LSeries a ((κ : ℂ) + t * Complex.I) * TauCeti.perronIntegrand y κ t) -
      ∑ n ∈ Finset.Icc 1 N, a n‖ ≤ 40 * y * u / T at hperron
  rw [hint_eq] at hperron
  have htri : ‖∑ n ∈ Finset.Icc 1 N, a n‖ ≤
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((κ : ℂ) + t * Complex.I)) -
        ∑ n ∈ Finset.Icc 1 N, a n‖ +
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((κ : ℂ) + t * Complex.I))‖ := by
    have h := norm_sub_le (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, H ((κ : ℂ) + t * Complex.I))
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, H ((κ : ℂ) + t * Complex.I)) -
        ∑ n ∈ Finset.Icc 1 N, a n)
    simpa [sub_sub_cancel, add_comm] using h
  have hlog1T : Real.log (1 + T) ≤ u := by
    have h1 : Real.log (1 + T) ≤ Real.log 2 + c₂ * Real.sqrt u := by
      calc Real.log (1 + T) ≤ Real.log (2 * T) := Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 2 + c₂ * Real.sqrt u := by
          rw [Real.log_mul two_ne_zero (by linarith), Real.log_exp]
    have hsq_le : Real.sqrt u ≤ u := by
      have hu2 : u ≤ u ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_right hu_pos.le (by linarith : (1 : ℝ) ≤ u)
      have := Real.sqrt_le_sqrt hu2
      rwa [Real.sqrt_sq hu_pos.le] at this
    have hc2u : c₂ * Real.sqrt u ≤ (1 / 16) * u :=
      mul_le_mul hc₂_le hsq_le (Real.sqrt_nonneg u) (by norm_num)
    linarith [Real.log_two_lt_d9]
  have hpi1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hwidth : κ - (1 - δ) ≤ 2 := by
    have : 1 / u ≤ 1 := (div_le_one hu_pos).mpr (by linarith)
    dsimp only [κ]; linarith
  have ht1 : 40 * y * u / T ≤ 40 * y * u * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) := by
    rw [div_eq_mul_inv, show T⁻¹ = Real.exp (-c₂ * Real.sqrt u) by
      dsimp only [T]; rw [← Real.exp_neg, neg_mul]]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hpos : 0 ≤ c₂ * Real.sqrt u := by positivity
    linarith
  have ht2 : 2 * y * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) * Real.log (1 + T) / Real.pi ≤
      2 * y * u * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) := by
    have hnn : 0 ≤ 2 * y * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) := by positivity
    have h1 := (div_le_self (mul_nonneg hnn (Real.log_nonneg (by linarith))) hpi1).trans
      (mul_le_mul_of_nonneg_left hlog1T hnn)
    exact h1.trans_eq (by ring)
  have ht3 : 3 * y * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) * (κ - (1 - δ)) / Real.pi ≤
      6 * y * u * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) := by
    have hnn : 0 ≤ 3 * y * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) := by positivity
    have h1 := (div_le_self (mul_nonneg hnn (by linarith)) hpi1).trans
      (mul_le_mul_of_nonneg_left hwidth hnn)
    have h6nn : 0 ≤ 6 * y * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) := by positivity
    have h2 : 3 * y * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) * 2 ≤
        6 * y * u * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) := by
      calc 3 * y * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) * 2
          = 6 * y * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) * 1 := by ring
        _ ≤ 6 * y * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) * u :=
            mul_le_mul_of_nonneg_left (by linarith) h6nn
        _ = 6 * y * u * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) := by ring
    exact h1.trans h2
  have hsum_terms : 40 * y * u * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) +
      (2 * y * u * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) +
        6 * y * u * Real.exp (-(1 / 25) * c₂ * Real.sqrt u)) =
      48 * y * u * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) := by ring
  exact htri.trans ((add_le_add (hperron.trans ht1) (hshift.trans (add_le_add ht2 ht3))).trans_eq
    hsum_terms)

/-- Siegel–Walfisz bound for $\sum_{1 \le n \le x} d_z(n)\,\chi(n)$ valid uniformly for all real
$z$ with $|z| \le 1$. -/
theorem prop_SW_of_abs_le_one {z A B : ℝ} (hz : |z| ≤ 1) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      3 ≤ x → (q : ℝ) ≤ (Real.log x) ^ B → χ ≠ 1 →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, generalizedDivisor (z : ℂ) n * χ n‖ ≤
        C * x / (Real.log x) ^ A := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.exists_LFunction_zeroFree_region_siegel
      (ε := 1 / (4 * B)) (by positivity)
  set c₂ : ℝ := swParamC2 c₀
  have hc₂_pos : 0 < c₂ := swParamC2_pos hc₀_pos
  set X₀ : ℝ := max 10 (2 * Real.exp ((swThreshold c₀ B) ^ 4))
  obtain ⟨K, hK_pos, hK⟩ :=
    MeasureTheory.PolynomialSiegelWalfisz.rpow_log_mul_exp_neg_sqrt_le (c₂ / 50) (A + 1)
      (by positivity)
  let C : ℝ := max (192 * K) ((Real.log X₀) ^ A)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x q _ χ hx3 hqB hχ ↦ ?_⟩
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) h1
  have hlogx_pos : 0 < Real.log x := zero_lt_one.trans hlogx_gt1
  by_cases hsmall : x < X₀
  · have htriv : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, generalizedDivisor (z : ℂ) n * χ n‖ ≤ x := by
      calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, generalizedDivisor (z : ℂ) n * χ n‖
          ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖generalizedDivisor (z : ℂ) n * χ n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul]
            exact (mul_le_mul (norm_generalizedDivisor_le_one hz n) (χ.norm_le_one n)
              (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        _ = (⌊x⌋₊ : ℝ) := by simp
        _ ≤ x := Nat.floor_le (by linarith)
    have hlog_le : (Real.log x) ^ A ≤ C := by
      have h1 : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
        Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log (by linarith) hsmall.le) hA.le
      exact h1.trans (le_max_right _ _)
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos A)]
    calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, generalizedDivisor (z : ℂ) n * χ n‖ * (Real.log x) ^ A
        ≤ x * C := mul_le_mul htriv hlog_le (Real.rpow_nonneg hlogx_pos.le _) (by linarith)
      _ = C * x := mul_comm _ _
  push Not at hsmall
  have hx10 : 10 ≤ x := (le_max_left _ _).trans hsmall
  have hx_exp : 2 * Real.exp ((swThreshold c₀ B) ^ 4) ≤ x := (le_max_right _ _).trans hsmall
  set N : ℕ := ⌊x⌋₊
  have hN10 : 10 ≤ N := Nat.le_floor (by exact_mod_cast hx10)
  have hN3 : 3 ≤ N := by omega
  set y : ℝ := (N : ℝ) + 1 / 2
  have hy_ge_half : x / 2 ≤ y := by
    have hfl : x - 1 < (N : ℝ) := Nat.sub_one_lt_floor x
    dsimp only [y]; linarith
  have hy_le_two : y ≤ 2 * x := by
    have hfl : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    dsimp only [y]; linarith
  have hy_pos : 0 < y := by linarith
  set u : ℝ := Real.log y
  have hu_ge : (swThreshold c₀ B) ^ 4 ≤ u := by
    have h1 : Real.exp ((swThreshold c₀ B) ^ 4) ≤ y := by linarith
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have hu_pos : 0 < u := lt_of_lt_of_le (by have := two_le_swThreshold c₀ B; positivity) hu_ge
  have hq_2u : (q : ℝ) ≤ (2 * u) ^ B := by
    have h1 : Real.log x ≤ 2 * u := by
      have h2 : Real.log x ≤ Real.log (2 * y) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul two_ne_zero hy_pos.ne'] at h2
      have h16 : (16 : ℝ) ≤ (swThreshold c₀ B) ^ 4 := by
        have h := pow_le_pow_left₀ zero_le_two (two_le_swThreshold c₀ B) 4
        norm_num at h; exact h
      linarith [Real.log_two_lt_d9]
    exact hqB.trans (Real.rpow_le_rpow hlogx_pos.le h1 hB.le)
  have hlarge := norm_sum_generalizedDivisor_mul_char_large hz hc₀_pos hB hχ hN3 (hc₀ q χ hχ)
    hq_2u hu_ge
  have hu_le_2logx : u ≤ 2 * Real.log x := by
    have h1 : u ≤ Real.log (2 * x) := Real.log_le_log hy_pos hy_le_two
    rw [Real.log_mul two_ne_zero (by linarith)] at h1
    linarith [Real.log_two_lt_d9]
  have hsqrt_u_ge : (1 / 2) * Real.sqrt (Real.log x) ≤ Real.sqrt u := by
    have h1 : (1 / 2) * Real.log x ≤ u := by
      have h2 : Real.log (x / 2) ≤ u := Real.log_le_log (by linarith) hy_ge_half
      rw [Real.log_div (by linarith) two_ne_zero] at h2
      have hlog4 : 2 * Real.log 2 ≤ Real.log x := by
        rw [show (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; norm_num]
        exact Real.log_le_log (by norm_num) (by linarith)
      linarith
    have h2 : ((1 / 2) * Real.sqrt (Real.log x)) ^ 2 ≤ (Real.sqrt u) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hlogx_pos.le, Real.sq_sqrt hu_pos.le]; nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg u) h2
  have hexp_x : Real.exp (-(1 / 25) * c₂ * Real.sqrt u) ≤
      Real.exp (-(c₂ / 50) * Real.sqrt (Real.log x)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hK_x := hK x hx3
  have hpow_split : (Real.log x) ^ (A + 1) = (Real.log x) ^ A * Real.log x := by
    rw [Real.rpow_add hlogx_pos, Real.rpow_one]
  rw [hpow_split, mul_assoc] at hK_x
  have hlog_exp_le : Real.log x * Real.exp (-(c₂ / 50) * Real.sqrt (Real.log x)) ≤
      K / (Real.log x) ^ A :=
    (le_div_iff₀' (Real.rpow_pos_of_pos hlogx_pos A)).mpr hK_x
  have hC_ge : 192 * K ≤ C := le_max_left _ _
  calc ‖∑ n ∈ Finset.Icc 1 N, generalizedDivisor (z : ℂ) n * χ n‖
      ≤ 48 * y * u * Real.exp (-(1 / 25) * c₂ * Real.sqrt u) := hlarge
    _ ≤ 48 * (2 * x) * (2 * Real.log x) * Real.exp (-(c₂ / 50) * Real.sqrt (Real.log x)) := by
        refine mul_le_mul ?_ hexp_x (Real.exp_pos _).le (by positivity)
        exact mul_le_mul (by linarith) hu_le_2logx hu_pos.le (by positivity)
    _ = 192 * x * (Real.log x * Real.exp (-(c₂ / 50) * Real.sqrt (Real.log x))) := by ring
    _ ≤ 192 * x * (K / (Real.log x) ^ A) :=
        mul_le_mul_of_nonneg_left hlog_exp_le (by positivity)
    _ = (192 * K) * x / (Real.log x) ^ A := by ring
    _ ≤ C * x / (Real.log x) ^ A :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_ge (by linarith))
          (Real.rpow_nonneg hlogx_pos.le A)

/-- Proposition `prop:SW`: Siegel–Walfisz bound for character twists of $d_z$,
$\sum_{1 \le n \le x} d_z(n)\,\chi(n) \ll_{z, A, B} x / (\log x)^A$, for real $z$ with
$0 < |z| \le 1$, $A, B > 0$, $q \le (\log x)^B$, and nonprincipal $\chi \bmod q$. -/
theorem prop_SW {z A B : ℝ} :
    0 < |z| → |z| ≤ 1 → 0 < A → 0 < B →
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      3 ≤ x → (q : ℝ) ≤ (Real.log x) ^ B → χ ≠ 1 →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, generalizedDivisor (z : ℂ) n * χ n‖ ≤
        C * x / (Real.log x) ^ A :=
  fun _ hz1 hA hB ↦ prop_SW_of_abs_le_one hz1 hA hB

/-- Proposition `prop:SW` stated directly in terms of `charTwistedSum`. -/
theorem prop_SW_charTwistedSum {z A B : ℝ} (hz0 : 0 < |z|) (hz1 : |z| ≤ 1)
    (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      3 ≤ x → (q : ℝ) ≤ (Real.log x) ^ B → χ ≠ 1 →
      ‖charTwistedSum z χ x‖ ≤ C * x / (Real.log x) ^ A := by
  simpa only [charTwistedSum_def] using prop_SW hz0 hz1 hA hB

end Papers.arxiv_2608_07198
