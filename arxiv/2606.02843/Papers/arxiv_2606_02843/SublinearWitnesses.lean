module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Gábriel, Máté Jánosik, Dávid
   Melján, Benedek Nádor, "The extensible no-$(k(n)+1)$-in-line problem", arXiv:2606.02843v1,
   https://arxiv.org/abs/2606.02843v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2606_02843.SublinearLimiter

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Sublinear Limiters, Corollary 4.4, and Jump-Function Counterexamples

This module establishes the concrete examples, closure properties, sharp corollary bounds, and
negative jump-function checks accompanying Section 4 of `arXiv:2606.02843v1` under standard Lean
axioms:

1. Positive scalar closure `IsSublinearLimiter.const_mul` and verification of `IsSublinearLimiter`
   for power limiters $k(n) = c n^\alpha$ ($c > 0, 0 < \alpha < 1$) and logarithmic limiters
   $k(n) = c \log n$ ($c > 0$).
2. Corollary 4.4: universal lower bounds $H^2 / 4$ for $k(n) = n^\alpha$ (and $c n^\alpha$), and
   the sharper bound $H / 4$ for $k(n) = \log n$ (and $c \log n$) arising from
   $\lim_{n \to \infty} \log \lfloor \lambda n \rfloor / \log n = 1$.
3. Remark 4.2(5): failure of `IsSublinearLimiter` for sequences with persistent multiplicative jumps
   $\liminf_{n \to \infty} k(n) / k(n + 1) \le c < 1$, instantiated concretely on the piecewise-
   constant jump limiter $k(n) = \lfloor (1/c)^m \rfloor$ for $n \in [(1/c)^m, (1/c)^{m+1})$.

## Main declarations

- `Papers.arxiv_2606_02843.IsSublinearLimiter.const_mul`: positive scalar closure.
- `Papers.arxiv_2606_02843.isSublinearLimiter_rpow`,
  `Papers.arxiv_2606_02843.isSublinearLimiter_const_mul_rpow`: power-law sublinear limiters.
- `Papers.arxiv_2606_02843.tendsto_log_floor_div_log_one`,
  `Papers.arxiv_2606_02843.isSublinearLimiter_log`,
  `Papers.arxiv_2606_02843.isSublinearLimiter_const_mul_log`: logarithmic sublinear limiters.
- `Papers.arxiv_2606_02843.exists_noKPlusOneInLine_rpow_density_ge_of_le`,
  `Papers.arxiv_2606_02843.exists_noKPlusOneInLine_rpow_density_ge`,
  `Papers.arxiv_2606_02843.exists_noKPlusOneInLine_const_mul_rpow_density_ge`,
  `Papers.arxiv_2606_02843.liminf_div_four_mul_log_floor_ge`,
  `Papers.arxiv_2606_02843.exists_noKPlusOneInLine_log_density_ge_div_four_of_le`,
  `Papers.arxiv_2606_02843.exists_noKPlusOneInLine_log_density_ge_div_four`,
  `Papers.arxiv_2606_02843.exists_noKPlusOneInLine_const_mul_log_density_ge_div_four`:
  Corollary 4.4 lower bounds for $n^\alpha$ and $\log n$.
- `Papers.arxiv_2606_02843.not_isSublinearLimiter_of_frequently_div_le`,
  `Papers.arxiv_2606_02843.jumpLimiter`,
  `Papers.arxiv_2606_02843.not_isSublinearLimiter_jumpLimiter`: Remark 4.2(5) jump-function
  exclusion.

## Source correspondence

- `toarxiv.tex` (`arXiv:2606.02843v1`):
  - Section 4 introduction (line 1084): `isSublinearLimiter_const_mul_rpow`,
    `isSublinearLimiter_const_mul_log`.
  - Remark 4.2(5) (lines 1115 and 1080): `not_isSublinearLimiter_of_frequently_div_le`,
    `jumpLimiter`, `not_isSublinearLimiter_jumpLimiter`.
  - Corollary 4.4 (lines 1273–1280): `exists_noKPlusOneInLine_rpow_density_ge`,
    `liminf_div_four_mul_log_floor_ge`, `exists_noKPlusOneInLine_log_density_ge_div_four`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_02843

open Filter Finset Set
open scoped Asymptotics Topology

private lemma coe_le_liminf_of_tendsto {f : ℕ → ℝ} {L c : ℝ}
    (hf : Filter.Tendsto f Filter.atTop (𝓝 L)) (hc : c ≤ L) :
    (c : EReal) ≤ Filter.liminf (fun n : ℕ ↦ ((f n : ℝ) : EReal)) Filter.atTop := by
  rw [le_liminf_iff]
  intro y hy
  induction y with
  | bot => exact Filter.Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact absurd hy (not_lt_of_ge le_top)
  | coe y' =>
    have hy' : y' < L := (EReal.coe_lt_coe_iff.mp hy).trans_le hc
    exact (hf.eventually (Ioi_mem_nhds hy')).mono fun _ h ↦ EReal.coe_lt_coe_iff.mpr h

private lemma coe_le_liminf_of_eventually {f : ℕ → ℝ} {c : ℝ}
    (hf : ∀ᶠ n : ℕ in Filter.atTop, c ≤ f n) :
    (c : EReal) ≤ Filter.liminf (fun n : ℕ ↦ ((f n : ℝ) : EReal)) Filter.atTop := by
  rw [le_liminf_iff]
  intro y hy
  induction y with
  | bot => exact Filter.Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact absurd hy (not_lt_of_ge le_top)
  | coe y' =>
    have hy' : y' < c := EReal.coe_lt_coe_iff.mp hy
    exact hf.mono fun _ h ↦ EReal.coe_lt_coe_iff.mpr (hy'.trans_le h)

private lemma not_bddAbove_of_tendsto_atTop {k : ℕ → ℝ}
    (hk : Filter.Tendsto k Filter.atTop Filter.atTop) :
    ¬ BddAbove (k '' Set.Ici 1) := by
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := ((Filter.tendsto_atTop.mp hk (B + 1)).and
    (Filter.eventually_ge_atTop 1)).exists
  have hle := hB ⟨n, hn.2, rfl⟩
  linarith

private lemma tendsto_mul_floor_atTop' {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ ↦ ⌊c * (n : ℝ)⌋₊) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨⌈(B : ℝ) / c⌉₊, fun n hn ↦ ?_⟩
  exact Nat.le_floor ((div_le_iff₀' hc).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)))

private lemma tendsto_floor_mul_div_nat {lam : ℝ} (hlam : 0 < lam) :
    Filter.Tendsto (fun n : ℕ ↦ (⌊lam * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) Filter.atTop (𝓝 lam) := by
  have hlo :
      Filter.Tendsto (fun n : ℕ ↦ lam - 1 / (n : ℝ)) Filter.atTop (𝓝 lam) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [le_div_iff₀ hn_pos]
    have hfl := Nat.sub_one_lt_floor (lam * (n : ℝ))
    linarith [show (lam - 1 / (n : ℝ)) * (n : ℝ) = lam * (n : ℝ) - 1 by
      field_simp [hn_pos.ne']]
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    exact (div_le_iff₀ hn_pos).mpr (Nat.floor_le (by positivity))

/-! ### Positive Scalar Closure and Power-Law Limiters -/

/-- Positive scalar multiples preserve `IsSublinearLimiter`. -/
theorem IsSublinearLimiter.const_mul {k : ℕ → ℝ} (hk : IsSublinearLimiter k)
    {c : ℝ} (hc : 0 < c) :
    IsSublinearLimiter (fun n : ℕ ↦ c * k n) := by
  obtain ⟨hk_nonneg, hk_o, hk_unb, hk_mono, hk_sublin1, hk_sublin5⟩ :=
    isSublinearLimiter_iff.mp hk
  rw [isSublinearLimiter_iff]
  refine ⟨fun n hn ↦ mul_nonneg hc.le (hk_nonneg hn), hk_o.const_mul_left c, ?_, ?_, ?_, ?_⟩
  · rintro ⟨B, hB⟩
    apply hk_unb
    refine ⟨B / c, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact (le_div_iff₀' hc).mpr (hB ⟨n, hn, rfl⟩)
  · rw [monotoneOnPosNat_iff]
    intro m n hm hmn
    exact mul_le_mul_of_nonneg_left ((monotoneOnPosNat_iff.mp hk_mono) hm hmn) hc.le
  · convert hk_sublin1 using 4 with n
    have hsum : (∑ i ∈ Finset.Icc 1 n, 2 * (c * k i)) = c * ∑ i ∈ Finset.Icc 1 n, 2 * k i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, show (n : ℝ) * (c * k n) = c * ((n : ℝ) * k n) by ring,
      mul_div_mul_left _ _ hc.ne']
  · intro lam hlam
    convert hk_sublin5 lam hlam using 4 with n
    by_cases hfl : ⌊lam * (n : ℝ)⌋₊ = 0
    · simp [hfl]
    · simp only [hfl, ↓reduceIte, mul_div_mul_left _ _ hc.ne']

private lemma integral_rpow_le_sum {α : ℝ} (hα : 0 ≤ α) :
    ∀ n : ℕ, ∫ x in (0 : ℝ)..(n : ℝ), x ^ α ≤ ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ α
  | 0 => by simp
  | m + 1 => by
    have hint1 : IntervalIntegrable (fun x : ℝ ↦ x ^ α) MeasureTheory.volume 0 (m : ℝ) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hint2 :
        IntervalIntegrable (fun x : ℝ ↦ x ^ α) MeasureTheory.volume (m : ℝ) ((m + 1 : ℕ) : ℝ) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hstep :
        ∫ x in (m : ℝ)..((m + 1 : ℕ) : ℝ), x ^ α ≤
          ∫ _x in (m : ℝ)..((m + 1 : ℕ) : ℝ), ((m + 1 : ℕ) : ℝ) ^ α := by
      refine intervalIntegral.integral_mono_on hm_le hint2 intervalIntegrable_const fun x hx ↦ ?_
      exact Real.rpow_le_rpow (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]) hx.2 hα
    have hconst :
        ∫ _x in (m : ℝ)..((m + 1 : ℕ) : ℝ), ((m + 1 : ℕ) : ℝ) ^ α = ((m + 1 : ℕ) : ℝ) ^ α := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have : ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 := by push_cast; ring
      rw [this, one_mul]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ← hsplit]
    linarith [integral_rpow_le_sum hα m]

/-- Power-law limiters $k(n) = n^\alpha$ ($0 < \alpha < 1$) are sublinear limiters. -/
theorem isSublinearLimiter_rpow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsSublinearLimiter (fun n : ℕ ↦ (n : ℝ) ^ α) := by
  have htend_top : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop
  rw [isSublinearLimiter_iff]
  refine ⟨fun n _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) α, ?_,
    not_bddAbove_of_tendsto_atTop htend_top, ?_, ?_, ?_⟩
  · have hratio :
        Filter.Tendsto (fun x : ℝ ↦ x ^ α / x) Filter.atTop (𝓝 0) := by
      refine (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [show -(1 - α) = α - 1 by ring, Real.rpow_sub hx, Real.rpow_one]
    have ho_real : (fun x : ℝ ↦ x ^ α) =o[Filter.atTop] id :=
      Asymptotics.isLittleO_of_tendsto
        (fun x hx ↦ by dsimp at hx; simp [hx, Real.zero_rpow hα0.ne']) hratio
    exact ho_real.comp_tendsto tendsto_natCast_atTop_atTop
  · rw [monotoneOnPosNat_iff]
    intro m n _ hmn
    exact Real.rpow_le_rpow (Nat.cast_nonneg m) (Nat.cast_le.mpr hmn) hα0.le
  · change ((1 : ℝ) : EReal) ≤ _
    refine coe_le_liminf_of_eventually ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hint_val :
        ∫ x in (0 : ℝ)..(n : ℝ), x ^ α = (n : ℝ) ^ (α + 1) / (α + 1) := by
      rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
    have hpow_eq : (n : ℝ) ^ (α + 1) = (n : ℝ) * (n : ℝ) ^ α := by
      rw [Real.rpow_add hn_pos, Real.rpow_one, mul_comm]
    have hsum_lb :
        2 * ((n : ℝ) * (n : ℝ) ^ α / (α + 1)) ≤ ∑ i ∈ Finset.Icc 1 n, 2 * (i : ℝ) ^ α := by
      have h_int_lb := integral_rpow_le_sum hα0.le n
      rw [hint_val, hpow_eq] at h_int_lb
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h_int_lb (by norm_num)
    have hden_pos : 0 < (n : ℝ) * (n : ℝ) ^ α := mul_pos hn_pos (Real.rpow_pos_of_pos hn_pos α)
    have hdiv_ge : 2 / (α + 1) ≤ (∑ i ∈ Finset.Icc 1 n, 2 * (i : ℝ) ^ α) /
        ((n : ℝ) * (n : ℝ) ^ α) := by
      rw [le_div_iff₀ hden_pos]
      calc
        2 / (α + 1) * ((n : ℝ) * (n : ℝ) ^ α) = 2 * ((n : ℝ) * (n : ℝ) ^ α / (α + 1)) := by
          ring
        _ ≤ ∑ i ∈ Finset.Icc 1 n, 2 * (i : ℝ) ^ α := hsum_lb
    have h2_ge : (1 : ℝ) ≤ 2 / (α + 1) := (le_div_iff₀ (by linarith)).mpr (by linarith)
    exact h2_ge.trans hdiv_ge
  · intro lam hlam
    rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
    · exact coe_le_liminf_of_eventually (Filter.Eventually.of_forall fun _ ↦ by positivity)
    · have htend_div := tendsto_floor_mul_div_nat hlam_pos
      have htend_rpow :
          Filter.Tendsto (fun n : ℕ ↦ ((⌊lam * (n : ℝ)⌋₊ : ℝ) / (n : ℝ)) ^ α)
            Filter.atTop (𝓝 (lam ^ α)) :=
        (Real.continuousAt_rpow_const lam α (Or.inl hlam_pos.ne')).tendsto.comp htend_div
      have hlim_ge : lam ≤ lam ^ α := by
        simpa using Real.rpow_le_rpow_of_exponent_ge hlam_pos hlam.2 hα1.le
      refine (coe_le_liminf_of_tendsto htend_rpow hlim_ge).trans_eq ?_
      refine Filter.liminf_congr ?_
      filter_upwards [(tendsto_mul_floor_atTop' hlam_pos).eventually_ge_atTop 1,
        Filter.eventually_ge_atTop 1] with n hfl1 hn1
      have hfl0 : ⌊lam * (n : ℝ)⌋₊ ≠ 0 := by omega
      simp only [hfl0, ↓reduceIte, Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

/-- Scaled power-law limiters $k(n) = c n^\alpha$ ($c > 0$, $0 < \alpha < 1$) are sublinear
limiters. -/
theorem isSublinearLimiter_const_mul_rpow {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) :
    IsSublinearLimiter (fun n : ℕ ↦ c * (n : ℝ) ^ α) :=
  (isSublinearLimiter_rpow hα0 hα1).const_mul hc

/-! ### Logarithmic Limiters -/

private lemma integral_log_le_sum :
    ∀ n : ℕ, 1 ≤ n → ∫ x in (1 : ℝ)..(n : ℝ), Real.log x ≤ ∑ i ∈ Finset.Icc 1 n, Real.log (i : ℝ)
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | m + 2, _ => by
    have hint1 : IntervalIntegrable Real.log MeasureTheory.volume 1 ((m + 1 : ℕ) : ℝ) :=
      intervalIntegral.intervalIntegrable_log'
    have hint2 :
        IntervalIntegrable Real.log MeasureTheory.volume ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ) :=
      intervalIntegral.intervalIntegrable_log'
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hm_le : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith
    have hstep :
        ∫ x in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ), Real.log x ≤
          ∫ _x in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ), Real.log ((m + 2 : ℕ) : ℝ) := by
      refine intervalIntegral.integral_mono_on hm_le hint2 intervalIntegrable_const fun x hx ↦ ?_
      have hx_pos : 0 < x := by
        have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
        linarith [hx.1]
      exact Real.log_le_log hx_pos hx.2
    have hconst :
        ∫ _x in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ), Real.log ((m + 2 : ℕ) : ℝ) =
          Real.log ((m + 2 : ℕ) : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have : ((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
      rw [this, one_mul]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 2), ← hsplit]
    linarith [integral_log_le_sum (m + 1) (by omega)]

/-- For every $\lambda > 0$, $\lim_{n \to \infty} \log(\lfloor \lambda n \rfloor) / \log n = 1$. -/
theorem tendsto_log_floor_div_log_one {lam : ℝ} (hlam : 0 < lam) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (⌊lam * (n : ℝ)⌋₊ : ℝ) / Real.log (n : ℝ))
      Filter.atTop (𝓝 1) := by
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htend_const_div : ∀ C : ℝ,
      Filter.Tendsto (fun n : ℕ ↦ 1 + C / Real.log (n : ℝ)) Filter.atTop (𝓝 1) := by
    intro C
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlog_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (htend_const_div (Real.log (lam / 2)))
    (htend_const_div (Real.log lam)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2,
      Filter.eventually_ge_atTop ⌈1 / (lam / 2)⌉₊] with n hn2 hnbig
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hmul1 : 1 ≤ (lam / 2) * (n : ℝ) :=
      (div_le_iff₀' (by positivity : 0 < lam / 2)).mp
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr hnbig))
    have hfl_ge : (lam / 2) * (n : ℝ) ≤ (⌊lam * (n : ℝ)⌋₊ : ℝ) := by
      have := Nat.sub_one_lt_floor (lam * (n : ℝ))
      linarith
    have hlog_le : Real.log ((lam / 2) * (n : ℝ)) ≤ Real.log (⌊lam * (n : ℝ)⌋₊ : ℝ) :=
      Real.log_le_log (by linarith) hfl_ge
    rw [Real.log_mul (by positivity) hn_pos.ne'] at hlog_le
    rw [show 1 + Real.log (lam / 2) / Real.log (n : ℝ) =
        (Real.log (n : ℝ) + Real.log (lam / 2)) / Real.log (n : ℝ) by field_simp [hlog_pos.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le
  · filter_upwards [Filter.eventually_ge_atTop 2,
      (tendsto_mul_floor_atTop' hlam).eventually_ge_atTop 1] with n hn2 hfl1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hfl_pos : (0 : ℝ) < (⌊lam * (n : ℝ)⌋₊ : ℝ) := by exact_mod_cast hfl1
    have hlog_le : Real.log (⌊lam * (n : ℝ)⌋₊ : ℝ) ≤ Real.log (lam * (n : ℝ)) :=
      Real.log_le_log hfl_pos (Nat.floor_le (by positivity))
    rw [Real.log_mul hlam.ne' hn_pos.ne'] at hlog_le
    rw [show 1 + Real.log lam / Real.log (n : ℝ) =
        (Real.log (n : ℝ) + Real.log lam) / Real.log (n : ℝ) by field_simp [hlog_pos.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hlog_pos.le

/-- The logarithmic limiter $k(n) = \log n$ is a sublinear limiter. -/
theorem isSublinearLimiter_log :
    IsSublinearLimiter (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  rw [isSublinearLimiter_iff]
  refine ⟨fun n hn ↦ Real.log_nonneg (by exact_mod_cast hn),
    Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop,
    not_bddAbove_of_tendsto_atTop hlog_top, ?_, ?_, ?_⟩
  · rw [monotoneOnPosNat_iff]
    intro m n hm hmn
    exact Real.log_le_log (by positivity) (Nat.cast_le.mpr hmn)
  · change ((1 : ℝ) : EReal) ≤ _
    refine coe_le_liminf_of_eventually ?_
    filter_upwards [Filter.eventually_ge_atTop 2, hlog_top.eventually_ge_atTop 2] with n hn2 hlog2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hint_eq :
        ∫ x in (1 : ℝ)..(n : ℝ), Real.log x = (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 := by
      rw [integral_log, Real.log_one, mul_zero, sub_zero]
    have hsum_lb :
        2 * ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1) ≤
          ∑ i ∈ Finset.Icc 1 n, 2 * Real.log (i : ℝ) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hint_eq ▸ integral_log_le_sum n (by omega)) (by norm_num)
    have hden_pos : 0 < (n : ℝ) * Real.log (n : ℝ) := mul_pos hn_pos hlog_pos
    refine (le_div_iff₀ hden_pos).mpr ?_
    have h2_ge : (n : ℝ) * Real.log (n : ℝ) ≤ 2 * ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1) := by
      have hmul : 2 * (n : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
      linarith
    rw [one_mul]
    exact h2_ge.trans hsum_lb
  · intro lam hlam
    rcases eq_or_lt_of_le hlam.1 with rfl | hlam_pos
    · refine coe_le_liminf_of_eventually (Filter.Eventually.of_forall fun n ↦ ?_)
      simp
    · have htend1 := tendsto_log_floor_div_log_one hlam_pos
      refine (coe_le_liminf_of_tendsto htend1 hlam.2).trans_eq (Filter.liminf_congr ?_)
      filter_upwards [(tendsto_mul_floor_atTop' hlam_pos).eventually_ge_atTop 1] with n hfl1
      have hfl0 : ⌊lam * (n : ℝ)⌋₊ ≠ 0 := by omega
      simp [hfl0]

/-- Scaled logarithmic limiters $k(n) = c \log n$ ($c > 0$) are sublinear limiters. -/
theorem isSublinearLimiter_const_mul_log {c : ℝ} (hc : 0 < c) :
    IsSublinearLimiter (fun n : ℕ ↦ c * Real.log (n : ℝ)) :=
  isSublinearLimiter_log.const_mul hc

/-! ### Corollary 4.4: Bounds for $n^\alpha$ and $\log n$ -/

/-- Universal density lower bound $H^2 / 4$ for the power-law sublinear limiter
$k(n) = n^\alpha$ ($0 < \alpha < 1$), assuming $\liminf |L \cap [1, n]^2| / (2n) \ge H > 0$. -/
theorem exists_noKPlusOneInLine_rpow_density_ge_of_le
    {L : Set (ℤ × ℤ)} (hL : NoThreeInLine L) {H : ℝ} (hH : 0 < H)
    (hHL : (H : EReal) ≤ pointSetDensity L (fun _ ↦ 2))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ S : Set (ℤ × ℤ), IsPositiveQuadrant S ∧
      IsNoKPlusOneInLine S (fun n : ℕ ↦ (n : ℝ) ^ α) ∧
      ((H ^ 2 / 4 : ℝ) : EReal) ≤ pointSetDensity S (fun n : ℕ ↦ (n : ℝ) ^ α) :=
  exists_noKPlusOneInLine_of_noThreeInLine_of_le hL hH hHL (isSublinearLimiter_rpow hα0 hα1)

/-- Exact-density universal lower bound $H^2 / 4$ for $k(n) = n^\alpha$ ($0 < \alpha < 1$) when
$\liminf |L \cap [1, n]^2| / (2n) = H > 0$. -/
theorem exists_noKPlusOneInLine_rpow_density_ge
    {L : Set (ℤ × ℤ)} (hL : NoThreeInLine L) {H : ℝ} (hH : 0 < H)
    (hHL : pointSetDensity L (fun _ ↦ 2) = (H : EReal))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ S : Set (ℤ × ℤ), IsPositiveQuadrant S ∧
      IsNoKPlusOneInLine S (fun n : ℕ ↦ (n : ℝ) ^ α) ∧
      ((H ^ 2 / 4 : ℝ) : EReal) ≤ pointSetDensity S (fun n : ℕ ↦ (n : ℝ) ^ α) :=
  exists_noKPlusOneInLine_rpow_density_ge_of_le hL hH hHL.ge hα0 hα1

/-- Universal density lower bound $H^2 / 4$ for scaled power-law sublinear limiters
$k(n) = c n^\alpha$ ($c > 0$, $0 < \alpha < 1$). -/
theorem exists_noKPlusOneInLine_const_mul_rpow_density_ge
    {L : Set (ℤ × ℤ)} (hL : NoThreeInLine L) {H : ℝ} (hH : 0 < H)
    (hHL : (H : EReal) ≤ pointSetDensity L (fun _ ↦ 2))
    {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ S : Set (ℤ × ℤ), IsPositiveQuadrant S ∧
      IsNoKPlusOneInLine S (fun n : ℕ ↦ c * (n : ℝ) ^ α) ∧
      ((H ^ 2 / 4 : ℝ) : EReal) ≤ pointSetDensity S (fun n : ℕ ↦ c * (n : ℝ) ^ α) :=
  exists_noKPlusOneInLine_of_noThreeInLine_of_le hL hH hHL
    (isSublinearLimiter_const_mul_rpow hc hα0 hα1)

/-- Intermediate logarithmic limit: for every $H > 0$,
$\liminf_{n \to \infty} \frac{H}{4} \frac{\log \lfloor H n \rfloor}{\log n} \ge \frac{H}{4}$
(with numerator $0$ when $\lfloor H n \rfloor = 0$). -/
theorem liminf_div_four_mul_log_floor_ge {H : ℝ} (hH : 0 < H) :
    ((H / 4 : ℝ) : EReal) ≤
      Filter.liminf
        (fun n : ℕ ↦
          (((H / 4 *
              ((if ⌊H * (n : ℝ)⌋₊ = 0 then (0 : ℝ) else Real.log (⌊H * (n : ℝ)⌋₊ : ℝ)) /
                Real.log (n : ℝ)) : ℝ) : EReal)))
        Filter.atTop := by
  have htend :
      Filter.Tendsto
        (fun n : ℕ ↦ (H / 4) * (Real.log (⌊H * (n : ℝ)⌋₊ : ℝ) / Real.log (n : ℝ)))
        Filter.atTop (𝓝 (H / 4)) := by
    simpa using tendsto_const_nhds.mul (tendsto_log_floor_div_log_one hH)
  refine (coe_le_liminf_of_tendsto htend le_rfl).trans_eq (Filter.liminf_congr ?_)
  filter_upwards [(tendsto_mul_floor_atTop' hH).eventually_ge_atTop 1] with n hfl1
  have hfl0 : ⌊H * (n : ℝ)⌋₊ ≠ 0 := by omega
  simp [hfl0]

/-- Universal density lower bound $H / 4$ for $k(n) = \log n$ when
$\liminf |L \cap [1, n]^2| / (2n) \ge H > 0$. -/
theorem exists_noKPlusOneInLine_log_density_ge_div_four_of_le
    {L : Set (ℤ × ℤ)} (hL : NoThreeInLine L) {H : ℝ} (hH : 0 < H)
    (hHL : (H : EReal) ≤ pointSetDensity L (fun _ ↦ 2)) :
    ∃ S : Set (ℤ × ℤ), IsPositiveQuadrant S ∧
      IsNoKPlusOneInLine S (fun n : ℕ ↦ Real.log (n : ℝ)) ∧
      ((H / 4 : ℝ) : EReal) ≤ pointSetDensity S (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  refine exists_noKPlusOneInLine_of_noThreeInLine_of_liminf_ge hL hH hHL isSublinearLimiter_log
    (ρ := fun _ ↦ 1) ?_ ?_
  · intro lam hlam
    refine (coe_le_liminf_of_tendsto (tendsto_log_floor_div_log_one hlam.1) le_rfl).trans_eq
      (Filter.liminf_congr ?_)
    filter_upwards [(tendsto_mul_floor_atTop' hlam.1).eventually_ge_atTop 1] with n hfl1
    have hfl0 : ⌊lam * (n : ℝ)⌋₊ ≠ 0 := by omega
    simp [hfl0]
  · intro d hd
    by_cases hd0 : d ≤ 0
    · exact ⟨1 / 2, by norm_num, by norm_num, hd0.trans (by positivity)⟩
    · have hA_pos : 0 < H / 4 := by positivity
      have hq_pos : 0 < d / (H / 4) := div_pos (lt_of_not_ge hd0) hA_pos
      have hq_lt : d / (H / 4) < 1 := (div_lt_one hA_pos).mpr hd
      refine ⟨(1 - d / (H / 4)) / 2, by linarith, by linarith, ?_⟩
      have hle : d / (H / 4) ≤ 1 - (1 - d / (H / 4)) / 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hle hA_pos.le
      rw [div_mul_cancel₀ d hA_pos.ne'] at hmul
      linarith [show (1 - (1 - d / (H / 4)) / 2) * (H / 4) =
        (1 - (1 - d / (H / 4)) / 2) * H / 4 * 1 by ring]

/-- Exact-density universal lower bound $H / 4$ for $k(n) = \log n$ when
$\liminf |L \cap [1, n]^2| / (2n) = H > 0$. -/
theorem exists_noKPlusOneInLine_log_density_ge_div_four
    {L : Set (ℤ × ℤ)} (hL : NoThreeInLine L) {H : ℝ} (hH : 0 < H)
    (hHL : pointSetDensity L (fun _ ↦ 2) = (H : EReal)) :
    ∃ S : Set (ℤ × ℤ), IsPositiveQuadrant S ∧
      IsNoKPlusOneInLine S (fun n : ℕ ↦ Real.log (n : ℝ)) ∧
      ((H / 4 : ℝ) : EReal) ≤ pointSetDensity S (fun n : ℕ ↦ Real.log (n : ℝ)) :=
  exists_noKPlusOneInLine_log_density_ge_div_four_of_le hL hH hHL.ge

/-- Universal density lower bound $H / 4$ for scaled logarithmic limiters $k(n) = c \log n$
($c > 0$). -/
theorem exists_noKPlusOneInLine_const_mul_log_density_ge_div_four
    {L : Set (ℤ × ℤ)} (hL : NoThreeInLine L) {H : ℝ} (hH : 0 < H)
    (hHL : (H : EReal) ≤ pointSetDensity L (fun _ ↦ 2))
    {c : ℝ} (hc : 0 < c) :
    ∃ S : Set (ℤ × ℤ), IsPositiveQuadrant S ∧
      IsNoKPlusOneInLine S (fun n : ℕ ↦ c * Real.log (n : ℝ)) ∧
      ((H / 4 : ℝ) : EReal) ≤ pointSetDensity S (fun n : ℕ ↦ c * Real.log (n : ℝ)) := by
  refine exists_noKPlusOneInLine_of_noThreeInLine_of_liminf_ge hL hH hHL
    (isSublinearLimiter_const_mul_log hc) (ρ := fun _ ↦ 1) ?_ ?_
  · intro lam hlam
    refine (coe_le_liminf_of_tendsto (tendsto_log_floor_div_log_one hlam.1) le_rfl).trans_eq
      (Filter.liminf_congr ?_)
    filter_upwards [(tendsto_mul_floor_atTop' hlam.1).eventually_ge_atTop 1] with n hfl1
    have hfl0 : ⌊lam * (n : ℝ)⌋₊ ≠ 0 := by omega
    simp only [hfl0, ↓reduceIte, mul_div_mul_left _ _ hc.ne']
  · intro d hd
    by_cases hd0 : d ≤ 0
    · exact ⟨1 / 2, by norm_num, by norm_num, hd0.trans (by positivity)⟩
    · have hA_pos : 0 < H / 4 := by positivity
      have hq_pos : 0 < d / (H / 4) := div_pos (lt_of_not_ge hd0) hA_pos
      have hq_lt : d / (H / 4) < 1 := (div_lt_one hA_pos).mpr hd
      refine ⟨(1 - d / (H / 4)) / 2, by linarith, by linarith, ?_⟩
      have hle : d / (H / 4) ≤ 1 - (1 - d / (H / 4)) / 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_right hle hA_pos.le
      rw [div_mul_cancel₀ d hA_pos.ne'] at hmul
      linarith [show (1 - (1 - d / (H / 4)) / 2) * (H / 4) =
        (1 - (1 - d / (H / 4)) / 2) * H / 4 * 1 by ring]

/-! ### Remark 4.2(5): Jump-Function Failure of Axiom (5) -/

/-- Any function $k : \mathbb{N} \to \mathbb{R}$ with persistent multiplicative jumps
$\exists^\infty n,\, k(n) / k(n + 1) \le c < 1$ fails `IsSublinearLimiter` (via the tail-ratio
condition at $\lambda = (\max c 0 + 1) / 2$). -/
theorem not_isSublinearLimiter_of_frequently_div_le {k : ℕ → ℝ} {c : ℝ} (hc : c < 1)
    (hf : ∃ᶠ n : ℕ in Filter.atTop, k n / k (n + 1) ≤ c) :
    ¬ IsSublinearLimiter k := by
  intro hk
  obtain ⟨_hk_nonneg, _hk_o, _hk_unb, hk_mono, _hk_sublin1, hk_sublin5⟩ :=
    isSublinearLimiter_iff.mp hk
  have hk_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < k n := hk.tendsto_atTop.eventually_gt_atTop 0
  let lam : ℝ := (max c 0 + 1) / 2
  have hlam0 : 0 < lam := by
    have : 0 ≤ max c 0 := le_max_right c 0
    dsimp [lam]; linarith
  have hlam1 : lam < 1 := by
    have : max c 0 < 1 := max_lt hc zero_lt_one
    dsimp [lam]; linarith
  have hc_lt_lam : c < lam := by
    have : c ≤ max c 0 := le_max_left c 0
    dsimp [lam]; linarith
  have hsub5 := hk_sublin5 lam ⟨hlam0.le, hlam1.le⟩
  have hev_gt : ∀ᶠ N : ℕ in Filter.atTop,
      c < (if ⌊lam * (N : ℝ)⌋₊ = 0 then (0 : ℝ) else k ⌊lam * (N : ℝ)⌋₊) / k N :=
    (eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.mpr hc_lt_lam).trans_le hsub5)).mono
      fun _ h ↦ EReal.coe_lt_coe_iff.mp h
  have hsucc_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < k (n + 1) :=
    (Filter.tendsto_add_atTop_nat 1).eventually hk_pos
  have hsucc_gt : ∀ᶠ n : ℕ in Filter.atTop,
      c < (if ⌊lam * ((n + 1 : ℕ) : ℝ)⌋₊ = 0 then (0 : ℝ) else k ⌊lam * ((n + 1 : ℕ) : ℝ)⌋₊) /
        k (n + 1) :=
    (Filter.tendsto_add_atTop_nat 1).eventually hev_gt
  have hfl1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ ⌊lam * ((n + 1 : ℕ) : ℝ)⌋₊ :=
    (Filter.tendsto_add_atTop_nat 1).eventually
      ((tendsto_mul_floor_atTop' hlam0).eventually_ge_atTop 1)
  obtain ⟨n, hn_div, hfl_ge1, hkn1_pos, hgt⟩ :=
    (hf.and_eventually (hfl1.and (hsucc_pos.and hsucc_gt))).exists
  have hfl_ne : ⌊lam * ((n + 1 : ℕ) : ℝ)⌋₊ ≠ 0 := by omega
  have hfl_le_n : ⌊lam * ((n + 1 : ℕ) : ℝ)⌋₊ ≤ n := by
    have hlt : lam * ((n + 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) :=
      mul_lt_of_lt_one_left (by positivity) hlam1
    have hfl_lt := (Nat.floor_lt (by positivity)).mpr hlt
    omega
  have hk_le : k ⌊lam * ((n + 1 : ℕ) : ℝ)⌋₊ ≤ k n :=
    (monotoneOnPosNat_iff.mp hk_mono) hfl_ge1 hfl_le_n
  simp only [hfl_ne, ↓reduceIte] at hgt
  have hratio_le : k ⌊lam * ((n + 1 : ℕ) : ℝ)⌋₊ / k (n + 1) ≤ k n / k (n + 1) :=
    div_le_div_of_nonneg_right hk_le hkn1_pos.le
  linarith

/-- Piecewise-constant jump limiter $k(n) = \lfloor (1/c)^m \rfloor$ on
$[(1/c)^m, (1/c)^{m+1})$. -/
@[nolint defsWithUnderscore]
noncomputable def jumpLimiter (c : ℝ) (n : ℕ) : ℝ :=
  (⌊(1 / c) ^ ⌊Real.log (n : ℝ) / Real.log (1 / c)⌋₊⌋₊ : ℝ)

lemma jumpLimiter_def (c : ℝ) (n : ℕ) :
    jumpLimiter c n = (⌊(1 / c) ^ ⌊Real.log (n : ℝ) / Real.log (1 / c)⌋₊⌋₊ : ℝ) := by
  rfl

private lemma floor_log_div_eq_of_pow_le_lt {r : ℝ} (hr : 1 < r) {n m : ℕ}
    (hlo : r ^ m ≤ (n : ℝ)) (hhi : (n : ℝ) < r ^ (m + 1)) :
    ⌊Real.log (n : ℝ) / Real.log r⌋₊ = m := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := (pow_pos hr0 m).trans_le hlo
  have hlog_lo : (m : ℝ) * Real.log r ≤ Real.log (n : ℝ) := by
    have := Real.log_le_log (pow_pos hr0 m) hlo
    rwa [Real.log_pow] at this
  have hlog_hi : Real.log (n : ℝ) < ((m + 1 : ℕ) : ℝ) * Real.log r := by
    have := Real.log_lt_log hn_pos hhi
    rwa [Real.log_pow] at this
  have hdiv_lo : (m : ℝ) ≤ Real.log (n : ℝ) / Real.log r := (le_div_iff₀ hlogr).mpr hlog_lo
  have hdiv_hi : Real.log (n : ℝ) / Real.log r < (m : ℝ) + 1 := by
    rw [div_lt_iff₀ hlogr]
    push_cast at hlog_hi
    exact hlog_hi
  exact Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) hdiv_lo) |>.mpr ⟨hdiv_lo, hdiv_hi⟩

/-- For every $c \in (0, 1)$, the jump function `jumpLimiter c` is not a sublinear limiter. -/
theorem not_isSublinearLimiter_jumpLimiter {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ¬ IsSublinearLimiter (jumpLimiter c) := by
  refine not_isSublinearLimiter_of_frequently_div_le (c := (c + 1) / 2) (by linarith) ?_
  let r : ℝ := 1 / c
  have hr1 : 1 < r := one_lt_one_div hc0 hc1
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hr_atTop : Filter.Tendsto (fun m : ℕ ↦ r ^ m) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hr1
  have hcoeff : 0 < (1 - c) / (2 * c) := div_pos (by linarith) (by positivity)
  rw [Filter.frequently_atTop]
  intro N₀
  obtain ⟨m, hm1, hm2, hm3⟩ :=
    ((hr_atTop.eventually_ge_atTop ((N₀ : ℝ) + 2)).and
      ((hr_atTop.eventually_ge_atTop (1 / (r - 1))).and
        (hr_atTop.eventually_ge_atTop (((c + 1) / 2) / ((1 - c) / (2 * c)))))).exists
  let N : ℕ := ⌈r ^ (m + 1)⌉₊
  have hN_ge : r ^ (m + 1) ≤ (N : ℝ) := Nat.le_ceil _
  have hN_lt : (N : ℝ) < r ^ (m + 1) + 1 := Nat.ceil_lt_add_one (pow_nonneg hr0.le _)
  have hr_sub_m : 1 ≤ r ^ m * (r - 1) := by
    have := mul_le_mul_of_nonneg_right hm2 (by linarith : 0 ≤ r - 1)
    rwa [div_mul_cancel₀ _ (by linarith : r - 1 ≠ 0)] at this
  have hpow_step : r ^ m + 1 ≤ r ^ (m + 1) := by
    have : r ^ (m + 1) - r ^ m = r ^ m * (r - 1) := by ring
    linarith
  have hm_ge2 : 2 ≤ r ^ m := by linarith
  have hN_ge2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ (N : ℝ) := by linarith [show r ^ m ≤ r ^ (m + 1) by linarith]
    exact_mod_cast this
  have hN_succ : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
  have hN_sub_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    have := congrArg (Nat.cast (R := ℝ)) hN_succ
    push_cast at this; linarith
  refine ⟨N - 1, ?_, ?_⟩
  · exact_mod_cast (by linarith : (N₀ : ℝ) ≤ ((N - 1 : ℕ) : ℝ))
  · rw [hN_succ]
    have hn_lo : r ^ m ≤ ((N - 1 : ℕ) : ℝ) := by linarith
    have hn_hi : ((N - 1 : ℕ) : ℝ) < r ^ (m + 1) := by linarith
    have hN_hi : (N : ℝ) < r ^ (m + 2) := by
      have hpow2 : r ^ (m + 1) + 1 ≤ r ^ (m + 2) := by
        have : r ^ (m + 2) - r ^ (m + 1) = r * (r ^ (m + 1) - r ^ m) := by ring
        have h1 : 1 ≤ r * (r ^ (m + 1) - r ^ m) := by nlinarith
        linarith
      linarith
    have hidx1 : ⌊Real.log ((N - 1 : ℕ) : ℝ) / Real.log r⌋₊ = m :=
      floor_log_div_eq_of_pow_le_lt hr1 hn_lo hn_hi
    have hidx2 : ⌊Real.log (N : ℝ) / Real.log r⌋₊ = m + 1 :=
      floor_log_div_eq_of_pow_le_lt hr1 hN_ge hN_hi
    rw [jumpLimiter_def, jumpLimiter_def]
    change (⌊r ^ ⌊Real.log ((N - 1 : ℕ) : ℝ) / Real.log r⌋₊⌋₊ : ℝ) /
        (⌊r ^ ⌊Real.log (N : ℝ) / Real.log r⌋₊⌋₊ : ℝ) ≤ (c + 1) / 2
    rw [hidx1, hidx2]
    have hnum_le : (⌊r ^ m⌋₊ : ℝ) ≤ r ^ m := Nat.floor_le (pow_nonneg hr0.le m)
    have hden_gt : r ^ (m + 1) - 1 < (⌊r ^ (m + 1)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hden_pos : 0 < (⌊r ^ (m + 1)⌋₊ : ℝ) := by linarith
    rw [div_le_iff₀ hden_pos]
    have hmul_coeff : ((c + 1) / 2) ≤ ((1 - c) / (2 * c)) * r ^ m := by
      have := mul_le_mul_of_nonneg_left hm3 hcoeff.le
      rwa [mul_div_cancel₀ _ hcoeff.ne'] at this
    have h1 : ((c + 1) / 2) * r - 1 = (1 - c) / (2 * c) := by
      dsimp [r]; field_simp [hc0.ne']; ring
    have hid : ((c + 1) / 2) * (r ^ (m + 1) - 1) - r ^ m =
        ((1 - c) / (2 * c)) * r ^ m - (c + 1) / 2 := by
      rw [← h1, pow_succ']; ring
    nlinarith

end Papers.arxiv_2606_02843
