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

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2606_02843.MultiscaleLinear
public import Papers.arxiv_2606_02843.PowerLimiter

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Irrational Linear Limiters, Full Theorems 1.4 and 1.5, and General Density Lower Bound

This module completes the linear and power-limiter constructions of `arXiv:2606.02843v1` under
standard Lean axioms:

1. **Multiscale linear construction** (`exists_multiscale_linear_set`):
   optimal asymptotic density $1$ for every linear limiter $k(n) = c n$ ($0 < c < 1$, and in
   particular irrational $c$), proved via strictly increasing positive rational approximations
   $p_k / m_k \nearrow c$ and the multiscale construction of `MultiscaleLinear`.
2. **Theorem 1.4** (`exists_linear_set`): optimal asymptotic density
   $1$ for every linear limiter $k(n) = c n$ with $0 < c < 1$ (splitting rational and irrational
   cases).
3. **Theorem 1.5** (`exists_power_limiter_pos_density`): strictly
   positive asymptotic density for every power limiter $k(n) = c n^\alpha$ with $c > 0$ and
   $0 < \alpha \le 1$.
4. **Lemma 2.10** (`exists_noKPlusOneInLine_density_ge_liminf_div`): for
   any $0 \le k(n) \le n$ ($n \ge 1$), there exists a positive-quadrant configuration with
   `IsNoKPlusOneInLine S k` and `pointSetDensity S k ≥ liminf_{n → ∞} k(n) / n`.

## Main declarations

- `exists_multiscale_linear_set`: generalizes Claim 2.6 to all $c \in (0, 1)$.
- `Papers.arxiv_2606_02843.exists_linear_set`: Theorem 1.4.
- `Papers.arxiv_2606_02843.exists_power_limiter_pos_density`: full Theorem 1.5.
- `Papers.arxiv_2606_02843.exists_noKPlusOneInLine_density_ge_liminf_div`: Lemma 2.10.

## Source correspondence

- `toarxiv.tex` (`arXiv:2606.02843v1`):
  - Claim 2.6 (lines 359–365, generalized to all $c \in (0, 1)$ and with Eq. (2.1) denominator
    corrected to $c n^2$ per Definition 1.1): `exists_multiscale_linear_set`.
  - Theorem 1.4 (lines 228–232): `exists_linear_set`.
  - Theorem 1.5 (lines 236–239): `exists_power_limiter_pos_density`.
  - Lemma 2.10 (lines 568–586): `exists_noKPlusOneInLine_density_ge_liminf_div`.

## Formalization Notes

See `README.md#formalization-notes` regarding raw base-10 truncation at zero digits in the
proof of Claim 2.6 (here bypassed directly by monotone rational approximation via `exists_rat_btwn`)
and the missing factor of $n$ in Eq. (2.1).
-/

public section

namespace Papers.arxiv_2606_02843

open Filter Finset Set

/-! ### Strictly Increasing Positive Rational Approximations -/

private noncomputable def approxRatSeq {c : ℝ} (hc0 : 0 < c) :
    ℕ → {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) < c}
  | 0 =>
    let hex := exists_rat_btwn hc0
    ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2⟩
  | k + 1 =>
    let prev := approxRatSeq hc0 k
    let lo : ℝ := max (prev.1 : ℝ) (c - 1 / ((k : ℝ) + 1))
    have hlo_lt : lo < c := max_lt prev.2.2 (sub_lt_self c (by positivity))
    let hex := exists_rat_btwn hlo_lt
    ⟨hex.choose, lt_of_le_of_lt (le_trans prev.2.1.le (le_max_left _ _)) hex.choose_spec.1,
      hex.choose_spec.2⟩

private lemma approxRatSeq_strictMono {c : ℝ} (hc0 : 0 < c) (k : ℕ) :
    ((approxRatSeq hc0 k).1 : ℝ) < ((approxRatSeq hc0 (k + 1)).1 : ℝ) := by
  dsimp only [approxRatSeq]
  let prev := approxRatSeq hc0 k
  let lo : ℝ := max (prev.1 : ℝ) (c - 1 / ((k : ℝ) + 1))
  have hlo_lt : lo < c := max_lt prev.2.2 (sub_lt_self c (by positivity))
  exact lt_of_le_of_lt (le_max_left _ _) (exists_rat_btwn hlo_lt).choose_spec.1

private lemma approxRatSeq_sub_bound {c : ℝ} (hc0 : 0 < c) (k : ℕ) :
    c - 1 / ((k : ℝ) + 1) < ((approxRatSeq hc0 (k + 1)).1 : ℝ) := by
  dsimp only [approxRatSeq]
  let prev := approxRatSeq hc0 k
  let lo : ℝ := max (prev.1 : ℝ) (c - 1 / ((k : ℝ) + 1))
  have hlo_lt : lo < c := max_lt prev.2.2 (sub_lt_self c (by positivity))
  exact lt_of_le_of_lt (le_max_right _ _) (exists_rat_btwn hlo_lt).choose_spec.1

private lemma exists_strictMono_rat_tendsto {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∃ p m : ℕ → ℕ,
      (∀ k : ℕ, 1 ≤ k → 1 ≤ p k ∧ p k < m k) ∧
      (∀ k : ℕ, 1 ≤ k → (p k : ℝ) / (m k : ℝ) < (p (k + 1) : ℝ) / (m (k + 1) : ℝ)) ∧
      (∀ k : ℕ, 1 ≤ k → (p k : ℝ) / (m k : ℝ) < c) ∧
      Filter.Tendsto (fun k : ℕ ↦ (p k : ℝ) / (m k : ℝ)) Filter.atTop (nhds c) := by
  let q := approxRatSeq hc0
  let p : ℕ → ℕ := fun k ↦ (q k).1.num.toNat
  let m : ℕ → ℕ := fun k ↦ (q k).1.den
  have hcast : ∀ k : ℕ, (p k : ℝ) / (m k : ℝ) = ((q k).1 : ℝ) := by
    intro k
    have hq_pos : (0 : ℚ) < (q k).1 := Rat.cast_pos.mp (q k).2.1
    have hnum_pos : 0 < (q k).1.num := Rat.num_pos.mpr hq_pos
    have hnum_coe : ((p k : ℤ) : ℝ) = ((q k).1.num : ℝ) := by
      dsimp only [p]
      rw [Int.toNat_of_nonneg hnum_pos.le]
    rw [Rat.cast_def]
    exact congrArg (· / ((q k).1.den : ℝ)) hnum_coe
  have hpm_lt : ∀ k : ℕ, 1 ≤ k → 1 ≤ p k ∧ p k < m k := by
    intro k _
    have hq_pos : (0 : ℚ) < (q k).1 := Rat.cast_pos.mp (q k).2.1
    have hnum_pos : 0 < (q k).1.num := Rat.num_pos.mpr hq_pos
    have hp1 : 1 ≤ p k := by dsimp only [p]; omega
    have hm_pos : (0 : ℝ) < (m k : ℝ) := by
      exact_mod_cast (q k).1.den_nz.bot_lt
    have hlt1 : (p k : ℝ) / (m k : ℝ) < 1 := by
      rw [hcast k]
      exact (q k).2.2.trans_le hc1
    have hlt_real : (p k : ℝ) < (m k : ℝ) := (div_lt_one hm_pos).mp hlt1
    exact ⟨hp1, by exact_mod_cast hlt_real⟩
  have hinc : ∀ k : ℕ, 1 ≤ k → (p k : ℝ) / (m k : ℝ) < (p (k + 1) : ℝ) / (m (k + 1) : ℝ) := by
    intro k _
    rw [hcast k, hcast (k + 1)]
    exact approxRatSeq_strictMono hc0 k
  have hlt_c : ∀ k : ℕ, 1 ≤ k → (p k : ℝ) / (m k : ℝ) < c := by
    intro k _
    rw [hcast k]
    exact (q k).2.2
  have htend : Filter.Tendsto (fun k : ℕ ↦ (p k : ℝ) / (m k : ℝ)) Filter.atTop (nhds c) := by
    have htend_lo : Filter.Tendsto (fun k : ℕ ↦ c - 1 / (k : ℝ)) Filter.atTop (nhds c) := by
      simpa using (tendsto_const_nhds (x := c)).sub
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [hcast (j + 1)]
      exact_mod_cast (approxRatSeq_sub_bound hc0 j).le
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      exact (hlt_c k hk).le
  exact ⟨p, m, hpm_lt, hinc, hlt_c, htend⟩

private lemma rat_seq_mono {p m : ℕ → ℕ}
    (hc_inc : ∀ k : ℕ, 1 ≤ k → (p k : ℝ) / (m k : ℝ) < (p (k + 1) : ℝ) / (m (k + 1) : ℝ)) :
    ∀ {r k : ℕ}, 1 ≤ r → r ≤ k → (p r : ℝ) / (m r : ℝ) ≤ (p k : ℝ) / (m k : ℝ) := by
  intro r k hr hrk
  induction k, hrk using Nat.le_induction with
  | base => exact le_rfl
  | succ k' hrk' ih => exact ih.trans (hc_inc k' (hr.trans hrk')).le

/-! ### Claim 2.6 and Full Theorems 1.4 and 1.5 -/

/-- For every real $c \in (0, 1)$, there exists a positive-quadrant lattice point set $S$ with
`IsNoKPlusOneInLine S (fun n ↦ c * n)` and asymptotic density $1$ relative to $c n$. -/
theorem exists_multiscale_linear_set {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ S : Set (ℤ × ℤ), IsPositiveQuadrant S ∧
      IsNoKPlusOneInLine S (fun n : ℕ ↦ c * (n : ℝ)) ∧
      pointSetDensity S (fun n : ℕ ↦ c * (n : ℝ)) = 1 := by
  obtain ⟨p, m, hpm_lt, hc_inc, hc_lt, htend⟩ := exists_strictMono_rat_tendsto hc0 hc1.le
  obtain ⟨g, s, _, hg_mono, hs_mono, hg_ge, _, _, hcnt⟩ :=
    exists_multiscale_params hpm_lt hc_inc 0
  let S : Set (ℤ × ℤ) := multiscaleSet p m g s
  have hquad : IsPositiveQuadrant S := isPositiveQuadrant_multiscaleSet p m g s
  have hno : IsNoKPlusOneInLine S (fun n : ℕ ↦ c * (n : ℝ)) := by
    rw [isNoKPlusOneInLine_iff]
    intro n hn ℓ hℓ
    let k : ℕ := max 1 n
    have hk1 : 1 ≤ k := le_max_left 1 n
    have hnk : n ≤ s k := (le_max_right 1 n).trans (hs_mono.id_le k)
    have hm_pos : ∀ r, 1 ≤ r → r ≤ k → 1 ≤ m r := fun r hr _ ↦ by
      have := hpm_lt r hr; omega
    have hline := ncard_multiscaleSet_inter_line_le hnk hm_pos
      (fun r hr hrk ↦ rat_seq_mono hc_inc hr hrk)
      (fun r hr _ ↦ hg_ge r hr) (fun r₁ r₂ _ hr₁₂ _ ↦ hg_mono.monotone hr₁₂)
      hs_mono.monotone hℓ
    have hck_le : ((p k : ℝ) / (m k : ℝ)) * (n : ℝ) ≤ c * (n : ℝ) :=
      mul_le_mul_of_nonneg_right (hc_lt k hk1).le (Nat.cast_nonneg n)
    exact hline.trans hck_le
  have hle1 : pointSetDensity S (fun n : ℕ ↦ c * (n : ℝ)) ≤ 1 := by
    refine pointSetDensity_le_one_of_isNoKPlusOneInLine hno ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hge1 : ((1 : ℝ) : EReal) ≤ pointSetDensity S (fun n : ℕ ↦ c * (n : ℝ)) := by
    rw [coe_le_pointSetDensity_iff]
    intro c' hc'
    have hlt_c : c' * c < c := by nlinarith
    have hev := htend.eventually (Ioi_mem_nhds hlt_c)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
    let k : ℕ := max 1 K
    have hk1 : 1 ≤ k := le_max_left 1 K
    have hck_ge : c' * c ≤ (p k : ℝ) / (m k : ℝ) := (hK k (le_max_right 1 K)).le
    filter_upwards [Filter.eventually_ge_atTop (max 1 (s (k + 1)))] with n hn
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hns : s (k + 1) ≤ n := (le_max_right _ _).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hden_pos : 0 < (c * (n : ℝ)) * (n : ℝ) := by positivity
    rw [le_div_iff₀ hden_pos]
    have hmul_c : c' * ((c * (n : ℝ)) * (n : ℝ)) ≤ ((p k : ℝ) / (m k : ℝ)) * (n : ℝ) ^ 2 := by
      have hsq_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg (n : ℝ)
      have h1 := mul_le_mul_of_nonneg_right hck_ge hsq_nn
      linarith
    exact hmul_c.trans (hcnt k hk1 n hns)
  exact ⟨S, hquad, hno, le_antisymm hle1 hge1⟩

/-- For every real $c \in (0, 1)$, there exists a positive-quadrant lattice point set $S$
satisfying `IsNoKPlusOneInLine S (fun n ↦ c * n)` and asymptotic density $1$ relative to $c n$. -/
theorem exists_linear_set {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ S : Set (ℤ × ℤ), IsPositiveQuadrant S ∧
      IsNoKPlusOneInLine S (fun n : ℕ ↦ c * (n : ℝ)) ∧
      pointSetDensity S (fun n : ℕ ↦ c * (n : ℝ)) = 1 := by
  by_cases h_irr : Irrational c
  · exact exists_multiscale_linear_set hc0 hc1
  · rw [Irrational, not_not] at h_irr
    obtain ⟨q, rfl⟩ := h_irr
    have hq_pos : (0 : ℚ) < q := Rat.cast_pos.mp hc0
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
    let p : ℕ := q.num.toNat
    let m : ℕ := q.den
    have hp1 : 1 ≤ p := by dsimp only [p]; omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast q.den_nz.bot_lt
    have hpm_eq : (p : ℝ) / (m : ℝ) = (q : ℝ) := by
      rw [Rat.cast_def]
      have hnum_coe : ((p : ℤ) : ℝ) = (q.num : ℝ) := by
        dsimp only [p]; rw [Int.toNat_of_nonneg hnum_pos.le]
      exact congrArg (· / (q.den : ℝ)) hnum_coe
    have hpm_le : p ≤ m := by
      have hlt : (p : ℝ) / (m : ℝ) < 1 := by rw [hpm_eq]; exact hc1
      exact_mod_cast ((div_lt_one hm_pos).mp hlt).le
    have hfun : (fun n : ℕ ↦ (p : ℝ) * (n : ℝ) / (m : ℝ)) = fun n : ℕ ↦ (q : ℝ) * (n : ℝ) := by
      funext n; rw [← hpm_eq]; ring
    obtain ⟨S, hquad, hno, hdens⟩ := exists_rational_linear_set hp1 hpm_le
    rw [hfun] at hno hdens
    exact ⟨S, hquad, hno, hdens⟩

/-- For every $c > 0$ and $0 < \alpha \le 1$, there exists a positive-quadrant lattice point set
$S$ with `IsNoKPlusOneInLine S (fun n ↦ c * n ^ α)` and strictly positive asymptotic density. -/
theorem exists_power_limiter_pos_density {c α : ℝ} (hc : 0 < c) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ S : Set (ℤ × ℤ), IsPositiveQuadrant S ∧
      IsNoKPlusOneInLine S (fun n : ℕ ↦ c * (n : ℝ) ^ α) ∧
      (0 : EReal) < pointSetDensity S (fun n : ℕ ↦ c * (n : ℝ) ^ α) := by
  rcases lt_or_eq_of_le hα1 with hα_lt | rfl
  · exact exists_power_limiter_pos_density_lt_one hc hα0 hα_lt
  · have hfun : (fun n : ℕ ↦ c * (n : ℝ) ^ (1 : ℝ)) = fun n : ℕ ↦ c * (n : ℝ) := by
      funext n; simp
    rw [hfun]
    rcases lt_or_ge c 1 with hc1 | hc1
    · obtain ⟨S, hquad, hno, hdens⟩ := exists_linear_set hc hc1
      exact ⟨S, hquad, hno, by rw [hdens]; exact zero_lt_one⟩
    · refine ⟨unitFracSet 2, isPositiveQuadrant_unitFracSet 2, ?_, ?_⟩
      · refine (isNoKPlusOneInLine_unitFracSet (by decide : 1 ≤ 2)).mono_limiter fun n _ ↦ ?_
        have h2 : (n : ℝ) / (2 : ℝ) ≤ (n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have hc_n : (n : ℝ) ≤ c * (n : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        exact h2.trans hc_n
      · have hdens2 : pointSetDensity (unitFracSet 2) (fun n : ℕ ↦ (n : ℝ) / (2 : ℝ)) = 1 :=
          pointSetDensity_unitFracSet (by decide : 1 ≤ 2)
        have h1_le : ((1 : ℝ) : EReal) ≤
            pointSetDensity (unitFracSet 2) (fun n : ℕ ↦ (n : ℝ) / (2 : ℝ)) := by
          rw [hdens2, EReal.coe_one]
        have hev_half : ∀ᶠ n : ℕ in Filter.atTop,
            (1 / 2 : ℝ) ≤ (gridCount (unitFracSet 2) n : ℝ) / (((n : ℝ) / 2) * (n : ℝ)) :=
          (coe_le_pointSetDensity_iff.mp h1_le) (1 / 2) (by norm_num)
        have hpos_κ : (0 : EReal) < ((1 / (4 * c) : ℝ) : EReal) :=
          EReal.coe_pos.mpr (by positivity)
        refine lt_of_lt_of_le hpos_κ ?_
        rw [coe_le_pointSetDensity_iff]
        intro c' hc'
        filter_upwards [hev_half, Filter.eventually_ge_atTop 1] with n hgn hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hden2 : 0 < ((n : ℝ) / 2) * (n : ℝ) := by positivity
        have hcnt_lo : (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤ (gridCount (unitFracSet 2) n : ℝ) := by
          have h1 := (le_div_iff₀ hden2).mp hgn
          linarith
        have hden_c : 0 < (c * (n : ℝ)) * (n : ℝ) := by positivity
        have hdiv : 1 / (4 * c) ≤
            (gridCount (unitFracSet 2) n : ℝ) / ((c * (n : ℝ)) * (n : ℝ)) := by
          rw [le_div_iff₀ hden_c]
          have hid : (1 / (4 * c)) * ((c * (n : ℝ)) * (n : ℝ)) = (1 / 4 : ℝ) * (n : ℝ) ^ 2 := by
            field_simp [hc.ne']
          linarith
        linarith

/-! ### Lemma 2.10: Universal Density Lower Bound $\liminf k(n) / n$ -/

/-- For every limiter $k : \mathbb{N} \to \mathbb{R}$ satisfying $0 \le k(n) \le n$ for all
$n \ge 1$, there exists a positive-quadrant lattice point set $S$ with `IsNoKPlusOneInLine S k`
and `Filter.liminf (fun n ↦ (k n / n : EReal)) Filter.atTop ≤ pointSetDensity S k`. -/
theorem exists_noKPlusOneInLine_density_ge_liminf_div {k : ℕ → ℝ}
    (hk0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ k n) (hkn : ∀ n : ℕ, 1 ≤ n → k n ≤ (n : ℝ)) :
    ∃ S : Set (ℤ × ℤ), IsPositiveQuadrant S ∧ IsNoKPlusOneInLine S k ∧
      Filter.liminf (fun n : ℕ ↦ (((k n / (n : ℝ)) : ℝ) : EReal)) Filter.atTop ≤
        pointSetDensity S k := by
  set L : EReal := Filter.liminf (fun n : ℕ ↦ (((k n / (n : ℝ)) : ℝ) : EReal)) Filter.atTop
  have hL_nonneg : (0 : EReal) ≤ L := by
    dsimp only [L]
    change ((0 : ℝ) : EReal) ≤ _
    rw [le_liminf_iff]
    intro y hy
    induction y with
    | bot => exact Filter.Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
    | top => exact absurd hy (not_lt_of_ge le_top)
    | coe r =>
      have hr : r < 0 := EReal.coe_lt_coe_iff.mp hy
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [EReal.coe_lt_coe_iff]
      have hdiv : 0 ≤ k n / (n : ℝ) := div_nonneg (hk0 n hn) (Nat.cast_nonneg n)
      linarith
  have hL_le_one : L ≤ 1 := by
    dsimp only [L]
    change _ ≤ ((1 : ℝ) : EReal)
    refine liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_)
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [EReal.coe_le_coe_iff]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    exact (div_le_one hn_pos).mpr (hkn n hn)
  have hL_ne_bot : L ≠ ⊥ := by
    intro h
    rw [h] at hL_nonneg
    exact not_le_of_gt (EReal.bot_lt_coe 0) hL_nonneg
  have hL_ne_top : L ≠ ⊤ := by
    intro h
    rw [h] at hL_le_one
    exact not_le_of_gt (EReal.coe_lt_top 1) hL_le_one
  let c : ℝ := L.toReal
  have hL_eq : L = (c : EReal) := (EReal.coe_toReal hL_ne_top hL_ne_bot).symm
  have hc_nn : 0 ≤ c := by
    have h0 : ((0 : ℝ) : EReal) ≤ (c : EReal) := hL_eq ▸ hL_nonneg
    exact EReal.coe_nonneg.mp h0
  have hc_le1 : c ≤ 1 := by
    have h1 : (c : EReal) ≤ ((1 : ℝ) : EReal) := hL_eq ▸ hL_le_one
    exact EReal.coe_le_coe_iff.mp h1
  rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
  · refine ⟨∅, ?_, ?_, ?_⟩
    · rw [isPositiveQuadrant_iff]; intro p hp; exact hp.elim
    · rw [isNoKPlusOneInLine_iff]
      intro n hn ℓ _
      simp only [lineGridCount_empty, Nat.cast_zero]
      exact hk0 n hn
    · rw [hL_eq, ← hc0]
      exact pointSetDensity_nonneg ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ hk0 n hn)
  · obtain ⟨p, m, hpm_lt, hc_inc, hc_lt, htend⟩ := exists_strictMono_rat_tendsto hc_pos hc_le1
    have htail : ∀ j : ℕ, ∃ N : ℕ, 1 ≤ N ∧
        ∀ n : ℕ, N ≤ n → (p (j + 1) : ℝ) / (m (j + 1) : ℝ) < k n / (n : ℝ) := by
      intro j
      have hlt_L : (((p (j + 1) : ℝ) / (m (j + 1) : ℝ) : ℝ) : EReal) < L := by
        rw [hL_eq, EReal.coe_lt_coe_iff]
        exact hc_lt (j + 1) (by omega)
      have hle_liminf : L ≤
          Filter.liminf (fun n : ℕ ↦ (((k n / (n : ℝ)) : ℝ) : EReal)) Filter.atTop := le_rfl
      rw [le_liminf_iff] at hle_liminf
      have hev := hle_liminf _ hlt_L
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
      refine ⟨max 1 M, le_max_left 1 M, fun n hn ↦ ?_⟩
      exact EReal.coe_lt_coe_iff.mp (hM n ((le_max_right 1 M).trans hn))
    let minS : ℕ → ℕ := fun j ↦ (htail j).choose
    have hminS_spec : ∀ j : ℕ, 1 ≤ minS j ∧
        ∀ n : ℕ, minS j ≤ n → (p (j + 1) : ℝ) / (m (j + 1) : ℝ) < k n / (n : ℝ) :=
      fun j ↦ (htail j).choose_spec
    obtain ⟨g, s, _, hs_min, hg_mono, hs_mono, hg_ge, _, _, hcnt⟩ :=
      exists_multiscale_params_ge hpm_lt hc_inc minS
    let S : Set (ℤ × ℤ) := multiscaleSet p m g s
    have hquad : IsPositiveQuadrant S := isPositiveQuadrant_multiscaleSet p m g s
    have hno : IsNoKPlusOneInLine S k := by
      rw [isNoKPlusOneInLine_iff]
      intro n hn ℓ hℓ
      by_cases hn_s0 : n ≤ s 0
      · have hemp : {z ∈ S ∩ gridSquareSet n | toRealPlane z ∈ ℓ} = ∅ := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨hzS, hzn⟩, _⟩
          exact Set.disjoint_left.mp (multiscaleSet_disjoint_initial hs_mono.monotone) hzS
            (gridSquareSet_mono hn_s0 hzn)
        rw [lineGridCount_def, hemp, Set.ncard_empty, Nat.cast_zero]
        exact hk0 n hn
      · push Not at hn_s0
        have hle_sn : n ≤ s n := hs_mono.id_le n
        let j : ℕ := Nat.find (⟨n, hle_sn⟩ : ∃ r : ℕ, n ≤ s r)
        have hj_spec : n ≤ s j := Nat.find_spec (⟨n, hle_sn⟩ : ∃ r : ℕ, n ≤ s r)
        have hj1 : 1 ≤ j := by
          by_contra hj0
          have hj_zero : j = 0 := by omega
          rw [hj_zero] at hj_spec
          omega
        have hj_prev : s (j - 1) < n := by
          by_contra hle
          push Not at hle
          exact Nat.find_min (⟨n, hle_sn⟩ : ∃ r : ℕ, n ≤ s r) (by omega : j - 1 < j) hle
        have hm_pos : ∀ r, 1 ≤ r → r ≤ j → 1 ≤ m r := fun r hr _ ↦ by
          have := hpm_lt r hr; omega
        have hline := ncard_multiscaleSet_inter_line_le hj_spec hm_pos
          (fun r hr hrj ↦ rat_seq_mono hc_inc hr hrj)
          (fun r hr _ ↦ hg_ge r hr) (fun r₁ r₂ _ hr₁₂ _ ↦ hg_mono.monotone hr₁₂)
          hs_mono.monotone hℓ
        have hmin_le_n : minS (j - 1) ≤ n := (hs_min (j - 1)).trans hj_prev.le
        have hrat_lt := (hminS_spec (j - 1)).2 n hmin_le_n
        have hj_eq : j - 1 + 1 = j := by omega
        rw [hj_eq] at hrat_lt
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hmul_le : ((p j : ℝ) / (m j : ℝ)) * (n : ℝ) ≤ k n := by
          have h1 := (lt_div_iff₀ hn_pos).mp hrat_lt
          exact h1.le
        exact hline.trans hmul_le
    have hdens : (c : EReal) ≤ pointSetDensity S k := by
      rw [coe_le_pointSetDensity_iff]
      intro c' hc'
      by_cases hc'_le : c' ≤ 0
      · filter_upwards [Filter.eventually_ge_atTop (max 1 (s 0 + 1))] with n hn
        have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
        have hnn : 0 ≤ (gridCount S n : ℝ) / (k n * (n : ℝ)) :=
          div_nonneg (Nat.cast_nonneg _) (mul_nonneg (hk0 n hn1) (Nat.cast_nonneg _))
        exact hc'_le.trans hnn
      · push Not at hc'_le
        have hev := htend.eventually (Ioi_mem_nhds hc')
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
        let j : ℕ := max 1 K
        have hj1 : 1 ≤ j := le_max_left 1 K
        have hcj_ge : c' ≤ (p j : ℝ) / (m j : ℝ) := (hK j (le_max_right 1 K)).le
        filter_upwards [Filter.eventually_ge_atTop (max 1 (max (s (j + 1)) (s 0 + 1)))] with n hn
        have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
        have hns : s (j + 1) ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
        have hns0 : s 0 + 1 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hmin0_le : minS 0 ≤ n := (hs_min 0).trans (by omega)
        have hk_gt0 : (p 1 : ℝ) / (m 1 : ℝ) < k n / (n : ℝ) :=
          (hminS_spec 0).2 n hmin0_le
        have hp1_pos : (0 : ℝ) < (p 1 : ℝ) / (m 1 : ℝ) := by
          have hp1_ge : 1 ≤ p 1 := (hpm_lt 1 le_rfl).1
          have hm1_gt : 0 < m 1 := by have := (hpm_lt 1 le_rfl).2; omega
          positivity
        have hk_pos : 0 < k n :=
          (div_pos_iff.mp (hp1_pos.trans hk_gt0)).elim
            (fun h ↦ h.1) (fun h ↦ absurd hn_pos (not_lt.mpr h.2.le))
        have hden_pos : 0 < k n * (n : ℝ) := mul_pos hk_pos hn_pos
        have hden_le : k n * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          have h1 := hkn n hn1
          nlinarith
        have hcnt_j := hcnt j hj1 n hns
        have hdiv_sq : c' ≤ (gridCount S n : ℝ) / ((n : ℝ) ^ 2) := by
          rw [le_div_iff₀ (sq_pos_of_pos hn_pos)]
          exact (mul_le_mul_of_nonneg_right hcj_ge (sq_nonneg (n : ℝ))).trans hcnt_j
        have hdiv_kn : (gridCount S n : ℝ) / ((n : ℝ) ^ 2) ≤
            (gridCount S n : ℝ) / (k n * (n : ℝ)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le
        exact hdiv_sq.trans hdiv_kn
    rw [hL_eq]
    exact ⟨S, hquad, hno, hdens⟩

end Papers.arxiv_2606_02843
