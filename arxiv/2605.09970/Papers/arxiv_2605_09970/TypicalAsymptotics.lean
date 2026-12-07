module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Pham, Hoang Ta, "A Fast Hierarchical
   Splitting Approach for Non-Adaptive Learning of Random Hypergraphs", arXiv:2605.09970 (v2),
   https://arxiv.org/abs/2605.09970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RandomHypergraph.Binomial
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Papers.arxiv_2605_09970.LevelHypergraph
public import Papers.arxiv_2605_09970.TypicalEnvelopes
public import Papers.arxiv_2605_09970.TypicalSetProb

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Asymptotic Typicality (Lemma 1) and Coupled Dummy-Vertex Padding

This module completes the proof of Lemma 1 (`\label{lem:typical}`) of Pham and Ta
(arXiv:2605.09970v2) and establishes the coupled dummy-vertex padding reduction from Section 2.1
for arbitrary vertex counts `n : ℕ`:

1. **Asymptotic scaling and tail-decay helpers**:
   two-sided `Θ` bounds for `q_n = Θ(n^{-3(1 - θ)})` and `expectedEdges n (q n) = Θ(n^{3θ})`,
   super-polynomial decay `M_n * r^{c * X_n} → 0` for `0 ≤ r < 1` and `X_n ≳ N_n^θ`, and the
   logarithmic Markov decay `(L_n + 1) / log^2 m_n → 0`.
2. **Lemma 1 (`lem:typical`) on `Fin (3 ^ L)`**:
   `lemma_typical_pow_three` constructs `ε_L = canonicalEps (expectedEdges (3 ^ L) (q L)) → 0`
   such that `ℙ[H ∈ 𝒯(ε_L)] → 1` as `L → ∞`.
3. **Coupled dummy-vertex padding for arbitrary `n : ℕ`**:
   `padLevel n = Nat.clog 3 n`, `padEmbed n : Fin n ↪ Fin (3 ^ padLevel n)`, and
   `lemma_padded_upperTypical` showing that padding `H_0 ~ ER(n, q_n)` to `Fin (3 ^ padLevel n)`
   yields an upper-typical hypergraph (`IsUpperTypical`) with probability tending to `1` as
   `n → ∞`.

## Main declarations

- `Papers.«arxiv-2605.09970».canonicalEps`: canonical tolerance sequence `mBar^{-1/3}` (for
  `mBar ≥ 8`, `1/2` otherwise).
- `Papers.«arxiv-2605.09970».lemma_typical_pow_three`: Lemma 1 (`\label{lem:typical}`) on
  `Fin (3 ^ L)`.
- `Papers.«arxiv-2605.09970».padLevel`, `Papers.«arxiv-2605.09970».padEmbed`,
  `Papers.«arxiv-2605.09970».expectedEdges_padLevel_bounds`,
  `Papers.«arxiv-2605.09970».lemma_padded_upperTypical`: dummy-vertex padding and coupled
  upper-typicality for arbitrary `n : ℕ`.

## Source correspondence

- `main_v1.tex`:
  - Section 2.1 (dummy-vertex padding to `3 ^ ⌈log_3 n⌉`): `padLevel`, `padEmbed`,
    `expectedEdges_padLevel_bounds`, `lemma_padded_upperTypical`.
  - Section 2.3, Lemma 1 (`\label{lem:typical}`): `lemma_typical_pow_three`.
- `appendix.tex`:
  - Section B (`\label{sec:appendix_lemm_typical}`): asymptotic union-bound assembly for Lemma 1.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.UniformHypergraph
open scoped Asymptotics ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2605_09970

/-! ### 1. Binomial cubic bounds and `Θ` scaling -/

section ScalingHelpers

private lemma six_mul_choose_three_aux : ∀ n : ℕ, 6 * n.choose 3 = n * (n - 1) * (n - 2)
  | 0 => by simp
  | 1 => by decide
  | 2 => by simp
  | m + 3 => by
      have h2 : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 2)).two_dvd
      have hrec : (m + 3).choose 3 = (m + 2).choose 2 + (m + 2).choose 3 :=
        Nat.choose_succ_succ (m + 2) 2
      have ih := six_mul_choose_three_aux (m + 2)
      have hsub1 : m + 3 - 1 = m + 2 := rfl
      have hsub2 : m + 3 - 2 = m + 1 := rfl
      have hsub1' : m + 2 - 1 = m + 1 := rfl
      have hsub2' : m + 2 - 2 = m := rfl
      rw [hsub1, hsub2, hrec]
      rw [hsub1', hsub2'] at ih
      calc 6 * ((m + 2).choose 2 + (m + 2).choose 3)
          = 3 * (2 * (m + 2).choose 2) + 6 * (m + 2).choose 3 := by ring
        _ = 3 * ((m + 2) * (m + 1)) + (m + 2) * (m + 1) * m := by rw [h2, ih]
        _ = (m + 3) * (m + 2) * (m + 1) := by ring

private lemma cube_le_choose_three_aux {n : ℕ} (hn : 6 ≤ n) :
    n ^ 3 ≤ 12 * n.choose 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  suffices h : (k + 6) ^ 3 ≤ 2 * (6 * (k + 6).choose 3) by omega
  rw [six_mul_choose_three_aux]
  have h1 : k + 6 - 1 = k + 5 := rfl
  have h2 : k + 6 - 2 = k + 4 := rfl
  rw [h1, h2]
  have heq : 2 * ((k + 6) * (k + 5) * (k + 4)) =
      (k + 6) ^ 3 + (k ^ 3 + 12 * k ^ 2 + 40 * k + 24) := by ring
  omega

private lemma choose_three_le_cube_aux {n : ℕ} :
    6 * n.choose 3 ≤ n ^ 3 := by
  rw [six_mul_choose_three_aux]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.sub_le n 1)) (Nat.sub_le n 2)).trans_eq
    (by ring)

private lemma isTheta_rpow_bounds {θ : ℝ} {q : ℕ → unitInterval}
    (hq : (fun n : ℕ ↦ (q n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-3 * (1 - θ)))) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ n : ℕ in atTop,
        c₁ * (n : ℝ) ^ (-3 * (1 - θ)) ≤ (q n : ℝ) ∧
        (q n : ℝ) ≤ c₂ * (n : ℝ) ^ (-3 * (1 - θ)) := by
  obtain ⟨hO1, hO2⟩ := hq
  rw [Asymptotics.isBigO_iff] at hO1 hO2
  obtain ⟨C₂, hC₂⟩ := hO1
  obtain ⟨C₁, hC₁⟩ := hO2
  refine ⟨1 / max C₁ 1, max C₂ 1, by positivity, by positivity, ?_⟩
  filter_upwards [hC₁, hC₂, eventually_ge_atTop 1] with n hn1 hn2 hn_ge1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr_pos : 0 < (n : ℝ) ^ (-3 * (1 - θ)) := Real.rpow_pos_of_pos hn_pos _
  have hq_nn : 0 ≤ (q n : ℝ) := unitInterval.nonneg (q n)
  rw [Real.norm_of_nonneg hr_pos.le, Real.norm_of_nonneg hq_nn] at hn1 hn2
  have hmax1 : 0 < max C₁ 1 := by positivity
  refine ⟨?_, ?_⟩
  · rw [one_div, inv_mul_eq_div, div_le_iff₀ hmax1]
    calc (n : ℝ) ^ (-3 * (1 - θ))
        ≤ C₁ * (q n : ℝ) := hn1
      _ ≤ max C₁ 1 * (q n : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hq_nn
      _ = (q n : ℝ) * max C₁ 1 := mul_comm _ _
  · exact hn2.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 1) hr_pos.le)

/-- Two-sided asymptotic scaling `expectedEdges n (q n) = Θ(n^{3θ})` when
`q_n = Θ(n^{-3(1 - θ)})`. -/
lemma expectedEdges_bounds {θ : ℝ} {q : ℕ → unitInterval}
    (hq : (fun n : ℕ ↦ (q n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-3 * (1 - θ)))) :
    ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧
      ∀ᶠ n : ℕ in atTop,
        a₁ * (n : ℝ) ^ (3 * θ) ≤ expectedEdges n (q n) ∧
        expectedEdges n (q n) ≤ a₂ * (n : ℝ) ^ (3 * θ) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbound⟩ := isTheta_rpow_bounds hq
  refine ⟨c₁ / 12, c₂ / 6, by positivity, by positivity, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop 6] with n ⟨hql, hqu⟩ hn6
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hch_low : (n : ℝ) ^ 3 ≤ 12 * (n.choose 3 : ℝ) := by
    exact_mod_cast cube_le_choose_three_aux hn6
  have hch_hi : 6 * (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 := by
    exact_mod_cast (choose_three_le_cube_aux (n := n))
  have hrpow_eq : (n : ℝ) ^ (-3 * (1 - θ)) * (n : ℝ) ^ 3 = (n : ℝ) ^ (3 * θ) := by
    rw [show (n : ℝ) ^ (3 : ℕ) = (n : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_add hn_pos]
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · calc (c₁ / 12) * (n : ℝ) ^ (3 * θ)
        = (c₁ * (n : ℝ) ^ (-3 * (1 - θ))) * ((n : ℝ) ^ 3 / 12) := by
          rw [← hrpow_eq]; ring
      _ ≤ (q n : ℝ) * (n.choose 3 : ℝ) :=
          mul_le_mul hql (by linarith) (by positivity) (unitInterval.nonneg _)
  · calc (q n : ℝ) * (n.choose 3 : ℝ)
        ≤ (c₂ * (n : ℝ) ^ (-3 * (1 - θ))) * ((n : ℝ) ^ 3 / 6) :=
          mul_le_mul hqu (by linarith) (Nat.cast_nonneg _) (by positivity)
      _ = (c₂ / 6) * (n : ℝ) ^ (3 * θ) := by
          rw [← hrpow_eq]; ring

end ScalingHelpers

/-! ### 2. Super-polynomial and logarithmic decay helpers -/

section DecayHelpers

private lemma tendsto_poly_mul_rpow_zero (c θ r : ℝ) (hc : 0 < c) (hθ : 0 < θ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {M X : ℕ → ℝ}
    (hM_nn : ∀ᶠ n in atTop, 0 ≤ M n)
    (hM_le : ∀ᶠ n in atTop, M n ≤ (N n : ℝ) ^ 3)
    (hX_ge : ∃ a > 0, ∀ᶠ n in atTop, a * (N n : ℝ) ^ θ ≤ X n) :
    Tendsto (fun n : ℕ ↦ M n * r ^ (c * X n)) atTop (nhds 0) := by
  obtain ⟨a, ha, hX⟩ := hX_ge
  have hN1 : ∀ᶠ n in atTop, 1 ≤ N n := hN.eventually (eventually_ge_atTop 1)
  rcases hr0.eq_or_lt with rfl | hr_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hX, hN1] with n hXn hn1
    have hn_pos : (0 : ℝ) < (N n : ℝ) := by positivity
    have hcx_pos : 0 < c * X n :=
      mul_pos hc (lt_of_lt_of_le (mul_pos ha (Real.rpow_pos_of_pos hn_pos _)) hXn)
    simp [Real.zero_rpow hcx_pos.ne']
  · set α : ℝ := -Real.log r
    have hα_pos : 0 < α := neg_pos.mpr (Real.log_neg hr_pos hr1)
    set k : ℕ := Nat.ceil (4 / θ) + 1
    have hk_ge : 4 ≤ (k : ℝ) * θ := by
      have hceil : 4 / θ ≤ (Nat.ceil (4 / θ) : ℝ) := Nat.le_ceil _
      have h4 : 4 ≤ (Nat.ceil (4 / θ) : ℝ) * θ := (div_le_iff₀ hθ).mp hceil
      have hcast : ((Nat.ceil (4 / θ) : ℝ)) ≤ (k : ℝ) := by
        dsimp only [k]; push_cast; linarith
      exact h4.trans (mul_le_mul_of_nonneg_right hcast hθ.le)
    set C : ℝ := (k.factorial : ℝ) / (α * c * a) ^ k
    have hlim : Tendsto (fun n : ℕ ↦ C / (N n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [hM_nn] with n hMn
      exact mul_nonneg hMn (Real.rpow_nonneg hr_pos.le _)
    · filter_upwards [hM_nn, hM_le, hX, hN1] with n hMn hM3 hXn hn1
      have hn_pos : (0 : ℝ) < (N n : ℝ) := by positivity
      have hn_ge1 : (1 : ℝ) ≤ (N n : ℝ) := by exact_mod_cast hn1
      set y : ℝ := (α * c * a) * (N n : ℝ) ^ θ
      have hy_pos : 0 < y := by positivity
      have hexp_le : r ^ (c * X n) ≤ Real.exp (-y) := by
        rw [Real.rpow_def_of_pos hr_pos]
        refine Real.exp_le_exp.mpr ?_
        have hlog_eq : Real.log r = -α := by dsimp only [α]; ring
        rw [hlog_eq]
        have hmul : α * (c * a * (N n : ℝ) ^ θ) ≤ α * (c * X n) :=
          mul_le_mul_of_nonneg_left
            (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hXn hc.le) hα_pos.le
        dsimp only [y]
        linarith
      have hfact : y ^ k / (k.factorial : ℝ) ≤ Real.exp y :=
        Real.pow_div_factorial_le_exp y hy_pos.le k
      have hyk_ge : (α * c * a) ^ k * (N n : ℝ) ^ 4 ≤ y ^ k := by
        have hmul : y ^ k = (α * c * a) ^ k * ((N n : ℝ) ^ θ) ^ k := mul_pow _ _ _
        rw [hmul, ← Real.rpow_natCast ((N n : ℝ) ^ θ), ← Real.rpow_mul hn_pos.le,
          mul_comm θ (k : ℝ)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc (N n : ℝ) ^ 4 = (N n : ℝ) ^ (4 : ℝ) := (Real.rpow_natCast _ 4).symm
          _ ≤ (N n : ℝ) ^ ((k : ℝ) * θ) := Real.rpow_le_rpow_of_exponent_le hn_ge1 hk_ge
      have hexp_inv : Real.exp (-y) ≤ C / (N n : ℝ) ^ 4 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos y) (by positivity), inv_div]
        calc (N n : ℝ) ^ 4 / C
            = ((α * c * a) ^ k * (N n : ℝ) ^ 4) / (k.factorial : ℝ) := by
              dsimp only [C]
              have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              have haca_ne : (α * c * a) ^ k ≠ 0 := by positivity
              field_simp [hk_ne, haca_ne]
          _ ≤ y ^ k / (k.factorial : ℝ) :=
              div_le_div_of_nonneg_right hyk_ge (Nat.cast_nonneg _)
          _ ≤ Real.exp y := hfact
      calc M n * r ^ (c * X n)
          ≤ (N n : ℝ) ^ 3 * (C / (N n : ℝ) ^ 4) :=
            mul_le_mul hM3 (hexp_le.trans hexp_inv) (Real.rpow_nonneg hr_pos.le _) (by positivity)
        _ = C / (N n : ℝ) := by
            field_simp [hn_pos.ne']

private lemma tendsto_log_ratio_zero {θ a₁ : ℝ} (hθ : 0 < θ) (ha₁ : 0 < a₁)
    {L_seq : ℕ → ℕ} (hL_tendsto : Tendsto L_seq atTop atTop) {m : ℕ → ℝ}
    (hm_low : ∀ᶠ n : ℕ in atTop, a₁ * ((3 ^ L_seq n : ℕ) : ℝ) ^ (3 * θ) ≤ m n) :
    Tendsto (fun n : ℕ ↦ ((L_seq n + 1 : ℕ) : ℝ) * (9 / (4 * (Real.log (m n)) ^ 2)))
      atTop (nhds 0) := by
  have hlog3 : 1 ≤ Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
  set c₀ : ℝ := 3 * θ / 2
  have hc₀ : 0 < c₀ := by positivity
  have hlin_tendsto :
      Tendsto (fun L : ℕ ↦ (3 * θ / 2) * (L : ℝ) + (Real.log a₁ - 3 * θ / 2)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds
  have hev_lin : ∀ᶠ n : ℕ in atTop,
      c₀ * ((L_seq n + 1 : ℕ) : ℝ) ≤ Real.log a₁ + (3 * θ) * (L_seq n : ℝ) := by
    filter_upwards [hL_tendsto.eventually (hlin_tendsto.eventually (eventually_ge_atTop (0 : ℝ)))]
      with n hn
    dsimp only [c₀]
    push_cast
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ (9 / (4 * c₀ ^ 2)) / ((L_seq n + 1 : ℕ) : ℝ))
      atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).comp hL_tendsto)
  refine squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall fun n ↦ by positivity
  · filter_upwards [hm_low, hev_lin] with n hml hlin
    have hpow_pos : (0 : ℝ) < ((3 ^ L_seq n : ℕ) : ℝ) := by positivity
    have hprod_pos : 0 < a₁ * ((3 ^ L_seq n : ℕ) : ℝ) ^ (3 * θ) := by positivity
    have hlog_le : Real.log (a₁ * ((3 ^ L_seq n : ℕ) : ℝ) ^ (3 * θ)) ≤ Real.log (m n) :=
      Real.log_le_log hprod_pos hml
    have hlog_eq : Real.log (a₁ * ((3 ^ L_seq n : ℕ) : ℝ) ^ (3 * θ)) =
        Real.log a₁ + (3 * θ) * ((L_seq n : ℝ) * Real.log 3) := by
      rw [Real.log_mul ha₁.ne' (Real.rpow_pos_of_pos hpow_pos _).ne',
        Real.log_rpow hpow_pos, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have h3 : (3 * θ) * (L_seq n : ℝ) ≤ (3 * θ) * ((L_seq n : ℝ) * Real.log 3) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (L_seq n : ℝ) = (L_seq n : ℝ) * 1 := (mul_one _).symm
        _ ≤ (L_seq n : ℝ) * Real.log 3 :=
            mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg _)
    have hc₀_le : c₀ * ((L_seq n + 1 : ℕ) : ℝ) ≤ Real.log (m n) := by
      linarith
    have hL1_pos : (0 : ℝ) < ((L_seq n + 1 : ℕ) : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (m n) := lt_of_lt_of_le (by positivity) hc₀_le
    rw [le_div_iff₀ hL1_pos]
    have hsq : c₀ ^ 2 * ((L_seq n + 1 : ℕ) : ℝ) ^ 2 ≤ (Real.log (m n)) ^ 2 := by
      calc c₀ ^ 2 * ((L_seq n + 1 : ℕ) : ℝ) ^ 2
          = (c₀ * ((L_seq n + 1 : ℕ) : ℝ)) ^ 2 := by ring
        _ ≤ (Real.log (m n)) ^ 2 := pow_le_pow_left₀ (by positivity) hc₀_le 2
    calc ((L_seq n + 1 : ℕ) : ℝ) * (9 / (4 * (Real.log (m n)) ^ 2)) *
            ((L_seq n + 1 : ℕ) : ℝ)
        = (9 * ((L_seq n + 1 : ℕ) : ℝ) ^ 2) / (4 * (Real.log (m n)) ^ 2) := by ring
      _ ≤ (9 * ((L_seq n + 1 : ℕ) : ℝ) ^ 2) /
            (4 * (c₀ ^ 2 * ((L_seq n + 1 : ℕ) : ℝ) ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hsq (by norm_num))
      _ = 9 / (4 * c₀ ^ 2) := by
          have hne : ((L_seq n + 1 : ℕ) : ℝ) ≠ 0 := hL1_pos.ne'
          have hc_ne : c₀ ≠ 0 := hc₀.ne'
          field_simp [hne, hc_ne]

/-- Canonical sequence `ε(mBar)` used in Lemma 1 (`lem:typical`) and padding typicality:
`mBar ^ (-1/3)` when `mBar ≥ 8` and `1/2` otherwise. -/
noncomputable def canonicalEps (mBar : ℝ) : ℝ :=
  if 8 ≤ mBar then mBar ^ (-(1 : ℝ) / 3) else (1 : ℝ) / 2

lemma canonicalEps_pos (mBar : ℝ) : 0 < canonicalEps mBar := by
  dsimp only [canonicalEps]
  split_ifs with h8
  · exact Real.rpow_pos_of_pos (by linarith) _
  · norm_num

lemma canonicalEps_le_half (mBar : ℝ) : canonicalEps mBar ≤ 1 / 2 := by
  dsimp only [canonicalEps]
  split_ifs with h8
  · have h2 : (2 : ℝ) ≤ mBar ^ ((1 : ℝ) / 3) := by
      have h8_eq : (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      exact h8_eq.trans_le (Real.rpow_le_rpow (by norm_num) h8 (by norm_num))
    have hneg : mBar ^ (-(1 : ℝ) / 3) = (mBar ^ ((1 : ℝ) / 3))⁻¹ := by
      rw [neg_div, Real.rpow_neg (by linarith)]
    rw [hneg]
    have hm_pos : 0 < mBar := by linarith
    have h2' : (1 / 2 : ℝ)⁻¹ ≤ mBar ^ ((1 : ℝ) / 3) := by norm_num; exact h2
    exact (inv_le_comm₀ (Real.rpow_pos_of_pos hm_pos ((1 : ℝ) / 3))
      (by norm_num : (0 : ℝ) < 1 / 2)).mpr h2'
  · exact le_rfl

lemma mul_canonicalEps_sq {mBar : ℝ} (h8 : 8 ≤ mBar) :
    mBar * (canonicalEps mBar) ^ 2 = mBar ^ ((1 : ℝ) / 3) := by
  have hm_pos : 0 < mBar := by linarith
  simp only [canonicalEps, h8, ↓reduceIte]
  nth_rw 1 [← Real.rpow_one mBar]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, ← Real.rpow_add hm_pos]
  congr 1
  norm_num

lemma tendsto_canonicalEps_zero {m : ℕ → ℝ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n ↦ canonicalEps (m n)) atTop (nhds 0) := by
  have h1 : Tendsto (fun n ↦ (m n) ^ (-(1 : ℝ) / 3)) atTop (nhds 0) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 3)).comp hm).congr
      (fun n ↦ by dsimp; rw [neg_div])
  refine h1.congr' ?_
  filter_upwards [hm.eventually (eventually_ge_atTop (8 : ℝ))] with n hn
  simp [canonicalEps, hn]

private lemma level_add_one_le_three_pow {L : ℕ} (hL2 : 2 ≤ L) :
    L + 1 ≤ 3 ^ L := by
  induction L with
  | zero => omega
  | succ n ih =>
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
      · omega
      · by_cases hn1 : n = 1
        · subst hn1; decide
        · have ih' := ih (by omega)
          have hpow : 3 ≤ 3 ^ n := Nat.le_self_pow (by omega) 3
          rw [pow_succ']
          omega

private lemma tendsto_prob_not_isStrongUpperTypical_zero {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {L_seq : ℕ → ℕ} (hL_tendsto : Tendsto L_seq atTop atTop)
    {q : ℕ → unitInterval}
    (hm_bounds : ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧
      ∀ᶠ n : ℕ in atTop,
        a₁ * ((3 ^ L_seq n : ℕ) : ℝ) ^ (3 * θ) ≤ expectedEdges (3 ^ L_seq n) (q n) ∧
        expectedEdges (3 ^ L_seq n) (q n) ≤ a₂ * ((3 ^ L_seq n : ℕ) : ℝ) ^ (3 * θ)) :
    Tendsto (fun n : ℕ ↦
      (binomialRandomMeasure 3 (Fin (3 ^ L_seq n)) (q n)).real
        {H : UniformHypergraph 3 (Fin (3 ^ L_seq n)) |
          ¬ IsStrongUpperTypical θ (expectedEdges (3 ^ L_seq n) (q n))
            (canonicalEps (expectedEdges (3 ^ L_seq n) (q n))) H})
      atTop (nhds 0) := by
  let N : ℕ → ℕ := fun n ↦ 3 ^ L_seq n
  let m : ℕ → ℝ := fun n ↦ expectedEdges (N n) (q n)
  let ε : ℕ → ℝ := fun n ↦ canonicalEps (m n)
  have hN_tendsto : Tendsto N atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 3)).comp hL_tendsto
  obtain ⟨a₁, a₂, ha₁, _, hm_b⟩ := hm_bounds
  have hm_tendsto : Tendsto m atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (((tendsto_rpow_atTop (by linarith : 0 < 3 * θ)).comp
        (tendsto_natCast_atTop_atTop.comp hN_tendsto)).const_mul_atTop ha₁)
    filter_upwards [hm_b] with n hn
    exact hn.1
  have hm_one_third : ∃ b₁ > 0, ∀ᶠ n : ℕ in atTop,
      b₁ * ((N n : ℕ) : ℝ) ^ θ ≤ (m n) ^ ((1 : ℝ) / 3) := by
    refine ⟨a₁ ^ ((1 : ℝ) / 3), Real.rpow_pos_of_pos ha₁ _, ?_⟩
    filter_upwards [hm_b, hN_tendsto.eventually (eventually_ge_atTop 1)] with n ⟨hml, _⟩ hN1
    have hN_pos : (0 : ℝ) < ((N n : ℕ) : ℝ) := by positivity
    calc a₁ ^ ((1 : ℝ) / 3) * ((N n : ℕ) : ℝ) ^ θ
        = a₁ ^ ((1 : ℝ) / 3) * (((N n : ℕ) : ℝ) ^ (3 * θ)) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_mul hN_pos.le]; congr 2; ring
      _ = (a₁ * ((N n : ℕ) : ℝ) ^ (3 * θ)) ^ ((1 : ℝ) / 3) := by
          rw [← Real.mul_rpow ha₁.le (Real.rpow_nonneg hN_pos.le _)]
      _ ≤ (m n) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) hml (by norm_num)
  have hm_two_thirds : ∃ b₁ > 0, ∀ᶠ n : ℕ in atTop,
      b₁ * ((N n : ℕ) : ℝ) ^ θ ≤ (m n) ^ ((2 : ℝ) / 3) := by
    obtain ⟨b₁, hb₁, h13⟩ := hm_one_third
    refine ⟨b₁, hb₁, ?_⟩
    filter_upwards [h13, hm_tendsto.eventually (eventually_ge_atTop (8 : ℝ))] with n hn hm8
    refine hn.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hL_le_N : ∀ᶠ n : ℕ in atTop, ((L_seq n + 1 : ℕ) : ℝ) ≤ ((N n : ℕ) : ℝ) := by
    filter_upwards [hL_tendsto.eventually (eventually_ge_atTop 2)] with n hL2
    exact_mod_cast level_add_one_le_three_pow hL2
  have hN2 : ∀ᶠ n : ℕ in atTop, 2 ≤ N n := hN_tendsto.eventually (eventually_ge_atTop 2)
  have hm8_ev : ∀ᶠ n : ℕ in atTop, 8 ≤ m n := hm_tendsto.eventually (eventually_ge_atTop (8 : ℝ))
  have hr_e3_0 : 0 ≤ Real.exp 1 / 3 := by positivity
  have hr_e3_1 : Real.exp 1 / 3 < 1 := by
    have := Real.exp_one_lt_three
    linarith
  have hr_13_0 : 0 ≤ 13 * Real.exp 1 / 36 := by positivity
  have hr_13_1 : 13 * Real.exp 1 / 36 < 1 := by
    have := Real.exp_one_lt_d9
    linarith
  have hr_exp_0 : 0 ≤ Real.exp (-1) := (Real.exp_pos (-1)).le
  have hr_exp_1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h_e0 : Tendsto (fun n ↦ Real.exp (-m n * (ε n) ^ 2 / 3)) atTop (nhds 0) := by
    have h := tendsto_poly_mul_rpow_zero (1 / 3) θ (Real.exp (-1)) (by norm_num) hθ0
      hr_exp_0 hr_exp_1 hN_tendsto
      (M := fun _ ↦ 1) (X := fun n ↦ (m n) ^ ((1 : ℝ) / 3))
      (Eventually.of_forall fun _ ↦ by norm_num)
      (by filter_upwards [hN2] with n hn2
          have h1 : (1 : ℝ) ≤ ((N n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N n)
          nlinarith [sq_nonneg ((N n : ℕ) : ℝ)])
      hm_one_third
    refine h.congr' ?_
    filter_upwards [hm8_ev] with n hm8
    have heq : m n * (ε n) ^ 2 = (m n) ^ ((1 : ℝ) / 3) := mul_canonicalEps_sq hm8
    rw [one_mul, Real.rpow_def_of_pos (Real.exp_pos (-1)), Real.log_exp,
      show -m n * (ε n) ^ 2 / 3 = -(m n * (ε n) ^ 2) / 3 by ring, heq]
    congr 1
    ring
  have h_Le : Tendsto (fun n ↦ ((L_seq n + 1 : ℕ) : ℝ) * Real.exp (-m n * (ε n) ^ 2 / 3))
      atTop (nhds 0) := by
    have h := tendsto_poly_mul_rpow_zero (1 / 3) θ (Real.exp (-1)) (by norm_num) hθ0
      hr_exp_0 hr_exp_1 hN_tendsto
      (M := fun n ↦ ((L_seq n + 1 : ℕ) : ℝ)) (X := fun n ↦ (m n) ^ ((1 : ℝ) / 3))
      (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
      (by filter_upwards [hL_le_N, hN2] with n hLN hn2
          have h1 : (1 : ℝ) ≤ ((N n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N n)
          nlinarith [sq_nonneg ((N n : ℕ) : ℝ)])
      hm_one_third
    refine h.congr' ?_
    filter_upwards [hm8_ev] with n hm8
    have heq : m n * (ε n) ^ 2 = (m n) ^ ((1 : ℝ) / 3) := mul_canonicalEps_sq hm8
    rw [Real.rpow_def_of_pos (Real.exp_pos (-1)), Real.log_exp,
      show -m n * (ε n) ^ 2 / 3 = -(m n * (ε n) ^ 2) / 3 by ring, heq]
    congr 2
    ring
  have h_d11 : Tendsto (fun n ↦ ((L_seq n + 1 : ℕ) : ℝ) *
      (((N n : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (18 * (m n) ^ ((1 : ℝ) / 3)))) atTop (nhds 0) := by
    have h := tendsto_poly_mul_rpow_zero 18 θ (Real.exp 1 / 3) (by norm_num) hθ0
      hr_e3_0 hr_e3_1 hN_tendsto
      (M := fun n ↦ ((L_seq n + 1 : ℕ) : ℝ) * ((N n : ℕ) : ℝ))
      (X := fun n ↦ (m n) ^ ((1 : ℝ) / 3))
      (Eventually.of_forall fun _ ↦ by positivity)
      (by filter_upwards [hL_le_N, hN2] with n hLN hn2
          have h1 : (1 : ℝ) ≤ ((N n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N n)
          nlinarith [sq_nonneg ((N n : ℕ) : ℝ)])
      hm_one_third
    exact h.congr fun n ↦ by ring
  have h_d12 : Tendsto (fun n ↦ ((L_seq n + 1 : ℕ) : ℝ) *
      (((N n : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (9 * (m n) ^ ((2 : ℝ) / 3)))) atTop (nhds 0) := by
    have h := tendsto_poly_mul_rpow_zero 9 θ (Real.exp 1 / 3) (by norm_num) hθ0
      hr_e3_0 hr_e3_1 hN_tendsto
      (M := fun n ↦ ((L_seq n + 1 : ℕ) : ℝ) * ((N n : ℕ) : ℝ))
      (X := fun n ↦ (m n) ^ ((2 : ℝ) / 3))
      (Eventually.of_forall fun _ ↦ by positivity)
      (by filter_upwards [hL_le_N, hN2] with n hLN hn2
          have h1 : (1 : ℝ) ≤ ((N n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N n)
          nlinarith [sq_nonneg ((N n : ℕ) : ℝ)])
      hm_two_thirds
    exact h.congr fun n ↦ by ring
  have h_d21 : Tendsto (fun n ↦ ((L_seq n + 1 : ℕ) : ℝ) *
      ((((N n).choose 2 : ℕ) : ℝ) * (13 * Real.exp 1 / 36) ^ (18 * (m n) ^ ((1 : ℝ) / 3))))
      atTop (nhds 0) := by
    have h := tendsto_poly_mul_rpow_zero 18 θ (13 * Real.exp 1 / 36) (by norm_num) hθ0
      hr_13_0 hr_13_1 hN_tendsto
      (M := fun n ↦ ((L_seq n + 1 : ℕ) : ℝ) * (((N n).choose 2 : ℕ) : ℝ))
      (X := fun n ↦ (m n) ^ ((1 : ℝ) / 3))
      (Eventually.of_forall fun _ ↦ by positivity)
      (by filter_upwards [hL_le_N] with n hLN
          have hch2 : (((N n).choose 2 : ℕ) : ℝ) ≤ ((N n : ℕ) : ℝ) ^ 2 := by
            have hnat : (N n).choose 2 ≤ (N n) ^ 2 := by
              rw [Nat.choose_two_right]
              exact (Nat.div_le_self _ 2).trans
                ((Nat.mul_le_mul_left _ (Nat.sub_le _ 1)).trans_eq (sq _).symm)
            exact_mod_cast hnat
          have hmul : ((L_seq n + 1 : ℕ) : ℝ) * (((N n).choose 2 : ℕ) : ℝ) ≤
              ((N n : ℕ) : ℝ) ^ 3 := by
            calc ((L_seq n + 1 : ℕ) : ℝ) * (((N n).choose 2 : ℕ) : ℝ)
                ≤ ((N n : ℕ) : ℝ) * ((N n : ℕ) : ℝ) ^ 2 :=
                  mul_le_mul hLN hch2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
              _ = ((N n : ℕ) : ℝ) ^ 3 := by ring
          exact hmul)
      hm_one_third
    exact h.congr fun n ↦ by ring
  let rhs : ℕ → ℝ := fun n ↦
    Real.exp (-m n * (ε n) ^ 2 / 3) +
    ((L_seq n + 1 : ℕ) : ℝ) * (
      (if θ > (2 : ℝ) / 3 then
        2 * (Real.exp 1 / 3) ^ (3 * m n / ((N n : ℕ) : ℝ) ^ 2) +
        2 * (Real.exp 1 / 3) ^ (9 * m n / ((N n : ℕ) : ℝ)) +
        Real.exp (-m n * (ε n) ^ 2 / 3)
      else
        9 / (4 * (Real.log (m n)) ^ 2) +
        (Real.exp 1 / 3) ^ (3 * (m n) ^ ((1 : ℝ) / 3)) +
        (Real.exp 1 / 3) ^ (9 * (m n) ^ ((2 : ℝ) / 3))) +
      ((N n : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (18 * (m n) ^ ((1 : ℝ) / 3)) +
      ((N n : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (9 * (m n) ^ ((2 : ℝ) / 3)) +
      (((N n).choose 2 : ℕ) : ℝ) *
        (13 * Real.exp 1 / 36) ^ (18 * (m n) ^ ((1 : ℝ) / 3)))
  have hrhs_tendsto : Tendsto rhs atTop (nhds 0) := by
    by_cases hθ : θ > (2 : ℝ) / 3
    · have h_t1 : Tendsto (fun n ↦ ((L_seq n + 1 : ℕ) : ℝ) *
          (2 * (Real.exp 1 / 3) ^ (3 * m n / ((N n : ℕ) : ℝ) ^ 2))) atTop (nhds 0) := by
        have h := tendsto_poly_mul_rpow_zero 3 (3 * θ - 2) (Real.exp 1 / 3) (by norm_num)
          (by linarith : 0 < 3 * θ - 2) hr_e3_0 hr_e3_1 hN_tendsto
          (M := fun n ↦ 2 * ((L_seq n + 1 : ℕ) : ℝ))
          (X := fun n ↦ m n / ((N n : ℕ) : ℝ) ^ 2)
          (Eventually.of_forall fun _ ↦ by positivity)
          (by filter_upwards [hL_le_N, hN2] with n hLN hn2
              have h2 : (2 : ℝ) ≤ ((N n : ℕ) : ℝ) := by exact_mod_cast hn2
              nlinarith [sq_nonneg ((N n : ℕ) : ℝ)])
          ⟨a₁, ha₁, by
            filter_upwards [hm_b, hN2] with n ⟨hml, _⟩ hn2
            have hN_pos : (0 : ℝ) < ((N n : ℕ) : ℝ) := by positivity
            rw [le_div_iff₀ (sq_pos_of_pos hN_pos)]
            have h2_eq : ((N n : ℕ) : ℝ) ^ 2 = ((N n : ℕ) : ℝ) ^ (2 : ℝ) :=
              (Real.rpow_natCast _ 2).symm
            calc a₁ * ((N n : ℕ) : ℝ) ^ (3 * θ - 2) * ((N n : ℕ) : ℝ) ^ 2
                = a₁ * (((N n : ℕ) : ℝ) ^ (3 * θ - 2) * ((N n : ℕ) : ℝ) ^ (2 : ℝ)) := by
                  rw [h2_eq]; ring
              _ = a₁ * ((N n : ℕ) : ℝ) ^ (3 * θ) := by
                  rw [← Real.rpow_add hN_pos]; congr 2; ring
              _ ≤ m n := hml⟩
        exact h.congr fun n ↦ by rw [mul_div_assoc]; ring
      have h_t2 : Tendsto (fun n ↦ ((L_seq n + 1 : ℕ) : ℝ) *
          (2 * (Real.exp 1 / 3) ^ (9 * m n / ((N n : ℕ) : ℝ)))) atTop (nhds 0) := by
        have h := tendsto_poly_mul_rpow_zero 9 (3 * θ - 1) (Real.exp 1 / 3) (by norm_num)
          (by linarith : 0 < 3 * θ - 1) hr_e3_0 hr_e3_1 hN_tendsto
          (M := fun n ↦ 2 * ((L_seq n + 1 : ℕ) : ℝ))
          (X := fun n ↦ m n / ((N n : ℕ) : ℝ))
          (Eventually.of_forall fun _ ↦ by positivity)
          (by filter_upwards [hL_le_N, hN2] with n hLN hn2
              have h2 : (2 : ℝ) ≤ ((N n : ℕ) : ℝ) := by exact_mod_cast hn2
              nlinarith [sq_nonneg ((N n : ℕ) : ℝ)])
          ⟨a₁, ha₁, by
            filter_upwards [hm_b, hN2] with n ⟨hml, _⟩ hn2
            have hN_pos : (0 : ℝ) < ((N n : ℕ) : ℝ) := by positivity
            rw [le_div_iff₀ hN_pos]
            calc a₁ * ((N n : ℕ) : ℝ) ^ (3 * θ - 1) * ((N n : ℕ) : ℝ)
                = a₁ * (((N n : ℕ) : ℝ) ^ (3 * θ - 1) * ((N n : ℕ) : ℝ) ^ (1 : ℝ)) := by
                  rw [Real.rpow_one]; ring
              _ = a₁ * ((N n : ℕ) : ℝ) ^ (3 * θ) := by
                  rw [← Real.rpow_add hN_pos]; congr 2; ring
              _ ≤ m n := hml⟩
        exact h.congr fun n ↦ by rw [mul_div_assoc]; ring
      have hsum : Tendsto (fun n ↦
          Real.exp (-m n * (ε n) ^ 2 / 3) +
          ((L_seq n + 1 : ℕ) : ℝ) * (2 * (Real.exp 1 / 3) ^ (3 * m n / ((N n : ℕ) : ℝ) ^ 2)) +
          ((L_seq n + 1 : ℕ) : ℝ) * (2 * (Real.exp 1 / 3) ^ (9 * m n / ((N n : ℕ) : ℝ))) +
          ((L_seq n + 1 : ℕ) : ℝ) * Real.exp (-m n * (ε n) ^ 2 / 3) +
          ((L_seq n + 1 : ℕ) : ℝ) *
            (((N n : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (18 * (m n) ^ ((1 : ℝ) / 3))) +
          ((L_seq n + 1 : ℕ) : ℝ) *
            (((N n : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (9 * (m n) ^ ((2 : ℝ) / 3))) +
          ((L_seq n + 1 : ℕ) : ℝ) *
            ((((N n).choose 2 : ℕ) : ℝ) *
              (13 * Real.exp 1 / 36) ^ (18 * (m n) ^ ((1 : ℝ) / 3)))) atTop (nhds 0) := by
        simpa using (((((h_e0.add h_t1).add h_t2).add h_Le).add h_d11).add h_d12).add h_d21
      refine hsum.congr fun n ↦ ?_
      dsimp only [rhs]
      simp only [hθ, ↓reduceIte]
      ring
    · have h_log : Tendsto (fun n ↦
          ((L_seq n + 1 : ℕ) : ℝ) * (9 / (4 * (Real.log (m n)) ^ 2))) atTop (nhds 0) :=
        tendsto_log_ratio_zero (by linarith) ha₁ hL_tendsto
          (hm_b.mono fun _ h ↦ h.1)
      have h_f1 : Tendsto (fun n ↦
          ((L_seq n + 1 : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (3 * (m n) ^ ((1 : ℝ) / 3)))
          atTop (nhds 0) :=
        tendsto_poly_mul_rpow_zero 3 θ (Real.exp 1 / 3) (by norm_num) hθ0 hr_e3_0 hr_e3_1
          hN_tendsto
          (M := fun n ↦ ((L_seq n + 1 : ℕ) : ℝ)) (X := fun n ↦ (m n) ^ ((1 : ℝ) / 3))
          (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
          (by filter_upwards [hL_le_N, hN2] with n hLN hn2
              have h1 : (1 : ℝ) ≤ ((N n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N n)
              nlinarith [sq_nonneg ((N n : ℕ) : ℝ)])
          hm_one_third
      have h_f2 : Tendsto (fun n ↦
          ((L_seq n + 1 : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (9 * (m n) ^ ((2 : ℝ) / 3)))
          atTop (nhds 0) :=
        tendsto_poly_mul_rpow_zero 9 θ (Real.exp 1 / 3) (by norm_num) hθ0 hr_e3_0 hr_e3_1
          hN_tendsto
          (M := fun n ↦ ((L_seq n + 1 : ℕ) : ℝ)) (X := fun n ↦ (m n) ^ ((2 : ℝ) / 3))
          (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
          (by filter_upwards [hL_le_N, hN2] with n hLN hn2
              have h1 : (1 : ℝ) ≤ ((N n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N n)
              nlinarith [sq_nonneg ((N n : ℕ) : ℝ)])
          hm_two_thirds
      have hsum : Tendsto (fun n ↦
          Real.exp (-m n * (ε n) ^ 2 / 3) +
          ((L_seq n + 1 : ℕ) : ℝ) * (9 / (4 * (Real.log (m n)) ^ 2)) +
          ((L_seq n + 1 : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (3 * (m n) ^ ((1 : ℝ) / 3)) +
          ((L_seq n + 1 : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (9 * (m n) ^ ((2 : ℝ) / 3)) +
          ((L_seq n + 1 : ℕ) : ℝ) *
            (((N n : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (18 * (m n) ^ ((1 : ℝ) / 3))) +
          ((L_seq n + 1 : ℕ) : ℝ) *
            (((N n : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (9 * (m n) ^ ((2 : ℝ) / 3))) +
          ((L_seq n + 1 : ℕ) : ℝ) *
            ((((N n).choose 2 : ℕ) : ℝ) *
              (13 * Real.exp 1 / 36) ^ (18 * (m n) ^ ((1 : ℝ) / 3)))) atTop (nhds 0) := by
        simpa using (((((h_e0.add h_log).add h_f1).add h_f2).add h_d11).add h_d12).add h_d21
      refine hsum.congr fun n ↦ ?_
      dsimp only [rhs]
      simp only [hθ, ↓reduceIte]
      ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hrhs_tendsto
  filter_upwards [hL_tendsto.eventually (eventually_ge_atTop 3), hm8_ev] with n hL3 hm8
  exact prob_not_isStrongUpperTypical_le hL3 θ (q n) (canonicalEps_pos (m n))
    (canonicalEps_le_half (m n)) hm8

end DecayHelpers

/-! ### 3. Lemma 1 (`lem:typical`) and coupled dummy-vertex padding -/

section MainTypicalLemmas

private lemma measurableSet_uniformHypergraph_fin {r n : ℕ}
    (S : Set (UniformHypergraph r (Fin n))) :
    MeasurableSet S := by
  classical
  let F : Finset (Finset (Finset (Fin n))) :=
    (Finset.univ : Finset (Finset (Fin n))).powerset.filter
      (fun E : Finset (Finset (Fin n)) ↦ ofEdgeSet r (Fin n) (E : Set (Finset (Fin n))) ∈ S)
  have hS : S = ⋃ E ∈ F,
      ({ofEdgeSet r (Fin n) (E : Set (Finset (Fin n)))} :
        Set (UniformHypergraph r (Fin n))) := by
    ext H
    simp only [F, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and, Set.mem_singleton_iff, exists_prop]
    refine ⟨fun hH ↦ ⟨H.edges, ?_, ?_⟩, ?_⟩
    · simpa [ofEdgeSet_edges] using hH
    · exact (ofEdgeSet_edges H).symm
    · rintro ⟨E, hES, rfl⟩
      exact hES
  rw [hS]
  exact Finset.measurableSet_biUnion _ fun E _ ↦ measurableSet_singleton _

private lemma lemma_typical_pow_three_lower_tendsto {θ : ℝ} (hθ0 : 0 < θ)
    {q : ℕ → unitInterval}
    {a₁ : ℝ} (ha₁ : 0 < a₁)
    (hm_low : ∀ᶠ L : ℕ in atTop,
      a₁ * ((3 ^ L : ℕ) : ℝ) ^ (3 * θ) ≤ expectedEdges (3 ^ L) (q L)) :
    Tendsto (fun L : ℕ ↦
      (binomialRandomMeasure 3 (Fin (3 ^ L)) (q L)).real
        {H : UniformHypergraph 3 (Fin (3 ^ L)) |
          ¬ ((1 - canonicalEps (expectedEdges (3 ^ L) (q L))) *
              expectedEdges (3 ^ L) (q L) ≤ (#H.edges : ℝ))})
      atTop (nhds 0) := by
  let N : ℕ → ℕ := fun L ↦ 3 ^ L
  let m : ℕ → ℝ := fun L ↦ expectedEdges (N L) (q L)
  let ε : ℕ → ℝ := fun L ↦ canonicalEps (m L)
  have hN_tendsto : Tendsto N atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 3)
  have hm_tendsto : Tendsto m atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (((tendsto_rpow_atTop (by linarith : 0 < 3 * θ)).comp
        (tendsto_natCast_atTop_atTop.comp hN_tendsto)).const_mul_atTop ha₁)
    filter_upwards [hm_low] with L hL
    exact hL
  have hm_one_third : ∃ b₁ > 0, ∀ᶠ L : ℕ in atTop,
      b₁ * ((N L : ℕ) : ℝ) ^ θ ≤ (m L) ^ ((1 : ℝ) / 3) := by
    refine ⟨a₁ ^ ((1 : ℝ) / 3), Real.rpow_pos_of_pos ha₁ _, ?_⟩
    filter_upwards [hm_low, eventually_ge_atTop 1] with L hml hL1
    have hN_pos : (0 : ℝ) < ((N L : ℕ) : ℝ) := by positivity
    calc a₁ ^ ((1 : ℝ) / 3) * ((N L : ℕ) : ℝ) ^ θ
        = a₁ ^ ((1 : ℝ) / 3) * (((N L : ℕ) : ℝ) ^ (3 * θ)) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_mul hN_pos.le]; congr 2; ring
      _ = (a₁ * ((N L : ℕ) : ℝ) ^ (3 * θ)) ^ ((1 : ℝ) / 3) := by
          rw [← Real.mul_rpow ha₁.le (Real.rpow_nonneg hN_pos.le _)]
      _ ≤ (m L) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) hml (by norm_num)
  have hm8_ev : ∀ᶠ L : ℕ in atTop, 8 ≤ m L := hm_tendsto.eventually (eventually_ge_atTop (8 : ℝ))
  have hr_exp_0 : 0 ≤ Real.exp (-1) := (Real.exp_pos (-1)).le
  have hr_exp_1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h_e2 : Tendsto (fun L ↦ Real.exp (-m L * (ε L) ^ 2 / 2)) atTop (nhds 0) := by
    have h := tendsto_poly_mul_rpow_zero (1 / 2) θ (Real.exp (-1)) (by norm_num) hθ0
      hr_exp_0 hr_exp_1 hN_tendsto
      (M := fun _ ↦ 1) (X := fun L ↦ (m L) ^ ((1 : ℝ) / 3))
      (Eventually.of_forall fun _ ↦ by norm_num)
      (by filter_upwards [eventually_ge_atTop 1] with L hL1
          have h1 : (1 : ℝ) ≤ ((N L : ℕ) : ℝ) := by
            exact_mod_cast Nat.one_le_pow L 3 (by decide)
          nlinarith [sq_nonneg ((N L : ℕ) : ℝ)])
      hm_one_third
    refine h.congr' ?_
    filter_upwards [hm8_ev] with L hm8
    have heq : -m L * (ε L) ^ 2 / 2 = -(1 : ℝ) * ((1 / 2) * (m L) ^ ((1 : ℝ) / 3)) := by
      rw [← mul_canonicalEps_sq hm8]; ring
    rw [one_mul, Real.rpow_def_of_pos (Real.exp_pos (-1)), Real.log_exp, heq]
  have h_e3 : Tendsto (fun L ↦ Real.exp (-m L * (ε L) ^ 2 / 3)) atTop (nhds 0) := by
    have h := tendsto_poly_mul_rpow_zero (1 / 3) θ (Real.exp (-1)) (by norm_num) hθ0
      hr_exp_0 hr_exp_1 hN_tendsto
      (M := fun _ ↦ 1) (X := fun L ↦ (m L) ^ ((1 : ℝ) / 3))
      (Eventually.of_forall fun _ ↦ by norm_num)
      (by filter_upwards [eventually_ge_atTop 1] with L hL1
          have h1 : (1 : ℝ) ≤ ((N L : ℕ) : ℝ) := by
            exact_mod_cast Nat.one_le_pow L 3 (by decide)
          nlinarith [sq_nonneg ((N L : ℕ) : ℝ)])
      hm_one_third
    refine h.congr' ?_
    filter_upwards [hm8_ev] with L hm8
    have heq : -m L * (ε L) ^ 2 / 3 = -(1 : ℝ) * ((1 / 3) * (m L) ^ ((1 : ℝ) / 3)) := by
      rw [← mul_canonicalEps_sq hm8]; ring
    rw [one_mul, Real.rpow_def_of_pos (Real.exp_pos (-1)), Real.log_exp, heq]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (zero_add (0 : ℝ) ▸ h_e2.add h_e3)
  filter_upwards [hm8_ev] with L hm8
  let P := binomialRandomMeasure 3 (Fin (N L)) (q L)
  let A : Set (UniformHypergraph 3 (Fin (N L))) :=
    {H | ¬ ((1 - ε L) * m L ≤ (#H.edges : ℝ))}
  let B : Set (UniformHypergraph 3 (Fin (N L))) :=
    {H | ¬ ((1 - ε L) * m L ≤ (#H.edges : ℝ) ∧ (#H.edges : ℝ) ≤ (1 + ε L) * m L)}
  have hsub : A ⊆ B := by
    intro H hH
    simp only [A, B, Set.mem_ofPred_eq, not_and_or] at hH ⊢
    exact Or.inl hH
  have hε1 : ε L ≤ 1 := (canonicalEps_le_half (m L)).trans (by norm_num)
  exact (measureReal_mono (μ := P) hsub (measure_ne_top P B)).trans
    (prob_not_card_edges_bounds (N L) (q L) (canonicalEps_pos (m L)) hε1)

/-- **Lemma 1 (`lem:typical`)** on `n = 3 ^ L` vertices: for fixed `θ ∈ (0, 1)` and
`q_L = Θ((3 ^ L)^{-3(1 - θ)})`, there exists a sequence `(ε_L)` with `ε_L → 0` such that
`ℙ[H ∈ 𝒯(ε_L)] → 1` as `L → ∞`. -/
theorem lemma_typical_pow_three {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℕ → unitInterval}
    (hq : (fun L : ℕ ↦ (q L : ℝ)) =Θ[atTop]
      (fun L : ℕ ↦ ((3 ^ L : ℕ) : ℝ) ^ (-3 * (1 - θ)))) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
      Tendsto (fun L : ℕ ↦
        (binomialRandomMeasure 3 (Fin (3 ^ L)) (q L)).real
          {H : UniformHypergraph 3 (Fin (3 ^ L)) |
            IsTypical θ (expectedEdges (3 ^ L) (q L)) (ε L) H})
        atTop (nhds 1) := by
  let N : ℕ → ℕ := fun L ↦ 3 ^ L
  let m : ℕ → ℝ := fun L ↦ expectedEdges (N L) (q L)
  let ε : ℕ → ℝ := fun L ↦ canonicalEps (m L)
  have hN_tendsto : Tendsto N atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 3)
  have hq_bound : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ L : ℕ in atTop,
        c₁ * ((N L : ℕ) : ℝ) ^ (-3 * (1 - θ)) ≤ (q L : ℝ) ∧
        (q L : ℝ) ≤ c₂ * ((N L : ℕ) : ℝ) ^ (-3 * (1 - θ)) := by
    obtain ⟨hO1, hO2⟩ := hq
    rw [Asymptotics.isBigO_iff] at hO1 hO2
    obtain ⟨C₂, hC₂⟩ := hO1
    obtain ⟨C₁, hC₁⟩ := hO2
    refine ⟨1 / max C₁ 1, max C₂ 1, by positivity, by positivity, ?_⟩
    filter_upwards [hC₁, hC₂] with L hL1 hL2
    have hN_pos : (0 : ℝ) < ((N L : ℕ) : ℝ) := by positivity
    have hr_pos : 0 < ((N L : ℕ) : ℝ) ^ (-3 * (1 - θ)) := Real.rpow_pos_of_pos hN_pos _
    have hq_nn : 0 ≤ (q L : ℝ) := unitInterval.nonneg (q L)
    rw [Real.norm_of_nonneg hr_pos.le, Real.norm_of_nonneg hq_nn] at hL1 hL2
    have hmax1 : 0 < max C₁ 1 := by positivity
    refine ⟨?_, ?_⟩
    · rw [one_div, inv_mul_eq_div, div_le_iff₀ hmax1]
      calc ((N L : ℕ) : ℝ) ^ (-3 * (1 - θ))
          ≤ C₁ * (q L : ℝ) := hL1
        _ ≤ max C₁ 1 * (q L : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) hq_nn
        _ = (q L : ℝ) * max C₁ 1 := mul_comm _ _
    · exact hL2.trans (mul_le_mul_of_nonneg_right (le_max_left C₂ 1) hr_pos.le)
  obtain ⟨c₁, c₂, hc₁, hc₂, hq_bound⟩ := hq_bound
  have hm_bounds : ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧
      ∀ᶠ L : ℕ in atTop,
        a₁ * ((N L : ℕ) : ℝ) ^ (3 * θ) ≤ m L ∧
        m L ≤ a₂ * ((N L : ℕ) : ℝ) ^ (3 * θ) := by
    refine ⟨c₁ / 12, c₂ / 6, by positivity, by positivity, ?_⟩
    filter_upwards [hq_bound, eventually_ge_atTop 2] with L ⟨hql, hqu⟩ hL2
    have hN6 : 6 ≤ N L := (by decide : 6 ≤ 3 ^ 2).trans (Nat.pow_le_pow_right (by decide) hL2)
    have hN_pos : (0 : ℝ) < ((N L : ℕ) : ℝ) := by positivity
    have hch_low : ((N L : ℕ) : ℝ) ^ 3 ≤ 12 * ((N L).choose 3 : ℝ) := by
      exact_mod_cast cube_le_choose_three_aux hN6
    have hch_hi : 6 * ((N L).choose 3 : ℝ) ≤ ((N L : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast (choose_three_le_cube_aux (n := N L))
    have hrpow_eq : ((N L : ℕ) : ℝ) ^ (-3 * (1 - θ)) * ((N L : ℕ) : ℝ) ^ 3 =
        ((N L : ℕ) : ℝ) ^ (3 * θ) := by
      rw [show ((N L : ℕ) : ℝ) ^ (3 : ℕ) = ((N L : ℕ) : ℝ) ^ (3 : ℝ) by norm_num,
        ← Real.rpow_add hN_pos]
      congr 1
      ring
    refine ⟨?_, ?_⟩
    · calc (c₁ / 12) * ((N L : ℕ) : ℝ) ^ (3 * θ)
          = (c₁ * ((N L : ℕ) : ℝ) ^ (-3 * (1 - θ))) * (((N L : ℕ) : ℝ) ^ 3 / 12) := by
            rw [← hrpow_eq]; ring
        _ ≤ (q L : ℝ) * ((N L).choose 3 : ℝ) :=
            mul_le_mul hql (by linarith) (by positivity) (unitInterval.nonneg _)
    · calc (q L : ℝ) * ((N L).choose 3 : ℝ)
          ≤ (c₂ * ((N L : ℕ) : ℝ) ^ (-3 * (1 - θ))) * (((N L : ℕ) : ℝ) ^ 3 / 6) :=
            mul_le_mul hqu (by linarith) (Nat.cast_nonneg _) (by positivity)
        _ = (c₂ / 6) * ((N L : ℕ) : ℝ) ^ (3 * θ) := by
            rw [← hrpow_eq]; ring
  obtain ⟨a₁, a₂, ha₁, ha₂, hm_b⟩ := hm_bounds
  have hm_tendsto : Tendsto m atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (((tendsto_rpow_atTop (by linarith : 0 < 3 * θ)).comp
        (tendsto_natCast_atTop_atTop.comp hN_tendsto)).const_mul_atTop ha₁)
    filter_upwards [hm_b] with L hL
    exact hL.1
  have h_low := lemma_typical_pow_three_lower_tendsto hθ0 ha₁ (hm_b.mono fun _ h ↦ h.1)
  have h_strong := tendsto_prob_not_isStrongUpperTypical_zero hθ0 hθ1 tendsto_id
    ⟨a₁, a₂, ha₁, ha₂, hm_b⟩
  have h_fail : Tendsto (fun L ↦
      (binomialRandomMeasure 3 (Fin (N L)) (q L)).real
        {H : UniformHypergraph 3 (Fin (N L)) | ¬ IsTypical θ (m L) (ε L) H})
      atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun L ↦ ?_) (zero_add (0 : ℝ) ▸ h_low.add h_strong)
    let P := binomialRandomMeasure 3 (Fin (N L)) (q L)
    let A : Set (UniformHypergraph 3 (Fin (N L))) := {H | ¬ ((1 - ε L) * m L ≤ (#H.edges : ℝ))}
    let B : Set (UniformHypergraph 3 (Fin (N L))) := {H | ¬ IsStrongUpperTypical θ (m L) (ε L) H}
    have hsub : {H : UniformHypergraph 3 (Fin (N L)) | ¬ IsTypical θ (m L) (ε L) H} ⊆ A ∪ B := by
      intro H hH
      simp only [A, B, Set.mem_ofPred_eq, Set.mem_union] at hH ⊢
      by_contra hnot
      push Not at hnot
      exact hH (hnot.2.isTypical hnot.1)
    exact (measureReal_mono (μ := P) hsub (measure_ne_top P (A ∪ B))).trans
      (measureReal_union_le (μ := P) A B)
  refine ⟨ε, tendsto_canonicalEps_zero hm_tendsto, ?_⟩
  have h_one : Tendsto (fun L ↦
      1 - (binomialRandomMeasure 3 (Fin (N L)) (q L)).real
        {H : UniformHypergraph 3 (Fin (N L)) | ¬ IsTypical θ (m L) (ε L) H})
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub h_fail
  refine h_one.congr fun L ↦ ?_
  let P := binomialRandomMeasure 3 (Fin (N L)) (q L)
  let S : Set (UniformHypergraph 3 (Fin (N L))) := {H | IsTypical θ (m L) (ε L) H}
  have hS : MeasurableSet S := measurableSet_uniformHypergraph_fin S
  have hcompl_eq : {H : UniformHypergraph 3 (Fin (N L)) | ¬ IsTypical θ (m L) (ε L) H} = Sᶜ := rfl
  rw [hcompl_eq]
  change 1 - P.real Sᶜ = P.real S
  rw [probReal_compl_eq_one_sub hS]
  ring

/-- Dummy-vertex padding level `⌈log_3 n⌉₊`. -/
def padLevel (n : ℕ) : ℕ := Nat.clog 3 n

/-- Canonical vertex embedding `Fin n ↪ Fin (3 ^ padLevel n)` for dummy-vertex padding. -/
def padEmbed (n : ℕ) : Fin n ↪ Fin (3 ^ padLevel n) :=
  Fin.castLEEmb (Nat.le_pow_clog (by decide) n)

lemma le_three_pow_padLevel (n : ℕ) : n ≤ 3 ^ padLevel n :=
  Nat.le_pow_clog (by decide) n

lemma three_pow_padLevel_le_three_mul {n : ℕ} (hn : 2 ≤ n) :
    3 ^ padLevel n ≤ 3 * n := by
  have h1 : 1 ≤ padLevel n := by
    by_contra h0
    have hp0 : padLevel n = 0 := by omega
    have hle := le_three_pow_padLevel n
    rw [hp0, pow_zero] at hle
    omega
  have hlt : 3 ^ (padLevel n - 1) < n :=
    Nat.pow_pred_clog_lt_self 3 (by omega)
  have heq : 3 ^ padLevel n = 3 * 3 ^ (padLevel n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ']
  omega

lemma expectedEdges_padLevel_bounds {n : ℕ} (hn6 : 6 ≤ n) (q : unitInterval) :
    expectedEdges n q ≤ expectedEdges (3 ^ padLevel n) q ∧
    expectedEdges (3 ^ padLevel n) q ≤ 54 * expectedEdges n q := by
  have hnN : n ≤ 3 ^ padLevel n := le_three_pow_padLevel n
  have hN3n : 3 ^ padLevel n ≤ 3 * n := three_pow_padLevel_le_three_mul (by omega)
  have hch1 : n.choose 3 ≤ (3 ^ padLevel n).choose 3 := Nat.choose_le_choose 3 hnN
  have hch2 : (3 ^ padLevel n).choose 3 ≤ 54 * n.choose 3 := by
    have h1 : 6 * (3 ^ padLevel n).choose 3 ≤ (3 ^ padLevel n) ^ 3 := choose_three_le_cube_aux
    have h2 : (3 ^ padLevel n) ^ 3 ≤ (3 * n) ^ 3 := Nat.pow_le_pow_left hN3n 3
    have h3 : (3 * n) ^ 3 = 27 * n ^ 3 := by ring
    have h4 : n ^ 3 ≤ 12 * n.choose 3 := cube_le_choose_three_aux hn6
    omega
  have hr1 : (n.choose 3 : ℝ) ≤ ((3 ^ padLevel n).choose 3 : ℝ) := by exact_mod_cast hch1
  have hr2 : ((3 ^ padLevel n).choose 3 : ℝ) ≤ 54 * (n.choose 3 : ℝ) := by exact_mod_cast hch2
  rw [expectedEdges_def, expectedEdges_def]
  refine ⟨mul_le_mul_of_nonneg_left hr1 (unitInterval.nonneg q), ?_⟩
  calc (q : ℝ) * ((3 ^ padLevel n).choose 3 : ℝ)
      ≤ (q : ℝ) * (54 * (n.choose 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hr2 (unitInterval.nonneg q)
    _ = 54 * ((q : ℝ) * (n.choose 3 : ℝ)) := by ring

lemma tendsto_padLevel_atTop : Tendsto padLevel atTop atTop := by
  refine tendsto_atTop.mpr fun k ↦ ?_
  filter_upwards [eventually_ge_atTop (3 ^ k)] with n hn
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (hn.trans (le_three_pow_padLevel n))

/-- Coupled dummy-vertex padding (`Section 2.1`): for any `θ ∈ (0, 1)` and edge probability
`q_n = Θ(n^{-3(1 - θ)})`, embedding `H_0 ~ ER(n, q_n)` into `Fin (3 ^ padLevel n)` yields an
upper-typical hypergraph (`IsUpperTypical`) with probability tending to `1` as `n → ∞`. -/
theorem lemma_padded_upperTypical {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {q : ℕ → unitInterval}
    (hq : (fun n : ℕ ↦ (q n : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-3 * (1 - θ)))) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦
        (binomialRandomMeasure 3 (Fin n) (q n)).real
          {H₀ : UniformHypergraph 3 (Fin n) |
            IsUpperTypical θ (expectedEdges (3 ^ padLevel n) (q n)) (ε n)
              (mapEmbedding (padEmbed n) H₀)})
        atTop (nhds 1) := by
  let N : ℕ → ℕ := fun n ↦ 3 ^ padLevel n
  let m : ℕ → ℝ := fun n ↦ expectedEdges (N n) (q n)
  let ε : ℕ → ℝ := fun n ↦ canonicalEps (m n)
  have hN_tendsto : Tendsto N atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 3)).comp tendsto_padLevel_atTop
  obtain ⟨a₁, a₂, ha₁, ha₂, hm_n_bounds⟩ := expectedEdges_bounds hq
  have hm_bounds : ∃ b₁ b₂ : ℝ, 0 < b₁ ∧ 0 < b₂ ∧
      ∀ᶠ n : ℕ in atTop,
        b₁ * ((N n : ℕ) : ℝ) ^ (3 * θ) ≤ m n ∧
        m n ≤ b₂ * ((N n : ℕ) : ℝ) ^ (3 * θ) := by
    refine ⟨a₁ / (3 : ℝ) ^ (3 * θ), 54 * a₂, by positivity, by positivity, ?_⟩
    filter_upwards [hm_n_bounds, eventually_ge_atTop 6] with n ⟨hnl, hnu⟩ hn6
    obtain ⟨hm_ge, hm_le⟩ := expectedEdges_padLevel_bounds hn6 (q n)
    have hn_le_N : (n : ℝ) ≤ ((N n : ℕ) : ℝ) := by exact_mod_cast le_three_pow_padLevel n
    have hN_le_3n : ((N n : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by
      exact_mod_cast three_pow_padLevel_le_three_mul (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h3_pos : (0 : ℝ) < (3 : ℝ) ^ (3 * θ) := by positivity
    refine ⟨?_, ?_⟩
    · have hpow_le : ((N n : ℕ) : ℝ) ^ (3 * θ) ≤ (3 * (n : ℝ)) ^ (3 * θ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hN_le_3n (by positivity)
      rw [Real.mul_rpow (by norm_num) hn_pos.le] at hpow_le
      calc (a₁ / (3 : ℝ) ^ (3 * θ)) * ((N n : ℕ) : ℝ) ^ (3 * θ)
          ≤ (a₁ / (3 : ℝ) ^ (3 * θ)) * ((3 : ℝ) ^ (3 * θ) * (n : ℝ) ^ (3 * θ)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = a₁ * (n : ℝ) ^ (3 * θ) := by field_simp [h3_pos.ne']
        _ ≤ expectedEdges n (q n) := hnl
        _ ≤ m n := hm_ge
    · calc m n ≤ 54 * expectedEdges n (q n) := hm_le
        _ ≤ 54 * (a₂ * (n : ℝ) ^ (3 * θ)) := mul_le_mul_of_nonneg_left hnu (by norm_num)
        _ = (54 * a₂) * (n : ℝ) ^ (3 * θ) := by ring
        _ ≤ (54 * a₂) * ((N n : ℕ) : ℝ) ^ (3 * θ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hn_pos.le hn_le_N (by positivity)) (by positivity)
  obtain ⟨b₁, b₂, hb₁, hb₂, hm_b⟩ := hm_bounds
  have hm_tendsto : Tendsto m atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (((tendsto_rpow_atTop (by linarith : 0 < 3 * θ)).comp
        (tendsto_natCast_atTop_atTop.comp hN_tendsto)).const_mul_atTop hb₁)
    filter_upwards [hm_b] with n hn
    exact hn.1
  have h_strong_fail : Tendsto (fun n ↦
      (binomialRandomMeasure 3 (Fin (N n)) (q n)).real
        {H : UniformHypergraph 3 (Fin (N n)) | ¬ IsStrongUpperTypical θ (m n) (ε n) H})
      atTop (nhds 0) :=
    tendsto_prob_not_isStrongUpperTypical_zero hθ0 hθ1 tendsto_padLevel_atTop
      ⟨b₁, b₂, hb₁, hb₂, hm_b⟩
  have h_strong_succ : Tendsto (fun n ↦
      (binomialRandomMeasure 3 (Fin (N n)) (q n)).real
        {H : UniformHypergraph 3 (Fin (N n)) | IsStrongUpperTypical θ (m n) (ε n) H})
      atTop (nhds 1) := by
    have h1 : Tendsto (fun n ↦
        1 - (binomialRandomMeasure 3 (Fin (N n)) (q n)).real
          {H : UniformHypergraph 3 (Fin (N n)) | ¬ IsStrongUpperTypical θ (m n) (ε n) H})
        atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub h_strong_fail
    refine h1.congr fun n ↦ ?_
    let P := binomialRandomMeasure 3 (Fin (N n)) (q n)
    let S : Set (UniformHypergraph 3 (Fin (N n))) := {H | IsStrongUpperTypical θ (m n) (ε n) H}
    have hS : MeasurableSet S := measurableSet_uniformHypergraph_fin S
    have hcompl_eq : {H : UniformHypergraph 3 (Fin (N n)) |
        ¬ IsStrongUpperTypical θ (m n) (ε n) H} = Sᶜ := rfl
    rw [hcompl_eq]
    change 1 - P.real Sᶜ = P.real S
    rw [probReal_compl_eq_one_sub hS]
    ring
  refine ⟨ε, tendsto_canonicalEps_zero hm_tendsto, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h_strong_succ tendsto_const_nhds
    (fun n ↦ ?_) (fun n ↦ ?_)
  · let P_N := binomialRandomMeasure 3 (Fin (N n)) (q n)
    let P_n := binomialRandomMeasure 3 (Fin n) (q n)
    let S_n : Set (UniformHypergraph 3 (Fin n)) :=
      {H₀ | IsUpperTypical θ (m n) (ε n) (mapEmbedding (padEmbed n) H₀)}
    have hS_n : MeasurableSet S_n := measurableSet_uniformHypergraph_fin S_n
    have hmap_eq : P_n = P_N.map (comapEmbedding (padEmbed n)) :=
      (map_comapEmbedding_binomialRandomMeasure (padEmbed n) (q n)).symm
    have hreal_map : P_n.real S_n = P_N.real (comapEmbedding (padEmbed n) ⁻¹' S_n) := by
      rw [hmap_eq, measureReal_def,
        Measure.map_apply (measurable_comapEmbedding (padEmbed n)) hS_n, measureReal_def]
    rw [hreal_map]
    refine measureReal_mono (μ := P_N) (fun H hH ↦ ?_) (measure_ne_top P_N _)
    exact (hH.mono (mapEmbedding_comapEmbedding_edges_subset (padEmbed n) H)).isUpperTypical
  · rw [← probReal_univ (μ := binomialRandomMeasure 3 (Fin n) (q n))]
    exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)

end MainTypicalLemmas

end Papers.arxiv_2605_09970
