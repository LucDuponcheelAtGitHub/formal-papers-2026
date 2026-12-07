module

/- Source paper attribution (adapted work):
Title: A Non-Autonomous Model for Parabolic Implosion
Authors: Katelynn Huneycutt, Samantha Sandberg-Clark, Liz Vivas
Source: arXiv:2601.16311 (v1), https://arxiv.org/abs/2601.16311
Copyright: Copyright (c) 2026 Katelynn Huneycutt, Samantha Sandberg-Clark, Liz Vivas
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2601_16311.ChebyshevPerturbations

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Cancellation Corollaries and Perturbation Limits for `polyQ` and `polyR`

Section 3 cancellation corollaries and limit theorems for `arXiv:2601.16311v1` (*A Non-Autonomous
Model for Parabolic Implosion*, by Katelynn Huneycutt, Samantha Sandberg-Clark, and Liz Vivas).

## Main declarations

* `Papers.arxiv_2601_16311.sum_consecutive_mul_unpertT_le`,
  `Papers.arxiv_2601_16311.sum_expsums_mul_unpertT_eq_zero`,
  `Papers.arxiv_2601_16311.norm_sum_expsums_mul_unpertT_le`: cancellation sum bounds.
* `Papers.arxiv_2601_16311.polyQ_limits_of_pert`,
  `Papers.arxiv_2601_16311.polyQ_limits_of_exp_seq`: limits `q_{N-1} + ρ_N⁻¹ → 0`,
  `q_N → 0`, and `q_{N+1} → 1`.
* `Papers.arxiv_2601_16311.polyR_eq_sub_shifted`,
  `Papers.arxiv_2601_16311.polyR_limits_of_pert`,
  `Papers.arxiv_2601_16311.polyR_limits_of_exp_seq`: shifted decomposition
  `r_k = q_k - (ρ + b 1) s_{k-1}` and limits `r_N → 1`, `r_{N+1} → 1`.

## Source correspondence

`arXiv:2601.16311v1`, Section 3 (`sec:orthogonalpolynomials`):

* `sum_consecutive_mul_unpertT_le`: `\label{consecutive}`.
* `sum_expsums_mul_unpertT_eq_zero`, `norm_sum_expsums_mul_unpertT_le`: `\label{expsums}`.
* `polyQ_limits_of_pert`, `polyQ_limits_of_exp_seq`: `\label{prop:qklimits}`.
* `polyR_eq_sub_shifted`: `\label{lem:r_kdiffeq}`.
* `polyR_limits_of_pert`, `polyR_limits_of_exp_seq`: `\label{prop:rklimits}`.

## Formalization Notes

None. Formalization notes for `arXiv:2601.16311v1`, Section 3:

* In the recurrences of Section 3 (`\label{prop:qklimits}` and `\label{lem:r_kdiffeq}`), the
  recurrence relation is written for `k ≥ 2`, whereas computing `q_2`, `r_2`, and `s_2` from the
  initial pair `(x_0, x_1)` uses the same recurrence starting at `k = 1`.
* In `\label{expsums}`, exact vanishing `∑_{k=1}^{N-1} a_k T_k = 0` holds for `N ≥ 3` (where
  `ρ ^ 2 = exp (4 * π * I / N) ≠ 1`); at `N = 2` (`ρ = -1`), the sum equals `-C / 4`, which still
  satisfies the required bound `‖C‖ / (2 * N)`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Topology

namespace Papers.arxiv_2601_16311

private lemma sum_Icc_two_mul_eq_pairs (f : ℕ → ℂ) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 (2 * m), f j = ∑ i ∈ Finset.range m, (f (2 * i + 1) + f (2 * i + 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Finset.Icc 1 (2 * (m + 1)) = insert (2 * m + 2) (Finset.Icc 1 (2 * m + 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 (2 * m + 1) = insert (2 * m + 1) (Finset.Icc 1 (2 * m)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), h2, Finset.sum_insert (by simp), ih,
      Finset.sum_range_succ]; ring

/-- **Paired odd-even summation bound**: if `‖c_k‖ ≤ C` for `1 ≤ k ≤ N - 1`
and `‖c_k + c_{k+1}‖ ≤ C / N` for odd `k` with `k + 1 ≤ N - 1`, then
`‖∑_{k=1}^{N-1} (c_k / N^2) T_k‖ ≤ 2 C / N` for all `N ≥ 2`. -/
theorem sum_consecutive_mul_unpertT_le {C : ℝ} (hC : 0 ≤ C) {N : ℕ} (hN : 2 ≤ N)
    {c : ℕ → ℂ} (hc_bdd : ∀ k ∈ Finset.Icc 1 (N - 1), ‖c k‖ ≤ C)
    (hc_pair : ∀ k ∈ Finset.Icc 1 (N - 2), Odd k → ‖c k + c (k + 1)‖ ≤ C / N) :
    let ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
    ‖∑ k ∈ Finset.Icc 1 (N - 1), (c k / (N : ℂ) ^ 2) * unpertT ρ₀ k‖ ≤ 2 * C / N := by
  dsimp only; set ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hρ_norm : ‖ρ₀‖ = 1 := norm_exp_two_pi_mul_I_div N
  set m : ℕ := (N - 1) / 2
  have hpair_le : ∀ i ∈ Finset.range m,
      ‖c (2 * i + 1) * unpertT ρ₀ (2 * i + 1) + c (2 * i + 2) * unpertT ρ₀ (2 * i + 2)‖ ≤
        (3 / 2 : ℝ) * C := fun i hi ↦ by
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hpair := hc_pair (2 * i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) ⟨i, by ring⟩
    have hbdd := hc_bdd (2 * i + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [show c (2 * i + 1) * unpertT ρ₀ (2 * i + 1) + c (2 * i + 2) * unpertT ρ₀ (2 * i + 2) =
      (c (2 * i + 1) + c (2 * i + 2)) * unpertT ρ₀ (2 * i + 1) +
        c (2 * i + 2) * (unpertT ρ₀ (2 * i + 2) - unpertT ρ₀ (2 * i + 1)) by ring]
    have hTdiff : ‖unpertT ρ₀ (2 * i + 2) - unpertT ρ₀ (2 * i + 1)‖ = 1 := by
      have hsucc := unpertT_succ_sub ρ₀ (2 * i + 1)
      rw [show 2 * i + 1 + 1 = 2 * i + 2 by omega] at hsucc
      rw [hsucc, norm_pow, hρ_norm, one_pow]
    have h1 : ‖(c (2 * i + 1) + c (2 * i + 2)) * unpertT ρ₀ (2 * i + 1)‖ ≤ C / 2 := by
      rw [norm_mul]
      calc
        ‖c (2 * i + 1) + c (2 * i + 2)‖ * ‖unpertT ρ₀ (2 * i + 1)‖
          ≤ (C / N) * (N / 2) :=
              mul_le_mul hpair (norm_unpertT_pi_div_le hN _) (norm_nonneg _) (by positivity)
        _ = C / 2 := by field_simp [hN_pos.ne']
    have h2 : ‖c (2 * i + 2) * (unpertT ρ₀ (2 * i + 2) - unpertT ρ₀ (2 * i + 1))‖ ≤ C := by
      rw [norm_mul, hTdiff, mul_one]; exact hbdd
    linarith [norm_add_le ((c (2 * i + 1) + c (2 * i + 2)) * unpertT ρ₀ (2 * i + 1))
      (c (2 * i + 2) * (unpertT ρ₀ (2 * i + 2) - unpertT ρ₀ (2 * i + 1)))]
  have hpairs_sum : ‖∑ i ∈ Finset.range m,
      (c (2 * i + 1) * unpertT ρ₀ (2 * i + 1) + c (2 * i + 2) * unpertT ρ₀ (2 * i + 2))‖ ≤
      (m : ℝ) * ((3 / 2 : ℝ) * C) := by
    calc
      ‖∑ i ∈ Finset.range m,
            (c (2 * i + 1) * unpertT ρ₀ (2 * i + 1) + c (2 * i + 2) * unpertT ρ₀ (2 * i + 2))‖
        ≤ ∑ i ∈ Finset.range m,
            ‖c (2 * i + 1) * unpertT ρ₀ (2 * i + 1) + c (2 * i + 2) * unpertT ρ₀ (2 * i + 2)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.range m, ((3 / 2 : ℝ) * C) := Finset.sum_le_sum hpair_le
      _ = (m : ℝ) * ((3 / 2 : ℝ) * C) := by simp
  have hm_le : (m : ℝ) ≤ (N : ℝ) / 2 := by
    have h2m : (2 * m : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * m ≤ N)
    linarith
  have hsum_main : ‖∑ k ∈ Finset.Icc 1 (N - 1), c k * unpertT ρ₀ k‖ ≤ 2 * C * N := by
    by_cases hpar : 2 * m = N - 1
    · rw [← hpar, sum_Icc_two_mul_eq_pairs]
      calc
        ‖∑ i ∈ Finset.range m, (c (2 * i + 1) * unpertT ρ₀ (2 * i + 1) +
              c (2 * i + 2) * unpertT ρ₀ (2 * i + 2))‖
          ≤ (m : ℝ) * ((3 / 2 : ℝ) * C) := hpairs_sum
        _ ≤ ((N : ℝ) / 2) * ((3 / 2 : ℝ) * C) := by gcongr
        _ ≤ 2 * C * N := by linarith [show 0 ≤ C * (N : ℝ) by positivity]
    · have hpar' : N - 1 = 2 * m + 1 := by omega
      have hIcc : Finset.Icc 1 (N - 1) = insert (N - 1) (Finset.Icc 1 (2 * m)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp; omega), sum_Icc_two_mul_eq_pairs]
      have hlast_le : ‖c (N - 1) * unpertT ρ₀ (N - 1)‖ ≤ C := by
        rw [norm_mul, unpertT_pi_div_N_sub_one hN, norm_neg, norm_inv, hρ_norm, inv_one, mul_one]
        exact hc_bdd (N - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      have hC_le : C ≤ C * (N : ℝ) / 2 := by
        have hN_real : (2 : ℝ) ≤ N := by exact_mod_cast hN
        nlinarith
      have htri := norm_add_le (c (N - 1) * unpertT ρ₀ (N - 1)) (∑ i ∈ Finset.range m,
        (c (2 * i + 1) * unpertT ρ₀ (2 * i + 1) + c (2 * i + 2) * unpertT ρ₀ (2 * i + 2)))
      calc
        ‖c (N - 1) * unpertT ρ₀ (N - 1) + ∑ i ∈ Finset.range m,
              (c (2 * i + 1) * unpertT ρ₀ (2 * i + 1) + c (2 * i + 2) * unpertT ρ₀ (2 * i + 2))‖
          ≤ C + (m : ℝ) * ((3 / 2 : ℝ) * C) := by linarith
        _ ≤ C * (N : ℝ) / 2 + ((N : ℝ) / 2) * ((3 / 2 : ℝ) * C) := by gcongr
        _ ≤ 2 * C * N := by linarith [show 0 ≤ C * (N : ℝ) by positivity]
  rw [show ∑ k ∈ Finset.Icc 1 (N - 1), (c k / (N : ℂ) ^ 2) * unpertT ρ₀ k =
      ((N : ℂ) ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 1 (N - 1), c k * unpertT ρ₀ k by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring,
    norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc
    ((N : ℝ) ^ 2)⁻¹ * ‖∑ k ∈ Finset.Icc 1 (N - 1), c k * unpertT ρ₀ k‖
      ≤ ((N : ℝ) ^ 2)⁻¹ * (2 * C * N) := mul_le_mul_of_nonneg_left hsum_main (by positivity)
    _ = 2 * C / N := by field_simp [hN_pos.ne']

/-- **Exponential cancellation sum for `N ≥ 3`**: when `c_k = C exp (2πik / N)`,
`∑_{k=1}^{N-1} (c_k / N^2) T_k = 0`. -/
theorem sum_expsums_mul_unpertT_eq_zero (C : ℂ) {N : ℕ} (hN : 3 ≤ N) :
    let ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
    ∑ k ∈ Finset.Icc 1 (N - 1),
      (C * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2) * unpertT ρ₀ k = 0 := by
  dsimp only; set ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N); have hN0 : N ≠ 0 := by omega
  have hρ_ne_one : ρ₀ ≠ 1 := exp_two_pi_mul_I_div_ne_one (by omega)
  have hρ_pow : ρ₀ ^ N = 1 := exp_two_pi_mul_I_div_pow_self hN0
  have hρ2_ne_one : ρ₀ ^ 2 ≠ 1 := by
    rw [show ρ₀ ^ 2 = Complex.exp (2 * Real.pi * Complex.I * (2 : ℕ) / N) by
      simp only [ρ₀, ← Complex.exp_nat_mul]; congr 1; push_cast; ring,
      ne_eq, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hN0]
    exact fun hdvd ↦ absurd (Nat.le_of_dvd (by norm_num) hdvd) (by omega)
  have hsum_root : ∀ z : ℂ, z ≠ 1 → z ^ N = 1 → ∑ k ∈ Finset.Icc 1 (N - 1), z ^ k = -1 := by
    intro z hz_ne hz_pow
    have hrange : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hT0 : unpertT z N = 0 := by rw [unpertT_eq_div_of_ne_one hz_ne, hz_pow, sub_self, zero_div]
    rw [unpertT_eq_geom_sum, hrange, Finset.sum_insert (by simp), pow_zero] at hT0
    linear_combination hT0
  have hrew : ∑ k ∈ Finset.Icc 1 (N - 1),
      (C * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2) * unpertT ρ₀ k =
      (C / ((N : ℂ) ^ 2 * (ρ₀ - 1))) *
        ((∑ k ∈ Finset.Icc 1 (N - 1), (ρ₀ ^ 2) ^ k) - ∑ k ∈ Finset.Icc 1 (N - 1), ρ₀ ^ k) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp_k : Complex.exp (2 * Real.pi * Complex.I * k / N) = ρ₀ ^ k := by
      simp only [ρ₀, ← Complex.exp_nat_mul]; congr 1; ring
    have hden : ρ₀ - 1 ≠ 0 := sub_ne_zero.mpr hρ_ne_one
    have hT_k : unpertT ρ₀ k = (ρ₀ ^ k - 1) / (ρ₀ - 1) := by
      rw [unpertT_eq_div_of_ne_one hρ_ne_one]
      field_simp [hden, sub_ne_zero.mpr hρ_ne_one.symm]; ring
    rw [hexp_k, hT_k]; field_simp [hden, Nat.cast_ne_zero.mpr hN0]; ring
  rw [hrew, hsum_root (ρ₀ ^ 2) hρ2_ne_one (by rw [← pow_mul, mul_comm, pow_mul, hρ_pow, one_pow]),
    hsum_root ρ₀ hρ_ne_one hρ_pow]; ring

/-- **Uniform bound for exponential cancellation sum for all `N ≥ 2`**:
when `c_k = C exp (2πik / N)`, `‖∑_{k=1}^{N-1} (c_k / N^2) T_k‖ ≤ ‖C‖ / (2 * N)`. -/
theorem norm_sum_expsums_mul_unpertT_le (C : ℂ) {N : ℕ} (hN : 2 ≤ N) :
    let ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
    ‖∑ k ∈ Finset.Icc 1 (N - 1),
      (C * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2) * unpertT ρ₀ k‖ ≤
      ‖C‖ / (2 * N) := by
  dsimp only
  rcases Nat.lt_or_ge N 3 with hN_lt | hN3
  · have hN2 : N = 2 := by omega
    subst hN2
    have hIcc : Finset.Icc 1 (2 - 1) = {1} := by decide
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) = -1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) =
        Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
    rw [hIcc, Finset.sum_singleton, hexp, unpertT_one]; norm_num [norm_div]
  · rw [sum_expsums_mul_unpertT_eq_zero C hN3, norm_zero]; positivity

/-! ### Perturbation limits for `polyQ` and `polyR` -/

/-- Re-expression of `polyQ (fun j ↦ ρ₀ + b j) ε k` in `pertRec ρ₀` normal form. -/
lemma polyQ_add_eq_pertRec (ρ₀ : ℂ) (b ε : ℕ → ℂ) (k : ℕ) :
    polyQ (fun j ↦ ρ₀ + b j) ε k = pertRec ρ₀ (fun j ↦ b j - ε j ^ 2) b 0 1 k := by
  rw [polyQ_eq_pertRec ρ₀]; congr 1 <;> ext j <;> ring

/-- Re-expression of `polyR (fun j ↦ ρ₀ + b j) ε k` in `pertRec ρ₀` normal form. -/
lemma polyR_add_eq_pertRec (ρ₀ : ℂ) (b ε : ℕ → ℂ) (k : ℕ) :
    polyR (fun j ↦ ρ₀ + b j) ε k = pertRec ρ₀ (fun j ↦ b j - ε j ^ 2) b 1 1 k := by
  rw [polyR_eq_pertRec ρ₀]; congr 1 <;> ext j <;> ring

private lemma tendsto_zero_of_eventually_norm_le_div {f : ℕ → ℂ} {C : ℝ}
    (hf : ∀ᶠ (N : ℕ) in atTop, ‖f N‖ ≤ C / (N : ℝ)) : Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hf

private lemma norm_sum_add_mul_unpertT_le {N : ℕ} (hN : 2 ≤ N) {C₀ D : ℝ} (hD : 0 ≤ D)
    {a₀ δ : ℕ → ℂ} (h0 : ‖∑ k ∈ Finset.Icc 1 (N - 1), a₀ k *
      unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) k‖ ≤ C₀ / N)
    (hδ : ∀ k ∈ Finset.Icc 1 (N - 1), ‖δ k‖ ≤ D / (N : ℝ) ^ 3) :
    ‖∑ k ∈ Finset.Icc 1 (N - 1), (a₀ k + δ k) *
      unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) k‖ ≤ (C₀ + D / 2) / N := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  rw [show ∑ k ∈ Finset.Icc 1 (N - 1), (a₀ k + δ k) * unpertT ρ₀ k =
      ∑ k ∈ Finset.Icc 1 (N - 1), a₀ k * unpertT ρ₀ k +
        ∑ k ∈ Finset.Icc 1 (N - 1), δ k * unpertT ρ₀ k by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring]
  have hδ_sum : ‖∑ k ∈ Finset.Icc 1 (N - 1), δ k * unpertT ρ₀ k‖ ≤ (D / 2) / N := by
    calc
      ‖∑ k ∈ Finset.Icc 1 (N - 1), δ k * unpertT ρ₀ k‖
        ≤ (N : ℝ) * ((D / (N : ℝ) ^ 3) * ((N : ℝ) / 2)) :=
            norm_sum_Icc_le (by positivity) (by omega) fun k hk ↦ by
              rw [norm_mul]; exact mul_le_mul (hδ k hk) (norm_unpertT_pi_div_le hN _)
                (norm_nonneg _) (by positivity)
      _ = (D / 2) / N := by field_simp [hN_pos.ne']
  linarith [norm_add_le (∑ k ∈ Finset.Icc 1 (N - 1), a₀ k * unpertT ρ₀ k)
    (∑ k ∈ Finset.Icc 1 (N - 1), δ k * unpertT ρ₀ k),
    show C₀ / (N : ℝ) + (D / 2) / N = (C₀ + D / 2) / N by ring]

private lemma polyQ_limits_of_pert_bounds {b ε : ℕ → ℕ → ℂ} {C' : ℝ}
    (hbound : ∀ᶠ (N : ℕ) in atTop,
      let ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
      let q := polyQ (fun k ↦ ρ₀ + b N k) (ε N)
      let T := unpertT ρ₀
      2 ≤ N ∧ ‖q (N - 1) - T (N - 1)‖ ≤ C' / N ∧ ‖q N‖ ≤ C' / N ∧ ‖q (N + 1) - 1‖ ≤ C' / N) :
    let ρ₀ : ℕ → ℂ := fun N ↦ Complex.exp (2 * Real.pi * Complex.I / N)
    Tendsto (fun N ↦ polyQ (fun k ↦ ρ₀ N + b N k) (ε N) (N - 1) + (ρ₀ N)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ polyQ (fun k ↦ ρ₀ N + b N k) (ε N) N) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ polyQ (fun k ↦ ρ₀ N + b N k) (ε N) (N + 1)) atTop (𝓝 1) := by
  dsimp only
  refine ⟨tendsto_zero_of_eventually_norm_le_div (C := C') ?_,
    tendsto_zero_of_eventually_norm_le_div (C := C') ?_, ?_⟩
  · filter_upwards [hbound] with N ⟨hN2, h1, _, _⟩
    simpa [unpertT_pi_div_N_sub_one hN2, sub_neg_eq_add] using h1
  · filter_upwards [hbound] with N ⟨_, _, h2, _⟩; exact h2
  · rw [← tendsto_sub_nhds_zero_iff]
    refine tendsto_zero_of_eventually_norm_le_div (C := C') ?_
    filter_upwards [hbound] with N ⟨_, _, _, h3⟩; exact h3

private lemma polyQ_bounds_of_paired_shared {b ε c E : ℕ → ℕ → ℂ} {C Cε C_sum : ℝ}
    (hC : 0 < C) (hCε : 0 < Cε) (hC_sum : 0 ≤ C_sum)
    (hε : ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N, ‖ε N k‖ ≤ Cε / (N : ℝ) ^ 2)
    (hcond : ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N,
      b N k = c N k / (N : ℂ) ^ 2 + E N k ∧ ‖c N k‖ ≤ C ∧ ‖E N k‖ ≤ C / (N : ℝ) ^ 3)
    (hsum0 : ∀ᶠ (N : ℕ) in atTop, ‖∑ k ∈ Finset.Icc 1 (N - 1),
      (c N k / (N : ℂ) ^ 2) * unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) k‖ ≤ C_sum / N) :
    ∃ C' > 0, ∀ᶠ (N : ℕ) in atTop,
      let ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
      let q := polyQ (fun k ↦ ρ₀ + b N k) (ε N)
      let T := unpertT ρ₀
      2 ≤ N ∧ ‖q (N - 1) - T (N - 1)‖ ≤ C' / N ∧ ‖q N‖ ≤ C' / N ∧ ‖q (N + 1) - 1‖ ≤ C' / N := by
  let M : ℝ := max C (Cε ^ 2)
  have hM_pos : 0 < M := lt_of_lt_of_le hC (le_max_left _ _)
  obtain ⟨C', hC', hsum⟩ :=
    polyQ_quadratic_summation_bound_of_cubic_shared hM_pos
      (show 0 ≤ C_sum + (C + Cε ^ 2) / 2 by positivity)
  refine ⟨C', hC', ?_⟩
  filter_upwards [hε, hcond, hsum0, eventually_ge_atTop 2] with N hεN hcondN hsum0N hN2
  have hN1 : 1 ≤ N := by omega
  have hsum_a : ‖∑ k ∈ Finset.Icc 1 (N - 1), (b N k - ε N k ^ 2) *
      unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) k‖ ≤ (C_sum + (C + Cε ^ 2) / 2) / N := by
    rw [show ∑ k ∈ Finset.Icc 1 (N - 1), (b N k - ε N k ^ 2) *
        unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) k =
      ∑ k ∈ Finset.Icc 1 (N - 1), (c N k / (N : ℂ) ^ 2 + (E N k - ε N k ^ 2)) *
        unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) k by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [(hcondN k (Finset.Icc_subset_Icc_right (by omega) hk)).1]; ring]
    refine norm_sum_add_mul_unpertT_le hN2 (by positivity) hsum0N fun k hk ↦ ?_
    have hkN : k ∈ Finset.Icc 1 N := Finset.Icc_subset_Icc_right (by omega) hk
    exact norm_sub_sq_le_div hN1 (hcondN k hkN).2.2 (hεN k hkN)
  have hbN := hsum N hN2 (fun k ↦ b N k - ε N k ^ 2) (b N) (c N) (E N)
    (fun k ↦ -(ε N k ^ 2)) 0 (fun k hk ↦ by
      rcases hcondN k hk with ⟨hb_eq, hc_le, hE_le⟩
      have hε_sq : ‖-(ε N k ^ 2)‖ ≤ M / (N : ℝ) ^ 4 := by
        rw [norm_neg]; exact le_trans (norm_sq_div_four_le (hεN k hk))
          (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
      refine ⟨by rw [hb_eq]; ring, by rw [hb_eq]; simp only [Pi.zero_apply, add_zero],
        le_trans hc_le (le_max_left _ _),
        le_trans hE_le (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
        hε_sq, ?_⟩
      simp only [Pi.zero_apply, norm_zero]; positivity)
    (by simpa using hsum_a)
  simpa [polyQ_add_eq_pertRec] using And.intro hN2 hbN

/-- **Convergence of `polyQ` under rotation and additive perturbations**:
for `ρ_N = exp (2 * π * I / N)` and sequences `b N k, ε N k` with `ε N k = O(1 / N ^ 2)` satisfying
(i) cubic `b`, (ii) paired odd-even quadratic `b` (allowing an `O(1 / N ^ 3)` remainder), or
(iii) exponential `b N k = C₀ exp (2 * π * I * k / N) / N ^ 2 + O(1 / N ^ 4)`, we have
`q_{N-1} + ρ_N⁻¹ → 0`, `q_N → 0`, and `q_{N+1} → 1` as `N → ∞`. -/
theorem polyQ_limits_of_pert (b ε : ℕ → ℕ → ℂ)
    (hε : ∃ Cε > 0, ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N, ‖ε N k‖ ≤ Cε / (N : ℝ) ^ 2)
    (h_cond :
      (∃ C > 0, ∃ c E : ℕ → ℕ → ℂ, ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N,
        b N k = c N k / (N : ℂ) ^ 3 + E N k ∧ ‖c N k‖ ≤ C ∧ ‖E N k‖ ≤ C / (N : ℝ) ^ 4) ∨
      (∃ C > 0, ∃ c E : ℕ → ℕ → ℂ, ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N,
        b N k = c N k / (N : ℂ) ^ 2 + E N k ∧ ‖c N k‖ ≤ C ∧ ‖E N k‖ ≤ C / (N : ℝ) ^ 3 ∧
        (Odd k → k + 1 ≤ N - 1 → ‖c N k + c N (k + 1)‖ ≤ C / (N : ℝ))) ∨
      (∃ C₀ : ℂ, ∃ C > 0, ∃ E : ℕ → ℕ → ℂ, ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N,
        b N k = C₀ * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2 + E N k ∧
        ‖E N k‖ ≤ C / (N : ℝ) ^ 4)) :
    let ρ₀ : ℕ → ℂ := fun N ↦ Complex.exp (2 * Real.pi * Complex.I / N)
    Tendsto (fun N ↦ polyQ (fun k ↦ ρ₀ N + b N k) (ε N) (N - 1) + (ρ₀ N)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ polyQ (fun k ↦ ρ₀ N + b N k) (ε N) N) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ polyQ (fun k ↦ ρ₀ N + b N k) (ε N) (N + 1)) atTop (𝓝 1) := by
  rcases hε with ⟨Cε, hCε, hε_ev⟩
  rcases h_cond with ⟨C, hC, c, E, hcond⟩ | ⟨C, hC, c, E, hcond⟩ | ⟨C₀, C, hC, E, hcond⟩
  · let M : ℝ := C + Cε ^ 2
    obtain ⟨C', _, hcubic⟩ := polyQ_cubic_bound (by positivity : 0 < M)
    refine polyQ_limits_of_pert_bounds (C' := C') ?_
    filter_upwards [hε_ev, hcond, eventually_ge_atTop 2] with N hεN hcondN hN2
    have hbN := hcubic N hN2 (fun k ↦ b N k - ε N k ^ 2) (b N) (c N)
      (fun k ↦ E N k - ε N k ^ 2) (E N) (fun k hk ↦ by
        rcases hcondN k hk with ⟨hb_eq, hc_le, hE_le⟩
        have hε_sq := norm_sq_div_four_le (hεN k hk)
        have hE1_le : ‖E N k - ε N k ^ 2‖ ≤ M / (N : ℝ) ^ 4 := by
          linarith [norm_sub_le (E N k) (ε N k ^ 2),
            show C / (N : ℝ) ^ 4 + Cε ^ 2 / (N : ℝ) ^ 4 = M / (N : ℝ) ^ 4 by dsimp only [M]; ring]
        refine ⟨by rw [hb_eq]; ring, hb_eq,
          le_trans hc_le (by dsimp only [M]; linarith [sq_nonneg Cε]),
          hE1_le, le_trans hE_le (div_le_div_of_nonneg_right
            (by dsimp only [M]; linarith [sq_nonneg Cε]) (by positivity))⟩)
    simpa [polyQ_add_eq_pertRec] using And.intro hN2 hbN
  · have hsum0 : ∀ᶠ (N : ℕ) in atTop, ‖∑ k ∈ Finset.Icc 1 (N - 1), (c N k / (N : ℂ) ^ 2) *
        unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) k‖ ≤ 2 * C / N := by
      filter_upwards [hcond, eventually_ge_atTop 2] with N hcondN hN2
      exact sum_consecutive_mul_unpertT_le hC.le hN2
        (fun k hk ↦ (hcondN k (Finset.Icc_subset_Icc_right (by omega) hk)).2.1)
        (fun k hk hodd ↦ (hcondN k (Finset.Icc_subset_Icc_right (by omega) hk)).2.2.2 hodd
          (by have := (Finset.mem_Icc.mp hk).2; omega))
    obtain ⟨C', _, hbounds⟩ := polyQ_bounds_of_paired_shared hC hCε (by positivity) hε_ev
      (hcond.mono fun N hN k hk ↦ ⟨(hN k hk).1, (hN k hk).2.1, (hN k hk).2.2.1⟩) hsum0
    exact polyQ_limits_of_pert_bounds hbounds
  · let c_exp : ℕ → ℕ → ℂ := fun N k ↦ C₀ * Complex.exp (2 * Real.pi * Complex.I * k / N)
    let M : ℝ := max ‖C₀‖ C; have hM_pos : 0 < M := lt_of_lt_of_le hC (le_max_right _ _)
    have hcond' : ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N,
        b N k = c_exp N k / (N : ℂ) ^ 2 + E N k ∧ ‖c_exp N k‖ ≤ M ∧ ‖E N k‖ ≤ M / (N : ℝ) ^ 3 := by
      filter_upwards [hcond, eventually_ge_atTop 1] with N hcondN hN1 k hk
      have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      have hc_le : ‖c_exp N k‖ ≤ M := by
        rw [show c_exp N k = C₀ * Complex.exp (2 * Real.pi * Complex.I * k / N) from rfl,
          norm_mul, norm_exp_two_pi_mul_I_mul_div, mul_one]; exact le_max_left _ _
      have hE_le : ‖E N k‖ ≤ M / (N : ℝ) ^ 3 := le_trans (hcondN k hk).2
        (le_trans
          (div_le_div_of_nonneg_left hC.le (by positivity) (pow_le_pow_right₀ hN_ge (by omega)))
          (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))
      exact ⟨(hcondN k hk).1, hc_le, hE_le⟩
    have hsum0 : ∀ᶠ (N : ℕ) in atTop, ‖∑ k ∈ Finset.Icc 1 (N - 1), (c_exp N k / (N : ℂ) ^ 2) *
        unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) k‖ ≤ (‖C₀‖ / 2) / N := by
      filter_upwards [eventually_ge_atTop 2] with N hN2
      simpa [c_exp, div_div, mul_comm (2 : ℝ) N] using norm_sum_expsums_mul_unpertT_le C₀ hN2
    obtain ⟨C', _, hbounds⟩ := polyQ_bounds_of_paired_shared hM_pos hCε (by positivity) hε_ev
      hcond' hsum0
    exact polyQ_limits_of_pert_bounds hbounds

/-- **Shifted decomposition for `pertRec` (`\label{lem:r_kdiffeq}` general form)**: for any
`ρ₀ : ℂ`, `a b : ℕ → ℂ`, and `1 ≤ k`,
`pertRec ρ₀ a b 1 1 k = pertRec ρ₀ a b 0 1 k - (ρ₀ + b 1) * shiftedPoly ρ₀ a b (k - 1)`. -/
theorem pertRec_one_one_eq_sub_shifted (ρ₀ : ℂ) (a b : ℕ → ℂ) {k : ℕ} (hk : 1 ≤ k) :
    pertRec ρ₀ a b 1 1 k = pertRec ρ₀ a b 0 1 k - (ρ₀ + b 1) * shiftedPoly ρ₀ a b (k - 1) := by
  have hbase : ∀ m : ℕ, pertRec ρ₀ a b 1 1 (m + 1) =
      pertRec ρ₀ a b 0 1 (m + 1) - (ρ₀ + b 1) * shiftedPoly ρ₀ a b m := by
    intro m; induction m using Nat.twoStepInduction with
    | zero => simp
    | one =>
      change pertRec ρ₀ a b 1 1 2 = pertRec ρ₀ a b 0 1 2 - (ρ₀ + b 1) * shiftedPoly ρ₀ a b 1
      rw [pertRec_add_two, pertRec_add_two, pertRec_zero, pertRec_zero,
        pertRec_one, pertRec_one, shiftedPoly_one]
      ring
    | more m ih0 ih1 =>
      rw [show m + 2 + 1 = m + 1 + 2 by rfl]
      conv_lhs => rw [pertRec_add_two]
      conv_rhs => rw [pertRec_add_two, shiftedPoly_add_two]
      rw [ih1, ih0]; ring
  have h := hbase (k - 1); rwa [Nat.sub_add_cancel hk] at h

/-- **Shifted decomposition for `polyR`**: for `ρ₀ : ℂ`, `b ε : ℕ → ℂ`,
and `1 ≤ k`, `polyR (fun j ↦ ρ₀ + b j) ε k = polyQ (fun j ↦ ρ₀ + b j) ε k - (ρ₀ + b 1) *
shiftedPoly ρ₀ (fun j ↦ b j - ε j ^ 2) b (k - 1)`. -/
theorem polyR_eq_sub_shifted (ρ₀ : ℂ) (b ε : ℕ → ℂ) {k : ℕ} (hk : 1 ≤ k) :
    polyR (fun j ↦ ρ₀ + b j) ε k =
      polyQ (fun j ↦ ρ₀ + b j) ε k -
        (ρ₀ + b 1) * shiftedPoly ρ₀ (fun j ↦ b j - ε j ^ 2) b (k - 1) := by
  rw [polyR_add_eq_pertRec, polyQ_add_eq_pertRec]
  exact pertRec_one_one_eq_sub_shifted ρ₀ (fun j ↦ b j - ε j ^ 2) b hk

private lemma shifted_sum_consecutive_le {C : ℝ} (hC : 0 ≤ C) {N : ℕ} (hN : 2 ≤ N)
    {c : ℕ → ℂ} (hc_bdd : ∀ k ∈ Finset.Icc 1 N, ‖c k‖ ≤ C)
    (hc_pair : ∀ k ∈ Finset.Icc 1 (N - 2), Odd k → ‖c k + c (k + 1)‖ ≤ C / N) :
    let ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
    ‖∑ k ∈ Finset.Icc 1 (N - 1), (2 * Real.pi * Complex.I * c (k + 1) / (N : ℂ) ^ 2) *
        unpertT ρ₀ k‖ ≤ (8 * Real.pi * C) / N := by
  dsimp only; set ρ₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_ge : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hρ_norm : ‖ρ₀‖ = 1 := norm_exp_two_pi_mul_I_div N
  have hshift_eq : ∑ k ∈ Finset.Icc 1 (N - 1), c (k + 1) * unpertT ρ₀ k =
      ∑ m ∈ Finset.Icc 1 (N - 1), c m * unpertT ρ₀ m -
        ∑ m ∈ Finset.Icc 1 (N - 1), c m * ρ₀ ^ (m - 1) + c N * unpertT ρ₀ (N - 1) := by
    have hdiff_sum : ∑ m ∈ Finset.Icc 1 (N - 1), c m * unpertT ρ₀ m -
        ∑ m ∈ Finset.Icc 1 (N - 1), c m * ρ₀ ^ (m - 1) =
        ∑ m ∈ Finset.Icc 1 (N - 1), c m * unpertT ρ₀ (m - 1) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hT := unpertT_succ_sub ρ₀ (m - 1); rw [Nat.sub_add_cancel hm1] at hT; rw [← hT]; ring
    rw [hdiff_sum]
    have hIcc1 : Finset.Icc 1 (N - 1) = insert 1 (Finset.Icc 2 (N - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIccN : Finset.Icc 2 N = insert N (Finset.Icc 2 (N - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit1 : ∑ m ∈ Finset.Icc 1 (N - 1), c m * unpertT ρ₀ (m - 1) =
        ∑ m ∈ Finset.Icc 2 (N - 1), c m * unpertT ρ₀ (m - 1) := by
      rw [hIcc1, Finset.sum_insert (by simp), Nat.sub_self, unpertT_zero, mul_zero, zero_add]
    have hreindex : ∑ k ∈ Finset.Icc 1 (N - 1), c (k + 1) * unpertT ρ₀ k =
        ∑ m ∈ Finset.Icc 2 N, c m * unpertT ρ₀ (m - 1) :=
      Finset.sum_bij (fun k _ ↦ k + 1) (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m - 1, by simp only [Finset.mem_Icc] at hm ⊢; omega, by
          simp only [Finset.mem_Icc] at hm; omega⟩) fun _ _ ↦ rfl
    rw [hreindex, hIccN, Finset.sum_insert (by simp; omega), hsplit1]; ring
  have h1 : ‖∑ m ∈ Finset.Icc 1 (N - 1), c m * unpertT ρ₀ m‖ ≤ 2 * C * N := by
    have hcon := sum_consecutive_mul_unpertT_le hC hN
      (fun k hk ↦ hc_bdd k (Finset.Icc_subset_Icc_right (by omega) hk)) hc_pair
    dsimp only at hcon
    rw [show ∑ m ∈ Finset.Icc 1 (N - 1), (c m / (N : ℂ) ^ 2) * unpertT ρ₀ m =
      ((N : ℂ) ^ 2)⁻¹ * ∑ m ∈ Finset.Icc 1 (N - 1), c m * unpertT ρ₀ m by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring,
      norm_mul, norm_inv, norm_pow, Complex.norm_natCast, ← div_eq_inv_mul,
      div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)] at hcon
    calc
      ‖∑ m ∈ Finset.Icc 1 (N - 1), c m * unpertT ρ₀ m‖ ≤ 2 * C / N * (N : ℝ) ^ 2 := hcon
      _ = 2 * C * N := by field_simp [hN_pos.ne']
  have h2 : ‖∑ m ∈ Finset.Icc 1 (N - 1), c m * ρ₀ ^ (m - 1)‖ ≤ C * N := by
    calc
      ‖∑ m ∈ Finset.Icc 1 (N - 1), c m * ρ₀ ^ (m - 1)‖ ≤ (N : ℝ) * C :=
          norm_sum_Icc_le hC (by omega) fun m hm ↦ by
            rw [norm_mul, norm_pow, hρ_norm, one_pow, mul_one]
            exact hc_bdd m (Finset.Icc_subset_Icc_right (by omega) hm)
      _ = C * N := by ring
  have h3 : ‖c N * unpertT ρ₀ (N - 1)‖ ≤ C * N := by
    rw [norm_mul, unpertT_pi_div_N_sub_one hN, norm_neg, norm_inv, hρ_norm, inv_one, mul_one]
    exact le_trans (hc_bdd N (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
      (le_mul_of_one_le_right hC (by linarith))
  have hsum_c : ‖∑ k ∈ Finset.Icc 1 (N - 1), c (k + 1) * unpertT ρ₀ k‖ ≤ 4 * C * N := by
    rw [hshift_eq]; linarith [norm_add_le (∑ m ∈ Finset.Icc 1 (N - 1), c m * unpertT ρ₀ m -
      ∑ m ∈ Finset.Icc 1 (N - 1), c m * ρ₀ ^ (m - 1)) (c N * unpertT ρ₀ (N - 1)),
      norm_sub_le (∑ m ∈ Finset.Icc 1 (N - 1), c m * unpertT ρ₀ m)
        (∑ m ∈ Finset.Icc 1 (N - 1), c m * ρ₀ ^ (m - 1))]
  rw [show ∑ k ∈ Finset.Icc 1 (N - 1),
      (2 * Real.pi * Complex.I * c (k + 1) / (N : ℂ) ^ 2) * unpertT ρ₀ k =
      ((2 * Real.pi * Complex.I : ℂ) / (N : ℂ) ^ 2) *
        ∑ k ∈ Finset.Icc 1 (N - 1), c (k + 1) * unpertT ρ₀ k by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring,
    norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  have h2pi := norm_two_pi_I_mul (1 : ℂ); rw [mul_one, norm_one, mul_one] at h2pi; rw [h2pi]
  calc
    (2 * Real.pi / (N : ℝ) ^ 2) * ‖∑ k ∈ Finset.Icc 1 (N - 1), c (k + 1) * unpertT ρ₀ k‖
      ≤ (2 * Real.pi / (N : ℝ) ^ 2) * (4 * C * N) :=
          mul_le_mul_of_nonneg_left hsum_c (by positivity)
    _ = (8 * Real.pi * C) / N := by field_simp [hN_pos.ne']; ring

private lemma tendsto_polyR_of_polyQ_shifted_limits {b ε : ℕ → ℕ → ℂ}
    (hb1 : Tendsto (fun N ↦ b N 1) atTop (𝓝 0))
    (hq :
      let ρ₀ : ℕ → ℂ := fun N ↦ Complex.exp (2 * Real.pi * Complex.I / N)
      Tendsto (fun N ↦ polyQ (fun k ↦ ρ₀ N + b N k) (ε N) N) atTop (𝓝 0) ∧
        Tendsto (fun N ↦ polyQ (fun k ↦ ρ₀ N + b N k) (ε N) (N + 1)) atTop (𝓝 1))
    (hs :
      let ρ₀ : ℕ → ℂ := fun N ↦ Complex.exp (2 * Real.pi * Complex.I / N)
      Tendsto (fun N ↦
        shiftedPoly (ρ₀ N) (fun j ↦ b N j - ε N j ^ 2) (b N) (N - 1) + (ρ₀ N)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun N ↦
        shiftedPoly (ρ₀ N) (fun j ↦ b N j - ε N j ^ 2) (b N) N) atTop (𝓝 0)) :
    let ρ₀ : ℕ → ℂ := fun N ↦ Complex.exp (2 * Real.pi * Complex.I / N)
    Tendsto (fun N ↦ polyR (fun k ↦ ρ₀ N + b N k) (ε N) N) atTop (𝓝 1) ∧
      Tendsto (fun N ↦ polyR (fun k ↦ ρ₀ N + b N k) (ε N) (N + 1)) atTop (𝓝 1) := by
  dsimp only; set ρ₀ : ℕ → ℂ := fun (N : ℕ) ↦ Complex.exp (2 * Real.pi * Complex.I / N)
  have hρ_lim : Tendsto ρ₀ atTop (𝓝 1) := by
    have harg : Tendsto (fun (N : ℕ) ↦ 2 * Real.pi * Complex.I / (N : ℂ)) atTop (𝓝 0) := by
      refine tendsto_zero_of_eventually_norm_le_div (C := 2 * Real.pi) ?_
      filter_upwards [eventually_ge_atTop 1] with N hN1
      rw [norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_natCast]
    simpa [ρ₀, Complex.exp_zero, Function.comp_def] using
      (Complex.continuous_exp.tendsto 0).comp harg
  have hρ_inv_lim : Tendsto (fun N ↦ (ρ₀ N)⁻¹) atTop (𝓝 1) := by simpa using hρ_lim.inv₀ one_ne_zero
  have hcoeff_lim : Tendsto (fun N ↦ ρ₀ N + b N 1) atTop (𝓝 1) := by simpa using hρ_lim.add hb1
  have hs_m1_lim : Tendsto (fun N ↦ shiftedPoly (ρ₀ N) (fun j ↦ b N j - ε N j ^ 2) (b N) (N - 1))
      atTop (𝓝 (-1)) := by
    have h := hs.1.sub hρ_inv_lim; simp only [add_sub_cancel_right] at h; simpa using h
  refine ⟨?_, ?_⟩
  · have hr : Tendsto (fun N ↦ polyQ (fun k ↦ ρ₀ N + b N k) (ε N) N -
        (ρ₀ N + b N 1) * shiftedPoly (ρ₀ N) (fun j ↦ b N j - ε N j ^ 2) (b N) (N - 1))
        atTop (𝓝 1) := by simpa using hq.1.sub (hcoeff_lim.mul hs_m1_lim)
    exact hr.congr' ((eventually_ge_atTop 1).mono fun N hN1 ↦
      (polyR_eq_sub_shifted (ρ₀ N) (b N) (ε N) hN1).symm)
  · have hr1 : Tendsto (fun N ↦ polyQ (fun k ↦ ρ₀ N + b N k) (ε N) (N + 1) -
        (ρ₀ N + b N 1) * shiftedPoly (ρ₀ N) (fun j ↦ b N j - ε N j ^ 2) (b N) N)
        atTop (𝓝 1) := by simpa using hq.2.sub (hcoeff_lim.mul hs.2)
    exact hr1.congr' (Eventually.of_forall fun N ↦ by
      simpa [Nat.add_sub_cancel] using
        (polyR_eq_sub_shifted (ρ₀ N) (b N) (ε N) (by omega : 1 ≤ N + 1)).symm)

private lemma tendsto_b1_zero_of_bound {b c E : ℕ → ℕ → ℂ} {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {C : ℝ} (hC : 0 < C)
    (hcond : ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N,
      b N k = 2 * Real.pi * Complex.I * c N k / (N : ℂ) ^ p + E N k ∧
      ‖c N k‖ ≤ C ∧ ‖E N k‖ ≤ C / (N : ℝ) ^ q) :
    Tendsto (fun N ↦ b N 1) atTop (𝓝 0) := by
  refine tendsto_zero_of_eventually_norm_le_div (C := 2 * Real.pi * C + C) ?_
  filter_upwards [hcond, eventually_ge_atTop 1] with N hcondN hN1
  rcases hcondN 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩) with ⟨hb_eq, hc_le, hE_le⟩
  have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  rw [hb_eq]
  have h1 : ‖2 * Real.pi * Complex.I * c N 1 / (N : ℂ) ^ p‖ ≤ 2 * Real.pi * C / N := by
    rw [norm_div, norm_pow, Complex.norm_natCast, norm_two_pi_I_mul]
    exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le (by positivity))
      (by positivity)) (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_self_pow₀ hN_ge (by omega)))
  have h2 := le_trans hE_le (div_le_div_of_nonneg_left hC.le (by positivity)
    (le_self_pow₀ hN_ge (by omega)))
  linarith [norm_add_le (2 * Real.pi * Complex.I * c N 1 / (N : ℂ) ^ p) (E N 1),
    show 2 * Real.pi * C / (N : ℝ) + C / N = (2 * Real.pi * C + C) / N by ring]

/-- **Convergence of `polyR` under rotation and additive perturbations**:
for `ρ_N = exp (2 * π * I / N)` and sequences `b N k, ε N k` with `ε N k = O(1 / N ^ 2)` satisfying
any of (i) `b N k = 2πi c N k / N^3 + O(1 / N ^ 4)`,
(ii) `b N k = 2πi c N k / N^2 + O(1 / N ^ 3)` with `c N k` uniformly bounded and
`c N k + c N (k + 1) = O(1 / N)` for odd `k`, or
(iii) `b N k = C₀ exp (2πik / N) / N^2 + O(1 / N ^ 4)`, we have `r_N → 1` and `r_{N+1} → 1` as
`N → ∞`. -/
theorem polyR_limits_of_pert (b ε : ℕ → ℕ → ℂ)
    (hε : ∃ Cε > 0, ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N, ‖ε N k‖ ≤ Cε / (N : ℝ) ^ 2)
    (h_cond :
      (∃ C > 0, ∃ c E : ℕ → ℕ → ℂ, ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N,
        b N k = 2 * Real.pi * Complex.I * c N k / (N : ℂ) ^ 3 + E N k ∧
        ‖c N k‖ ≤ C ∧ ‖E N k‖ ≤ C / (N : ℝ) ^ 4) ∨
      (∃ C > 0, ∃ c E : ℕ → ℕ → ℂ, ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N,
        b N k = 2 * Real.pi * Complex.I * c N k / (N : ℂ) ^ 2 + E N k ∧
        ‖c N k‖ ≤ C ∧ ‖E N k‖ ≤ C / (N : ℝ) ^ 3 ∧
        (Odd k → k + 1 ≤ N - 1 → ‖c N k + c N (k + 1)‖ ≤ C / (N : ℝ))) ∨
      (∃ C₀ : ℂ, ∃ C > 0, ∃ E : ℕ → ℕ → ℂ, ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N,
        b N k = C₀ * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2 + E N k ∧
        ‖E N k‖ ≤ C / (N : ℝ) ^ 4)) :
    let ρ₀ : ℕ → ℂ := fun N ↦ Complex.exp (2 * Real.pi * Complex.I / N)
    Tendsto (fun N ↦ polyR (fun k ↦ ρ₀ N + b N k) (ε N) N) atTop (𝓝 1) ∧
      Tendsto (fun N ↦ polyR (fun k ↦ ρ₀ N + b N k) (ε N) (N + 1)) atTop (𝓝 1) := by
  dsimp only; set ρ₀ : ℕ → ℂ := fun (N : ℕ) ↦ Complex.exp (2 * Real.pi * Complex.I / N)
  let b_s : ℕ → ℕ → ℂ := fun N k ↦ if k < N then b N (k + 1) else 0
  let ε_s : ℕ → ℕ → ℂ := fun N k ↦ if k < N then ε N (k + 1) else 0
  have hs_congr : ∀ N : ℕ, 1 ≤ N →
      shiftedPoly (ρ₀ N) (fun j ↦ b N j - ε N j ^ 2) (b N) (N - 1) =
        polyQ (fun k ↦ ρ₀ N + b_s N k) (ε_s N) (N - 1) ∧
      shiftedPoly (ρ₀ N) (fun j ↦ b N j - ε N j ^ 2) (b N) N =
        polyQ (fun k ↦ ρ₀ N + b_s N k) (ε_s N) N := by
    intro N _; rw [polyQ_add_eq_pertRec, polyQ_add_eq_pertRec, shiftedPoly_def, shiftedPoly_def]
    refine ⟨pertRec_congr (fun j hj ↦ ?_) (fun j hj ↦ ?_),
      pertRec_congr (fun j hj ↦ ?_) (fun j hj ↦ ?_)⟩ <;>
      · have hj_lt : j < N := by simp only [Finset.mem_Icc] at hj; omega
        simp [b_s, ε_s, hj_lt]
  rcases hε with ⟨Cε, hCε, hε_ev⟩
  have hε_s : ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N, ‖ε_s N k‖ ≤ Cε / (N : ℝ) ^ 2 := by
    filter_upwards [hε_ev] with N hεN k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    dsimp only [ε_s]; split_ifs with hlt
    · exact hεN (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · simp only [norm_zero]; positivity
  rcases h_cond with ⟨C, hC, c, E, hcond⟩ | ⟨C, hC, c, E, hcond⟩ | ⟨C₀, C, hC, E, hcond⟩
  · have hq_cond : ∃ C' > 0, ∃ c' E' : ℕ → ℕ → ℂ, ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N,
        b N k = c' N k / (N : ℂ) ^ 3 + E' N k ∧ ‖c' N k‖ ≤ C' ∧ ‖E' N k‖ ≤ C' / (N : ℝ) ^ 4 := by
      refine ⟨max (2 * Real.pi * C) C, by positivity,
        fun N k ↦ 2 * Real.pi * Complex.I * c N k, E, ?_⟩
      filter_upwards [hcond] with N hcondN k hk; rcases hcondN k hk with ⟨hb_eq, hc_le, hE_le⟩
      have hc' : ‖2 * Real.pi * Complex.I * c N k‖ ≤ max (2 * Real.pi * C) C := by
        rw [norm_two_pi_I_mul]; exact le_trans (mul_le_mul_of_nonneg_left hc_le (by positivity))
          (le_max_left _ _)
      exact ⟨hb_eq, hc',
        le_trans hE_le (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩
    have hq_lim := polyQ_limits_of_pert b ε ⟨Cε, hCε, hε_ev⟩ (Or.inl hq_cond)
    have hb1 := tendsto_b1_zero_of_bound (p := 3) (q := 4) (by omega) (by omega) hC hcond
    have hs_cond : ∃ C' > 0, ∃ c' E' : ℕ → ℕ → ℂ, ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N,
        b_s N k = c' N k / (N : ℂ) ^ 3 + E' N k ∧ ‖c' N k‖ ≤ C' ∧ ‖E' N k‖ ≤ C' / (N : ℝ) ^ 4 := by
      refine ⟨max (2 * Real.pi * C) C, by positivity,
        fun N k ↦ if k < N then 2 * Real.pi * Complex.I * c N (k + 1) else 0,
        fun N k ↦ if k < N then E N (k + 1) else 0, ?_⟩
      filter_upwards [hcond] with N hcondN k hk; split_ifs with hlt
      · rcases hcondN (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) with ⟨hb_eq, hc_le, hE_le⟩
        have hc' : ‖2 * Real.pi * Complex.I * c N (k + 1)‖ ≤ max (2 * Real.pi * C) C := by
          rw [norm_two_pi_I_mul]; exact le_trans (mul_le_mul_of_nonneg_left hc_le (by positivity))
            (le_max_left _ _)
        exact ⟨by simp [b_s, hlt, hb_eq], hc',
          le_trans hE_le (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩
      · simp only [b_s, hlt, ↓reduceIte, norm_zero]
        exact ⟨by ring, by positivity, by positivity⟩
    have hs_lim := polyQ_limits_of_pert b_s ε_s ⟨Cε, hCε, hε_s⟩ (Or.inl hs_cond)
    exact tendsto_polyR_of_polyQ_shifted_limits hb1 ⟨hq_lim.2.1, hq_lim.2.2⟩
      ⟨hs_lim.1.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ by
          dsimp only; rw [← (hs_congr N hN).1]),
       hs_lim.2.1.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ by
          dsimp only; rw [← (hs_congr N hN).2])⟩
  · have hq_cond : ∃ C' > 0, ∃ c' E' : ℕ → ℕ → ℂ, ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N,
        b N k = c' N k / (N : ℂ) ^ 2 + E' N k ∧ ‖c' N k‖ ≤ C' ∧ ‖E' N k‖ ≤ C' / (N : ℝ) ^ 3 ∧
        (Odd k → k + 1 ≤ N - 1 → ‖c' N k + c' N (k + 1)‖ ≤ C' / (N : ℝ)) := by
      refine ⟨max (2 * Real.pi * C) C, by positivity,
        fun N k ↦ 2 * Real.pi * Complex.I * c N k, E, ?_⟩
      filter_upwards [hcond] with N hcondN k hk
      rcases hcondN k hk with ⟨hb_eq, hc_le, hE_le, hpair⟩
      have hc' : ‖2 * Real.pi * Complex.I * c N k‖ ≤ max (2 * Real.pi * C) C := by
        rw [norm_two_pi_I_mul]; exact le_trans (mul_le_mul_of_nonneg_left hc_le (by positivity))
          (le_max_left _ _)
      refine ⟨hb_eq, hc',
        le_trans hE_le (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)),
        fun hodd hlt ↦ ?_⟩
      rw [show 2 * Real.pi * Complex.I * c N k + 2 * Real.pi * Complex.I * c N (k + 1) =
        2 * Real.pi * Complex.I * (c N k + c N (k + 1)) by ring, norm_two_pi_I_mul]
      calc
        2 * Real.pi * ‖c N k + c N (k + 1)‖ ≤ 2 * Real.pi * (C / N) :=
            mul_le_mul_of_nonneg_left (hpair hodd hlt) (by positivity)
        _ = (2 * Real.pi * C) / N := by ring
        _ ≤ max (2 * Real.pi * C) C / N :=
            div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    have hq_lim := polyQ_limits_of_pert b ε ⟨Cε, hCε, hε_ev⟩ (Or.inr (Or.inl hq_cond))
    have hb1 := tendsto_b1_zero_of_bound (p := 2) (q := 3) (by omega) (by omega) hC
      (hcond.mono fun N hN k hk ↦ ⟨(hN k hk).1, (hN k hk).2.1, (hN k hk).2.2.1⟩)
    let c_s : ℕ → ℕ → ℂ := fun N k ↦ if k < N then 2 * Real.pi * Complex.I * c N (k + 1) else 0
    let E_s : ℕ → ℕ → ℂ := fun N k ↦ if k < N then E N (k + 1) else 0
    let M : ℝ := max (2 * Real.pi * C) C
    have hM_pos : 0 < M := lt_of_lt_of_le hC (le_max_right _ _)
    have hcond_s : ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N,
        b_s N k = c_s N k / (N : ℂ) ^ 2 + E_s N k ∧
        ‖c_s N k‖ ≤ M ∧ ‖E_s N k‖ ≤ M / (N : ℝ) ^ 3 := by
      filter_upwards [hcond] with N hcondN k hk; dsimp only [b_s, c_s, E_s]; split_ifs with hlt
      · rcases hcondN (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) with
          ⟨hb_eq, hc_le, hE_le, _⟩
        have hc' : ‖2 * Real.pi * Complex.I * c N (k + 1)‖ ≤ M := by
          rw [norm_two_pi_I_mul]; exact le_trans (mul_le_mul_of_nonneg_left hc_le (by positivity))
            (le_max_left _ _)
        exact ⟨hb_eq, hc',
          le_trans hE_le (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩
      · simp only [norm_zero]; exact ⟨by ring, by positivity, by positivity⟩
    have hsum0 : ∀ᶠ (N : ℕ) in atTop, ‖∑ k ∈ Finset.Icc 1 (N - 1), (c_s N k / (N : ℂ) ^ 2) *
        unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) k‖ ≤ (8 * Real.pi * C) / N := by
      filter_upwards [hcond, eventually_ge_atTop 2] with N hcondN hN2
      rw [show ∑ k ∈ Finset.Icc 1 (N - 1), (c_s N k / (N : ℂ) ^ 2) *
          unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) k =
        ∑ k ∈ Finset.Icc 1 (N - 1), (2 * Real.pi * Complex.I * c N (k + 1) / (N : ℂ) ^ 2) *
          unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) k by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt : k < N := by simp only [Finset.mem_Icc] at hk; omega
        simp [c_s, hk_lt]]
      exact shifted_sum_consecutive_le hC.le hN2 (fun k hk ↦ (hcondN k hk).2.1)
        (fun k hk hodd ↦ (hcondN k (Finset.Icc_subset_Icc_right (by omega) hk)).2.2.2 hodd
          (by have := (Finset.mem_Icc.mp hk).2; omega))
    obtain ⟨C', _, hs_bounds⟩ :=
      polyQ_bounds_of_paired_shared hM_pos hCε (by positivity) hε_s hcond_s hsum0
    have hs_lim := polyQ_limits_of_pert_bounds hs_bounds
    exact tendsto_polyR_of_polyQ_shifted_limits hb1 ⟨hq_lim.2.1, hq_lim.2.2⟩
      ⟨hs_lim.1.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ by
          dsimp only; rw [← (hs_congr N hN).1]),
       hs_lim.2.1.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ by
          dsimp only; rw [← (hs_congr N hN).2])⟩
  · have hq_lim := polyQ_limits_of_pert b ε ⟨Cε, hCε, hε_ev⟩
      (Or.inr (Or.inr ⟨C₀, C, hC, E, hcond⟩))
    have hb1 : Tendsto (fun N ↦ b N 1) atTop (𝓝 0) := by
      refine tendsto_zero_of_eventually_norm_le_div (C := ‖C₀‖ + C) ?_
      filter_upwards [hcond, eventually_ge_atTop 1] with N hcondN hN1
      rcases hcondN 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩) with ⟨hb_eq, hE_le⟩
      have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      rw [hb_eq]
      have h1 : ‖C₀ * Complex.exp (2 * Real.pi * Complex.I * (1 : ℕ) / N) / (N : ℂ) ^ 2‖ ≤
          ‖C₀‖ / N := by
        rw [norm_div, norm_pow, Complex.norm_natCast, norm_mul,
          norm_exp_two_pi_mul_I_mul_div, mul_one]
        exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
          (le_self_pow₀ hN_ge (by omega))
      have h2 := le_trans hE_le (div_le_div_of_nonneg_left hC.le (by positivity)
        (le_self_pow₀ hN_ge (by omega)))
      linarith [norm_add_le (C₀ * Complex.exp (2 * Real.pi * Complex.I * (1 : ℕ) / N) / (N : ℂ) ^ 2)
        (E N 1), show ‖C₀‖ / (N : ℝ) + C / N = (‖C₀‖ + C) / N by ring]
    let c_s : ℕ → ℕ → ℂ := fun N k ↦
      if k < N then (C₀ * ρ₀ N) * Complex.exp (2 * Real.pi * Complex.I * k / N) else 0
    let E_s : ℕ → ℕ → ℂ := fun N k ↦ if k < N then E N (k + 1) else 0
    let M : ℝ := max ‖C₀‖ C; have hM_pos : 0 < M := lt_of_lt_of_le hC (le_max_right _ _)
    have hc_shift_eq : ∀ N k : ℕ, k < N →
        c_s N k = C₀ * Complex.exp (2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) / N) := by
      intro N k hk; simp only [c_s, hk, ↓reduceIte, ρ₀]; rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hcond_s : ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N,
        b_s N k = c_s N k / (N : ℂ) ^ 2 + E_s N k ∧
        ‖c_s N k‖ ≤ M ∧ ‖E_s N k‖ ≤ M / (N : ℝ) ^ 3 := by
      filter_upwards [hcond, eventually_ge_atTop 1] with N hcondN hN1 k hk
      have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN1
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      dsimp only [b_s, E_s]; split_ifs with hlt
      · rcases hcondN (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) with ⟨hb_eq, hE_le⟩
        have hc_le : ‖c_s N k‖ ≤ M := by
          simp only [c_s, hlt, ite_true]
          rw [norm_mul, norm_mul, show ‖ρ₀ N‖ = 1 from norm_exp_two_pi_mul_I_div N, mul_one,
            norm_exp_two_pi_mul_I_mul_div, mul_one]; exact le_max_left _ _
        have hE_s : ‖E N (k + 1)‖ ≤ M / (N : ℝ) ^ 3 := le_trans hE_le
          (le_trans
            (div_le_div_of_nonneg_left hC.le (by positivity) (pow_le_pow_right₀ hN_ge (by omega)))
            (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))
        exact ⟨by rw [hb_eq, hc_shift_eq N k hlt], hc_le, hE_s⟩
      · simp only [c_s, hlt, ↓reduceIte, norm_zero]
        exact ⟨by ring, by positivity, by positivity⟩
    have hsum0 : ∀ᶠ (N : ℕ) in atTop, ‖∑ k ∈ Finset.Icc 1 (N - 1), (c_s N k / (N : ℂ) ^ 2) *
        unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) k‖ ≤ (‖C₀‖ / 2) / N := by
      filter_upwards [eventually_ge_atTop 2] with N hN2
      rw [show ∑ k ∈ Finset.Icc 1 (N - 1), (c_s N k / (N : ℂ) ^ 2) *
          unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) k =
        ∑ k ∈ Finset.Icc 1 (N - 1),
          ((C₀ * ρ₀ N) * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2) *
            unpertT (ρ₀ N) k by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_lt : k < N := by simp only [Finset.mem_Icc] at hk; omega
        simp [c_s, hk_lt, ρ₀]]
      have hlexp := norm_sum_expsums_mul_unpertT_le (C₀ * ρ₀ N) hN2
      rw [norm_mul, show ‖ρ₀ N‖ = 1 from norm_exp_two_pi_mul_I_div N, mul_one] at hlexp
      simpa [ρ₀, div_div, mul_comm (2 : ℝ) N] using hlexp
    obtain ⟨C', _, hs_bounds⟩ :=
      polyQ_bounds_of_paired_shared hM_pos hCε (by positivity) hε_s hcond_s hsum0
    have hs_lim := polyQ_limits_of_pert_bounds hs_bounds
    exact tendsto_polyR_of_polyQ_shifted_limits hb1 ⟨hq_lim.2.1, hq_lim.2.2⟩
      ⟨hs_lim.1.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ by
          dsimp only; rw [← (hs_congr N hN).1]),
       hs_lim.2.1.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ by
          dsimp only; rw [← (hs_congr N hN).2])⟩

/-- Sequence-valued exponential-cancellation variant of `polyQ_limits_of_pert`: allows `C₀ : ℕ → ℂ`
to vary with `N` provided `‖C₀ N‖` is eventually bounded by some constant `M₀ ≥ 0`. -/
theorem polyQ_limits_of_exp_seq (b ε : ℕ → ℕ → ℂ) (C₀ : ℕ → ℂ)
    (hε : ∃ Cε > 0, ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N, ‖ε N k‖ ≤ Cε / (N : ℝ) ^ 2)
    (hC₀ : ∃ M₀ ≥ 0, ∀ᶠ (N : ℕ) in atTop, ‖C₀ N‖ ≤ M₀)
    (hcond : ∃ C > 0, ∃ E : ℕ → ℕ → ℂ, ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N,
      b N k = C₀ N * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2 + E N k ∧
      ‖E N k‖ ≤ C / (N : ℝ) ^ 4) :
    let ρ₀ : ℕ → ℂ := fun N ↦ Complex.exp (2 * Real.pi * Complex.I / N)
    Tendsto (fun N ↦ polyQ (fun k ↦ ρ₀ N + b N k) (ε N) (N - 1) + (ρ₀ N)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ polyQ (fun k ↦ ρ₀ N + b N k) (ε N) N) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ polyQ (fun k ↦ ρ₀ N + b N k) (ε N) (N + 1)) atTop (𝓝 1) := by
  rcases hε with ⟨Cε, hCε, hε_ev⟩
  rcases hC₀ with ⟨M₀, hM₀, hC₀_ev⟩
  rcases hcond with ⟨C, hC, E, hcond_ev⟩
  let c_exp : ℕ → ℕ → ℂ := fun N k ↦ C₀ N * Complex.exp (2 * Real.pi * Complex.I * k / N)
  let M : ℝ := max M₀ C; have hM_pos : 0 < M := lt_of_lt_of_le hC (le_max_right _ _)
  have hcond' : ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N,
      b N k = c_exp N k / (N : ℂ) ^ 2 + E N k ∧ ‖c_exp N k‖ ≤ M ∧ ‖E N k‖ ≤ M / (N : ℝ) ^ 3 := by
    filter_upwards [hC₀_ev, hcond_ev, eventually_ge_atTop 1] with N hC₀N hcondN hN1 k hk
    have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hc_le : ‖c_exp N k‖ ≤ M := by
      rw [show c_exp N k = C₀ N * Complex.exp (2 * Real.pi * Complex.I * k / N) from rfl,
        norm_mul, norm_exp_two_pi_mul_I_mul_div, mul_one]
      exact le_trans hC₀N (le_max_left _ _)
    have hE_le : ‖E N k‖ ≤ M / (N : ℝ) ^ 3 := le_trans (hcondN k hk).2
      (le_trans
        (div_le_div_of_nonneg_left hC.le (by positivity) (pow_le_pow_right₀ hN_ge (by omega)))
        (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))
    exact ⟨(hcondN k hk).1, hc_le, hE_le⟩
  have hsum0 : ∀ᶠ (N : ℕ) in atTop, ‖∑ k ∈ Finset.Icc 1 (N - 1), (c_exp N k / (N : ℂ) ^ 2) *
      unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) k‖ ≤ (M₀ / 2) / N := by
    filter_upwards [hC₀_ev, eventually_ge_atTop 2] with N hC₀N hN2
    have hle := norm_sum_expsums_mul_unpertT_le (C₀ N) hN2
    dsimp only at hle
    calc
      ‖∑ k ∈ Finset.Icc 1 (N - 1), (c_exp N k / (N : ℂ) ^ 2) *
          unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) k‖
        ≤ ‖C₀ N‖ / (2 * N) := hle
      _ ≤ M₀ / (2 * N) := div_le_div_of_nonneg_right hC₀N (by positivity)
      _ = (M₀ / 2) / N := by ring
  obtain ⟨C', _, hbounds⟩ := polyQ_bounds_of_paired_shared hM_pos hCε (by positivity) hε_ev
    hcond' hsum0
  exact polyQ_limits_of_pert_bounds hbounds

/-- Sequence-valued exponential-cancellation variant of `polyR_limits_of_pert`: allows `C₀ : ℕ → ℂ`
to vary with `N` provided `‖C₀ N‖` is eventually bounded by some constant `M₀ ≥ 0`. -/
theorem polyR_limits_of_exp_seq (b ε : ℕ → ℕ → ℂ) (C₀ : ℕ → ℂ)
    (hε : ∃ Cε > 0, ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N, ‖ε N k‖ ≤ Cε / (N : ℝ) ^ 2)
    (hC₀ : ∃ M₀ ≥ 0, ∀ᶠ (N : ℕ) in atTop, ‖C₀ N‖ ≤ M₀)
    (hcond : ∃ C > 0, ∃ E : ℕ → ℕ → ℂ, ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N,
      b N k = C₀ N * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2 + E N k ∧
      ‖E N k‖ ≤ C / (N : ℝ) ^ 4) :
    let ρ₀ : ℕ → ℂ := fun N ↦ Complex.exp (2 * Real.pi * Complex.I / N)
    Tendsto (fun N ↦ polyR (fun k ↦ ρ₀ N + b N k) (ε N) N) atTop (𝓝 1) ∧
      Tendsto (fun N ↦ polyR (fun k ↦ ρ₀ N + b N k) (ε N) (N + 1)) atTop (𝓝 1) := by
  dsimp only; set ρ₀ : ℕ → ℂ := fun (N : ℕ) ↦ Complex.exp (2 * Real.pi * Complex.I / N)
  let b_s : ℕ → ℕ → ℂ := fun N k ↦ if k < N then b N (k + 1) else 0
  let ε_s : ℕ → ℕ → ℂ := fun N k ↦ if k < N then ε N (k + 1) else 0
  have hs_congr : ∀ N : ℕ, 1 ≤ N →
      shiftedPoly (ρ₀ N) (fun j ↦ b N j - ε N j ^ 2) (b N) (N - 1) =
        polyQ (fun k ↦ ρ₀ N + b_s N k) (ε_s N) (N - 1) ∧
      shiftedPoly (ρ₀ N) (fun j ↦ b N j - ε N j ^ 2) (b N) N =
        polyQ (fun k ↦ ρ₀ N + b_s N k) (ε_s N) N := by
    intro N _; rw [polyQ_add_eq_pertRec, polyQ_add_eq_pertRec, shiftedPoly_def, shiftedPoly_def]
    refine ⟨pertRec_congr (fun j hj ↦ ?_) (fun j hj ↦ ?_),
      pertRec_congr (fun j hj ↦ ?_) (fun j hj ↦ ?_)⟩ <;>
      · have hj_lt : j < N := by simp only [Finset.mem_Icc] at hj; omega
        simp [b_s, ε_s, hj_lt]
  rcases hε with ⟨Cε, hCε, hε_ev⟩
  rcases hC₀ with ⟨M₀, hM₀, hC₀_ev⟩
  rcases hcond with ⟨C, hC, E, hcond_ev⟩
  have hε_s : ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N, ‖ε_s N k‖ ≤ Cε / (N : ℝ) ^ 2 := by
    filter_upwards [hε_ev] with N hεN k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    dsimp only [ε_s]; split_ifs with hlt
    · exact hεN (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · simp only [norm_zero]; positivity
  have hq_lim := polyQ_limits_of_exp_seq b ε C₀ ⟨Cε, hCε, hε_ev⟩ ⟨M₀, hM₀, hC₀_ev⟩
    ⟨C, hC, E, hcond_ev⟩
  have hb1 : Tendsto (fun N ↦ b N 1) atTop (𝓝 0) := by
    refine tendsto_zero_of_eventually_norm_le_div (C := M₀ + C) ?_
    filter_upwards [hC₀_ev, hcond_ev, eventually_ge_atTop 1] with N hC₀N hcondN hN1
    rcases hcondN 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩) with ⟨hb_eq, hE_le⟩
    have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    rw [hb_eq]
    have h1 : ‖C₀ N * Complex.exp (2 * Real.pi * Complex.I * (1 : ℕ) / N) / (N : ℂ) ^ 2‖ ≤
        M₀ / N := by
      rw [norm_div, norm_pow, Complex.norm_natCast, norm_mul,
        norm_exp_two_pi_mul_I_mul_div, mul_one]
      exact le_trans (div_le_div_of_nonneg_right hC₀N (by positivity))
        (div_le_div_of_nonneg_left hM₀ (by positivity) (le_self_pow₀ hN_ge (by omega)))
    have h2 := le_trans hE_le (div_le_div_of_nonneg_left hC.le (by positivity)
      (le_self_pow₀ hN_ge (by omega)))
    linarith [norm_add_le (C₀ N * Complex.exp (2 * Real.pi * Complex.I * (1 : ℕ) / N) /
      (N : ℂ) ^ 2) (E N 1), show M₀ / (N : ℝ) + C / N = (M₀ + C) / N by ring]
  let c_s : ℕ → ℕ → ℂ := fun N k ↦
    if k < N then (C₀ N * ρ₀ N) * Complex.exp (2 * Real.pi * Complex.I * k / N) else 0
  let E_s : ℕ → ℕ → ℂ := fun N k ↦ if k < N then E N (k + 1) else 0
  let M : ℝ := max M₀ C; have hM_pos : 0 < M := lt_of_lt_of_le hC (le_max_right _ _)
  have hc_shift_eq : ∀ N k : ℕ, k < N →
      c_s N k = C₀ N * Complex.exp (2 * Real.pi * Complex.I * ((k + 1 : ℕ) : ℂ) / N) := by
    intro N k hk; simp only [c_s, hk, ↓reduceIte, ρ₀]; rw [mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hcond_s : ∀ᶠ (N : ℕ) in atTop, ∀ k ∈ Finset.Icc 1 N,
      b_s N k = c_s N k / (N : ℂ) ^ 2 + E_s N k ∧
      ‖c_s N k‖ ≤ M ∧ ‖E_s N k‖ ≤ M / (N : ℝ) ^ 3 := by
    filter_upwards [hC₀_ev, hcond_ev, eventually_ge_atTop 1] with N hC₀N hcondN hN1 k hk
    have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    dsimp only [b_s, E_s]; split_ifs with hlt
    · rcases hcondN (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) with ⟨hb_eq, hE_le⟩
      have hc_le : ‖c_s N k‖ ≤ M := by
        simp only [c_s, hlt, ite_true]
        rw [norm_mul, norm_mul, show ‖ρ₀ N‖ = 1 from norm_exp_two_pi_mul_I_div N, mul_one,
          norm_exp_two_pi_mul_I_mul_div, mul_one]
        exact le_trans hC₀N (le_max_left _ _)
      have hE_s : ‖E N (k + 1)‖ ≤ M / (N : ℝ) ^ 3 := le_trans hE_le
        (le_trans
          (div_le_div_of_nonneg_left hC.le (by positivity) (pow_le_pow_right₀ hN_ge (by omega)))
          (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))
      exact ⟨by rw [hb_eq, hc_shift_eq N k hlt], hc_le, hE_s⟩
    · simp only [c_s, hlt, ↓reduceIte, norm_zero]
      exact ⟨by ring, by positivity, by positivity⟩
  have hsum0 : ∀ᶠ (N : ℕ) in atTop, ‖∑ k ∈ Finset.Icc 1 (N - 1), (c_s N k / (N : ℂ) ^ 2) *
      unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) k‖ ≤ (M₀ / 2) / N := by
    filter_upwards [hC₀_ev, eventually_ge_atTop 2] with N hC₀N hN2
    rw [show ∑ k ∈ Finset.Icc 1 (N - 1), (c_s N k / (N : ℂ) ^ 2) *
        unpertT (Complex.exp (2 * Real.pi * Complex.I / N)) k =
      ∑ k ∈ Finset.Icc 1 (N - 1),
        ((C₀ N * ρ₀ N) * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2) *
          unpertT (ρ₀ N) k by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < N := by simp only [Finset.mem_Icc] at hk; omega
      simp [c_s, hk_lt, ρ₀]]
    have hlexp := norm_sum_expsums_mul_unpertT_le (C₀ N * ρ₀ N) hN2
    rw [norm_mul, show ‖ρ₀ N‖ = 1 from norm_exp_two_pi_mul_I_div N, mul_one] at hlexp
    dsimp only at hlexp
    calc
      ‖∑ k ∈ Finset.Icc 1 (N - 1),
          ((C₀ N * ρ₀ N) * Complex.exp (2 * Real.pi * Complex.I * k / N) / (N : ℂ) ^ 2) *
            unpertT (ρ₀ N) k‖
        ≤ ‖C₀ N‖ / (2 * N) := hlexp
      _ ≤ M₀ / (2 * N) := div_le_div_of_nonneg_right hC₀N (by positivity)
      _ = (M₀ / 2) / N := by ring
  obtain ⟨C', _, hs_bounds⟩ :=
    polyQ_bounds_of_paired_shared hM_pos hCε (by positivity) hε_s hcond_s hsum0
  have hs_lim := polyQ_limits_of_pert_bounds hs_bounds
  exact tendsto_polyR_of_polyQ_shifted_limits hb1 ⟨hq_lim.2.1, hq_lim.2.2⟩
    ⟨hs_lim.1.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ by
        dsimp only; rw [← (hs_congr N hN).1]),
     hs_lim.2.1.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ by
        dsimp only; rw [← (hs_congr N hN).2])⟩

end Papers.arxiv_2601_16311

end
