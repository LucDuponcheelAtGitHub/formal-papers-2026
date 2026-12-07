module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Pratt, "Breaking the $2^n$ barrier
   for graph $k$-coloring", arXiv:2607.27159, https://arxiv.org/abs/2607.27159. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_27159.DegenVerifier

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_27159.Zamir

/-!
# Speedup for Many Mostly-Light Neighborhoods (`Lemma lem:degen`, `main.tex:255-338`)

This module completes the proof of `Lemma lem:degen` (*Speedup for many mostly-light
neighborhoods*, `main.tex:255-338`):

1. Chooses a rational `η_q ∈ (0, min η (1 / 4))` and invokes Zamir's Theorem (`zamir_induction`
   at fraction `1 / 2` and degree `d = degenDegree k c`).
2. Selects `D_lam` after fixing the `D_lam`-independent coin-length and verifier exponents `d_exp`
   and `d_w`, ensuring all exponential runtime rates are strictly below `1` via
   `degen_branch_exponent_lt_half` (`Defs.lean`).
3. Proves **`lemma_degen_raw`** (exposing the concrete seeded verifier `(ℓ, V)` with explicit
   soundness and `O((2 - ε) ^ n)` time/space/coin-length bounds for reuse in `Main.lean`) and
   **`lemma_degen`** (packaging `SolvesWithErrorInTimeO` under `ErrorModel.oneSidedRP (1 / 2)`).

## Main results

* `Papers.arxiv_2607_27159.lemma_degen_raw`: concrete seeded verifier for `Lemma lem:degen`,
  with unconditional soundness, rejection probability `≤ 1 / 2`, and `O((2 - ε) ^ n)` multi-tape
  TM time, space, and coin length.
* `Papers.arxiv_2607_27159.lemma_degen`: formal statement of `Lemma lem:degen`
  (`main.tex:255-265`) as `∃ d, ∀ {η}, 0 < η → ∃ ε, ... SolvesWithErrorInTimeO
  (degenPromise k d c η) (encProfileInput k) (ErrorModel.oneSidedRP (1 / 2) ...)
  (fun x => (2 - ε) ^ x.G.n)`.
-/

public section

namespace Papers.arxiv_2607_27159

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime Cslib.Complexity

/-! ### Auxiliary real-analysis helpers for `D_lam` parameter selection -/

private theorem thresh_bounds_real {D_lam : ℕ} (hD1 : 1 ≤ D_lam) (n : ℕ) :
    let th := (n + D_lam - 1) / D_lam
    th ≤ n ∧ (n : ℝ) / (D_lam : ℝ) ≤ (th : ℝ) ∧ (th : ℝ) ≤ (n : ℝ) / (D_lam : ℝ) + 1 := by
  intro th
  have hDpos : (0 : ℝ) < (D_lam : ℝ) := by exact_mod_cast hD1
  have hth_le_n : th ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [th, Nat.div_eq_of_lt (show D_lam - 1 < D_lam by omega)]
    · refine (Nat.div_lt_iff_lt_mul hD1).mpr ?_ |> Nat.lt_succ_iff.mp
      have h1 : n ≤ n * D_lam := Nat.le_mul_of_pos_right n hD1
      have hdist : n.succ * D_lam = n * D_lam + D_lam := by rw [Nat.succ_eq_add_one]; ring
      omega
  have hmul_ge : n ≤ D_lam * th := by
    have hdm := Nat.div_add_mod (n + D_lam - 1) D_lam
    have hlt := Nat.mod_lt (n + D_lam - 1) hD1
    dsimp only [th] at hdm ⊢
    omega
  have hmul_le : D_lam * th ≤ n + D_lam := by
    have hdm := Nat.div_add_mod (n + D_lam - 1) D_lam
    dsimp only [th] at hdm ⊢
    omega
  refine ⟨hth_le_n, ?_, ?_⟩
  · rw [div_le_iff₀ hDpos]
    have h : (n : ℝ) ≤ (D_lam : ℝ) * (th : ℝ) := by exact_mod_cast hmul_ge
    linarith
  · rw [le_iff_lt_or_eq]
    left
    have h1 : (D_lam : ℝ) * (th : ℝ) ≤ (n : ℝ) + (D_lam : ℝ) - 1 := by
      have hle : D_lam * th ≤ n + D_lam - 1 := Nat.mul_div_le (n + D_lam - 1) D_lam
      have hge1 : 1 ≤ n + D_lam := by omega
      have hcast : ((n + D_lam - 1 : ℕ) : ℝ) = (n : ℝ) + (D_lam : ℝ) - 1 := by
        rw [Nat.cast_sub hge1, Nat.cast_add, Nat.cast_one]
      have h2 : ((D_lam * th : ℕ) : ℝ) ≤ ((n + D_lam - 1 : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast at h2; linarith
    have h2 : (th : ℝ) < ((n : ℝ) + (D_lam : ℝ)) / (D_lam : ℝ) := by
      rw [lt_div_iff₀ hDpos]; linarith
    have h3 : ((n : ℝ) + (D_lam : ℝ)) / (D_lam : ℝ) = (n : ℝ) / (D_lam : ℝ) + 1 := by
      rw [add_div, div_self hDpos.ne']
    linarith

private theorem lmax_upper_real {k r D_lam : ℕ} (hr : 1 ≤ r) (hD1 : 1 ≤ D_lam) (n : ℕ) :
    let th := (n + D_lam - 1) / D_lam
    let L := (2 ^ k * th + r - 1) / r + 1
    (L : ℝ) ≤ ((2 : ℝ) ^ k / ((D_lam : ℝ) * (r : ℝ))) * (n : ℝ) +
      ((2 : ℝ) ^ k / (r : ℝ) + 2) := by
  intro th L
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hD_pos : (0 : ℝ) < (D_lam : ℝ) := by exact_mod_cast hD1
  have hth_ub := (thresh_bounds_real hD1 n).2.2
  have hdiv_le : (((2 ^ k * th + r - 1) / r : ℕ) : ℝ) ≤ ((2 : ℝ) ^ k * (th : ℝ)) / (r : ℝ) + 1 := by
    have hle : r * ((2 ^ k * th + r - 1) / r) ≤ 2 ^ k * th + r :=
      (Nat.mul_div_le _ _).trans (by omega)
    have hcast : (r : ℝ) * (((2 ^ k * th + r - 1) / r : ℕ) : ℝ) ≤
        (2 : ℝ) ^ k * (th : ℝ) + (r : ℝ) := by exact_mod_cast hle
    have h1 : (((2 ^ k * th + r - 1) / r : ℕ) : ℝ) ≤
        ((2 : ℝ) ^ k * (th : ℝ) + (r : ℝ)) / (r : ℝ) := (le_div_iff₀ hr_pos).mpr (by linarith)
    rw [add_div, div_self hr_pos.ne'] at h1
    exact h1
  have hL_cast : (L : ℝ) = (((2 ^ k * th + r - 1) / r : ℕ) : ℝ) + 1 := by
    dsimp only [L]; push_cast; rfl
  have hsub : ((2 : ℝ) ^ k * (th : ℝ)) / (r : ℝ) ≤
      ((2 : ℝ) ^ k / ((D_lam : ℝ) * (r : ℝ))) * (n : ℝ) + (2 : ℝ) ^ k / (r : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hth_ub (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    have h2 := div_le_div_of_nonneg_right h1 hr_pos.le
    have heq : (2 : ℝ) ^ k * ((n : ℝ) / (D_lam : ℝ) + 1) / (r : ℝ) =
        ((2 : ℝ) ^ k / ((D_lam : ℝ) * (r : ℝ))) * (n : ℝ) + (2 : ℝ) ^ k / (r : ℝ) := by
      field_simp [hD_pos.ne', hr_pos.ne']
    linarith
  linarith

private theorem nat_pow_le_two_rpow_logb {a : ℕ} (ha : 1 ≤ a) (m : ℕ) :
    ((a ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (Real.logb 2 (a : ℝ) * (m : ℝ)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  push_cast
  conv_lhs =>
    rw [← Real.rpow_logb (b := 2) (x := (a : ℝ)) (by norm_num) (by norm_num) ha_pos]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]

private theorem two_rpow_of_le_linear {α a b : ℝ} (hα : 0 ≤ α) {m : ℕ} {x : ℝ}
    (hm : (m : ℝ) ≤ a * x + b) :
    (2 : ℝ) ^ (α * (m : ℝ)) ≤ (2 : ℝ) ^ (α * b) * (2 : ℝ) ^ ((α * a) * x) := by
  rw [← Real.rpow_add (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have h1 := mul_le_mul_of_nonneg_left hm hα
  linarith

private theorem degen_pos_asymptotics
    {k d c D_lam num den d_exp d_w d_poly d_p C_z K_wf e_z : ℕ}
    {η_q : ℚ} {μ₀ δ_z H_eta β δ_all : ℝ} {R_z : ℕ → ℕ}
    (hk : 1 ≤ k) (hcd : c < d) (hD1 : 1 ≤ D_lam)
    (hηq0 : (0 : ℝ) < (η_q : ℝ)) (hηq_lt_half_r : (η_q : ℝ) < 1 / 2)
    (hnum_den_le : ∀ n : ℕ, (((num * n) / den : ℕ) : ℝ) ≤ (1 / 2 - (η_q : ℝ)) * (n : ℝ))
    (hH_eq : H_eta = binEntropyBits (1 / 2 - (η_q : ℝ)))
    (hH_nn : 0 ≤ H_eta)
    (hμ₀1 : μ₀ < 1)
    (hδz_eq : δ_z = Real.logb 2 (2 - μ₀)) (hδz_pos : 0 < δ_z)
    (hRz_def : ∀ m : ℕ, R_z m =
      Nat.ceil ((C_z : ℝ) * ((K_wf : ℝ) * ((m : ℝ) + 1) ^ 2) ^ e_z + (C_z : ℝ) * (2 - μ₀) ^ m))
    (hβ_eq : β = Real.logb 2 ((2 * degenBranchFactor k d c : ℕ) : ℝ) / ((d - c : ℕ) : ℝ))
    (hδ_pos : 0 < δ_all) (hδ_lt1 : δ_all < 1)
    (hrate_H : H_eta + (2 : ℝ) ^ k * β / (D_lam : ℝ) ≤ δ_all)
    (hrate_Z : δ_z + (2 : ℝ) ^ k * β / (D_lam : ℝ) +
      (2 : ℝ) ^ k * Real.logb 2 (k : ℝ) / (D_lam : ℝ) ≤ δ_all)
    (hrate_B1 : 1 - 1 / (D_lam : ℝ) + (2 : ℝ) ^ k * β / (D_lam : ℝ) ≤ δ_all)
    (hrate_W : (2 : ℝ) ^ k * β / (D_lam : ℝ) +
      (d_w : ℝ) * ((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ))) ≤ δ_all)
    (hrate_C : (d_exp : ℝ) * ((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ))) ≤ δ_all)
    (hrate_1 : (2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ)) ≤ δ_all) :
    ∃ (ε : ℝ) (C : ℕ), 0 < ε ∧ ε < 1 ∧
      (∀ x : ProfileInput k,
        let th := (x.G.n + D_lam - 1) / D_lam
        let L := (2 ^ k * th + (d - c) - 1) / (d - c) + 1
        (degenCoinLen k d c D_lam x : ℝ) +
          (((2 ^ L + 1) ^ d_exp * (x.G.n + 1) ^ d_poly : ℕ) : ℝ) +
          (((2 ^ L + 1) ^ d_exp * (x.G.n + 1) ^ d_poly : ℕ) : ℝ) ≤
          (C : ℝ) * (2 - ε) ^ x.G.n + (C : ℝ)) ∧
      (∀ (x : ProfileInput k) (w : List Bool), w.length = degenCoinLen k d c D_lam x →
        let th := (x.G.n + D_lam - 1) / D_lam
        let L := (2 ^ k * th + (d - c) - 1) / (d - c) + 1
        let Sx := ∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i
        ((encProfileInput k x).length +
          ((2 ^ L + 1) ^ d_exp * (x.G.n + 1) ^ d_poly : ℕ) +
          ((2 ^ L + 1) ^ d_exp * (x.G.n + 1) ^ d_poly : ℕ) +
          (((2 * degenBranchFactor k d c) ^ L + 1) *
            (2 ^ (x.G.n - th) + Sx + (k ^ (2 ^ k * th) + 1) * (R_z x.G.n + 1) +
              (w.length + 1) ^ d_w + 1) * (x.G.n + 1) ^ d_p : ℕ) +
          (((2 * degenBranchFactor k d c) ^ L + 1) *
            (2 ^ (x.G.n - th) + Sx + (k ^ (2 ^ k * th) + 1) * (R_z x.G.n + 1) +
              (w.length + 1) ^ d_w + 1) * (x.G.n + 1) ^ d_p : ℕ) : ℝ) ≤
          (C : ℝ) * (2 - ε) ^ x.G.n + (C : ℝ)) := by
  have hr1 : 1 ≤ d - c := by omega
  have hr_pos : (0 : ℝ) < ((d - c : ℕ) : ℝ) := by exact_mod_cast hr1
  have hD_pos : (0 : ℝ) < (D_lam : ℝ) := by exact_mod_cast hD1
  have hBpos : 0 < degenBranchFactor k d c := degenBranchFactor_pos k d c
  have hlog2B_pos : 0 < Real.logb 2 ((2 * degenBranchFactor k d c : ℕ) : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < 2 * degenBranchFactor k d c by omega))
  have hlogk_nn : 0 ≤ Real.logb 2 (k : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hk)
  let e_fin := max (d_poly + 4) (d_p + 2 * e_z + 2 * d_w + 4)
  obtain ⟨ε, hε0, hε1, C_sub, hC_sub_pos, hsub⟩ := exists_subtwo_of_exp_lt_one hδ_lt1 e_fin
  let c_L : ℝ := (2 : ℝ) ^ k / ((d - c : ℕ) : ℝ) + 2
  let K_2B : ℝ := 2 * (2 : ℝ) ^ (Real.logb 2 ((2 * degenBranchFactor k d c : ℕ) : ℝ) * c_L)
  let K_2L : ℝ := 2 * (2 : ℝ) ^ c_L
  let K_kw : ℝ := 2 * (2 : ℝ) ^ (Real.logb 2 (k : ℝ) * (2 : ℝ) ^ k)
  let K_Rz : ℝ := (C_z : ℝ) * (K_wf : ℝ) ^ e_z + (C_z : ℝ) + 2
  let K_Lb : ℝ := (((2 ^ k + d + 2) * 10 : ℕ) : ℝ)
  let K_c : ℝ := K_2L ^ d_exp + K_Lb * K_2L + 4
  let K_v : ℝ := K_2B * (1 + 1 + K_kw * K_Rz + (2 * K_Lb * K_2L) ^ d_w + 1) + 5 * k + 64
  let C : ℕ := Nat.ceil (C_sub * (4 * K_c + 4 * K_v + 16)) + 16
  have hc_L_nn : 0 ≤ c_L := by positivity
  have hK_2B_ge1 : (1 : ℝ) ≤ K_2B :=
    (by norm_num : (1 : ℝ) ≤ 2 * 1).trans (mul_le_mul_of_nonneg_left
      (Real.one_le_rpow (by norm_num) (mul_nonneg hlog2B_pos.le hc_L_nn)) (by norm_num))
  have hK_2L_ge1 : (1 : ℝ) ≤ K_2L :=
    (by norm_num : (1 : ℝ) ≤ 2 * 1).trans (mul_le_mul_of_nonneg_left
      (Real.one_le_rpow (by norm_num) hc_L_nn) (by norm_num))
  have hK_kw_ge1 : (1 : ℝ) ≤ K_kw :=
    (by norm_num : (1 : ℝ) ≤ 2 * 1).trans (mul_le_mul_of_nonneg_left
      (Real.one_le_rpow (by norm_num) (mul_nonneg hlogk_nn (pow_nonneg (by norm_num) _)))
      (by norm_num))
  have hK_Rz_ge1 : (1 : ℝ) ≤ K_Rz :=
    le_add_of_nonneg_of_le (by positivity) (by norm_num)
  have hK_Lb_ge1 : (1 : ℝ) ≤ K_Lb := by
    dsimp only [K_Lb]
    exact_mod_cast Nat.mul_pos (Nat.add_pos_right _ (by omega)) (by omega)
  have h2L_bd : ∀ n : ℕ,
      let th := (n + D_lam - 1) / D_lam
      let L := (2 ^ k * th + (d - c) - 1) / (d - c) + 1
      ((2 ^ L + 1 : ℕ) : ℝ) ≤
        K_2L * (2 : ℝ) ^ (((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ))) * n) := by
    intro n th L
    have h2 := two_rpow_of_le_linear (α := 1) (by norm_num) (lmax_upper_real (k := k) hr1 hD1 n)
    rw [one_mul, one_mul, one_mul] at h2
    have h2' : ((2 ^ L : ℕ) : ℝ) ≤
        (2 : ℝ) ^ c_L * (2 : ℝ) ^ (((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ))) * n) := by
      simpa only [c_L, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast] using h2
    have h3 : (1 : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    rw [Nat.cast_add, Nat.cast_one]
    dsimp only [K_2L]
    linarith only [h2', h3]
  have h2B_bd : ∀ n : ℕ,
      let th := (n + D_lam - 1) / D_lam
      let L := (2 ^ k * th + (d - c) - 1) / (d - c) + 1
      (((2 * degenBranchFactor k d c) ^ L + 1 : ℕ) : ℝ) ≤
        K_2B * (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * n) := by
    intro n th L
    have h1 := nat_pow_le_two_rpow_logb (show 1 ≤ 2 * degenBranchFactor k d c by omega) L
    have h2 := two_rpow_of_le_linear hlog2B_pos.le (lmax_upper_real (k := k) hr1 hD1 n)
    have heq : Real.logb 2 ((2 * degenBranchFactor k d c : ℕ) : ℝ) *
        ((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ))) = (2 : ℝ) ^ k * β / (D_lam : ℝ) := by
      rw [hβ_eq]; field_simp [hD_pos.ne', hr_pos.ne']
    rw [heq] at h2
    have h3 : (1 : ℝ) ≤ (((2 * degenBranchFactor k d c) ^ L : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow L (2 * degenBranchFactor k d c) (by omega)
    rw [Nat.cast_add, Nat.cast_one]
    dsimp only [K_2B, c_L]
    linarith only [h1, h2, h3]
  have hL_nat_le : ∀ n : ℕ,
      let th := (n + D_lam - 1) / D_lam
      let L := (2 ^ k * th + (d - c) - 1) / (d - c) + 1
      L * (n + 10) ≤ (2 ^ k + d + 2) * 10 * (n + 1) ^ 2 := by
    intro n th L
    have hth_le : th ≤ n + 1 := (thresh_bounds_real hD1 n).1.trans (Nat.le_succ n)
    have hL1 : L ≤ (2 ^ k + d + 2) * (n + 1) := by
      have h1 : (2 ^ k * th + (d - c) - 1) / (d - c) ≤ 2 ^ k * th + d :=
        (Nat.div_le_self _ _).trans (by omega)
      have h2 : 2 ^ k * th ≤ 2 ^ k * (n + 1) := Nat.mul_le_mul_left _ hth_le
      have h3 : d ≤ d * (n + 1) := Nat.le_mul_of_pos_right d (Nat.succ_pos n)
      have hdist : (2 ^ k + d + 2) * (n + 1) =
          2 ^ k * (n + 1) + d * (n + 1) + 2 * (n + 1) := by ring
      dsimp only [L]; omega
    have h10 : n + 10 ≤ 10 * (n + 1) := by omega
    calc L * (n + 10) ≤ ((2 ^ k + d + 2) * (n + 1)) * (10 * (n + 1)) := Nat.mul_le_mul hL1 h10
      _ = (2 ^ k + d + 2) * 10 * (n + 1) ^ 2 := by ring
  have hcoin_len_bd : ∀ x : ProfileInput k,
      ((degenCoinLen k d c D_lam x + 1 : ℕ) : ℝ) ≤
        2 * K_Lb * K_2L *
          (2 : ℝ) ^ (((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ))) * (x.G.n : ℝ)) *
          ((x.G.n : ℝ) + 1) ^ 2 := by
    intro x
    let n := x.G.n
    let th := (n + D_lam - 1) / D_lam
    let L := (2 ^ k * th + (d - c) - 1) / (d - c) + 1
    have h2L := h2L_bd n
    have hLb : ((L * (n + 10) : ℕ) : ℝ) ≤ K_Lb * ((n : ℝ) + 1) ^ 2 := by
      dsimp only [K_Lb]; exact_mod_cast hL_nat_le n
    have hle_prod : degenCoinLen k d c D_lam x ≤ (2 ^ L + 1) * (L * (n + 10)) := by
      by_cases hn0 : x.G.n = 0
      · rw [degenCoinLen_of_zero hn0]; exact Nat.zero_le _
      · rw [degenCoinLen_of_ne_zero hn0]
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hcast : (degenCoinLen k d c D_lam x : ℝ) ≤
        K_Lb * K_2L * (2 : ℝ) ^ (((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ))) * (n : ℝ)) *
          ((n : ℝ) + 1) ^ 2 := by
      have h1 : (degenCoinLen k d c D_lam x : ℝ) ≤
          ((2 ^ L + 1 : ℕ) : ℝ) * ((L * (n + 10) : ℕ) : ℝ) := by exact_mod_cast hle_prod
      calc _ ≤ (K_2L * (2 : ℝ) ^ (((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ))) * (n : ℝ))) *
            (K_Lb * ((n : ℝ) + 1) ^ 2) :=
            h1.trans (mul_le_mul h2L hLb (by positivity) (by positivity))
        _ = K_Lb * K_2L *
            (2 : ℝ) ^ (((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ))) * (n : ℝ)) *
            ((n : ℝ) + 1) ^ 2 := by ring
    have hge1 : (1 : ℝ) ≤ K_Lb * K_2L *
        (2 : ℝ) ^ (((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ))) * (n : ℝ)) *
        ((n : ℝ) + 1) ^ 2 := by
      have h1 : (1 : ℝ) ≤
          (2 : ℝ) ^ (((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ))) * (n : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have h2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have h3 : (1 : ℝ) ≤ K_Lb * K_2L := one_le_mul_of_one_le_of_one_le hK_Lb_ge1 hK_2L_ge1
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 h1) h2
    push_cast; linarith
  have hTcoin_bd : ∀ x : ProfileInput k,
      let th := (x.G.n + D_lam - 1) / D_lam
      let L := (2 ^ k * th + (d - c) - 1) / (d - c) + 1
      (((2 ^ L + 1) ^ d_exp * (x.G.n + 1) ^ d_poly : ℕ) : ℝ) ≤
        K_2L ^ d_exp * ((2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) * ((x.G.n : ℝ) + 1) ^ e_fin) := by
    intro x th L
    have h2L := h2L_bd x.G.n
    have hpow : (((2 ^ L + 1) ^ d_exp : ℕ) : ℝ) ≤
        K_2L ^ d_exp * (2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) := by
      have h1 : (((2 ^ L + 1 : ℕ) : ℝ)) ^ d_exp ≤
          (K_2L * (2 : ℝ) ^ (((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ))) *
            (x.G.n : ℝ))) ^ d_exp :=
        pow_le_pow_left₀ (by positivity) h2L d_exp
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)] at h1
      have hexp : (2 : ℝ) ^ (((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ))) * (x.G.n : ℝ) *
          (d_exp : ℝ)) ≤ (2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hm := mul_le_mul_of_nonneg_right hrate_C (Nat.cast_nonneg (α := ℝ) x.G.n)
        linarith
      have h2 := h1.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
      simpa using h2
    have hnr1 : (1 : ℝ) ≤ (x.G.n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) x.G.n]
    have hnp : ((x.G.n + 1 : ℕ) : ℝ) ^ d_poly ≤ ((x.G.n : ℝ) + 1) ^ e_fin := by
      push_cast; exact pow_le_pow_right₀ hnr1 (by dsimp only [e_fin]; omega)
    push_cast at hpow hnp ⊢
    calc _ ≤ (K_2L ^ d_exp * (2 : ℝ) ^ (δ_all * (x.G.n : ℝ))) * ((x.G.n : ℝ) + 1) ^ e_fin :=
          mul_le_mul hpow hnp (by positivity) (by positivity)
      _ = K_2L ^ d_exp * ((2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) * ((x.G.n : ℝ) + 1) ^ e_fin) := by ring
  have hTver_bd : ∀ (x : ProfileInput k) (w : List Bool), w.length = degenCoinLen k d c D_lam x →
      let th := (x.G.n + D_lam - 1) / D_lam
      let L := (2 ^ k * th + (d - c) - 1) / (d - c) + 1
      let Sx := ∑ i ∈ Finset.range ((num * x.G.n) / den + 1), x.G.n.choose i
      ((((2 * degenBranchFactor k d c) ^ L + 1) *
        (2 ^ (x.G.n - th) + Sx + (k ^ (2 ^ k * th) + 1) * (R_z x.G.n + 1) +
          (w.length + 1) ^ d_w + 1) * (x.G.n + 1) ^ d_p : ℕ) : ℝ) ≤
        K_v * ((2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) * ((x.G.n : ℝ) + 1) ^ e_fin) := by
    intro x w hw th L Sx
    let n := x.G.n
    have hnr1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2B := h2B_bd n
    have h_b1 : (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) *
        ((2 ^ (n - th) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (δ_all * (n : ℝ)) := by
      have hnth : ((n - th : ℕ) : ℝ) ≤ (1 - 1 / (D_lam : ℝ)) * (n : ℝ) := by
        obtain ⟨hle, hge, _⟩ := thresh_bounds_real hD1 n
        have heq : (1 - 1 / (D_lam : ℝ)) * (n : ℝ) = (n : ℝ) - (n : ℝ) / (D_lam : ℝ) := by ring
        rw [Nat.cast_sub hle]; linarith only [hge, heq]
      have h1 : ((2 ^ (n - th) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 - 1 / (D_lam : ℝ)) * (n : ℝ)) := by
        push_cast; rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hnth
      calc _ ≤ (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) *
            (2 : ℝ) ^ ((1 - 1 / (D_lam : ℝ)) * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ) + (1 - 1 / (D_lam : ℝ))) * (n : ℝ)) := by
            rw [← Real.rpow_add (by norm_num), ← add_mul]
        _ ≤ (2 : ℝ) ^ (δ_all * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right (by linarith [hrate_B1]) (Nat.cast_nonneg n))
    have h_Sx : (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) * (Sx : ℝ) ≤
        (2 : ℝ) ^ (δ_all * (n : ℝ)) := by
      have h1 : (Sx : ℝ) ≤ (2 : ℝ) ^ (H_eta * (n : ℝ)) := by
        rw [hH_eq]
        exact sum_choose_le_two_rpow_binEntropyBits_of_le hηq0 hηq_lt_half_r (hnum_den_le n)
      calc _ ≤ (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) *
            (2 : ℝ) ^ (H_eta * (n : ℝ)) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 : ℝ) ^ ((H_eta + (2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (δ_all * (n : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right hrate_H (Nat.cast_nonneg n))
    have h_Z : (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) *
        (((k ^ (2 ^ k * th) + 1) * (R_z n + 1) : ℕ) : ℝ) ≤
        K_kw * K_Rz * (2 : ℝ) ^ (δ_all * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * e_z) := by
      have hkw_le : ((k ^ (2 ^ k * th) + 1 : ℕ) : ℝ) ≤
          K_kw * (2 : ℝ) ^ (((2 : ℝ) ^ k * Real.logb 2 (k : ℝ) / (D_lam : ℝ)) * (n : ℝ)) := by
        have h1 := nat_pow_le_two_rpow_logb hk (2 ^ k * th)
        have hth_ub := (thresh_bounds_real hD1 n).2.2
        have h2 : ((2 ^ k * th : ℕ) : ℝ) ≤
            ((2 : ℝ) ^ k / (D_lam : ℝ)) * (n : ℝ) + (2 : ℝ) ^ k := by
          push_cast
          have := mul_le_mul_of_nonneg_left hth_ub (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
          have heq : (2 : ℝ) ^ k * ((n : ℝ) / (D_lam : ℝ) + 1) =
              ((2 : ℝ) ^ k / (D_lam : ℝ)) * (n : ℝ) + (2 : ℝ) ^ k := by ring
          linarith
        have h3 := two_rpow_of_le_linear hlogk_nn h2
        have h4 : (1 : ℝ) ≤ ((k ^ (2 ^ k * th) : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_pow _ _ hk
        have heq : Real.logb 2 (k : ℝ) * ((2 : ℝ) ^ k / (D_lam : ℝ)) =
            (2 : ℝ) ^ k * Real.logb 2 (k : ℝ) / (D_lam : ℝ) := by ring
        rw [heq] at h3
        rw [Nat.cast_add, Nat.cast_one]
        dsimp only [K_kw]; linarith only [h1, h3, h4]
      have hRz_le : ((R_z n + 1 : ℕ) : ℝ) ≤
          K_Rz * (2 : ℝ) ^ (δ_z * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * e_z) := by
        have h2m_nn : 0 ≤ 2 - μ₀ := by linarith only [hμ₀1]
        have hceil_lt : (R_z n : ℝ) ≤
            (C_z : ℝ) * ((K_wf : ℝ) * ((n : ℝ) + 1) ^ 2) ^ e_z +
              (C_z : ℝ) * (2 - μ₀) ^ n + 1 := by
          rw [hRz_def n]
          have hnn : 0 ≤ (C_z : ℝ) * ((K_wf : ℝ) * ((n : ℝ) + 1) ^ 2) ^ e_z +
              (C_z : ℝ) * (2 - μ₀) ^ n := by positivity
          exact (Nat.ceil_lt_add_one hnn).le
        have h2m_eq : (2 - μ₀) ^ n = (2 : ℝ) ^ (δ_z * (n : ℝ)) := by
          rw [hδz_eq]
          conv_lhs =>
            rw [← Real.rpow_logb (b := 2) (x := 2 - μ₀) (by norm_num) (by norm_num) (by linarith)]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have h1_le_exp : (1 : ℝ) ≤ (2 : ℝ) ^ (δ_z * (n : ℝ)) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        have h1_le_poly : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (2 * e_z) := one_le_pow₀ hnr1
        have hterm1 : (C_z : ℝ) * ((K_wf : ℝ) * ((n : ℝ) + 1) ^ 2) ^ e_z =
            (C_z : ℝ) * (K_wf : ℝ) ^ e_z * ((n : ℝ) + 1) ^ (2 * e_z) := by
          rw [mul_pow, ← pow_mul]; ring
        push_cast; rw [hterm1, h2m_eq] at hceil_lt
        have hA : (C_z : ℝ) * (K_wf : ℝ) ^ e_z * ((n : ℝ) + 1) ^ (2 * e_z) ≤
            (C_z : ℝ) * (K_wf : ℝ) ^ e_z *
              ((2 : ℝ) ^ (δ_z * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * e_z)) :=
          mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (by positivity) h1_le_exp) (by positivity)
        have hB : (C_z : ℝ) * (2 : ℝ) ^ (δ_z * (n : ℝ)) ≤
            (C_z : ℝ) * ((2 : ℝ) ^ (δ_z * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * e_z)) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) h1_le_poly)
            (by positivity)
        have hC : (2 : ℝ) ≤ 2 * ((2 : ℝ) ^ (δ_z * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * e_z)) := by
          have := one_le_mul_of_one_le_of_one_le h1_le_exp h1_le_poly
          linarith
        have hdist : K_Rz * (2 : ℝ) ^ (δ_z * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * e_z) =
            (C_z : ℝ) * (K_wf : ℝ) ^ e_z *
              ((2 : ℝ) ^ (δ_z * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * e_z)) +
            (C_z : ℝ) * ((2 : ℝ) ^ (δ_z * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * e_z)) +
            2 * ((2 : ℝ) ^ (δ_z * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * e_z)) := by
          dsimp only [K_Rz]; ring
        linarith only [hceil_lt, hA, hB, hC, hdist]
      have hprod := mul_le_mul hkw_le hRz_le (by positivity) (by positivity)
      have hexp : (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) *
          ((2 : ℝ) ^ (((2 : ℝ) ^ k * Real.logb 2 (k : ℝ) / (D_lam : ℝ)) * (n : ℝ)) *
            (2 : ℝ) ^ (δ_z * (n : ℝ))) ≤ (2 : ℝ) ^ (δ_all * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hm := mul_le_mul_of_nonneg_right hrate_Z (Nat.cast_nonneg (α := ℝ) n)
        linarith
      calc (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) *
            (((k ^ (2 ^ k * th) + 1) * (R_z n + 1) : ℕ) : ℝ)
          = (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) *
              (((k ^ (2 ^ k * th) + 1 : ℕ) : ℝ) * ((R_z n + 1 : ℕ) : ℝ)) := by push_cast; rfl
        _ ≤ (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) *
              ((K_kw * (2 : ℝ) ^ (((2 : ℝ) ^ k * Real.logb 2 (k : ℝ) / (D_lam : ℝ)) * (n : ℝ))) *
                (K_Rz * (2 : ℝ) ^ (δ_z * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * e_z))) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = K_kw * K_Rz *
              ((2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) *
                ((2 : ℝ) ^ (((2 : ℝ) ^ k * Real.logb 2 (k : ℝ) / (D_lam : ℝ)) * (n : ℝ)) *
                  (2 : ℝ) ^ (δ_z * (n : ℝ)))) * ((n : ℝ) + 1) ^ (2 * e_z) := by ring
        _ ≤ K_kw * K_Rz * (2 : ℝ) ^ (δ_all * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * e_z) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hexp (by positivity)
    have h_W : (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) *
        (((w.length + 1) ^ d_w : ℕ) : ℝ) ≤
        (2 * K_Lb * K_2L) ^ d_w * (2 : ℝ) ^ (δ_all * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * d_w) := by
      rw [hw]
      have hcl := hcoin_len_bd x
      have hpow : (((degenCoinLen k d c D_lam x + 1 : ℕ) : ℝ)) ^ d_w ≤
          (2 * K_Lb * K_2L) ^ d_w *
            (2 : ℝ) ^ (((d_w : ℝ) * ((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ)))) * (n : ℝ)) *
            ((n : ℝ) + 1) ^ (2 * d_w) := by
        calc _ ≤ (2 * K_Lb * K_2L *
              (2 : ℝ) ^ (((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ))) * (n : ℝ)) *
              ((n : ℝ) + 1) ^ 2) ^ d_w := pow_le_pow_left₀ (by positivity) hcl d_w
          _ = (2 * K_Lb * K_2L) ^ d_w *
              ((2 : ℝ) ^ (((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ))) * (n : ℝ))) ^ d_w *
              (((n : ℝ) + 1) ^ 2) ^ d_w := by rw [mul_pow, mul_pow]
          _ = (2 * K_Lb * K_2L) ^ d_w *
              (2 : ℝ) ^ (((d_w : ℝ) * ((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ)))) *
                (n : ℝ)) *
              ((n : ℝ) + 1) ^ (2 * d_w) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num), ← pow_mul]
              congr 2; congr 1; ring
      have hexp : (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) *
          (2 : ℝ) ^ (((d_w : ℝ) * ((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ)))) * (n : ℝ)) ≤
          (2 : ℝ) ^ (δ_all * (n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num), ← add_mul]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right hrate_W (Nat.cast_nonneg n))
      have hcast_eq : (((degenCoinLen k d c D_lam x + 1) ^ d_w : ℕ) : ℝ) =
          (((degenCoinLen k d c D_lam x + 1 : ℕ) : ℝ)) ^ d_w := by push_cast; rfl
      rw [hcast_eq]
      calc _ ≤ (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) *
            ((2 * K_Lb * K_2L) ^ d_w *
              (2 : ℝ) ^ (((d_w : ℝ) * ((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ)))) *
                (n : ℝ)) *
              ((n : ℝ) + 1) ^ (2 * d_w)) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (2 * K_Lb * K_2L) ^ d_w *
            ((2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) *
              (2 : ℝ) ^ (((d_w : ℝ) * ((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ)))) *
                (n : ℝ))) *
            ((n : ℝ) + 1) ^ (2 * d_w) := by ring
        _ ≤ (2 * K_Lb * K_2L) ^ d_w * (2 : ℝ) ^ (δ_all * (n : ℝ)) *
              ((n : ℝ) + 1) ^ (2 * d_w) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hexp (by positivity)
    have h_1 : (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) * (1 : ℝ) ≤
        (2 : ℝ) ^ (δ_all * (n : ℝ)) := by
      rw [mul_one]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (by linarith [hrate_H, hH_nn]) (Nat.cast_nonneg n))
    let P_m := ((n : ℝ) + 1) ^ (2 * e_z + 2 * d_w)
    have hPm_ge1 : (1 : ℝ) ≤ P_m := one_le_pow₀ hnr1
    have hPm_ez : ((n : ℝ) + 1) ^ (2 * e_z) ≤ P_m := pow_le_pow_right₀ hnr1 (by omega)
    have hPm_dw : ((n : ℝ) + 1) ^ (2 * d_w) ≤ P_m := pow_le_pow_right₀ hnr1 (by omega)
    have hsum5 : (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) *
        (((2 ^ (n - th) + Sx + (k ^ (2 ^ k * th) + 1) * (R_z n + 1) +
          (w.length + 1) ^ d_w + 1 : ℕ) : ℝ)) ≤
        (1 + 1 + K_kw * K_Rz + (2 * K_Lb * K_2L) ^ d_w + 1) *
          ((2 : ℝ) ^ (δ_all * (n : ℝ)) * P_m) := by
      have hdist : (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) *
          (((2 ^ (n - th) + Sx + (k ^ (2 ^ k * th) + 1) * (R_z n + 1) +
            (w.length + 1) ^ d_w + 1 : ℕ) : ℝ)) =
          (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) * ((2 ^ (n - th) : ℕ) : ℝ) +
          (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) * (Sx : ℝ) +
          (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) *
            (((k ^ (2 ^ k * th) + 1) * (R_z n + 1) : ℕ) : ℝ) +
          (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) *
            (((w.length + 1) ^ d_w : ℕ) : ℝ) +
          (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) * (1 : ℝ) := by
        push_cast; ring
      rw [hdist]
      have ha : (2 : ℝ) ^ (δ_all * (n : ℝ)) ≤ (2 : ℝ) ^ (δ_all * (n : ℝ)) * P_m :=
        le_mul_of_one_le_right (by positivity) hPm_ge1
      have hb : K_kw * K_Rz * (2 : ℝ) ^ (δ_all * (n : ℝ)) * ((n : ℝ) + 1) ^ (2 * e_z) ≤
          K_kw * K_Rz * ((2 : ℝ) ^ (δ_all * (n : ℝ)) * P_m) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hPm_ez (by positivity)) (by positivity)
      have hc : (2 * K_Lb * K_2L) ^ d_w * (2 : ℝ) ^ (δ_all * (n : ℝ)) *
          ((n : ℝ) + 1) ^ (2 * d_w) ≤
          (2 * K_Lb * K_2L) ^ d_w * ((2 : ℝ) ^ (δ_all * (n : ℝ)) * P_m) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hPm_dw (by positivity)) (by positivity)
      linarith only [h_b1, h_Sx, h_Z, h_W, h_1, ha, hb, hc]
    have hP_tot : P_m * ((n : ℝ) + 1) ^ d_p ≤ ((n : ℝ) + 1) ^ e_fin := by
      dsimp only [P_m]; rw [← pow_add]
      exact pow_le_pow_right₀ hnr1 (by dsimp only [e_fin]; omega)
    have hK_le : K_2B * (1 + 1 + K_kw * K_Rz + (2 * K_Lb * K_2L) ^ d_w + 1) ≤ K_v := by
      dsimp only [K_v]
      have hnn : (0 : ℝ) ≤ 5 * (k : ℝ) + 64 := by positivity
      linarith only [hnn]
    calc ((((2 * degenBranchFactor k d c) ^ L + 1) *
          (2 ^ (n - th) + Sx + (k ^ (2 ^ k * th) + 1) * (R_z n + 1) +
            (w.length + 1) ^ d_w + 1) * (n + 1) ^ d_p : ℕ) : ℝ)
        = (((2 * degenBranchFactor k d c) ^ L + 1 : ℕ) : ℝ) *
            (((2 ^ (n - th) + Sx + (k ^ (2 ^ k * th) + 1) * (R_z n + 1) +
              (w.length + 1) ^ d_w + 1 : ℕ) : ℝ)) * ((n : ℝ) + 1) ^ d_p := by push_cast; rfl
      _ ≤ (K_2B * (2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ))) *
            (((2 ^ (n - th) + Sx + (k ^ (2 ^ k * th) + 1) * (R_z n + 1) +
              (w.length + 1) ^ d_w + 1 : ℕ) : ℝ)) * ((n : ℝ) + 1) ^ d_p := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right h2B (by positivity)
      _ = K_2B * ((2 : ℝ) ^ (((2 : ℝ) ^ k * β / (D_lam : ℝ)) * (n : ℝ)) *
            (((2 ^ (n - th) + Sx + (k ^ (2 ^ k * th) + 1) * (R_z n + 1) +
              (w.length + 1) ^ d_w + 1 : ℕ) : ℝ))) * ((n : ℝ) + 1) ^ d_p := by ring
      _ ≤ K_2B * ((1 + 1 + K_kw * K_Rz + (2 * K_Lb * K_2L) ^ d_w + 1) *
            ((2 : ℝ) ^ (δ_all * (n : ℝ)) * P_m)) * ((n : ℝ) + 1) ^ d_p := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hsum5 (by positivity)
      _ = (K_2B * (1 + 1 + K_kw * K_Rz + (2 * K_Lb * K_2L) ^ d_w + 1)) *
            ((2 : ℝ) ^ (δ_all * (n : ℝ)) * (P_m * ((n : ℝ) + 1) ^ d_p)) := by ring
      _ ≤ K_v * ((2 : ℝ) ^ (δ_all * (n : ℝ)) * ((n : ℝ) + 1) ^ e_fin) :=
          mul_le_mul hK_le (mul_le_mul_of_nonneg_left hP_tot (by positivity))
            (by positivity) (by positivity)
  refine ⟨ε, C, hε0, hε1, ?_, ?_⟩
  · intro x th L
    have hTc := hTcoin_bd x
    have hcl := hcoin_len_bd x
    have hnr1 : (1 : ℝ) ≤ (x.G.n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) x.G.n]
    have hcl' : (degenCoinLen k d c D_lam x : ℝ) ≤
        2 * K_Lb * K_2L * ((2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) * ((x.G.n : ℝ) + 1) ^ e_fin) := by
      have h1 : (2 : ℝ) ^ (((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ))) * (x.G.n : ℝ)) ≤
          (2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_right hrate_1 (Nat.cast_nonneg _))
      have h2 : ((x.G.n : ℝ) + 1) ^ 2 ≤ ((x.G.n : ℝ) + 1) ^ e_fin :=
        pow_le_pow_right₀ hnr1 (by dsimp only [e_fin]; omega)
      have h3 : (degenCoinLen k d c D_lam x : ℝ) ≤
          2 * K_Lb * K_2L *
            ((2 : ℝ) ^ (((2 : ℝ) ^ k / ((D_lam : ℝ) * ((d - c : ℕ) : ℝ))) * (x.G.n : ℝ)) *
              ((x.G.n : ℝ) + 1) ^ 2) := by
        rw [Nat.cast_add, Nat.cast_one, mul_assoc (2 * K_Lb * K_2L)] at hcl
        linarith only [hcl]
      exact h3.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul h1 h2 (by positivity) (by positivity)) (by positivity))
    have hKc_le : 2 * K_Lb * K_2L + 2 * K_2L ^ d_exp ≤ 4 * K_c + 4 * K_v + 16 := by
      have hkv0 : 0 ≤ K_v := by positivity
      have h1 : 0 ≤ K_2L ^ d_exp := by positivity
      have h2 : 0 ≤ K_Lb * K_2L := by positivity
      dsimp only [K_c]; linarith only [hkv0, h1, h2]
    have hC_ge : C_sub * (4 * K_c + 4 * K_v + 16) ≤ (C : ℝ) := by
      have hceil := Nat.le_ceil (C_sub * (4 * K_c + 4 * K_v + 16))
      dsimp only [C]; rw [Nat.cast_add]; linarith only [hceil]
    have hsum : (degenCoinLen k d c D_lam x : ℝ) +
        (((2 ^ L + 1) ^ d_exp * (x.G.n + 1) ^ d_poly : ℕ) : ℝ) +
        (((2 ^ L + 1) ^ d_exp * (x.G.n + 1) ^ d_poly : ℕ) : ℝ) ≤
        (4 * K_c + 4 * K_v + 16) *
          ((2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) * ((x.G.n : ℝ) + 1) ^ e_fin) := by
      have h0 : 0 ≤ (2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) * ((x.G.n : ℝ) + 1) ^ e_fin := by positivity
      have hm := mul_le_mul_of_nonneg_right hKc_le h0
      linarith only [hcl', hTc, hm]
    calc _ ≤ (4 * K_c + 4 * K_v + 16) * (C_sub * (2 - ε) ^ x.G.n) :=
          hsum.trans (mul_le_mul_of_nonneg_left (hsub x.G.n) (by positivity))
      _ = C_sub * (4 * K_c + 4 * K_v + 16) * (2 - ε) ^ x.G.n := by ring
      _ ≤ (C : ℝ) * (2 - ε) ^ x.G.n :=
          mul_le_mul_of_nonneg_right hC_ge (pow_nonneg (by linarith only [hε1]) _)
      _ ≤ (C : ℝ) * (2 - ε) ^ x.G.n + (C : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  · intro x w hw th L Sx
    have hTc := hTcoin_bd x
    have hTv := hTver_bd x w hw
    have hnr1 : (1 : ℝ) ≤ (x.G.n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) x.G.n]
    have hLx : ((encProfileInput k x).length : ℝ) ≤
        (5 * (k : ℝ) + 32) * ((2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) * ((x.G.n : ℝ) + 1) ^ e_fin) := by
      have h1 : ((encProfileInput k x).length : ℝ) ≤
          (5 * (k : ℝ) + 32) * ((x.G.n : ℝ) + 1) ^ 2 := by
        have := length_encProfileInput_poly k x
        have hcast : ((encProfileInput k x).length + 1 : ℝ) ≤
            (5 * (k : ℝ) + 32) * ((x.G.n : ℝ) + 1) ^ 2 := by exact_mod_cast this
        linarith only [hcast]
      have h2 : ((x.G.n : ℝ) + 1) ^ 2 ≤ ((x.G.n : ℝ) + 1) ^ e_fin :=
        pow_le_pow_right₀ hnr1 (by dsimp only [e_fin]; omega)
      have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_left
        (h2.trans (le_mul_of_one_le_left (by positivity) h3)) (by positivity))
    have hC_ge : C_sub * (4 * K_c + 4 * K_v + 16) ≤ (C : ℝ) := by
      have hceil := Nat.le_ceil (C_sub * (4 * K_c + 4 * K_v + 16))
      dsimp only [C]; rw [Nat.cast_add]; linarith only [hceil]
    have h5k_le : (5 * (k : ℝ) + 32) ≤ K_v := by
      have hnn : 0 ≤ K_2B * (1 + 1 + K_kw * K_Rz + (2 * K_Lb * K_2L) ^ d_w + 1) := by positivity
      dsimp only [K_v]; linarith only [hnn]
    have h2L_le : K_2L ^ d_exp ≤ K_c := by
      have hnn : 0 ≤ K_Lb * K_2L + 4 := by positivity
      dsimp only [K_c]; linarith only [hnn]
    have hsum : ((encProfileInput k x).length : ℝ) +
        (((2 ^ L + 1) ^ d_exp * (x.G.n + 1) ^ d_poly : ℕ) : ℝ) +
        (((2 ^ L + 1) ^ d_exp * (x.G.n + 1) ^ d_poly : ℕ) : ℝ) +
        ((((2 * degenBranchFactor k d c) ^ L + 1) *
          (2 ^ (x.G.n - th) + Sx + (k ^ (2 ^ k * th) + 1) * (R_z x.G.n + 1) +
            (w.length + 1) ^ d_w + 1) * (x.G.n + 1) ^ d_p : ℕ) : ℝ) +
        ((((2 * degenBranchFactor k d c) ^ L + 1) *
          (2 ^ (x.G.n - th) + Sx + (k ^ (2 ^ k * th) + 1) * (R_z x.G.n + 1) +
            (w.length + 1) ^ d_w + 1) * (x.G.n + 1) ^ d_p : ℕ) : ℝ) ≤
        (4 * K_c + 4 * K_v + 16) *
          ((2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) * ((x.G.n : ℝ) + 1) ^ e_fin) := by
      have h0 : 0 ≤ (2 : ℝ) ^ (δ_all * (x.G.n : ℝ)) * ((x.G.n : ℝ) + 1) ^ e_fin := by positivity
      have hkc0 : 0 ≤ K_c := by positivity
      have hkv0 : 0 ≤ K_v := by positivity
      have hcoef : (5 * (k : ℝ) + 32) + 2 * K_2L ^ d_exp + 2 * K_v ≤ 4 * K_c + 4 * K_v + 16 := by
        linarith only [h5k_le, h2L_le, hkc0, hkv0]
      have hm := mul_le_mul_of_nonneg_right hcoef h0
      linarith only [hLx, hTc, hTv, hm]
    calc _ ≤ (4 * K_c + 4 * K_v + 16) * (C_sub * (2 - ε) ^ x.G.n) :=
          hsum.trans (mul_le_mul_of_nonneg_left (hsub x.G.n) (by positivity))
      _ = C_sub * (4 * K_c + 4 * K_v + 16) * (2 - ε) ^ x.G.n := by ring
      _ ≤ (C : ℝ) * (2 - ε) ^ x.G.n :=
          mul_le_mul_of_nonneg_right hC_ge (pow_nonneg (by linarith only [hε1]) _)
      _ ≤ (C : ℝ) * (2 - ε) ^ x.G.n + (C : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)

/-! ### `Lemma lem:degen` (raw form for `Main.lean` and `SolvesWithErrorInTimeO` form) -/

/-- **Raw form of `Lemma lem:degen` (`main.tex:255-338`)**: for all `k, c : ℕ` and `η > 0`,
supplies an explicit `ε ∈ (0, 1)`, unary coin-length function `ℓ`, and seeded multi-tape TM
verifier `V` such that `V` is unconditionally sound, rejects at most half of seeds on every
`yes`-instance of `degenPromise k (degenDegree k c) c η`, and has coin length, time, and space
bounded by `O((2 - ε) ^ n)`. -/
theorem lemma_degen_raw (k c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ (ε : ℝ) (ℓ : ProfileInput k → ℕ) (V : ProfileInput k × List Bool → Bool)
      (Tℓ Sℓ : ProfileInput k → ℕ) (Tv Sv : ProfileInput k × List Bool → ℕ) (C : ℕ),
      0 < ε ∧ ε < 1 ∧
      ComputableInO ℓ (encProfileInput k) encUnary Tℓ Sℓ ∧
      ComputableInO V (encPair (encProfileInput k) encBits) encBool Tv Sv ∧
      (∀ x y, x.G.n = y.G.n → ℓ x = ℓ y) ∧
      (∀ x, (ℓ x : ℝ) + (Tℓ x : ℝ) + (Sℓ x : ℝ) ≤ (C : ℝ) * (2 - ε) ^ x.G.n + C) ∧
      (∀ x w, w.length = ℓ x →
        ((encProfileInput k x).length + Tℓ x + Sℓ x + Tv (x, w) + Sv (x, w) : ℝ) ≤
          (C : ℝ) * (2 - ε) ^ x.G.n + C) ∧
      (∀ x w, V (x, w) = true → Nonempty (x.G.toSimpleGraph.Coloring (Fin k))) ∧
      (∀ x ∈ (degenPromise k (degenDegree k c) c η).yes,
        (acceptCount (fun p => !V p) x (ℓ x) : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (ℓ x)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · -- Degenerate case `k = 0`: `G` is `0`-colorable iff `G.n = 0`.
    let ℓ : ProfileInput 0 → ℕ := fun _ => 0
    let V : ProfileInput 0 × List Bool → Bool := fun p => decide (p.1.G.n = 0)
    have hℓ : ComputableInO ℓ (encProfileInput 0) encUnary
        (fun x => (encProfileInput 0 x).length) (fun x => (encProfileInput 0 x).length) :=
      ComputableInO.const 0
    have hn0 : ComputableInPolyTime (fun x : ProfileInput 0 => decide (x.G.n = 0))
        (encProfileInput 0) encBool :=
      (unary_beq (computableInPolyTime_adjGraph_n_unary.comp
        (computableInPolyTime_profileInput_G 0)) (const 0)).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.mpr (by simp [beq_iff_eq]))
    obtain ⟨d_0, _, h0_deg⟩ := hn0.exists_degree
    have hV : ComputableInO V (encPair (encProfileInput 0) encBits) encBool
        (fun p => (encPair (encProfileInput 0) encBits p).length +
          ((encProfileInput 0 p.1).length + 1) ^ d_0)
        (fun p => (encPair (encProfileInput 0) encBits p).length +
          ((encProfileInput 0 p.1).length + 1) ^ d_0) :=
      h0_deg.inO.comp (ComputableInO.fst (encProfileInput 0) encBits)
    obtain ⟨ε, hε0, hε1, C_sub, hC_sub_pos, hsub⟩ :=
      exists_subtwo_of_exp_lt_one (δ := 0) (by norm_num) (2 * d_0 + 2)
    let C : ℕ := Nat.ceil (C_sub * (32 : ℝ) ^ (d_0 + 2) * 16) + 16
    refine ⟨ε, ℓ, V, _, _, _, _, C, hε0, hε1, hℓ, hV, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro x
      have hLx : ((encProfileInput 0 x).length : ℝ) ≤ 32 * ((x.G.n : ℝ) + 1) ^ 2 := by
        have := length_encProfileInput_poly 0 x
        have hcast : ((encProfileInput 0 x).length + 1 : ℝ) ≤ 32 * ((x.G.n : ℝ) + 1) ^ 2 := by
          exact_mod_cast this
        linarith
      have hpow2 : ((x.G.n : ℝ) + 1) ^ 2 ≤ ((x.G.n : ℝ) + 1) ^ (2 * d_0 + 2) :=
        pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) x.G.n]) (by omega)
      have hsubx := hsub x.G.n
      simp only [zero_mul, Real.rpow_zero, one_mul] at hsubx
      have h32 : (64 : ℝ) ≤ (32 : ℝ) ^ (d_0 + 2) * 16 := by
        have h1 : (32 : ℝ) ^ 2 ≤ (32 : ℝ) ^ (d_0 + 2) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at h1; linarith
      have hC_ge : C_sub * (32 : ℝ) ^ (d_0 + 2) * 16 ≤ (C : ℝ) := by
        have := Nat.le_ceil (C_sub * (32 : ℝ) ^ (d_0 + 2) * 16)
        dsimp only [C]; push_cast; linarith
      have h2e_nn : (0 : ℝ) ≤ (2 - ε) ^ x.G.n := pow_nonneg (by linarith) _
      dsimp only [ℓ]; push_cast
      nlinarith [mul_le_mul_of_nonneg_right hC_ge h2e_nn]
    · intro x w hw
      have hw0 : w.length = 0 := hw
      have hLx : ((encProfileInput 0 x).length + 1 : ℝ) ≤ 32 * ((x.G.n : ℝ) + 1) ^ 2 := by
        exact_mod_cast length_encProfileInput_poly 0 x
      have hpow_d0 : (((encProfileInput 0 x).length + 1 : ℕ) : ℝ) ^ d_0 ≤
          (32 : ℝ) ^ d_0 * ((x.G.n : ℝ) + 1) ^ (2 * d_0 + 2) := by
        have hnr1 : (1 : ℝ) ≤ (x.G.n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) x.G.n]
        calc (((encProfileInput 0 x).length + 1 : ℕ) : ℝ) ^ d_0
            ≤ (32 * ((x.G.n : ℝ) + 1) ^ 2) ^ d_0 := by
              push_cast; exact pow_le_pow_left₀ (by positivity) hLx d_0
          _ = (32 : ℝ) ^ d_0 * ((x.G.n : ℝ) + 1) ^ (2 * d_0) := by rw [mul_pow, ← pow_mul]
          _ ≤ (32 : ℝ) ^ d_0 * ((x.G.n : ℝ) + 1) ^ (2 * d_0 + 2) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hnr1 (by omega)) (by positivity)
      have hpair : (encPair (encProfileInput 0) encBits (x, w)).length =
          2 * (encProfileInput 0 x).length + 1 := by
        rw [length_encPair, encBits_apply, hw0, add_zero]
      have hnr1 : (1 : ℝ) ≤ (x.G.n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) x.G.n]
      have hpow2 : ((x.G.n : ℝ) + 1) ^ 2 ≤ ((x.G.n : ℝ) + 1) ^ (2 * d_0 + 2) :=
        pow_le_pow_right₀ hnr1 (by omega)
      have hsubx := hsub x.G.n
      simp only [zero_mul, Real.rpow_zero, one_mul] at hsubx
      have h32p : (32 : ℝ) ^ d_0 ≤ (32 : ℝ) ^ (d_0 + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h32_1 : (32 : ℝ) ^ 2 ≤ (32 : ℝ) ^ (d_0 + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hC_ge : C_sub * (32 : ℝ) ^ (d_0 + 2) * 16 ≤ (C : ℝ) := by
        have := Nat.le_ceil (C_sub * (32 : ℝ) ^ (d_0 + 2) * 16)
        dsimp only [C]; push_cast; linarith
      have h2e_nn : (0 : ℝ) ≤ (2 - ε) ^ x.G.n := pow_nonneg (by linarith) _
      rw [hpair]; push_cast
      have hsum_le : ((encProfileInput 0 x).length : ℝ) + ((encProfileInput 0 x).length : ℝ) +
          ((encProfileInput 0 x).length : ℝ) +
          (2 * ((encProfileInput 0 x).length : ℝ) + 1 +
            (((encProfileInput 0 x).length : ℝ) + 1) ^ d_0) +
          (2 * ((encProfileInput 0 x).length : ℝ) + 1 +
            (((encProfileInput 0 x).length : ℝ) + 1) ^ d_0) ≤
          (32 : ℝ) ^ (d_0 + 2) * 16 * ((x.G.n : ℝ) + 1) ^ (2 * d_0 + 2) + 16 := by
        have h1 : (((encProfileInput 0 x).length : ℝ) + 1) ^ d_0 ≤
            (32 : ℝ) ^ (d_0 + 2) * ((x.G.n : ℝ) + 1) ^ (2 * d_0 + 2) := by
          push_cast at hpow_d0
          exact hpow_d0.trans (mul_le_mul_of_nonneg_right h32p (by positivity))
        have h2 : ((encProfileInput 0 x).length : ℝ) ≤
            (32 : ℝ) * ((x.G.n : ℝ) + 1) ^ (2 * d_0 + 2) := by nlinarith
        have h3 : (32 : ℝ) * 7 ≤ (32 : ℝ) ^ (d_0 + 2) * 14 := by norm_num at h32_1; linarith
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (x.G.n : ℝ) + 1) (2 * d_0 + 2)]
      have hC16 : (16 : ℝ) ≤ (C : ℝ) := by dsimp only [C]; push_cast; linarith
      have hmul_sub : (32 : ℝ) ^ (d_0 + 2) * 16 * ((x.G.n : ℝ) + 1) ^ (2 * d_0 + 2) ≤
          (C : ℝ) * (2 - ε) ^ x.G.n := by
        calc _ ≤ (32 : ℝ) ^ (d_0 + 2) * 16 * (C_sub * (2 - ε) ^ x.G.n) :=
              mul_le_mul_of_nonneg_left hsubx (by positivity)
          _ = C_sub * (32 : ℝ) ^ (d_0 + 2) * 16 * (2 - ε) ^ x.G.n := by ring
          _ ≤ (C : ℝ) * (2 - ε) ^ x.G.n := mul_le_mul_of_nonneg_right hC_ge h2e_nn
      linarith
    · intro x w hacc
      have hn0 : x.G.n = 0 := decide_eq_true_eq.mp hacc
      exact ⟨SimpleGraph.Coloring.mk (fun v => absurd v.isLt (by omega))
        (fun {v} => absurd v.isLt (by omega))⟩
    · intro x hmem
      obtain ⟨col, _, _⟩ := mem_degenPromise_yes.mp hmem
      have hn0 : x.G.n = 0 := by
        by_contra hne
        exact Fin.elim0 (col ⟨0, Nat.pos_of_ne_zero hne⟩)
      have hacc0 : acceptCount (fun p => !V p) x 0 = 0 := by
        rw [acceptCount_eq_zero_iff]; intro w; simp [V, hn0]
      dsimp only [ℓ]; rw [hacc0]; norm_num
  · -- Main case `1 ≤ k`.
    set d := degenDegree k c
    have hcd : c < d := lt_degenDegree k c
    set r := d - c
    have hr1 : 1 ≤ r := by omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    -- Step 1: Pick rational `η_q ∈ (0, min η (1 / 4))`.
    obtain ⟨η_q, hηq0, hηq_lt⟩ := exists_rat_btwn (lt_min hη (by norm_num : (0 : ℝ) < 1 / 4))
    have hηq_le : (η_q : ℝ) ≤ η := (lt_min_iff.mp hηq_lt).1.le
    have hηq_lt_q : (η_q : ℝ) < 1 / 4 := (lt_min_iff.mp hηq_lt).2
    have hηq_lt_half_r : (η_q : ℝ) < 1 / 2 := by linarith
    have hηq_lt_half : η_q < 1 / 2 := by
      exact_mod_cast (show (η_q : ℝ) < ((1 / 2 : ℚ) : ℝ) by simpa using hηq_lt_half_r)
    set num := (1 / 2 - η_q).num.toNat
    set den := (1 / 2 - η_q).den
    have hq_cast : ((1 / 2 - η_q : ℚ) : ℝ) = (num : ℝ) / (den : ℝ) := by
      have hq_pos : (0 : ℚ) < 1 / 2 - η_q := sub_pos.mpr hηq_lt_half
      have hnum_pos : (0 : ℤ) < (1 / 2 - η_q).num := Rat.num_pos.mpr hq_pos
      rw [Rat.cast_def]; congr 1
      have h1 : ((num : ℤ) : ℝ) = ((1 / 2 - η_q).num : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnum_pos.le
      exact_mod_cast h1.symm
    have hnum_den_le : ∀ n : ℕ, (((num * n) / den : ℕ) : ℝ) ≤ (1 / 2 - (η_q : ℝ)) * (n : ℝ) := by
      intro n
      have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (1 / 2 - η_q).pos
      have hdiv : (((num * n) / den : ℕ) : ℝ) ≤ ((num * n : ℕ) : ℝ) / (den : ℝ) := by
        rw [le_div_iff₀ hden_pos]
        exact_mod_cast Nat.div_mul_le_self (num * n) den
      have h1 : (1 / 2 - (η_q : ℝ)) = (num : ℝ) / (den : ℝ) := by
        simpa [Rat.cast_sub] using hq_cast
      rw [h1, div_mul_eq_mul_div]
      simpa [Nat.cast_mul] using hdiv
    set H_eta := binEntropyBits (1 / 2 - (η_q : ℝ))
    have hH_lt1 : H_eta < 1 := binEntropyBits_lt_one (by linarith)
    have hH_nn : 0 ≤ H_eta := binEntropyBits_nonneg (by linarith) (by linarith)
    -- Step 2: Obtain Zamir's algorithm for `(k, d, M = 2)` and monotone `R_z`.
    obtain ⟨μ₀, alg_z, Tz, Sz, C_z, e_z, hμ₀0, hμ₀1, halg_z, hcorr_z, hsound_z, hbd_z⟩ :=
      zamir_induction k d 2 (by omega)
    obtain ⟨K_wf, hKwf_pos, hK_wf⟩ := encLen_wf_poly k
    let R_z (m : ℕ) : ℕ :=
      Nat.ceil ((C_z : ℝ) * ((K_wf : ℝ) * ((m : ℝ) + 1) ^ 2) ^ e_z + (C_z : ℝ) * (2 - μ₀) ^ m)
    have hRz_mono : Monotone R_z := by
      intro a b hab
      refine Nat.ceil_mono (add_le_add ?_ ?_)
      · refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ e_z)
          (Nat.cast_nonneg C_z)
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2)
          (Nat.cast_nonneg K_wf)
        have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
        linarith
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hab) (Nat.cast_nonneg C_z)
    have hRz : ∀ inst, inst.lists.length = inst.G.n → (∀ l ∈ inst.lists, l.length = k) →
        Tz inst ≤ R_z inst.G.n ∧ Sz inst ≤ R_z inst.G.n := by
      intro inst hll hlw
      have hlen : ((encListColorInstance inst).length + 1 : ℝ) ≤
          (K_wf : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2 := by
        exact_mod_cast hK_wf inst hll.le (fun l hl => (hlw l hl).le)
      have hbd := hbd_z inst
      have hpow : ((encListColorInstance inst).length + 1 : ℝ) ^ e_z ≤
          ((K_wf : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2) ^ e_z :=
        pow_le_pow_left₀ (by positivity) hlen e_z
      have hsum : (Tz inst : ℝ) + (Sz inst : ℝ) ≤
          (C_z : ℝ) * ((K_wf : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2) ^ e_z +
            (C_z : ℝ) * (2 - μ₀) ^ inst.G.n := by
        have := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg C_z)
        linarith
      have hceil := Nat.le_ceil
        ((C_z : ℝ) * ((K_wf : ℝ) * ((inst.G.n : ℝ) + 1) ^ 2) ^ e_z +
          (C_z : ℝ) * (2 - μ₀) ^ inst.G.n)
      have hT : (Tz inst : ℝ) ≤ (R_z inst.G.n : ℝ) := by
        have : (0 : ℝ) ≤ (Sz inst : ℝ) := Nat.cast_nonneg _
        linarith
      have hS : (Sz inst : ℝ) ≤ (R_z inst.G.n : ℝ) := by
        have : (0 : ℝ) ≤ (Tz inst : ℝ) := Nat.cast_nonneg _
        linarith
      exact ⟨by exact_mod_cast hT, by exact_mod_cast hS⟩
    set δ_z := Real.logb 2 (2 - μ₀)
    have hδz_pos : 0 < δ_z := Real.logb_pos (by norm_num) (by linarith)
    have hδz_lt1 : δ_z < 1 := by
      calc δ_z < Real.logb 2 2 := Real.logb_lt_logb (by norm_num) (by linarith) (by linarith)
        _ = 1 := Real.logb_self_eq_one (by norm_num)
    set μ := 1 - δ_z
    have hμ_pos : 0 < μ := by dsimp only [μ]; linarith
    -- Step 3: Fix `D_lam`-independent exponents `d_exp` and `d_w`, then pick `D_lam`.
    obtain ⟨d_exp, hcoin_all⟩ := computableInO_degenCoinLen
    obtain ⟨d_w, hver_all⟩ :=
      computableInO_degenVerifier k num den d c hk alg_z Tz Sz R_z halg_z hRz hRz_mono
    set B := degenBranchFactor k d c
    have hBpos : 0 < B := degenBranchFactor_pos k d c
    have h2B_ge2 : 2 ≤ 2 * B := by omega
    set β := Real.logb 2 ((2 * B : ℕ) : ℝ) / (r : ℝ)
    have hlog2B_pos : 0 < Real.logb 2 ((2 * B : ℕ) : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < 2 * B by omega))
    have hβ_pos : 0 < β := div_pos hlog2B_pos hr_pos
    have h2k_β_lt_half : (2 : ℝ) ^ k * β < 1 / 2 := by
      have hsum_pos : (0 : ℝ) < ((∑ i ∈ Finset.range (c + 1), d.choose i : ℕ) : ℝ) := by
        have h1 : 1 ≤ ∑ i ∈ Finset.range (c + 1), d.choose i := by
          calc 1 = d.choose 0 := by simp
            _ ≤ ∑ i ∈ Finset.range (c + 1), d.choose i :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                  (Finset.mem_range.mpr (Nat.succ_pos c))
        exact_mod_cast h1
      have h2B_eq : ((2 * B : ℕ) : ℝ) =
          (2 : ℝ) ^ (1 + k) * ((∑ i ∈ Finset.range (c + 1), d.choose i : ℕ) : ℝ) := by
        dsimp only [B]; rw [degenBranchFactor_eq]; push_cast; rw [pow_add, pow_one, mul_assoc]
      have hlog_eq : Real.logb 2 ((2 * B : ℕ) : ℝ) =
          1 + (k : ℝ) + Real.logb 2 ((∑ i ∈ Finset.range (c + 1), d.choose i : ℕ) : ℝ) := by
        rw [h2B_eq, Real.logb_mul (by positivity) hsum_pos.ne',
          Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        push_cast; rfl
      have hbranch := degen_branch_exponent_lt_half k c
      dsimp only [β]
      rw [hlog_eq, mul_div_assoc']
      simpa only [d, degenDegree_eq, r] using hbranch
    have hlogk_nn : 0 ≤ Real.logb 2 (k : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hk)
    set M_rate : ℝ := (2 : ℝ) ^ k *
      (β + Real.logb 2 (k : ℝ) + ((d_exp + d_w + 4 : ℕ) : ℝ) / (r : ℝ) + 1)
    have hM_pos : 0 < M_rate := by positivity
    set gap : ℝ := min ((1 - H_eta) / 2) (min (μ / 2) (1 / 2))
    have hgap_pos : 0 < gap := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
    set D_lam : ℕ := max (2 ^ (k + 3)) (Nat.ceil (M_rate / gap) + 1)
    have hD8 : 2 ^ (k + 3) ≤ D_lam := le_max_left _ _
    have hD1 : 1 ≤ D_lam := Nat.one_le_two_pow.trans hD8
    have hD_pos : (0 : ℝ) < (D_lam : ℝ) := by exact_mod_cast hD1
    have hM_div_D : M_rate / (D_lam : ℝ) < gap := by
      rw [div_lt_iff₀ hD_pos]
      have h1 : M_rate / gap < (D_lam : ℝ) := by
        have hceil := Nat.le_ceil (M_rate / gap)
        have hge : (Nat.ceil (M_rate / gap) + 1 : ℕ) ≤ D_lam := le_max_right _ _
        have hge_r : (Nat.ceil (M_rate / gap) : ℝ) + 1 ≤ (D_lam : ℝ) := by exact_mod_cast hge
        linarith
      linarith [(div_lt_iff₀ hgap_pos).mp h1]
    -- All four exponential rates are strictly bounded by `δ_all < 1`.
    set δ_all : ℝ := max (max ((1 + H_eta) / 2) (1 - μ / 2))
      (max (1 - 1 / (2 * (D_lam : ℝ))) (1 / 2))
    have hδ_lt1 : δ_all < 1 :=
      max_lt (max_lt (by linarith) (by linarith))
        (max_lt (by
          have : 0 < 1 / (2 * (D_lam : ℝ)) := by positivity
          linarith) (by norm_num))
    have hδ_pos : 0 < δ_all :=
      lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hrate_H : H_eta + (2 : ℝ) ^ k * β / (D_lam : ℝ) ≤ δ_all := by
      have h1 : (2 : ℝ) ^ k * β / (D_lam : ℝ) ≤ M_rate / (D_lam : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hD_pos.le
        dsimp only [M_rate]
        have : 0 ≤ Real.logb 2 (k : ℝ) + ((d_exp + d_w + 4 : ℕ) : ℝ) / (r : ℝ) + 1 := by
          positivity
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
      have h2 : M_rate / (D_lam : ℝ) < (1 - H_eta) / 2 := hM_div_D.trans_le (min_le_left _ _)
      exact (by linarith : H_eta + (2 : ℝ) ^ k * β / (D_lam : ℝ) ≤ (1 + H_eta) / 2).trans
        (le_trans (le_max_left _ _) (le_max_left _ _))
    have hrate_Z : δ_z + (2 : ℝ) ^ k * β / (D_lam : ℝ) +
        (2 : ℝ) ^ k * Real.logb 2 (k : ℝ) / (D_lam : ℝ) ≤ δ_all := by
      have h1 : (2 : ℝ) ^ k * β / (D_lam : ℝ) + (2 : ℝ) ^ k * Real.logb 2 (k : ℝ) / (D_lam : ℝ) ≤
          M_rate / (D_lam : ℝ) := by
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ hD_pos.le
        dsimp only [M_rate]
        have : 0 ≤ ((d_exp + d_w + 4 : ℕ) : ℝ) / (r : ℝ) + 1 := by positivity
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
      have h2 : M_rate / (D_lam : ℝ) < μ / 2 :=
        hM_div_D.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      exact (by dsimp only [μ] at h2; linarith :
          δ_z + (2 : ℝ) ^ k * β / (D_lam : ℝ) +
            (2 : ℝ) ^ k * Real.logb 2 (k : ℝ) / (D_lam : ℝ) ≤ 1 - μ / 2).trans
        (le_trans (le_max_right _ _) (le_max_left _ _))
    have hrate_B1 : 1 - 1 / (D_lam : ℝ) + (2 : ℝ) ^ k * β / (D_lam : ℝ) ≤ δ_all := by
      have h1 : (2 : ℝ) ^ k * β / (D_lam : ℝ) < 1 / (2 * (D_lam : ℝ)) := by
        rw [div_lt_div_iff₀ hD_pos (by positivity)]
        nlinarith
      have h2 : 1 - 1 / (D_lam : ℝ) + 1 / (2 * (D_lam : ℝ)) = 1 - 1 / (2 * (D_lam : ℝ)) := by
        field_simp [hD_pos.ne']; ring
      exact (by linarith : 1 - 1 / (D_lam : ℝ) + (2 : ℝ) ^ k * β / (D_lam : ℝ) ≤
          1 - 1 / (2 * (D_lam : ℝ))).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    have hrate_W : (2 : ℝ) ^ k * β / (D_lam : ℝ) +
        (d_w : ℝ) * ((2 : ℝ) ^ k / ((D_lam : ℝ) * (r : ℝ))) ≤ δ_all := by
      have h1 : (2 : ℝ) ^ k * β / (D_lam : ℝ) +
          (d_w : ℝ) * ((2 : ℝ) ^ k / ((D_lam : ℝ) * (r : ℝ))) ≤ M_rate / (D_lam : ℝ) := by
        have heq : (d_w : ℝ) * ((2 : ℝ) ^ k / ((D_lam : ℝ) * (r : ℝ))) =
            ((2 : ℝ) ^ k * ((d_w : ℝ) / (r : ℝ))) / (D_lam : ℝ) := by
          field_simp [hD_pos.ne', hr_pos.ne']
        rw [heq, ← add_div]
        refine div_le_div_of_nonneg_right ?_ hD_pos.le
        dsimp only [M_rate]
        have hdw : (d_w : ℝ) / (r : ℝ) ≤ ((d_exp + d_w + 4 : ℕ) : ℝ) / (r : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (show d_w ≤ d_exp + d_w + 4 by omega))
            hr_pos.le
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
      have h2 : M_rate / (D_lam : ℝ) < 1 / 2 :=
        hM_div_D.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      exact (by linarith : _ ≤ (1 / 2 : ℝ)).trans (le_trans (le_max_right _ _) (le_max_right _ _))
    have hrate_C : (d_exp : ℝ) * ((2 : ℝ) ^ k / ((D_lam : ℝ) * (r : ℝ))) ≤ δ_all := by
      have h1 : (d_exp : ℝ) * ((2 : ℝ) ^ k / ((D_lam : ℝ) * (r : ℝ))) ≤ M_rate / (D_lam : ℝ) := by
        have heq : (d_exp : ℝ) * ((2 : ℝ) ^ k / ((D_lam : ℝ) * (r : ℝ))) =
            ((2 : ℝ) ^ k * ((d_exp : ℝ) / (r : ℝ))) / (D_lam : ℝ) := by
          field_simp [hD_pos.ne', hr_pos.ne']
        rw [heq]
        refine div_le_div_of_nonneg_right ?_ hD_pos.le
        dsimp only [M_rate]
        have hde : (d_exp : ℝ) / (r : ℝ) ≤ ((d_exp + d_w + 4 : ℕ) : ℝ) / (r : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (show d_exp ≤ d_exp + d_w + 4 by omega))
            hr_pos.le
        have hinner : (d_exp : ℝ) / (r : ℝ) ≤
            β + Real.logb 2 (k : ℝ) + ((d_exp + d_w + 4 : ℕ) : ℝ) / (r : ℝ) + 1 := by linarith
        exact mul_le_mul_of_nonneg_left hinner (by positivity)
      have h2 : M_rate / (D_lam : ℝ) < 1 / 2 :=
        hM_div_D.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      exact (by linarith : _ ≤ (1 / 2 : ℝ)).trans (le_trans (le_max_right _ _) (le_max_right _ _))
    have hrate_1 : (2 : ℝ) ^ k / ((D_lam : ℝ) * (r : ℝ)) ≤ δ_all := by
      have h1 : (2 : ℝ) ^ k / ((D_lam : ℝ) * (r : ℝ)) ≤ M_rate / (D_lam : ℝ) := by
        have heq : (2 : ℝ) ^ k / ((D_lam : ℝ) * (r : ℝ)) =
            ((2 : ℝ) ^ k * ((1 : ℝ) / (r : ℝ))) / (D_lam : ℝ) := by
          field_simp [hD_pos.ne', hr_pos.ne']
        rw [heq]
        refine div_le_div_of_nonneg_right ?_ hD_pos.le
        dsimp only [M_rate]
        have h14 : (1 : ℝ) / (r : ℝ) ≤ ((d_exp + d_w + 4 : ℕ) : ℝ) / (r : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ d_exp + d_w + 4 by omega))
            hr_pos.le
        have hinner : (1 : ℝ) / (r : ℝ) ≤
            β + Real.logb 2 (k : ℝ) + ((d_exp + d_w + 4 : ℕ) : ℝ) / (r : ℝ) + 1 := by
          linarith only [h14, hβ_pos, hlogk_nn]
        exact mul_le_mul_of_nonneg_left hinner (by positivity)
      exact (h1.trans (hM_div_D.le.trans ((min_le_right _ _).trans (min_le_right _ _)))).trans
        (le_trans (le_max_right _ _) (le_max_right _ _))
    -- Step 4: Instantiate coin-length and verifier certificates at `D_lam`.
    obtain ⟨d_poly, hcoin_o⟩ := hcoin_all k d c D_lam
    obtain ⟨d_p, hver_o⟩ := hver_all D_lam hD1
    obtain ⟨ε, C, hε0, hε1, hbd_c, hbd_v⟩ := degen_pos_asymptotics
      (k := k) (d := d) (c := c) (D_lam := D_lam) (num := num) (den := den)
      (d_exp := d_exp) (d_w := d_w) (d_poly := d_poly) (d_p := d_p)
      (C_z := C_z) (K_wf := K_wf) (e_z := e_z) (η_q := η_q)
      (μ₀ := μ₀) (δ_z := δ_z) (H_eta := H_eta) (β := β) (δ_all := δ_all) (R_z := R_z)
      hk hcd hD1 hηq0 hηq_lt_half_r hnum_den_le rfl hH_nn hμ₀1 rfl hδz_pos
      (fun _ => rfl) rfl hδ_pos hδ_lt1 hrate_H hrate_Z hrate_B1 hrate_W hrate_C hrate_1
    -- Step 5: Assemble the raw theorem.
    refine ⟨ε, degenCoinLen k d c D_lam, degenVerifier k num den d c D_lam alg_z,
      _, _, _, _, C, hε0, hε1, hcoin_o, hver_o, fun _ _ h => degenCoinLen_eq_of_eq_n h,
      hbd_c, hbd_v, ?_, ?_⟩
    · intro x w hacc
      exact degenVerifier_sound hk hsound_z hacc
    · intro x hmem
      have hmem_q : x ∈ (degenPromise k d c (η_q : ℝ)).yes := by
        rw [mem_degenPromise_yes] at hmem ⊢
        obtain ⟨col, hcol_p, hfrac⟩ := hmem
        refine ⟨col, hcol_p, hfrac.trans ?_⟩
        exact_mod_cast Finset.card_le_card fun v hv => by
          rw [mem_mostlyLightFinset_iff] at hv ⊢
          refine ⟨hv.1, let ⟨R, hR, hc⟩ := hv.2; ⟨R, ?_, hc⟩⟩
          rw [Profile.isEtaGood_iff] at hR ⊢
          linarith only [hR, hηq_le]
      exact degenVerifier_complete_prob hk hηq_lt_half hcd hD8 hcorr_z hmem_q

/-- **Lemma `lem:degen` (`main.tex:255-265`)** (*Speedup for many mostly-light neighborhoods*):
for every `k, c : ℕ`, there exists `d : ℕ` (namely `degenDegree k c`) such that for every
`η > 0`, there exists `ε ∈ (0, 1)` such that `degenPromise k d c η` is solved with one-sided
`RP` error `1 / 2` in time `O((2 - ε) ^ n)`. -/
theorem lemma_degen (k c : ℕ) :
    ∃ (d : ℕ), ∀ {η : ℝ}, 0 < η →
      ∃ (ε : ℝ), 0 < ε ∧ ε < 1 ∧
        SolvesWithErrorInTimeO (degenPromise k d c η) (encProfileInput k)
          (ErrorModel.oneSidedRP (1 / 2) (by norm_num) (by norm_num))
          (fun x => (2 - ε) ^ x.G.n) := by
  refine ⟨degenDegree k c, fun {η} hη => ?_⟩
  obtain ⟨ε, ℓ, V, Tℓ, Sℓ, Tv, Sv, C, hε0, hε1, hℓ, hV, _, _, htime, hsound, hcomp⟩ :=
    lemma_degen_raw k c hη
  refine ⟨ε, hε0, hε1, ℓ, V, Tℓ, Sℓ, Tv, Sv, C, hℓ, hV, ?_, hcomp, ?_⟩
  · intro x w hw
    have h := htime x w hw
    have h1 : (0 : ℝ) ≤ (Sℓ x : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (Sv (x, w) : ℝ) := Nat.cast_nonneg _
    linarith
  · intro x hno
    rw [mem_degenPromise_no] at hno
    have h0 : acceptCount V x (ℓ x) = 0 := by
      rw [acceptCount_eq_zero_iff]
      intro w
      cases h : V (x, List.ofFn w)
      · rfl
      · exact absurd (hsound x (List.ofFn w) h) (not_nonempty_iff.mpr hno)
    rw [h0]; simp [ErrorModel.oneSidedRP]

end Papers.arxiv_2607_27159
