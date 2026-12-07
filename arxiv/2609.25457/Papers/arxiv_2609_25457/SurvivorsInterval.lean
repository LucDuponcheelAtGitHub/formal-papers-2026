module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, "Density of large
   holes among power-free lattice points", arXiv:2609.25457 (v2),
   https://arxiv.org/abs/2609.25457v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25457.Survivors

import Mathlib.Analysis.Complex.Exponential
import Papers.arxiv_2609_25457.SurvivorsSharp

/-!
# Uniform One-Dimensional Interval Survivor Counts

Formalizes the uniform one-dimensional interval survivor count (`exists_sharp_interval_count_Ico`,
`exists_sharp_interval_count`, `exists_sharp_interval_count_primesUpTo`) deduced from the sharp
fixed-dimension uncovered-point estimate `exists_survivors_sharp`, from Section 3.2 of Francesco
Cellarosi, *Density of large holes among power-free lattice points* (`arXiv:2609.25457v2`,
`power_free_lattice_holes_v56.tex`), under standard Lean axioms.

## Main declarations

- `exists_sharp_interval_count_Ico`: uniform $O_r(n / (\log n)^4)$ approximation of survivor counts
  in half-open intervals `Ico a (a + n)` modulo prime powers $p^r$ ($p \le (\log n)^4$).
- `exists_sharp_interval_count`: same bound stated for arbitrary intervals $I \subset \mathbb{Z}$
  of $n$ consecutive integers.
- `exists_sharp_interval_count_primesUpTo`: variant taking residue classes $v_p$ indexed solely by
  primes $p \le (\log n)^4$.

## Source correspondence

`power_free_lattice_holes_v56.tex`:
- `\label{cor:sharp-interval-count}` (`\label{eq:sharp-interval-count}`, lines 1390–1450):
  `exists_sharp_interval_count_Ico`, `exists_sharp_interval_count`,
  `exists_sharp_interval_count_primesUpTo`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_25457

open Filter Finset
open scoped ENNReal

/-! ### Corollary `cor:sharp-interval-count`: One-dimensional interval survivor count -/

section SharpIntervalCount

/-- Uniform one-dimensional survivor count on half-open intervals `Ico a (a + n)`: for $r \ge
2$, there
exist $n_0(r) \ge 3$ and $C(r) > 0$ such that for every $n \ge n_0(r)$, every $a \in \mathbb{Z}$,
and every residue-class family $v_p \in \mathbb{Z}/p^r\mathbb{Z}$,
$|\#\{j \in [a, a + n) \cap \mathbb{Z} : j \not\equiv v_p \pmod{p^r}\ \forall p \le (\log n)^4\}
- n / \zeta(r)| \le C(r) n / (\log n)^4$. -/
theorem exists_sharp_interval_count_Ico {r : ℕ} (hr : 2 ≤ r) :
    ∃ (n₀ : ℕ) (C : ℝ), 3 ≤ n₀ ∧ 0 < C ∧
      ∀ {n : ℕ}, n₀ ≤ n → ∀ (a : ℤ) (v : ∀ p : Nat.Primes, ZMod ((p : ℕ) ^ r)),
        |(((Finset.Ico a (a + (n : ℤ))).filter fun j : ℤ ↦
            ∀ p ∈ primesUpTo ⌊(Real.log (n : ℝ)) ^ (4 : ℕ)⌋₊,
              (j : ZMod ((p : ℕ) ^ r)) ≠ v p).card : ℝ) -
          (n : ℝ) / zetaReal (r : ℝ)| ≤ C * (n : ℝ) / (Real.log (n : ℝ)) ^ 4 := by
  obtain ⟨R₀, C₁, hR₀_ge3, hC₁_pos, hsharp⟩ :=
    exists_survivors_sharp (le_rfl : 1 ≤ 1) (by omega : 1 ≤ r) (by omega : 2 ≤ 1 * r)
  let R_min : ℝ := max R₀ (Real.exp ((16 : ℝ) ^ r * (((4 * r + 1).factorial : ℕ) : ℝ)))
  let n₀ : ℕ := max (2 * ⌈R_min⌉₊ + 3) (⌈Real.exp 240⌉₊ + 1)
  let C : ℝ := 16 * C₁ + 1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  refine ⟨n₀, C, (by omega : 3 ≤ 2 * ⌈R_min⌉₊ + 3).trans (le_max_left _ _),
    by positivity, fun {n} hn a v ↦ ?_⟩
  have hn_left : 2 * ⌈R_min⌉₊ + 3 ≤ n := (le_max_left _ _).trans hn
  have hn_right : ⌈Real.exp 240⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
  have hn3 : 3 ≤ n := by omega
  let R_nat : ℕ := (n - 1) / 2
  let N_nat : ℕ := 2 * R_nat + 1
  let R : ℝ := (R_nat : ℝ)
  have hR_nat_ge : ⌈R_min⌉₊ + 1 ≤ R_nat := by omega
  have hR_ge_min : R_min ≤ R :=
    (Nat.le_ceil R_min).trans (by dsimp only [R]; exact_mod_cast (by omega : ⌈R_min⌉₊ ≤ R_nat))
  have hR_ge_R₀ : R₀ ≤ R := (le_max_left _ _).trans hR_ge_min
  have hR3 : 3 ≤ R := hR₀_ge3.trans hR_ge_R₀
  have hR_exp : Real.exp ((16 : ℝ) ^ r * (((4 * r + 1).factorial : ℕ) : ℝ)) ≤ R :=
    (le_max_right _ _).trans hR_ge_min
  set T_R : ℝ := Real.log R
  have hTR_ge : (16 : ℝ) ^ r * (((4 * r + 1).factorial : ℕ) : ℝ) ≤ T_R := by
    simpa [T_R] using Real.log_le_log (Real.exp_pos _) hR_exp
  have hTR_pos : 0 < T_R := lt_of_lt_of_le (by positivity) hTR_ge
  have hexp_TR : Real.exp T_R = R := Real.exp_log (by linarith)
  have hn_le_R2 : (n : ℝ) ≤ R ^ 2 := by
    have hnat : n ≤ R_nat ^ 2 := by
      have h1 : n ≤ 2 * R_nat + 2 := by omega
      have h2 : 3 ≤ R_nat := by dsimp only [R] at hR3; exact_mod_cast hR3
      nlinarith
    dsimp only [R]
    exact_mod_cast hnat
  have hR_le_n : R ≤ (n : ℝ) := by dsimp only [R]; exact_mod_cast (by omega : R_nat ≤ n)
  set L : ℝ := Real.log (n : ℝ)
  have hTR_le_L : T_R ≤ L := Real.log_le_log (by linarith) hR_le_n
  have hL_le_2TR : L ≤ 2 * T_R := by
    calc L ≤ Real.log (R ^ 2) := Real.log_le_log (by positivity) hn_le_R2
      _ = 2 * T_R := by rw [Real.log_pow]; push_cast; ring
  let Y_R : ℝ := T_R ^ 4
  let Y_n : ℝ := L ^ 4
  let z_R : ℝ := (2 * R) ^ (1 / (r : ℝ))
  have hYR_le_Yn : Y_R ≤ Y_n := pow_le_pow_left₀ hTR_pos.le hTR_le_L 4
  have hYn_le_zR : Y_n ≤ z_R := by
    have hfac_pos : (0 : ℝ) < (((4 * r + 1).factorial : ℕ) : ℝ) := by positivity
    have hexp_le := Real.pow_div_factorial_le_exp T_R hTR_pos.le (4 * r + 1)
    rw [hexp_TR] at hexp_le
    have h16_pow : (16 : ℝ) ^ r * T_R ^ (4 * r) ≤ R := by
      calc (16 : ℝ) ^ r * T_R ^ (4 * r)
          = T_R ^ (4 * r) * ((16 : ℝ) ^ r * (((4 * r + 1).factorial : ℕ) : ℝ)) /
              (((4 * r + 1).factorial : ℕ) : ℝ) := by field_simp [hfac_pos.ne']
        _ ≤ T_R ^ (4 * r) * T_R / (((4 * r + 1).factorial : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hTR_ge (pow_nonneg hTR_pos.le _)) hfac_pos.le
        _ = T_R ^ (4 * r + 1) / (((4 * r + 1).factorial : ℕ) : ℝ) := by rw [pow_succ _ (4 * r)]
        _ ≤ R := hexp_le
    have hzR_pos : 0 < z_R := Real.rpow_pos_of_pos (by linarith) _
    have hzR_pow : z_R ^ r = 2 * R := by
      dsimp only [z_R]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div_mul_cancel hr_pos.ne',
        Real.rpow_one]
    have hpow : Y_n ^ r ≤ z_R ^ r := by
      calc Y_n ^ r ≤ ((2 * T_R) ^ 4) ^ r :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by linarith) hL_le_2TR 4) r
        _ = (16 : ℝ) ^ r * T_R ^ (4 * r) := by
            rw [show (2 * T_R) ^ 4 = 16 * T_R ^ 4 by ring, mul_pow, ← pow_mul]
        _ ≤ R := h16_pow
        _ ≤ 2 * R := by linarith
        _ = z_R ^ r := hzR_pow.symm
    exact (pow_le_pow_iff_left₀ (by positivity) hzR_pos.le (by omega)).mp hpow
  let t : ℤ := a + (R_nat : ℤ)
  let I' : Finset ℤ := Finset.Ico a (a + (N_nat : ℤ))
  let I : Finset ℤ := Finset.Ico a (a + (n : ℤ))
  let e : (Fin 1 → ℤ) ↪ ℤ :=
    ⟨fun x ↦ t + x 0, fun x₁ x₂ hx ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact add_left_cancel hx⟩
  have he_apply (x : Fin 1 → ℤ) : e x = t + x 0 := rfl
  have hmem_win (x : Fin 1 → ℤ) :
      x ∈ windowFinset 1 1 R ↔ -(R_nat : ℤ) ≤ x 0 ∧ x 0 ≤ (R_nat : ℤ) := by
    rw [mem_windowFinset_iff (le_rfl : (1 : ℝ≥0∞) ≤ 1), lqNorm_one, Fin.sum_univ_one, abs_le]
    dsimp only [R]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩⟩
  have hwin_map : (windowFinset 1 1 R).map e = I' := by
    ext j
    simp only [Finset.mem_map, hmem_win, I', mem_Ico, he_apply]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; dsimp only [t, N_nat]; omega
    · intro ⟨hj1, hj2⟩
      refine ⟨fun _ ↦ j - t, ⟨by dsimp only [t, N_nat] at hj1 hj2 ⊢; omega,
        by dsimp only [t, N_nat] at hj1 hj2 ⊢; omega⟩, by dsimp only; omega⟩
  have hwin_count : windowCount 1 1 R = N_nat := by
    rw [windowCount_def, ← card_map e, hwin_map, Int.card_Ico]
    omega
  let w : ModelSpace 1 r := fun p _ ↦ v p - (t : ZMod ((p : ℕ) ^ r))
  let P_pred : ℤ → Prop := fun j ↦
    ∀ p ∈ primesUpTo ⌊Y_n⌋₊, (j : ZMod ((p : ℕ) ^ r)) ≠ v p
  have huncov_map : (uncoveredFinset 1 r 1 R Y_n w).map e = I'.filter P_pred := by
    ext j
    simp only [Finset.mem_map, mem_uncoveredFinset_iff, mem_filter, ← hwin_map]
    constructor
    · rintro ⟨x, ⟨hx_win, hx_av⟩, rfl⟩
      refine ⟨⟨x, hx_win, rfl⟩, fun p hp heq ↦ hx_av p hp ?_⟩
      ext i; rw [Fin.eq_zero i]
      dsimp only [w] at heq ⊢
      rw [he_apply, Int.cast_add] at heq
      exact eq_sub_iff_add_eq'.mpr heq
    · rintro ⟨⟨x, hx_win, rfl⟩, hj_av⟩
      refine ⟨x, ⟨hx_win, fun p hp hwx ↦ hj_av p hp ?_⟩, rfl⟩
      have h0 := congrFun hwx 0
      dsimp only [w] at h0 ⊢
      rw [he_apply, Int.cast_add]
      exact eq_sub_iff_add_eq'.mp h0
  have huncov_card : uncoveredCount 1 r 1 R Y_n w = (I'.filter P_pred).card := by
    rw [uncoveredCount_def, ← card_map e, huncov_map]
  have hK0_eq : K0Const 1 r 1 R = (N_nat : ℝ) / zetaReal (r : ℝ) := by
    rw [K0Const_def, hwin_count, one_mul]
  have hprop := (hsharp hR_ge_R₀ (le_rfl : (1 : ℝ≥0∞) ≤ 1)).2.1 w
  rw [hwin_count, hK0_eq] at hprop
  have hUYn : |((I'.filter P_pred).card : ℝ) - (N_nat : ℝ) / zetaReal (r : ℝ)| ≤
      C₁ * (N_nat : ℝ) / (Real.log (N_nat : ℝ)) ^ 4 := by
    rw [← huncov_card]
    exact abs_uncoveredCount_sub_le_of_max_le hYR_le_Yn hYn_le_zR hprop
  have hII'_diff : |((I.filter P_pred).card : ℝ) - ((I'.filter P_pred).card : ℝ)| ≤ 1 := by
    rcases (by omega : n = N_nat ∨ n = N_nat + 1) with hn_eq | hn_eq
    · have heq : I = I' := by simp [I, I', hn_eq]
      simp [heq]
    · have hins : I = insert (a + (N_nat : ℤ)) I' := by
        ext j; simp only [I, I', hn_eq, mem_Ico, mem_insert]; omega
      have hnot : a + (N_nat : ℤ) ∉ I' := by simp [I']
      rw [hins, filter_insert]
      split_ifs with hp
      · rw [card_insert_of_notMem (fun h ↦ hnot (mem_filter.mp h).1)]
        push_cast; norm_num
      · simp
  have hzeta_gt1 : 1 < zetaReal (r : ℝ) :=
    one_lt_zetaReal (by exact_mod_cast (by omega : 1 < r))
  have hNn_diff : |(N_nat : ℝ) / zetaReal (r : ℝ) - (n : ℝ) / zetaReal (r : ℝ)| ≤ 1 := by
    have hle : (N_nat : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : N_nat ≤ n)
    have hsub_le : (n : ℝ) - (N_nat : ℝ) ≤ 1 := by
      have : n - N_nat ≤ 1 := by omega
      have hcast : ((n - N_nat : ℕ) : ℝ) ≤ 1 := by exact_mod_cast this
      rwa [Nat.cast_sub (by omega)] at hcast
    rw [abs_sub_comm, ← sub_div, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have htri_total : |((I.filter P_pred).card : ℝ) - (n : ℝ) / zetaReal (r : ℝ)| ≤
      C₁ * (N_nat : ℝ) / (Real.log (N_nat : ℝ)) ^ 4 + 2 := by
    have h1 := abs_sub_le ((I.filter P_pred).card : ℝ) ((I'.filter P_pred).card : ℝ)
      ((n : ℝ) / zetaReal (r : ℝ))
    have h2 := abs_sub_le ((I'.filter P_pred).card : ℝ) ((N_nat : ℝ) / zetaReal (r : ℝ))
      ((n : ℝ) / zetaReal (r : ℝ))
    linarith
  have hN_nat_ge2 : 2 ≤ N_nat := by omega
  have hn_le_N2 : (n : ℝ) ≤ (N_nat : ℝ) ^ 2 := by
    have hnat : n ≤ N_nat ^ 2 := by
      have h1 : n ≤ N_nat + 1 := by omega
      nlinarith [hN_nat_ge2, h1]
    exact_mod_cast hnat
  have hN_ge2 : (2 : ℝ) ≤ (N_nat : ℝ) := by exact_mod_cast hN_nat_ge2
  have hlogN_pos : 0 < Real.log (N_nat : ℝ) := Real.log_pos (by linarith)
  have hL_le_2logN : L ≤ 2 * Real.log (N_nat : ℝ) := by
    calc L ≤ Real.log ((N_nat : ℝ) ^ 2) := Real.log_le_log (by positivity) hn_le_N2
      _ = 2 * Real.log (N_nat : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hL_ge240 : 240 ≤ L := by
    have hexp_n : Real.exp 240 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp 240⌉₊ ≤ n))
    simpa [L] using Real.log_le_log (Real.exp_pos 240) hexp_n
  have hL_pos : 0 < L := by linarith
  have hfirst_term : C₁ * (N_nat : ℝ) / (Real.log (N_nat : ℝ)) ^ 4 ≤
      16 * C₁ * (n : ℝ) / L ^ 4 := by
    have hN_le_n : (N_nat : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : N_nat ≤ n)
    have hpow_L : L ^ 4 ≤ 16 * (Real.log (N_nat : ℝ)) ^ 4 := by
      calc L ^ 4 ≤ (2 * Real.log (N_nat : ℝ)) ^ 4 := pow_le_pow_left₀ hL_pos.le hL_le_2logN 4
        _ = 16 * (Real.log (N_nat : ℝ)) ^ 4 := by ring
    rw [div_le_div_iff₀ (pow_pos hlogN_pos 4) (pow_pos hL_pos 4)]
    calc C₁ * (N_nat : ℝ) * L ^ 4
        ≤ C₁ * (n : ℝ) * (16 * (Real.log (N_nat : ℝ)) ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hN_le_n hC₁_pos.le) hpow_L
            (pow_nonneg hL_pos.le 4) (by positivity)
      _ = 16 * C₁ * (n : ℝ) * (Real.log (N_nat : ℝ)) ^ 4 := by ring
  have htwo_le : 2 ≤ (n : ℝ) / L ^ 4 := by
    rw [le_div_iff₀ (pow_pos hL_pos 4)]
    have hexp5 := Real.pow_div_factorial_le_exp L hL_pos.le 5
    rw [Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ)),
      show (Nat.factorial 5 : ℝ) = 120 by norm_num] at hexp5
    calc 2 * L ^ 4 = L ^ 4 * 240 / 120 := by ring
      _ ≤ L ^ 4 * L / 120 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL_ge240 (pow_nonneg hL_pos.le 4)) (by norm_num)
      _ = L ^ 5 / 120 := by ring
      _ ≤ (n : ℝ) := hexp5
  calc |((I.filter P_pred).card : ℝ) - (n : ℝ) / zetaReal (r : ℝ)|
      ≤ C₁ * (N_nat : ℝ) / (Real.log (N_nat : ℝ)) ^ 4 + 2 := htri_total
    _ ≤ 16 * C₁ * (n : ℝ) / L ^ 4 + (n : ℝ) / L ^ 4 := add_le_add hfirst_term htwo_le
    _ = C * (n : ℝ) / L ^ 4 := by dsimp only [C]; ring

/-- Uniform one-dimensional survivor count for arbitrary intervals $I \subset \mathbb{Z}$ of $n$
consecutive integers. -/
theorem exists_sharp_interval_count {r : ℕ} (hr : 2 ≤ r) :
    ∃ (n₀ : ℕ) (C : ℝ), 3 ≤ n₀ ∧ 0 < C ∧
      ∀ {n : ℕ}, n₀ ≤ n → ∀ {I : Finset ℤ}, (∃ a : ℤ, I = Finset.Ico a (a + (n : ℤ))) →
        ∀ (v : ∀ p : Nat.Primes, ZMod ((p : ℕ) ^ r)),
          |((I.filter fun j : ℤ ↦
              ∀ p ∈ primesUpTo ⌊(Real.log (n : ℝ)) ^ (4 : ℕ)⌋₊,
                (j : ZMod ((p : ℕ) ^ r)) ≠ v p).card : ℝ) -
            (n : ℝ) / zetaReal (r : ℝ)| ≤ C * (n : ℝ) / (Real.log (n : ℝ)) ^ 4 := by
  obtain ⟨n₀, C, hn₀, hC, hbound⟩ := exists_sharp_interval_count_Ico hr
  refine ⟨n₀, C, hn₀, hC, ?_⟩
  rintro n hn I ⟨a, rfl⟩ v
  exact hbound hn a v

/-- Form of Corollary `\label{cor:sharp-interval-count}` taking residue classes $v_p$ indexed
solely by primes $p \le Y = (\log n)^4$. -/
theorem exists_sharp_interval_count_primesUpTo {r : ℕ} (hr : 2 ≤ r) :
    ∃ (n₀ : ℕ) (C : ℝ), 3 ≤ n₀ ∧ 0 < C ∧
      ∀ {n : ℕ}, n₀ ≤ n → ∀ {I : Finset ℤ}, (∃ a : ℤ, I = Finset.Ico a (a + (n : ℤ))) →
        ∀ (v : ∀ p : primesUpTo ⌊(Real.log (n : ℝ)) ^ (4 : ℕ)⌋₊, ZMod ((p.1 : ℕ) ^ r)),
          |((I.filter fun j : ℤ ↦
              ∀ p : primesUpTo ⌊(Real.log (n : ℝ)) ^ (4 : ℕ)⌋₊,
                (j : ZMod ((p.1 : ℕ) ^ r)) ≠ v p).card : ℝ) -
            (n : ℝ) / zetaReal (r : ℝ)| ≤ C * (n : ℝ) / (Real.log (n : ℝ)) ^ 4 := by
  obtain ⟨n₀, C, hn₀, hC, hbound⟩ := exists_sharp_interval_count hr
  refine ⟨n₀, C, hn₀, hC, fun {n} hn {I} hI v ↦ ?_⟩
  let S := primesUpTo ⌊(Real.log (n : ℝ)) ^ (4 : ℕ)⌋₊
  let v' : ∀ p : Nat.Primes, ZMod ((p : ℕ) ^ r) :=
    fun p ↦ if hp : p ∈ S then v ⟨p, hp⟩ else 0
  have hfilt : (I.filter fun j : ℤ ↦ ∀ p : S, (j : ZMod ((p.1 : ℕ) ^ r)) ≠ v p) =
      I.filter fun j : ℤ ↦ ∀ p ∈ S, (j : ZMod ((p : ℕ) ^ r)) ≠ v' p := by
    refine filter_congr fun j _ ↦ ?_
    exact ⟨fun h p hp ↦ by simpa [v', hp] using h ⟨p, hp⟩,
      fun h ⟨p, hp⟩ ↦ by simpa [v', hp] using h p hp⟩
  rw [hfilt]
  exact hbound hn hI v'

end SharpIntervalCount

end Papers.arxiv_2609_25457
