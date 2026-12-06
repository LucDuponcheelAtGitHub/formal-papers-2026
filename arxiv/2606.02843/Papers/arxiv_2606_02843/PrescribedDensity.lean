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

public import Papers.arxiv_2606_02843.Defs

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2606_02843.GrowthCriteria
import Papers.arxiv_2606_02843.IrrationalLinear
import Papers.arxiv_2606_02843.RationalLinear

/-!
# Prescribed Optimal Asymptotic Density ($c \in [0, 1]$)

This module formalizes Theorem 3.5 of `arXiv:2606.02843v1` under standard Lean
axioms: for every prescribed density $c \in [0, 1]$, there exist a positive-quadrant lattice
configuration $S \subseteq \mathbb{N}^+ \times \mathbb{N}^+$ and a monotone positive limiter
$k : \mathbb{N} \to \mathbb{R}$ with $k(n) \le n$ ($n \ge 1$) such that `IsNoKPlusOneInLine S k`,
`pointSetDensity S k = c`, and no extensible no-$(k(n)+1)$-in-line set exceeds density $c$:

1. For $c = 1$, the linear limiter $k(n) = n / 2$ and `unitFracSet 2` attain density $1$.
2. For $c = 0$, the step-factorial limiter $k(n) = m!$ on $[m!, (m+1)!)$ has jump ratios
   $k(m! - 1) / k(m!) = 1 / m \to 0$, forcing every valid configuration to have density $0$,
   attained by $\emptyset$.
3. For $0 < c < 1$, setting $r := 1 / c > 1$ and $k(n) = \lfloor r^m \rfloor$ on
   $[r^m, r^{m+1})$ yields jump ratios $k(n_m) / k(n_m + 1) \to c$ at $n_m = \lceil r^{m+1} \rceil
   - 1$, capping every valid configuration at density $c$, while $\liminf k(n) / n \ge c$ yields
   a configuration of density $c$ via `exists_noKPlusOneInLine_density_ge_liminf_div`.

## Main declarations

- `Papers.arxiv_2606_02843.exists_optimal_limiter_density_eq`: Theorem 3.5,
  existence of a positive-quadrant configuration $S$ and monotone positive limiter $k(n) \le n$
  whose maximum achievable asymptotic density is any prescribed $c \in [0, 1]$.

## Source correspondence

- `toarxiv.tex` (`arXiv:2606.02843v1`):
  - Theorem 3.5 (lines 1071–1081): `exists_optimal_limiter_density_eq`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_02843

open Filter Set

/-! ### Shared `liminf` Ratio Upper-Bound Helper -/

private lemma liminf_coe_le_of_forall_pos_frequently {u : ℕ → ℝ} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ u n ≤ c + ε) :
    Filter.liminf (fun n : ℕ ↦ ((u n : ℝ) : EReal)) Filter.atTop ≤ (c : EReal) := by
  have hε_le : ∀ ε : ℝ, 0 < ε →
      Filter.liminf (fun n : ℕ ↦ ((u n : ℝ) : EReal)) Filter.atTop ≤ ((c + ε : ℝ) : EReal) := by
    intro ε hε
    refine Filter.liminf_le_of_frequently_le' ?_
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hnN, hnu⟩ := h ε hε N
    exact ⟨n, hnN, EReal.coe_le_coe_iff.mpr hnu⟩
  generalize hL_eq : Filter.liminf (fun n : ℕ ↦ ((u n : ℝ) : EReal)) Filter.atTop = L at hε_le
  induction L with
  | bot => exact bot_le
  | top => exact absurd (hε_le 1 one_pos) (not_le_of_gt (EReal.coe_lt_top _))
  | coe v =>
    rw [EReal.coe_le_coe_iff]
    by_contra hgt
    push Not at hgt
    have hhalf := EReal.coe_le_coe_iff.mp (hε_le ((v - c) / 2) (by linarith))
    linarith

private lemma inv_lt_of_inv_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : 1 / a < b) :
    1 / b < a := by
  rw [div_lt_iff₀ hb]
  have h1 : 1 < a * b := by
    rw [mul_comm]
    exact (div_lt_iff₀ ha).mp h
  linarith

private lemma pointSetDensity_le_of_ratio_frequently {k : ℕ → ℝ} (hk : PosOnPosNat k) {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ k n / k (n + 1) ≤ c + ε) :
    ∀ S' : Set (ℤ × ℤ), IsNoKPlusOneInLine S' k → pointSetDensity S' k ≤ (c : EReal) := by
  intro S' hS'
  have hk_ev : ∀ᶠ n : ℕ in Filter.atTop, 0 < k n :=
    (Filter.eventually_ge_atTop 1).mono fun _ hn ↦ posOnPosNat_iff.mp hk hn
  exact (pointSetDensity_le_liminf_ratio hS' hk_ev).trans
    (liminf_coe_le_of_forall_pos_frequently h)

/-! ### Case $c = 1$: Linear Limiter $k(n) = n / 2$ -/

private lemma exists_optimal_limiter_density_one :
    ∃ (S : Set (ℤ × ℤ)) (k : ℕ → ℝ),
      IsPositiveQuadrant S ∧
      MonotoneOnPosNat k ∧
      PosOnPosNat k ∧
      (∀ n : ℕ, 1 ≤ n → k n ≤ (n : ℝ)) ∧
      IsNoKPlusOneInLine S k ∧
      pointSetDensity S k = ((1 : ℝ) : EReal) ∧
      ∀ S' : Set (ℤ × ℤ), IsNoKPlusOneInLine S' k → pointSetDensity S' k ≤ ((1 : ℝ) : EReal) := by
  let k : ℕ → ℝ := fun n ↦ (n : ℝ) / ((2 : ℕ) : ℝ)
  obtain ⟨S, hquad, hno, hdens⟩ := exists_unitFrac_linear_set (m := 2) (by decide : 1 ≤ 2)
  have hmono : MonotoneOnPosNat k :=
    monotoneOnPosNat_iff.mpr fun m n _ hmn ↦ by dsimp [k]; gcongr
  have hpos : PosOnPosNat k :=
    posOnPosNat_iff.mpr fun n hn ↦ by dsimp [k]; positivity
  have hle : ∀ n : ℕ, 1 ≤ n → k n ≤ (n : ℝ) := fun n _ ↦ by
    dsimp [k]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdens1 : pointSetDensity S k = ((1 : ℝ) : EReal) := by
    rw [EReal.coe_one]
    exact hdens
  have hupper : ∀ S' : Set (ℤ × ℤ), IsNoKPlusOneInLine S' k →
      pointSetDensity S' k ≤ ((1 : ℝ) : EReal) := by
    intro S' hS'
    have hk_ev : ∀ᶠ n : ℕ in Filter.atTop, 0 < k n :=
      (Filter.eventually_ge_atTop 1).mono fun _ hn ↦ posOnPosNat_iff.mp hpos hn
    rw [EReal.coe_one]
    exact pointSetDensity_le_one_of_isNoKPlusOneInLine hS' hk_ev
  exact ⟨S, k, hquad, hmono, hpos, hle, hno, hdens1, hupper⟩

/-! ### Case $c = 0$: Factorial Step Limiter -/

private lemma exists_nat_lt_factorial_succ (n : ℕ) : ∃ m : ℕ, n < (m + 1).factorial :=
  ⟨n, (Nat.lt_add_one n).trans_le (Nat.self_le_factorial (n + 1))⟩

private noncomputable def factorialIndex (n : ℕ) : ℕ :=
  Nat.find (exists_nat_lt_factorial_succ n)

private lemma factorialIndex_spec {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ factorialIndex n ∧
      (factorialIndex n).factorial ≤ n ∧
      n < (factorialIndex n + 1).factorial := by
  have hlt : n < (factorialIndex n + 1).factorial :=
    Nat.find_spec (exists_nat_lt_factorial_succ n)
  have hm1 : 1 ≤ factorialIndex n := by
    by_contra h0
    have hz : factorialIndex n = 0 := by omega
    rw [hz, zero_add, Nat.factorial_one] at hlt
    omega
  have hnot : ¬ n < (factorialIndex n - 1 + 1).factorial :=
    Nat.find_min (exists_nat_lt_factorial_succ n)
      (by omega : factorialIndex n - 1 < factorialIndex n)
  have hle : (factorialIndex n).factorial ≤ n := by
    rw [Nat.sub_add_cancel hm1] at hnot
    exact not_lt.mp hnot
  exact ⟨hm1, hle, hlt⟩

private lemma factorialIndex_eq_of_le_lt {n m : ℕ} (hle : m.factorial ≤ n)
    (hlt : n < (m + 1).factorial) :
    factorialIndex n = m := by
  have hn1 : 1 ≤ n := (Nat.factorial_pos m).trans_le hle
  obtain ⟨_, hk_le, hk_lt⟩ := factorialIndex_spec hn1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt_m | hgt_m
  · have hstep : (factorialIndex n + 1).factorial ≤ m.factorial := Nat.factorial_le (by omega)
    omega
  · have hstep : (m + 1).factorial ≤ (factorialIndex n).factorial := Nat.factorial_le (by omega)
    omega

private noncomputable def factorialLimiter (n : ℕ) : ℝ :=
  ((factorialIndex n).factorial : ℝ)

private lemma factorialLimiter_mono : MonotoneOnPosNat factorialLimiter := by
  rw [monotoneOnPosNat_iff]
  intro m n hm1 hmn
  obtain ⟨_, hm_le, _⟩ := factorialIndex_spec hm1
  obtain ⟨_, _, hn_lt⟩ := factorialIndex_spec (hm1.trans hmn)
  have hidx_le : factorialIndex m ≤ factorialIndex n := by
    by_contra hgt
    push Not at hgt
    have hstep : (factorialIndex n + 1).factorial ≤ (factorialIndex m).factorial :=
      Nat.factorial_le (by omega)
    omega
  dsimp [factorialLimiter]
  exact_mod_cast Nat.factorial_le hidx_le

private lemma factorialLimiter_pos : PosOnPosNat factorialLimiter :=
  posOnPosNat_iff.mpr fun n _ ↦ by
    dsimp [factorialLimiter]
    exact_mod_cast Nat.factorial_pos (factorialIndex n)

private lemma factorialLimiter_le_self : ∀ n : ℕ, 1 ≤ n → factorialLimiter n ≤ (n : ℝ) := by
  intro n hn
  dsimp [factorialLimiter]
  exact_mod_cast (factorialIndex_spec hn).2.1

private lemma factorialLimiter_jump_ratio {m : ℕ} (hm : 2 ≤ m) :
    (m - 1).factorial ≤ m.factorial - 1 ∧
      factorialLimiter (m.factorial - 1) / factorialLimiter (m.factorial - 1 + 1) =
        1 / (m : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hfact_eq : m.factorial = m * (m - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hm1]
    rw [Nat.factorial_succ, Nat.sub_add_cancel hm1]
  have hprev_pos : 1 ≤ (m - 1).factorial := Nat.factorial_pos (m - 1)
  have hmul_ge : 2 * (m - 1).factorial ≤ m.factorial := by
    rw [hfact_eq]
    exact Nat.mul_le_mul_right _ hm
  have hm_fact_pos : 1 ≤ m.factorial := by omega
  have hprev_le : (m - 1).factorial ≤ m.factorial - 1 := by omega
  have hprev_lt : m.factorial - 1 < (m - 1 + 1).factorial := by
    rw [Nat.sub_add_cancel hm1]
    omega
  have hcurr_lt : m.factorial < (m + 1).factorial := by
    rw [Nat.factorial_succ]
    nlinarith [Nat.factorial_pos m]
  have hidx1 : factorialIndex (m.factorial - 1) = m - 1 :=
    factorialIndex_eq_of_le_lt hprev_le hprev_lt
  have hidx2 : factorialIndex (m.factorial - 1 + 1) = m := by
    rw [Nat.sub_add_cancel hm_fact_pos]
    exact factorialIndex_eq_of_le_lt le_rfl hcurr_lt
  refine ⟨hprev_le, ?_⟩
  dsimp [factorialLimiter]
  rw [hidx1, hidx2, hfact_eq]
  have hm_r : (0 : ℝ) < (m : ℝ) := by positivity
  have hprev_r : (0 : ℝ) < ((m - 1).factorial : ℝ) := by exact_mod_cast hprev_pos
  push_cast
  field_simp [hm_r.ne', hprev_r.ne']

private lemma exists_optimal_limiter_density_zero :
    ∃ (S : Set (ℤ × ℤ)) (k : ℕ → ℝ),
      IsPositiveQuadrant S ∧
      MonotoneOnPosNat k ∧
      PosOnPosNat k ∧
      (∀ n : ℕ, 1 ≤ n → k n ≤ (n : ℝ)) ∧
      IsNoKPlusOneInLine S k ∧
      pointSetDensity S k = ((0 : ℝ) : EReal) ∧
      ∀ S' : Set (ℤ × ℤ), IsNoKPlusOneInLine S' k → pointSetDensity S' k ≤ ((0 : ℝ) : EReal) := by
  have hupper : ∀ S' : Set (ℤ × ℤ), IsNoKPlusOneInLine S' factorialLimiter →
      pointSetDensity S' factorialLimiter ≤ ((0 : ℝ) : EReal) := by
    refine pointSetDensity_le_of_ratio_frequently factorialLimiter_pos fun ε hε N ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    let m : ℕ := max K (N + 2)
    have hm2 : 2 ≤ m := by omega
    obtain ⟨hprev_le, hratio⟩ := factorialLimiter_jump_ratio hm2
    have hN_le : N ≤ m.factorial - 1 := by
      have hm_self : m - 1 ≤ (m - 1).factorial := Nat.self_le_factorial (m - 1)
      omega
    have hm_gt : 1 / ε < (m : ℝ) := hK.trans_le (Nat.cast_le.mpr (le_max_left K (N + 2)))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hinv_lt : 1 / (m : ℝ) < ε := inv_lt_of_inv_lt hε hm_pos hm_gt
    refine ⟨m.factorial - 1, hN_le, ?_⟩
    rw [hratio, zero_add]
    exact hinv_lt.le
  have hquad : IsPositiveQuadrant (∅ : Set (ℤ × ℤ)) :=
    isPositiveQuadrant_iff.mpr fun _ hp ↦ hp.elim
  have hno : IsNoKPlusOneInLine (∅ : Set (ℤ × ℤ)) factorialLimiter := by
    rw [isNoKPlusOneInLine_iff]
    intro n hn _ _
    simp only [lineGridCount_empty, Nat.cast_zero]
    exact (posOnPosNat_iff.mp factorialLimiter_pos hn).le
  have hdens_ge : ((0 : ℝ) : EReal) ≤ pointSetDensity (∅ : Set (ℤ × ℤ)) factorialLimiter := by
    rw [EReal.coe_zero]
    exact pointSetDensity_nonneg
      ((Filter.eventually_ge_atTop 1).mono fun _ hn ↦
        (posOnPosNat_iff.mp factorialLimiter_pos hn).le)
  have hdens : pointSetDensity (∅ : Set (ℤ × ℤ)) factorialLimiter = ((0 : ℝ) : EReal) :=
    le_antisymm (hupper ∅ hno) hdens_ge
  exact ⟨∅, factorialLimiter, hquad, factorialLimiter_mono, factorialLimiter_pos,
    factorialLimiter_le_self, hno, hdens, hupper⟩

/-! ### Case $0 < c < 1$: Geometric Step Limiter -/

private noncomputable def geomIndex (r : ℝ) (n : ℕ) : ℕ :=
  ⌊Real.log (n : ℝ) / Real.log r⌋₊

private lemma geomIndex_spec {r : ℝ} (hr : 1 < r) {n : ℕ} (hn : 1 ≤ n) :
    r ^ geomIndex r n ≤ (n : ℝ) ∧ (n : ℝ) < r ^ (geomIndex r n + 1) := by
  have hr_pos : 0 < r := by linarith
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hq_nn : 0 ≤ Real.log (n : ℝ) / Real.log r :=
    div_nonneg (Real.log_nonneg hn_ge1) hlogr_pos.le
  have hm_le : (geomIndex r n : ℝ) ≤ Real.log (n : ℝ) / Real.log r := Nat.floor_le hq_nn
  have hmul_le : (geomIndex r n : ℝ) * Real.log r ≤ Real.log (n : ℝ) :=
    (le_div_iff₀ hlogr_pos).mp hm_le
  have hm_lt : Real.log (n : ℝ) / Real.log r < ((geomIndex r n + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one _
  have hmul_lt : Real.log (n : ℝ) < ((geomIndex r n + 1 : ℕ) : ℝ) * Real.log r :=
    (div_lt_iff₀ hlogr_pos).mp hm_lt
  constructor
  · calc
      r ^ geomIndex r n = Real.exp (Real.log r) ^ geomIndex r n := by rw [Real.exp_log hr_pos]
      _ = Real.exp ((geomIndex r n : ℝ) * Real.log r) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (Real.log (n : ℝ)) := Real.exp_le_exp.mpr hmul_le
      _ = (n : ℝ) := Real.exp_log hn_pos
  · calc
      (n : ℝ) = Real.exp (Real.log (n : ℝ)) := (Real.exp_log hn_pos).symm
      _ < Real.exp (((geomIndex r n + 1 : ℕ) : ℝ) * Real.log r) := Real.exp_lt_exp.mpr hmul_lt
      _ = Real.exp (Real.log r) ^ (geomIndex r n + 1) := Real.exp_nat_mul _ _
      _ = r ^ (geomIndex r n + 1) := by rw [Real.exp_log hr_pos]

private lemma geomIndex_eq_of_le_lt {r : ℝ} (hr : 1 < r) {n m : ℕ} (hn : 1 ≤ n)
    (hle : r ^ m ≤ (n : ℝ)) (hlt : (n : ℝ) < r ^ (m + 1)) :
    geomIndex r n = m := by
  obtain ⟨hk_le, hk_lt⟩ := geomIndex_spec hr hn
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt_m | hgt_m
  · have hstep : r ^ (geomIndex r n + 1) ≤ r ^ m := pow_le_pow_right₀ hr.le (by omega)
    linarith
  · have hstep : r ^ (m + 1) ≤ r ^ geomIndex r n := pow_le_pow_right₀ hr.le (by omega)
    linarith

private noncomputable def geomStepLimiter (r : ℝ) (n : ℕ) : ℝ :=
  (⌊r ^ geomIndex r n⌋₊ : ℝ)

private lemma geomStepLimiter_mono {r : ℝ} (hr : 1 < r) :
    MonotoneOnPosNat (geomStepLimiter r) := by
  rw [monotoneOnPosNat_iff]
  intro m n hm1 hmn
  obtain ⟨hm_le, _⟩ := geomIndex_spec hr hm1
  obtain ⟨_, hn_lt⟩ := geomIndex_spec hr (hm1.trans hmn)
  have hidx_le : geomIndex r m ≤ geomIndex r n := by
    by_contra hgt
    push Not at hgt
    have hstep : r ^ (geomIndex r n + 1) ≤ r ^ geomIndex r m :=
      pow_le_pow_right₀ hr.le (by omega)
    have hmn_r : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    linarith
  dsimp [geomStepLimiter]
  exact_mod_cast Nat.floor_mono (pow_le_pow_right₀ hr.le hidx_le)

private lemma geomStepLimiter_pos {r : ℝ} (hr : 1 < r) :
    PosOnPosNat (geomStepLimiter r) := by
  rw [posOnPosNat_iff]
  intro n _
  dsimp [geomStepLimiter]
  have hpow_ge1 : (1 : ℝ) ≤ r ^ geomIndex r n := one_le_pow₀ hr.le
  have hge1 : 1 ≤ ⌊r ^ geomIndex r n⌋₊ :=
    (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hpow_ge1)
  exact_mod_cast hge1

private lemma geomStepLimiter_le_self {r : ℝ} (hr : 1 < r) :
    ∀ n : ℕ, 1 ≤ n → geomStepLimiter r n ≤ (n : ℝ) := by
  intro n hn
  dsimp [geomStepLimiter]
  have hr_nn : 0 ≤ r ^ geomIndex r n := pow_nonneg (by linarith) _
  exact (Nat.floor_le hr_nn).trans (geomIndex_spec hr hn).1

private lemma geomStepLimiter_jump_le {r : ℝ} (hr : 1 < r) {m : ℕ}
    (hm : 2 < r ^ m * (r - 1)) :
    r ^ m ≤ ((⌈r ^ (m + 1)⌉₊ - 1 : ℕ) : ℝ) ∧
      geomStepLimiter r (⌈r ^ (m + 1)⌉₊ - 1) / geomStepLimiter r (⌈r ^ (m + 1)⌉₊ - 1 + 1) ≤
        1 / r + 1 / (r * (r ^ (m + 1) - 1)) := by
  let n : ℕ := ⌈r ^ (m + 1)⌉₊ - 1
  have hr_pos : 0 < r := by linarith
  have hrm_pos : 0 < r ^ m := pow_pos hr_pos m
  have hrm1_pos : 0 < r ^ (m + 1) := pow_pos hr_pos (m + 1)
  have hrm_ge1 : 1 ≤ r ^ m := one_le_pow₀ hr.le
  have hrm1_eq : r ^ (m + 1) = r ^ m + r ^ m * (r - 1) := by
    rw [pow_succ]
    ring
  have hrm1_gt3 : 3 < r ^ (m + 1) := by linarith
  have hceil_ge4 : 4 ≤ ⌈r ^ (m + 1)⌉₊ := by
    have hlt : (3 : ℝ) < (⌈r ^ (m + 1)⌉₊ : ℝ) := hrm1_gt3.trans_le (Nat.le_ceil _)
    have hnat : 3 < ⌈r ^ (m + 1)⌉₊ := by exact_mod_cast hlt
    omega
  have hn1 : 1 ≤ n := by dsimp [n]; omega
  have hn_succ : n + 1 = ⌈r ^ (m + 1)⌉₊ := by dsimp [n]; omega
  have hn_succ_r : (n : ℝ) + 1 = (⌈r ^ (m + 1)⌉₊ : ℝ) := by exact_mod_cast hn_succ
  have hceil_lt : (⌈r ^ (m + 1)⌉₊ : ℝ) < r ^ (m + 1) + 1 :=
    Nat.ceil_lt_add_one hrm1_pos.le
  have hn_ge_rm1_sub : r ^ (m + 1) - 1 ≤ (n : ℝ) := by
    have h1 : r ^ (m + 1) ≤ (⌈r ^ (m + 1)⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  have hrm_le_n : r ^ m ≤ (n : ℝ) := by linarith
  have hn_lt_rm1 : (n : ℝ) < r ^ (m + 1) := by linarith
  have hrm1_le_n1 : r ^ (m + 1) ≤ ((n + 1 : ℕ) : ℝ) := by
    rw [hn_succ]
    exact Nat.le_ceil _
  have hn1_lt_rm2 : ((n + 1 : ℕ) : ℝ) < r ^ (m + 2) := by
    have hdiff : r ^ (m + 2) - r ^ (m + 1) = r * (r ^ m * (r - 1)) := by
      rw [pow_succ, pow_succ]
      ring
    have hgt2 : 2 < r * (r ^ m * (r - 1)) := by
      have h1 : 1 * 2 < r * (r ^ m * (r - 1)) := by nlinarith
      linarith
    have hcast : ((n + 1 : ℕ) : ℝ) = (⌈r ^ (m + 1)⌉₊ : ℝ) := by exact_mod_cast hn_succ
    linarith
  have hidx1 : geomIndex r n = m := geomIndex_eq_of_le_lt hr hn1 hrm_le_n hn_lt_rm1
  have hidx2 : geomIndex r (n + 1) = m + 1 :=
    geomIndex_eq_of_le_lt hr (by omega) hrm1_le_n1 hn1_lt_rm2
  refine ⟨hrm_le_n, ?_⟩
  change geomStepLimiter r n / geomStepLimiter r (n + 1) ≤ _
  dsimp [geomStepLimiter]
  rw [hidx1, hidx2]
  have hnum_le : (⌊r ^ m⌋₊ : ℝ) ≤ r ^ m := Nat.floor_le hrm_pos.le
  have hden_lt : r ^ (m + 1) - 1 < (⌊r ^ (m + 1)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have hden1_pos : 0 < r ^ (m + 1) - 1 := by linarith
  have hden2_pos : (0 : ℝ) < (⌊r ^ (m + 1)⌋₊ : ℝ) := by linarith
  have hstep1 : (⌊r ^ m⌋₊ : ℝ) / (⌊r ^ (m + 1)⌋₊ : ℝ) ≤ r ^ m / (⌊r ^ (m + 1)⌋₊ : ℝ) :=
    div_le_div_of_nonneg_right hnum_le hden2_pos.le
  have hstep2 : r ^ m / (⌊r ^ (m + 1)⌋₊ : ℝ) ≤ r ^ m / (r ^ (m + 1) - 1) :=
    div_le_div_of_nonneg_left hrm_pos.le hden1_pos hden_lt.le
  have hid : r ^ m / (r ^ (m + 1) - 1) = 1 / r + 1 / (r * (r ^ (m + 1) - 1)) := by
    rw [pow_succ]
    have hrm1_ne : r ^ m * r - 1 ≠ 0 := by rw [← pow_succ]; exact hden1_pos.ne'
    field_simp [hr_pos.ne', hrm1_ne]
    ring
  exact (hstep1.trans hstep2).trans_eq hid

private lemma geomStepLimiter_liminf_div_ge {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    (c : EReal) ≤
      Filter.liminf (fun n : ℕ ↦ (((geomStepLimiter (1 / c) n / (n : ℝ) : ℝ) : EReal)))
        Filter.atTop := by
  let r : ℝ := 1 / c
  have hr : 1 < r := one_lt_one_div hc0 hc1
  change (c : EReal) ≤
    Filter.liminf (fun n : ℕ ↦ (((geomStepLimiter r n / (n : ℝ) : ℝ) : EReal))) Filter.atTop
  rw [le_liminf_iff]
  intro y hy
  induction y with
  | bot => exact Filter.Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact absurd hy (not_lt_of_ge le_top)
  | coe c' =>
    have hc' : c' < c := EReal.coe_lt_coe_iff.mp hy
    have hε : 0 < c - c' := by linarith
    have hr_pos : 0 < r := by linarith
    obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (1 / (c - c')) hr
    filter_upwards [Filter.eventually_ge_atTop (max 1 ⌈r ^ M⌉₊)] with n hn
    rw [EReal.coe_lt_coe_iff]
    have hn1 : 1 ≤ n := (le_max_left 1 _).trans hn
    have hceil_le : ⌈r ^ M⌉₊ ≤ n := (le_max_right 1 _).trans hn
    have hn_ge_pow : r ^ M ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil_le)
    obtain ⟨_, hn_lt⟩ := geomIndex_spec hr hn1
    have hM_le : M ≤ geomIndex r n := by
      by_contra hgt
      push Not at hgt
      have hstep : r ^ (geomIndex r n + 1) ≤ r ^ M := pow_le_pow_right₀ hr.le (by omega)
      linarith
    have hpow_gt : 1 / (c - c') < r ^ (geomIndex r n + 1) :=
      lt_of_lt_of_le hM (pow_le_pow_right₀ hr.le (by omega))
    have hpow1_pos : 0 < r ^ (geomIndex r n + 1) := pow_pos hr_pos _
    have hinv_lt : 1 / r ^ (geomIndex r n + 1) < c - c' :=
      inv_lt_of_inv_lt hε hpow1_pos hpow_gt
    have hfl_lt : r ^ geomIndex r n - 1 < geomStepLimiter r n := by
      dsimp [geomStepLimiter]
      exact Nat.sub_one_lt_floor _
    have hge0 : 0 ≤ r ^ geomIndex r n - 1 := by
      have hge1 : 1 ≤ r ^ geomIndex r n := one_le_pow₀ hr.le
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hdiv1 : (r ^ geomIndex r n - 1) / (n : ℝ) < geomStepLimiter r n / (n : ℝ) :=
      div_lt_div_of_pos_right hfl_lt hn_pos
    have hdiv2 : (r ^ geomIndex r n - 1) / r ^ (geomIndex r n + 1) ≤
        (r ^ geomIndex r n - 1) / (n : ℝ) :=
      div_le_div_of_nonneg_left hge0 hn_pos hn_lt.le
    have hid : (r ^ geomIndex r n - 1) / r ^ (geomIndex r n + 1) =
        c - 1 / r ^ (geomIndex r n + 1) := by
      have hrc : 1 / r = c := by dsimp [r]; rw [one_div_one_div]
      rw [← hrc, pow_succ]
      have hpow_ne : r ^ geomIndex r n ≠ 0 := (pow_pos hr_pos _).ne'
      field_simp [hr_pos.ne', hpow_ne]
    linarith

private lemma exists_optimal_limiter_density_Ioo {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ (S : Set (ℤ × ℤ)) (k : ℕ → ℝ),
      IsPositiveQuadrant S ∧
      MonotoneOnPosNat k ∧
      PosOnPosNat k ∧
      (∀ n : ℕ, 1 ≤ n → k n ≤ (n : ℝ)) ∧
      IsNoKPlusOneInLine S k ∧
      pointSetDensity S k = (c : EReal) ∧
      ∀ S' : Set (ℤ × ℤ), IsNoKPlusOneInLine S' k → pointSetDensity S' k ≤ (c : EReal) := by
  let r : ℝ := 1 / c
  have hr : 1 < r := one_lt_one_div hc0 hc1
  let k : ℕ → ℝ := geomStepLimiter r
  have hmono : MonotoneOnPosNat k := geomStepLimiter_mono hr
  have hpos : PosOnPosNat k := geomStepLimiter_pos hr
  have hle : ∀ n : ℕ, 1 ≤ n → k n ≤ (n : ℝ) := geomStepLimiter_le_self hr
  have hupper : ∀ S' : Set (ℤ × ℤ), IsNoKPlusOneInLine S' k →
      pointSetDensity S' k ≤ (c : EReal) := by
    refine pointSetDensity_le_of_ratio_frequently hpos fun ε hε N ↦ ?_
    have hr_pos : 0 < r := by linarith
    have hr_sub_pos : 0 < r - 1 := by linarith
    let B : ℝ := max (2 / (r - 1)) (max (N : ℝ) (1 / (r * ε) + 1))
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B hr
    have hm_jump : 2 < r ^ m * (r - 1) := by
      have hlt : 2 / (r - 1) < r ^ m := lt_of_le_of_lt (le_max_left _ _) hm
      have h1 := (div_lt_iff₀ hr_sub_pos).mp hlt
      linarith
    obtain ⟨hrm_le_n, hratio⟩ := geomStepLimiter_jump_le hr hm_jump
    have hN_le : N ≤ ⌈r ^ (m + 1)⌉₊ - 1 := by
      have hlt : (N : ℝ) < r ^ m :=
        lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hm
      exact_mod_cast (hlt.trans_le hrm_le_n).le
    have hrm_gt_err : 1 / (r * ε) + 1 < r ^ m :=
      lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hm
    have hrm1_gt : 1 / (r * ε) < r ^ (m + 1) - 1 := by
      have hpow_lt : r ^ m < r ^ (m + 1) := pow_lt_pow_right₀ hr (Nat.lt_succ_self m)
      linarith
    have hinv_pos : 0 < 1 / (r * ε) := by positivity
    have hsub1_pos : 0 < r ^ (m + 1) - 1 := hinv_pos.trans hrm1_gt
    have hden_pos : 0 < r * (r ^ (m + 1) - 1) := mul_pos hr_pos hsub1_pos
    have herr_lt : 1 / (r * (r ^ (m + 1) - 1)) < ε := by
      refine inv_lt_of_inv_lt hε hden_pos ?_
      rw [div_lt_iff₀ hε]
      have h1 := (div_lt_iff₀ (mul_pos hr_pos hε)).mp hrm1_gt
      linarith
    have hrc : 1 / r = c := by dsimp [r]; rw [one_div_one_div]
    refine ⟨⌈r ^ (m + 1)⌉₊ - 1, hN_le, ?_⟩
    exact hratio.trans (by linarith)
  have hk0 : ∀ n : ℕ, 1 ≤ n → 0 ≤ k n := fun n hn ↦ (posOnPosNat_iff.mp hpos hn).le
  obtain ⟨S, hquad, hno, hlim⟩ := exists_noKPlusOneInLine_density_ge_liminf_div hk0 hle
  have hlim_c : (c : EReal) ≤
      Filter.liminf (fun n : ℕ ↦ (((k n / (n : ℝ) : ℝ) : EReal))) Filter.atTop :=
    geomStepLimiter_liminf_div_ge hc0 hc1
  have hdens : pointSetDensity S k = (c : EReal) :=
    le_antisymm (hupper S hno) (hlim_c.trans hlim)
  exact ⟨S, k, hquad, hmono, hpos, hle, hno, hdens, hupper⟩

/-! ### Theorem 3.5: Prescribed Optimal Asymptotic Density -/

/-- For every $c \in [0, 1]$, there exist a positive-quadrant lattice point set $S$ and a
monotone positive limiter $k$ satisfying $k(n) \le n$ ($n \ge 1$) such that
`IsNoKPlusOneInLine S k`, `pointSetDensity S k = c`, and every extensible
no-$(k(n)+1)$-in-line configuration $S'$ satisfies `pointSetDensity S' k ≤ c`. -/
theorem exists_optimal_limiter_density_eq {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (S : Set (ℤ × ℤ)) (k : ℕ → ℝ),
      IsPositiveQuadrant S ∧
      MonotoneOnPosNat k ∧
      PosOnPosNat k ∧
      (∀ n : ℕ, 1 ≤ n → k n ≤ (n : ℝ)) ∧
      IsNoKPlusOneInLine S k ∧
      pointSetDensity S k = (c : EReal) ∧
      ∀ S' : Set (ℤ × ℤ), IsNoKPlusOneInLine S' k → pointSetDensity S' k ≤ (c : EReal) := by
  rcases hc with ⟨hc0, hc1⟩
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · exact exists_optimal_limiter_density_zero
  · rcases eq_or_lt_of_le hc1 with rfl | hc_lt
    · exact exists_optimal_limiter_density_one
    · exact exists_optimal_limiter_density_Ioo hc_pos hc_lt

end Papers.arxiv_2606_02843
