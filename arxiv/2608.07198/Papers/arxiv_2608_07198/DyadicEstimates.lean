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

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2608_07198.DivisorTools

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2608_07198.ExpSumTools

/-!
# Dyadic Decomposition, Window Dichotomy, and Grouped Type I/II Estimates

Formalizes Sections 4.2 and 4.3 of Nicolas Robles, "Heath-Brown identities for fractional powers
of $\zeta$" (`arXiv:2608.07198`): dyadic localization (`lem:dyadic-loss`), the window dichotomy
(`lem:window`), mean-square and pointwise $x^{o(1)}$ Type I estimates (`lem:type-I-ms`,
`lem:type-I-pw`), and divisor-bounded Type II estimates (`cor:type-II-divisor`).

## Source correspondence

`main_HB_fractional.tex` (`arXiv:2608.07198`):
- Lemma 4.2 (`lem:dyadic-loss`): `dyadicParam`, `dyadicInterval`, `dyadicInterval_disjoint`,
  `mem_dyadicInterval_iff`, `existsUnique_dyadicInterval`, `card_dyadic_choices_le`.
- Lemma 4.3 (`lem:window`): `lem_window`.
- Lemmas 4.4, 4.5 (`lem:type-I-ms`, `lem:type-I-pw`): `typeIMsLogExp`, `lem_typeI_ms`,
  `lem_typeI_pw`.
- Corollary 4.8 (`cor:type-II-divisor`): `typeIIDivisorLogExp`, `cor_typeII_divisor`,
  `cor_typeII_divisor_window`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_07198

open Finset

/-! ### Dyadic parameters, intervals, and counting (`lem:dyadic-loss`) -/

/-- Dyadic lower parameter $N_k$: $1/2$ for $k = 0$ and $2^{k - 1}$ for $k \ge 1$. -/
noncomputable def dyadicParam (k : ℕ) : ℝ := if k = 0 then (1 / 2 : ℝ) else (2 : ℝ) ^ (k - 1)

/-- Definitional equality for `dyadicParam`. -/
theorem dyadicParam_def (k : ℕ) :
    dyadicParam k = if k = 0 then (1 / 2 : ℝ) else (2 : ℝ) ^ (k - 1) := by rfl

@[simp] theorem dyadicParam_zero : dyadicParam 0 = 1 / 2 := by simp [dyadicParam_def]
@[simp] theorem dyadicParam_succ (k : ℕ) : dyadicParam (k + 1) = (2 : ℝ) ^ k := by
  simp [dyadicParam_def]

/-- Positivity of `dyadicParam k`. -/
theorem dyadicParam_pos (k : ℕ) : 0 < dyadicParam k := by
  cases k with | zero => norm_num | succ k => simp only [dyadicParam_succ]; positivity

/-- For $k \ge 1$, the dyadic parameter satisfies $N_k \ge 1$. -/
theorem dyadicParam_ge_one {k : ℕ} (hk : 1 ≤ k) : 1 ≤ dyadicParam k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [dyadicParam_succ]; exact one_le_pow₀ one_le_two

/-- Dyadic integer interval $(N_k, 2N_k] \cap \mathbb{N}$. -/
def dyadicInterval (k : ℕ) : Finset ℕ := if k = 0 then {1} else Finset.Ioc (2 ^ (k - 1)) (2 ^ k)

/-- Definitional equality for `dyadicInterval`. -/
theorem dyadicInterval_def (k : ℕ) :
    dyadicInterval k = if k = 0 then {1} else Finset.Ioc (2 ^ (k - 1)) (2 ^ k) := by rfl

@[simp] theorem dyadicInterval_zero : dyadicInterval 0 = {1} := by simp [dyadicInterval_def]
@[simp] theorem dyadicInterval_succ (k : ℕ) :
    dyadicInterval (k + 1) = Finset.Ioc (2 ^ k) (2 ^ (k + 1)) := by simp [dyadicInterval_def]

/-- Cardinality of `dyadicInterval k`: $1$ for $k = 0$ and $2^{k - 1}$ for $k \ge 1$. -/
theorem dyadicInterval_card (k : ℕ) :
    (dyadicInterval k).card = if k = 0 then 1 else 2 ^ (k - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    simp only [dyadicInterval_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Nat.card_Ioc, pow_succ]; omega

/-- Every integer in `dyadicInterval k` satisfies $N_k < n \le 2 N_k$. -/
theorem mem_dyadicInterval_bounds {k n : ℕ} (hn : n ∈ dyadicInterval k) :
    dyadicParam k < (n : ℝ) ∧ (n : ℝ) ≤ 2 * dyadicParam k := by
  cases k with
  | zero => simp only [dyadicInterval_zero, mem_singleton] at hn; subst hn; norm_num
  | succ k =>
    simp only [dyadicInterval_succ, mem_Ioc] at hn; rw [dyadicParam_succ]
    refine ⟨by exact_mod_cast hn.1, ?_⟩
    rw [show (2 : ℝ) * (2 : ℝ) ^ k = ((2 ^ (k + 1) : ℕ) : ℝ) by push_cast; rw [pow_succ']]
    exact_mod_cast hn.2

/-- Every element of `dyadicInterval k` is a positive integer. -/
theorem mem_dyadicInterval_pos {k n : ℕ} (hn : n ∈ dyadicInterval k) : 1 ≤ n := by
  cases k with
  | zero => simp only [dyadicInterval_zero, mem_singleton] at hn; omega
  | succ k =>
    simp only [dyadicInterval_succ, mem_Ioc] at hn
    have := Nat.one_le_pow k 2 (by norm_num); omega

/-- The dyadic intervals `dyadicInterval k` are pairwise disjoint across $k \in \mathbb{N}$. -/
theorem dyadicInterval_disjoint {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (dyadicInterval j) (dyadicInterval k) := by
  rw [Finset.disjoint_left]; intro n hnj hnk
  have hlt : ∀ {a b : ℕ}, a < b → n ∈ dyadicInterval a → n ∈ dyadicInterval b → False := by
    intro a b hab ha hb
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ b by omega)
    simp only [dyadicInterval_succ, mem_Ioc] at hb
    cases a with
    | zero =>
      simp only [dyadicInterval_zero, mem_singleton] at ha
      have := Nat.one_le_pow r 2 (by norm_num); omega
    | succ a =>
      simp only [dyadicInterval_succ, mem_Ioc] at ha
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show a + 1 ≤ r by omega); omega
  rcases lt_or_gt_of_ne hjk with h | h
  · exact hlt h hnj hnk
  · exact hlt h hnk hnj

/-- Exact characterization of which dyadic interval contains a positive integer $n \ge 1$. -/
theorem mem_dyadicInterval_iff {k n : ℕ} (hn : 1 ≤ n) :
    n ∈ dyadicInterval k ↔ k = if n = 1 then 0 else Nat.log 2 (n - 1) + 1 := by
  have hmem : n ∈ dyadicInterval (if n = 1 then 0 else Nat.log 2 (n - 1) + 1) := by
    split_ifs with hn1
    · subst hn1; simp
    · rw [dyadicInterval_succ, mem_Ioc]
      have := Nat.pow_log_le_self 2 (show n - 1 ≠ 0 by omega)
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n - 1); omega
  exact ⟨fun hm ↦ by_contra fun hne ↦ Finset.disjoint_left.mp (dyadicInterval_disjoint hne) hm hmem,
    fun h ↦ h ▸ hmem⟩

/-- Every integer $1 \le n \le \lfloor x \rfloor$ belongs to `dyadicInterval k` for a unique
$k \le \lfloor \log_2 \lfloor x \rfloor \rfloor + 1$. -/
theorem existsUnique_dyadicInterval {x : ℝ} {n : ℕ} (hn1 : 1 ≤ n) (hnx : n ≤ ⌊x⌋₊) :
    ∃! k : ℕ, k ≤ Nat.log 2 ⌊x⌋₊ + 1 ∧ n ∈ dyadicInterval k := by
  refine ⟨if n = 1 then 0 else Nat.log 2 (n - 1) + 1, ⟨?_, (mem_dyadicInterval_iff hn1).mpr rfl⟩,
    fun k hk ↦ (mem_dyadicInterval_iff hn1).mp hk.2⟩
  split_ifs with hn
  · omega
  · have := Nat.log_mono_right (b := 2) (show n - 1 ≤ ⌊x⌋₊ by omega); omega

private lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x :=
  (Real.log_exp 1).symm.trans_lt
    (Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))

private lemma log_le_two_mul_log_two_x {x y : ℝ} (hy0 : 0 < y) (hy : y ≤ (2 * x) ^ 2) :
    Real.log y ≤ 2 * Real.log (2 * x) :=
  (Real.log_le_log hy0 hy).trans_eq (by rw [Real.log_pow]; norm_num)

private lemma nat_log_two_floor_add_two_le {x : ℝ} (hx : 3 ≤ x) :
    ((Nat.log 2 ⌊x⌋₊ + 2 : ℕ) : ℝ) ≤ 4 * Real.log (2 * x) := by
  have hpow : ((2 : ℝ) ^ Nat.log 2 ⌊x⌋₊) ≤ x :=
    (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr (by linarith)).ne' :
      ((2 : ℝ) ^ Nat.log 2 ⌊x⌋₊) ≤ ⌊x⌋₊).trans (Nat.floor_le (by linarith))
  have hlog_pow : (Nat.log 2 ⌊x⌋₊ : ℝ) * Real.log 2 ≤ Real.log x := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
  have hlogx_le : Real.log x ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
  have h1_lt : 1 < Real.log (2 * x) := (one_lt_log_of_three_le hx).trans_le hlogx_le
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  push_cast; nlinarith

/-- Dyadic choice counting bound (`lem:dyadic-loss`): $O_r((\log 2x)^r)$ choices for $x \ge 3$. -/
theorem card_dyadic_choices_le (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 3 ≤ x →
      ((Nat.log 2 ⌊x⌋₊ + 2 : ℕ) : ℝ) ^ r ≤ C * (Real.log (2 * x)) ^ r :=
  ⟨(4 : ℝ) ^ r, by positivity, fun x hx ↦ by
    rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (nat_log_two_floor_add_two_le hx) r⟩

/-! ### Window-or-long-variable dichotomy (`lem:window`) -/

private lemma exists_subset_window_of_small {R : ℕ} {u : Fin R → ℝ} {A : Finset (Fin R)}
    {base : ℝ} (hbase : base ≤ 2 / 5) (hu : ∀ i ∈ A, 0 ≤ u i ∧ u i ≤ 1 / 5)
    (hgt : 2 / 5 < base + ∑ i ∈ A, u i) :
    ∃ B ⊆ A, 2 / 5 < base + ∑ i ∈ B, u i ∧ base + ∑ i ∈ B, u i ≤ 3 / 5 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp only [sum_empty, add_zero] at hgt; linarith
  | insert a s ha ih =>
    by_cases hs : 2 / 5 < base + ∑ i ∈ s, u i
    · obtain ⟨B, hBs, hlo, hhi⟩ := ih (fun i hi ↦ hu i (mem_insert_of_mem hi)) hs
      exact ⟨B, hBs.trans (subset_insert a s), hlo, hhi⟩
    · refine ⟨insert a s, subset_rfl, hgt, ?_⟩
      rw [sum_insert ha]; linarith [(hu a (mem_insert_self a s)).2]

/-- Window-or-long-variable dichotomy (`lem:window`): if $x \ge 3$, $N_i \ge 1$, and
$x^{4/5} < \prod_i N_i \le x$, then either some nonempty subset $I$ has
$\prod_{i \in I} N_i \in (x^{2/5}, x^{3/5}]$, or some $i_0$ has $N_{i_0} > x^{3/10}$ and
$\prod_{i \ne i_0} N_i < x^{7/10}$. -/
theorem lem_window {R : ℕ} {x : ℝ} (hx : 3 ≤ x) {N : Fin R → ℝ}
    (hN_ge : ∀ i, 1 ≤ N i)
    (hprod_gt : x ^ ((4 : ℝ) / 5) < ∏ i, N i)
    (hprod_le : ∏ i, N i ≤ x) :
    (∃ I : Finset (Fin R), I.Nonempty ∧
        x ^ ((2 : ℝ) / 5) < ∏ i ∈ I, N i ∧ ∏ i ∈ I, N i ≤ x ^ ((3 : ℝ) / 5)) ∨
      (∃ i₀ : Fin R, x ^ ((3 : ℝ) / 10) < N i₀ ∧
        ∏ i ∈ Finset.univ.erase i₀, N i < x ^ ((7 : ℝ) / 10)) := by
  classical
  have hx_pos : 0 < x := by linarith
  have hL_pos : 0 < Real.log x := Real.log_pos (by linarith)
  let u : Fin R → ℝ := fun i ↦ Real.log (N i) / Real.log x
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦ div_nonneg (Real.log_nonneg (hN_ge i)) hL_pos.le
  have hprod_eq : ∀ I : Finset (Fin R), ∏ i ∈ I, N i = x ^ (∑ i ∈ I, u i) := fun I ↦ by
    have hpos : 0 < ∏ i ∈ I, N i := Finset.prod_pos fun i _ ↦ lt_of_lt_of_le zero_lt_one (hN_ge i)
    rw [Real.rpow_def_of_pos hx_pos, ← Real.exp_log hpos]; congr 1
    rw [Real.log_prod (fun i _ ↦ (lt_of_lt_of_le zero_lt_one (hN_ge i)).ne'), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [u]; field_simp [hL_pos.ne']
  have hσ_gt : (4 : ℝ) / 5 < ∑ i : Fin R, u i :=
    (Real.rpow_lt_rpow_left_iff (by linarith : (1 : ℝ) < x)).mp (hprod_eq Finset.univ ▸ hprod_gt)
  have hσ_le : ∑ i : Fin R, u i ≤ 1 :=
    (Real.rpow_le_rpow_left_iff (by linarith : (1 : ℝ) < x)).mp
      (by simpa [hprod_eq Finset.univ] using hprod_le)
  by_cases hgood : ∃ I : Finset (Fin R), (2 : ℝ) / 5 < ∑ i ∈ I, u i ∧ ∑ i ∈ I, u i ≤ 3 / 5
  · left; obtain ⟨I, hlo, hhi⟩ := hgood
    have hIne : I.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; simp at hlo; linarith
    exact ⟨I, hIne, hprod_eq I ▸ Real.rpow_lt_rpow_of_exponent_lt (by linarith) hlo,
      hprod_eq I ▸ Real.rpow_le_rpow_of_exponent_le (by linarith) hhi⟩
  · right; push Not at hgood
    have hlong : ∃ i₀ : Fin R, (3 : ℝ) / 10 < u i₀ := by
      by_contra hno; push Not at hno
      let S : Finset (Fin R) := Finset.univ.filter (fun i ↦ u i ≤ 1 / 5)
      let M : Finset (Fin R) := Finset.univ.filter (fun i ↦ ¬ u i ≤ 1 / 5)
      have hM_card : M.card ≤ 1 := by
        by_contra hge2
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hge2)
        have ha' : (1 : ℝ) / 5 < u a := not_le.mp (Finset.mem_filter.mp ha).2
        have hb' : (1 : ℝ) / 5 < u b := not_le.mp (Finset.mem_filter.mp hb).2
        have := hgood {a, b} (by rw [Finset.sum_pair hab]; linarith)
        rw [Finset.sum_pair hab] at this; linarith [hno a, hno b]
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ u i ≤ 1 / 5) u
      have huS : ∀ i ∈ S, 0 ≤ u i ∧ u i ≤ 1 / 5 :=
        fun i hi ↦ ⟨hu_nn i, (Finset.mem_filter.mp hi).2⟩
      rcases Finset.eq_empty_or_nonempty M with hMe | hMne
      · rw [show Finset.univ.filter (fun i ↦ ¬ u i ≤ 1 / 5) = ∅ from hMe,
          Finset.sum_empty, add_zero] at hpart
        obtain ⟨B, _, hlo, hhi⟩ := exists_subset_window_of_small (base := 0) (by norm_num) huS
          (by linarith)
        linarith [hgood B (by linarith)]
      · obtain ⟨j, hMj⟩ := Finset.card_eq_one.mp (le_antisymm hM_card (Finset.card_pos.mpr hMne))
        have hj_not_S : j ∉ S := by
          have hjM : j ∈ M := hMj ▸ Finset.mem_singleton_self j
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (Finset.mem_filter.mp hjM).2
        rw [show Finset.univ.filter (fun i ↦ ¬ u i ≤ 1 / 5) = {j} from hMj,
          Finset.sum_singleton] at hpart
        obtain ⟨B, hBS, hlo, hhi⟩ := exists_subset_window_of_small (base := u j)
          (by linarith [hno j]) huS (by linarith)
        have hsum : ∑ i ∈ insert j B, u i = u j + ∑ i ∈ B, u i :=
          Finset.sum_insert fun h ↦ hj_not_S (hBS h)
        linarith [hgood (insert j B) (by linarith)]
    obtain ⟨i₀, hi₀⟩ := hlong
    refine ⟨i₀, ?_, ?_⟩
    · rw [show N i₀ = x ^ (u i₀) by simpa using hprod_eq {i₀}]
      exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) hi₀
    · rw [hprod_eq (Finset.univ.erase i₀)]
      have := Finset.sum_erase_eq_sub (f := u) (Finset.mem_univ i₀)
      exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)

/-! ### Type I estimate, mean-square form (`lem:type-I-ms`) -/

/-- Explicit logarithmic exponent $(K^2 + 4) / 2$ for the mean-square Type I estimate. -/
noncomputable def typeIMsLogExp (K : ℕ) : ℝ := ((K : ℝ) ^ 2 + 4) / 2

/-- Definitional equality for `typeIMsLogExp`. -/
theorem typeIMsLogExp_def (K : ℕ) : typeIMsLogExp K = ((K : ℝ) ^ 2 + 4) / 2 := by rfl

private lemma distInt_ge_half_inv_of_approx {q : ℕ} {r : ℤ} {α : ℝ}
    (hq : 2 ≤ q) (hcop : IsCoprime r (q : ℤ))
    (hα : |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    1 / (2 * (q : ℝ)) ≤ Real.distInt α := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hnot_dvd : ¬ ((q : ℤ) ∣ r) := fun hdvd ↦ by
    have habs : (q : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp (hcop.isUnit_of_dvd' hdvd dvd_rfl)
    simp only [Int.natAbs_natCast] at habs; omega
  have hrat_lb : 1 / (q : ℝ) ≤ Real.distInt ((r : ℝ) / q) := by
    obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq ((r : ℝ) / q)
    rw [hk, show (r : ℝ) / q - k = ((r - k * (q : ℤ) : ℤ) : ℝ) / q by
      field_simp; push_cast; ring, abs_div, abs_of_pos hq_pos]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast Int.one_le_abs (fun heq ↦ hnot_dvd ⟨k, by linarith⟩)) hq_pos.le
  have htri : Real.distInt ((r : ℝ) / q) ≤ Real.distInt α + |α - (r : ℝ) / q| := by
    rw [show (r : ℝ) / q = α + (-(α - (r : ℝ) / q)) by ring]
    refine (Real.distInt_add_le _ _).trans ?_
    rw [Real.distInt_neg]; gcongr
    simpa using Real.distInt_le_abs_sub_int (α - (r : ℝ) / q) 0
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hsub : 1 / (2 * (q : ℝ)) ≤ 1 / (q : ℝ) - 1 / (q : ℝ) ^ 2 := by
    rw [le_sub_iff_add_le, show 1 / (2 * (q : ℝ)) + 1 / (q : ℝ) ^ 2 =
      ((q : ℝ) + 2) / (2 * (q : ℝ) ^ 2) by field_simp,
      show 1 / (q : ℝ) = (2 * (q : ℝ)) / (2 * (q : ℝ) ^ 2) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

private lemma sqrt_add_three_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a + b + c) ≤ Real.sqrt a + Real.sqrt b + Real.sqrt c := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have := Real.sq_sqrt ha; have := Real.sq_sqrt hb; have := Real.sq_sqrt hc
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg c]

private lemma norm_inner_typeI_le (x α : ℝ) {m lo hi : ℕ}
    (hlo : 1 ≤ lo) (hhi : (hi : ℝ) ≤ x / (m : ℝ)) :
    ‖∑ n ∈ Finset.Icc lo hi, CircleMethod.stdExp (((m * n : ℕ) : ℝ) * α)‖ ≤
      Real.expSumCap (x / (m : ℝ)) ((m : ℝ) * α) := by
  have hcard : ((Finset.Icc lo hi).card : ℝ) ≤ x / (m : ℝ) :=
    (Nat.cast_le.mpr (by rw [Nat.card_Icc]; omega)).trans hhi
  have hsum : ∑ n ∈ Finset.Icc lo hi, CircleMethod.stdExp (((m * n : ℕ) : ℝ) * α) =
      ∑ n ∈ Finset.Icc lo hi, CircleMethod.stdExp ((n : ℝ) * ((m : ℝ) * α)) :=
    Finset.sum_congr rfl fun n _ ↦ by congr 1; push_cast; ring
  rw [hsum]
  exact ((norm_sum_Icc_stdExp_le ((m : ℝ) * α) lo hi).trans
    (expMinBound_mono_left hcard _)).trans (expMinBound_le_expSumCap _ _)

/-- Mean-square Type I estimate (`lem:type-I-ms`). -/
theorem lem_typeI_ms {K : ℕ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x R α : ℝ) (r : ℤ) (q : ℕ) (A : ℕ → ℂ) (lo hi : ℕ → ℕ),
      3 ≤ x → 1 ≤ q → (q : ℝ) ≤ x → (1 / 2 : ℝ) ≤ R → R ≤ x →
      IsCoprime r (q : ℤ) → |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      (∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ R → ‖A m‖ ≤ (tauFunc K m : ℝ)) →
      (∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ R → 1 ≤ lo m ∧ (hi m : ℝ) ≤ x / (m : ℝ)) →
      ‖∑ m ∈ Finset.Icc 1 ⌊R⌋₊, A m *
          ∑ n ∈ Finset.Icc (lo m) (hi m), CircleMethod.stdExp (((m * n : ℕ) : ℝ) * α)‖ ≤
        C * (x / Real.sqrt (q : ℝ) + Real.sqrt (x * R) + Real.sqrt (x * (q : ℝ))) *
          (Real.log (2 * x)) ^ typeIMsLogExp K := by
  obtain ⟨C_sq, hC_sq, htau_sq⟩ := exists_sum_tauFunc_sq_le K hK
  obtain ⟨C_ms, hC_ms, hminsq⟩ := exists_sum_minsq_le 1 le_rfl
  let C_p : ℝ := Real.sqrt (C_sq * 2 * (2 : ℝ) ^ (K ^ 2 - 1) * (C_ms * 2))
  refine ⟨2 + 4 * C_p, by positivity,
    fun x R α r q A lo hi hx hq hqx hRlo hRhi hcop hα hA hI ↦ ?_⟩
  have hlog2x_gt : 1 < Real.log (2 * x) :=
    (one_lt_log_of_three_le hx).trans_le (Real.log_le_log (by linarith) (by linarith))
  have hlog2x_pos : 0 < Real.log (2 * x) := by linarith
  have hq_pos : (0 : ℝ) < q := by positivity
  set B : ℝ := x / Real.sqrt (q : ℝ) + Real.sqrt (x * R) + Real.sqrt (x * (q : ℝ))
  have hlog_pow_ge1 : 1 ≤ (Real.log (2 * x)) ^ typeIMsLogExp K :=
    Real.one_le_rpow hlog2x_gt.le (by rw [typeIMsLogExp_def]; positivity)
  by_cases hR1 : R < 1
  · rw [Nat.floor_eq_zero.mpr hR1, Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    positivity
  push Not at hR1
  let g : ℕ → ℝ := fun m ↦ Real.expSumCap (x / (m : ℝ)) ((m : ℝ) * α)
  have hg_nn : ∀ m, 0 ≤ g m := fun m ↦ Real.expSumCap_nonneg (by positivity) _
  have htri : ‖∑ m ∈ Finset.Icc 1 ⌊R⌋₊, A m *
        ∑ n ∈ Finset.Icc (lo m) (hi m), CircleMethod.stdExp (((m * n : ℕ) : ℝ) * α)‖ ≤
      ∑ m ∈ Finset.Icc 1 ⌊R⌋₊, ‖A m‖ * g m :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ by
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmR : (m : ℝ) ≤ R := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hm).2
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (norm_inner_typeI_le x α (hI m hm1 hmR).1 (hI m hm1 hmR).2) (norm_nonneg _))
  have hsplit : ∑ m ∈ Finset.Icc 1 ⌊R⌋₊, ‖A m‖ * g m =
      ‖A 1‖ * g 1 + ∑ m ∈ Finset.Icc 2 ⌊R⌋₊, ‖A m‖ * g m := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨le_rfl, Nat.floor_pos.mpr hR1⟩)]
    congr 1; exact Finset.sum_congr (by ext m; simp only [mem_erase, mem_Icc]; omega) fun _ _ ↦ rfl
  have hm1_bound : ‖A 1‖ * g 1 ≤ 2 * B * (Real.log (2 * x)) ^ typeIMsLogExp K := by
    have hA1 : ‖A 1‖ ≤ 1 := by simpa using hA 1 le_rfl (by simpa using hR1)
    have hg1 : g 1 ≤ 2 * B := by
      dsimp only [g, B]; rw [Nat.cast_one, div_one, one_mul]
      by_cases hq1 : q = 1
      · subst hq1; simp only [Nat.cast_one, Real.sqrt_one, div_one]
        linarith [Real.expSumCap_le_left x α, Real.sqrt_nonneg (x * R), Real.sqrt_nonneg (x * 1)]
      · have hdist := distInt_ge_half_inv_of_approx (by omega) hcop hα
        have hinv : Real.expSumCap x α ≤ 2 * (q : ℝ) := by
          refine (Real.expSumCap_le_inv_distInt (lt_of_lt_of_le (by positivity) hdist)).trans ?_
          rw [← one_div, div_le_iff₀ (lt_of_lt_of_le (by positivity) hdist)]
          have := mul_le_mul_of_nonneg_left hdist (by positivity : (0 : ℝ) ≤ 2 * q)
          rwa [mul_one_div_cancel (by positivity)] at this
        have hq_sq : (q : ℝ) ≤ Real.sqrt (x * (q : ℝ)) :=
          (Real.sqrt_sq hq_pos.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
        linarith [div_nonneg (by linarith : (0 : ℝ) ≤ x) (Real.sqrt_nonneg (q : ℝ)),
          Real.sqrt_nonneg (x * R)]
    exact ((mul_le_mul_of_nonneg_right hA1 (hg_nn 1)).trans (by linarith)).trans
      (le_mul_of_one_le_right (by positivity) hlog_pow_ge1)
  set L : ℕ := Nat.log 2 ⌊R⌋₊ + 1
  have hcov : Finset.Icc 2 ⌊R⌋₊ ⊆ (Finset.Icc 1 L).biUnion
      (fun k ↦ (dyadicInterval k).filter (· ≤ ⌊R⌋₊)) := fun m hm ↦ by
    rcases Finset.mem_Icc.mp hm with ⟨hm2, hmR⟩; rw [Finset.mem_biUnion]
    exact ⟨Nat.log 2 (m - 1) + 1,
      Finset.mem_Icc.mpr ⟨by omega, Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1⟩,
      Finset.mem_filter.mpr ⟨(mem_dyadicInterval_iff (by omega)).mpr
        (by simp [show m ≠ 1 by omega]), hmR⟩⟩
  have hpiece : ∀ k ∈ Finset.Icc 1 L,
      ∑ m ∈ (dyadicInterval k).filter (· ≤ ⌊R⌋₊), ‖A m‖ * g m ≤
        C_p * B * (Real.log (2 * x)) ^ (((K : ℝ) ^ 2 + 2) / 2) := by
    intro k hk; rcases Finset.mem_Icc.mp hk with ⟨hk1, hkL⟩
    set M : ℝ := ((2 ^ (k - 1) : ℕ) : ℝ)
    have hM1 : 1 ≤ M := by dsimp only [M]; exact_mod_cast Nat.one_le_pow (k - 1) 2 (by norm_num)
    have hMR : M ≤ R :=
      (Nat.cast_le.mpr ((Nat.pow_le_pow_right (by norm_num)
        (by omega : k - 1 ≤ Nat.log 2 ⌊R⌋₊)).trans
        (Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hR1).ne'))).trans (Nat.floor_le (by linarith))
    have hMx : M ≤ x := hMR.trans hRhi
    have h2M_eq : 2 * M = ((2 ^ k : ℕ) : ℝ) := by
      dsimp only [M]; push_cast; rw [← pow_succ', show k - 1 + 1 = k by omega]
    have hA_sq : ∑ m ∈ (dyadicInterval k).filter (· ≤ ⌊R⌋₊), ‖A m‖ ^ 2 ≤
        C_sq * 2 * (2 : ℝ) ^ (K ^ 2 - 1) * M * (Real.log (2 * x)) ^ (K ^ 2 - 1) := by
      have hsub1 : ∑ m ∈ (dyadicInterval k).filter (· ≤ ⌊R⌋₊), ‖A m‖ ^ 2 ≤
          ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, (tauFunc K m : ℝ) ^ 2 :=
        (Finset.sum_le_sum fun m hm ↦ by
          rcases Finset.mem_filter.mp hm with ⟨hmd, hmR⟩
          exact pow_le_pow_left₀ (norm_nonneg _)
            (hA m (mem_dyadicInterval_pos hmd) ((Nat.le_floor_iff (by linarith)).mp hmR)) 2).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
            have hmd := (Finset.mem_filter.mp hm).1
            rw [Finset.mem_Icc, h2M_eq, Nat.floor_natCast]
            simp only [dyadicInterval_def, show k ≠ 0 by omega, ↓reduceIte, Finset.mem_Ioc] at hmd
            exact ⟨by have := Nat.one_le_pow (k - 1) 2 (by norm_num); omega, hmd.2⟩)
            (fun _ _ _ ↦ sq_nonneg _))
      have hlog4M := log_le_two_mul_log_two_x (x := x) (y := 2 * (2 * M)) (by positivity)
        (by nlinarith)
      exact (hsub1.trans (htau_sq (2 * M) (by linarith))).trans
        ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog4M _)
          (by positivity)).trans_eq (by rw [mul_pow]; ring))
    have hg_sq : ∑ m ∈ (dyadicInterval k).filter (· ≤ ⌊R⌋₊), g m ^ 2 ≤
        (C_ms * 2) * (x / M) * (x / (q : ℝ) + M + (q : ℝ)) * Real.log (2 * x) := by
      have hdyad_eq : dyadicInterval k = Finset.Ioc ⌊M⌋₊ ⌊(2 : ℝ) ^ (1 : ℝ) * M⌋₊ := by
        simp only [dyadicInterval_def, show k ≠ 0 by omega, ↓reduceIte, Real.rpow_one, h2M_eq,
          Nat.floor_natCast]
        rw [show ⌊M⌋₊ = 2 ^ (k - 1) from Nat.floor_natCast _]
      have hsub2 : ∑ m ∈ (dyadicInterval k).filter (· ≤ ⌊R⌋₊), g m ^ 2 ≤
          ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊(2 : ℝ) ^ (1 : ℝ) * M⌋₊, g m ^ 2 :=
        hdyad_eq ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ sq_nonneg _)
      have hlogMq := log_le_two_mul_log_two_x (x := x) (y := 2 * M * (q : ℝ)) (by positivity)
        (by nlinarith)
      exact (hsub2.trans (hminsq α r q hq hcop hα x M (by linarith) hM1)).trans
        ((mul_le_mul_of_nonneg_left hlogMq (by positivity)).trans_eq (by ring))
    have hprod_sq : (∑ m ∈ (dyadicInterval k).filter (· ≤ ⌊R⌋₊), ‖A m‖ * g m) ^ 2 ≤
        (C_sq * 2 * (2 : ℝ) ^ (K ^ 2 - 1) * (C_ms * 2)) *
          (x * (x / (q : ℝ) + M + (q : ℝ))) * (Real.log (2 * x)) ^ (K ^ 2 + 2) := by
      have hlog_step : (Real.log (2 * x)) ^ (K ^ 2 - 1) * Real.log (2 * x) ≤
          (Real.log (2 * x)) ^ (K ^ 2 + 2) := by
        have hK2 : 1 ≤ K ^ 2 := by nlinarith
        rw [← pow_succ, show K ^ 2 - 1 + 1 = K ^ 2 by omega]
        exact pow_le_pow_right₀ hlog2x_gt.le (by omega)
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
        ((mul_le_mul hA_sq hg_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by positivity)).trans ?_)
      rw [show (C_sq * 2 * (2 : ℝ) ^ (K ^ 2 - 1) * M * (Real.log (2 * x)) ^ (K ^ 2 - 1)) *
            ((C_ms * 2) * (x / M) * (x / (q : ℝ) + M + (q : ℝ)) * Real.log (2 * x)) =
          (C_sq * 2 * (2 : ℝ) ^ (K ^ 2 - 1) * (C_ms * 2)) * (x * (x / (q : ℝ) + M + (q : ℝ))) *
            ((Real.log (2 * x)) ^ (K ^ 2 - 1) * Real.log (2 * x)) by
        field_simp [show M ≠ 0 by linarith]]
      exact mul_le_mul_of_nonneg_left hlog_step (by positivity)
    have hsqrt_log : Real.sqrt ((Real.log (2 * x)) ^ (K ^ 2 + 2)) =
        (Real.log (2 * x)) ^ (((K : ℝ) ^ 2 + 2) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlog2x_pos.le]
      congr 1; push_cast; ring
    have hsqrt_mid : Real.sqrt (x * (x / (q : ℝ) + M + (q : ℝ))) ≤ B := by
      rw [show x * (x / (q : ℝ) + M + (q : ℝ)) = x ^ 2 / (q : ℝ) + x * M + x * (q : ℝ) by ring]
      refine (sqrt_add_three_le (by positivity) (by positivity) (by positivity)).trans ?_
      rw [Real.sqrt_div (sq_nonneg x), Real.sqrt_sq (by linarith : (0 : ℝ) ≤ x)]
      dsimp only [B]; gcongr
    calc ∑ m ∈ (dyadicInterval k).filter (· ≤ ⌊R⌋₊), ‖A m‖ * g m
        = Real.sqrt ((∑ m ∈ (dyadicInterval k).filter (· ≤ ⌊R⌋₊), ‖A m‖ * g m) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (hg_nn _))).symm
      _ ≤ C_p * Real.sqrt (x * (x / (q : ℝ) + M + (q : ℝ))) *
            (Real.log (2 * x)) ^ (((K : ℝ) ^ 2 + 2) / 2) :=
          (Real.sqrt_le_sqrt hprod_sq).trans_eq (by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hsqrt_log])
      _ ≤ _ := by gcongr
  have hcard_L : ((Finset.Icc 1 L).card : ℝ) ≤ 4 * Real.log (2 * x) := by
    have hL_le : L ≤ Nat.log 2 ⌊x⌋₊ + 2 := by
      have := Nat.log_mono_right (b := 2) (Nat.floor_mono hRhi); omega
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact (Nat.cast_le.mpr hL_le).trans (nat_log_two_floor_add_two_le hx)
  have htail : ∑ m ∈ Finset.Icc 2 ⌊R⌋₊, ‖A m‖ * g m ≤
      4 * C_p * B * (Real.log (2 * x)) ^ typeIMsLogExp K := by
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 L : Set ℕ)
        (fun k ↦ (dyadicInterval k).filter (· ≤ ⌊R⌋₊)) := fun j _ k _ hjk ↦
      (dyadicInterval_disjoint hjk).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsum_piece : ∑ k ∈ Finset.Icc 1 L, ∑ m ∈ (dyadicInterval k).filter (· ≤ ⌊R⌋₊),
        ‖A m‖ * g m ≤ (4 * Real.log (2 * x)) *
          (C_p * B * (Real.log (2 * x)) ^ (((K : ℝ) ^ 2 + 2) / 2)) :=
      ((Finset.sum_le_sum hpiece).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right hcard_L (by positivity))
    calc _ ≤ ∑ k ∈ Finset.Icc 1 L, ∑ m ∈ (dyadicInterval k).filter (· ≤ ⌊R⌋₊), ‖A m‖ * g m :=
          (Finset.sum_le_sum_of_subset_of_nonneg hcov
            fun _ _ _ ↦ mul_nonneg (norm_nonneg _) (hg_nn _)).trans_eq (Finset.sum_biUnion hdisj)
      _ ≤ _ := hsum_piece
      _ = _ := by
          rw [typeIMsLogExp_def, show ((K : ℝ) ^ 2 + 4) / 2 = ((K : ℝ) ^ 2 + 2) / 2 + 1 by ring,
            Real.rpow_add hlog2x_pos, Real.rpow_one]; ring
  linarith

/-! ### Type I estimate, pointwise $x^{o(1)}$ form (`lem:type-I-pw`) -/

private lemma div_log_mono_on_Ici_exp_one :
    MonotoneOn (fun t : ℝ ↦ t / Real.log t) (Set.Ici (Real.exp 1)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici (Real.exp 1)) ?_ ?_ ?_
  · refine ContinuousOn.div continuousOn_id
      (Real.continuousOn_log.mono fun t ht ↦ ne_of_gt ((Real.exp_pos 1).trans_le ht)) fun t ht ↦ ?_
    have : 1 ≤ Real.log t := by simpa using Real.log_le_log (Real.exp_pos 1) ht
    linarith
  · intro t ht; rw [interior_Ici] at ht
    have ht_pos : 0 < t := (Real.exp_pos 1).trans ht
    have : 1 < Real.log t := by simpa using Real.log_lt_log (Real.exp_pos 1) ht
    exact ((hasDerivAt_id t).div (Real.hasDerivAt_log ht_pos.ne') (by linarith)).differentiableAt
      |>.differentiableWithinAt
  · intro t ht; rw [interior_Ici] at ht
    have ht_pos : 0 < t := (Real.exp_pos 1).trans ht
    have hlog : 1 < Real.log t := by simpa using Real.log_lt_log (Real.exp_pos 1) ht
    have hd : HasDerivAt (fun s : ℝ ↦ s / Real.log s)
        ((1 * Real.log t - t * t⁻¹) / Real.log t ^ 2) t :=
      (hasDerivAt_id t).div (Real.hasDerivAt_log ht_pos.ne') (by linarith)
    rw [hd.deriv, one_mul, mul_inv_cancel₀ ht_pos.ne']; exact div_nonneg (by linarith) (sq_nonneg _)

/-- Pointwise $x^{o(1)}$ Type I estimate (`lem:type-I-pw`). -/
theorem lem_typeI_pw {K : ℕ} (hK : 1 ≤ K) :
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ (x R α : ℝ) (r : ℤ) (q : ℕ) (A : ℕ → ℂ) (lo hi : ℕ → ℕ),
        3 ≤ x → 1 ≤ q → (q : ℝ) ≤ x → (1 / 2 : ℝ) ≤ R → R ≤ x →
        IsCoprime r (q : ℤ) → |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
        (∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ R → ‖A m‖ ≤ (tauFunc K m : ℝ)) →
        (∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ R → 1 ≤ lo m ∧ (hi m : ℝ) ≤ x / (m : ℝ)) →
        ‖∑ m ∈ Finset.Icc 1 ⌊R⌋₊, A m *
            ∑ n ∈ Finset.Icc (lo m) (hi m), CircleMethod.stdExp (((m * n : ℕ) : ℝ) * α)‖ ≤
          C * Real.exp (C' * Real.log x / Real.log (Real.log x)) *
            (x / (q : ℝ) + R + (q : ℝ)) * Real.log (2 * x) := by
  obtain ⟨C₁, hC₁, htau_max⟩ := exists_tauFunc_le_exp_log_div_log_log
  let C₀ : ℝ := 1 + ∑ j ∈ Finset.Icc 1 26, (tauFunc K j : ℝ)
  let C' : ℝ := (K : ℝ) * C₁
  have h1_le_C₀ : 1 ≤ C₀ := by
    have : (0 : ℝ) ≤ ∑ j ∈ Finset.Icc 1 26, (tauFunc K j : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    linarith
  have hC'_pos : 0 < C' := mul_pos (Nat.cast_pos.mpr hK) hC₁
  refine ⟨48 * C₀, C', by positivity, hC'_pos,
    fun x R α r q A lo hi hx hq hqx hRlo hRhi hcop hα hA hI ↦ ?_⟩
  have hlogx_gt : 1 < Real.log x := one_lt_log_of_three_le hx
  have hllx_pos : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt
  have hlog2x_pos : 0 < Real.log (2 * x) := Real.log_pos (by linarith)
  by_cases hR1 : R < 1
  · rw [Nat.floor_eq_zero.mpr hR1, Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    positivity
  push Not at hR1
  have htau_bound : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ x →
      (tauFunc K m : ℝ) ≤ C₀ * Real.exp (C' * Real.log x / Real.log (Real.log x)) := by
    intro m hm1 hmx
    by_cases hm26 : m ≤ 26
    · have := Finset.single_le_sum (f := fun j ↦ (tauFunc K j : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_Icc.mpr ⟨hm1, hm26⟩)
      exact (by linarith : (tauFunc K m : ℝ) ≤ C₀).trans (le_mul_of_one_le_right (by linarith)
        (Real.one_le_exp (div_nonneg (mul_nonneg hC'_pos.le (by linarith)) hllx_pos.le)))
    · have hlogm_ge : Real.exp 1 ≤ Real.log (m : ℝ) := by
        have hexp3 : Real.exp 3 < 27 := by
          rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
          nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
        have hm27 : (27 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 27 ≤ m by omega)
        have h3_le : 3 ≤ Real.log (m : ℝ) :=
          (Real.log_exp 3).symm.trans_le (Real.log_le_log (Real.exp_pos 3) (hexp3.le.trans hm27))
        linarith [Real.exp_one_lt_d9]
      have hratio := div_log_mono_on_Ici_exp_one hlogm_ge
        (hlogm_ge.trans (Real.log_le_log (by positivity) hmx)) (Real.log_le_log (by positivity) hmx)
      have hK_le : ((K - 1 : ℕ) : ℝ) * C₁ ≤ C' :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le K 1) hC₁.le
      calc (tauFunc K m : ℝ)
          ≤ Real.exp (((K - 1 : ℕ) : ℝ) * C₁ * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) :=
            htau_max K m hK (by omega)
        _ ≤ Real.exp (C' * Real.log x / Real.log (Real.log x)) := Real.exp_le_exp.mpr (by
            rw [mul_div_assoc, mul_div_assoc]
            exact mul_le_mul hK_le hratio
              (div_nonneg (by linarith [Real.exp_pos 1])
                (Real.log_pos (by linarith [Real.exp_one_gt_d9])).le) hC'_pos.le)
        _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le h1_le_C₀
  have hlogRq := log_le_two_mul_log_two_x (x := x) (y := 2 * R * (q : ℝ)) (by positivity)
    (by nlinarith)
  calc ‖∑ m ∈ Finset.Icc 1 ⌊R⌋₊, A m *
          ∑ n ∈ Finset.Icc (lo m) (hi m), CircleMethod.stdExp (((m * n : ℕ) : ℝ) * α)‖
      ≤ C₀ * Real.exp (C' * Real.log x / Real.log (Real.log x)) *
          ∑ m ∈ Finset.Icc 1 ⌊R⌋₊, Real.expSumCap (x / (m : ℝ)) ((m : ℝ) * α) := by
        rw [Finset.mul_sum]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmR : (m : ℝ) ≤ R := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hm).2
        rw [norm_mul]
        exact mul_le_mul ((hA m hm1 hmR).trans (htau_bound m hm1 (hmR.trans hRhi)))
          (norm_inner_typeI_le x α (hI m hm1 hmR).1 (hI m hm1 hmR).2)
          (norm_nonneg _) (by positivity)
    _ ≤ C₀ * Real.exp (C' * Real.log x / Real.log (Real.log x)) *
          (24 * (x / (q : ℝ) + R + (q : ℝ)) * (2 * Real.log (2 * x))) :=
        mul_le_mul_of_nonneg_left ((sum_typeI_le_explicit hq hcop hα (by linarith) hR1).trans
          (mul_le_mul_of_nonneg_left hlogRq (by positivity))) (by positivity)
    _ = _ := by ring

/-! ### Type II estimate with divisor-bounded grouped coefficients (`cor:type-II-divisor`) -/

/-- Explicit logarithmic exponent $\max(K^2, 2K)$ for the divisor-bounded Type II estimate. -/
noncomputable def typeIIDivisorLogExp (K : ℕ) : ℝ := max ((K : ℝ) ^ 2) (2 * (K : ℝ))

/-- Definitional equality for `typeIIDivisorLogExp`. -/
theorem typeIIDivisorLogExp_def (K : ℕ) :
    typeIIDivisorLogExp K = max ((K : ℝ) ^ 2) (2 * (K : ℝ)) := by rfl

private lemma sum_sq_le_tau_log {K : ℕ} {C_sq cD x M : ℝ} {A : ArithmeticFunction ℂ}
    (hC_sq : 0 < C_sq) (hM1 : 1 ≤ M) (hlogM : Real.log (2 * M) ≤ cD * Real.log (2 * x))
    (hA : ∀ m : ℕ, ‖A m‖ ≤ (tauFunc K m : ℝ))
    (htau_sq : ∑ m ∈ Finset.Icc 1 ⌊M⌋₊, (tauFunc K m : ℝ) ^ 2 ≤
      C_sq * M * (Real.log (2 * M)) ^ (K ^ 2 - 1)) :
    ∑ m ∈ Finset.Icc 1 ⌊M⌋₊, ‖A m‖ ^ 2 ≤
      C_sq * cD ^ (K ^ 2 - 1) * M * (Real.log (2 * x)) ^ (K ^ 2 - 1) :=
  ((Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hA m) 2).trans htau_sq).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlogM _)
      (by positivity)).trans_eq (by rw [mul_pow]; ring))

/-- Divisor-bounded Type II bilinear estimate (`cor:type-II-divisor`,
`eq:type-II-divisor-bound`). -/
theorem cor_typeII_divisor {K : ℕ} (hK : 1 ≤ K) {D₀ : ℝ} (hD₀ : 1 ≤ D₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x M N α : ℝ) (r : ℤ) (q : ℕ) (A B : ArithmeticFunction ℂ),
      3 ≤ x → 0 ≤ M → 0 ≤ N → M * N ≤ D₀ * x → 1 ≤ q →
      IsCoprime r (q : ℤ) → |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      (∀ m : ℕ, ‖A m‖ ≤ (tauFunc K m : ℝ)) →
      (∀ n : ℕ, ‖B n‖ ≤ (tauFunc K n : ℝ)) →
      (∀ m : ℕ, M < (m : ℝ) → A m = 0) →
      (∀ n : ℕ, N < (n : ℝ) → B n = 0) →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (A * B) n * CircleMethod.stdExp ((n : ℝ) * α)‖ ≤
        C * Real.sqrt x * Real.sqrt ((q : ℝ) + M + N + x / (q : ℝ)) *
          (Real.log (2 * x)) ^ typeIIDivisorLogExp K := by
  obtain ⟨C_mean, hC_mean, htau_mean⟩ := exists_sum_tauFunc_le (2 * K) (by omega)
  obtain ⟨C_sq, hC_sq, htau_sq⟩ := exists_sum_tauFunc_sq_le K hK
  let cD : ℝ := Real.log D₀ + 1
  have hcD_ge : 1 ≤ cD := by dsimp only [cD]; linarith [Real.log_nonneg hD₀]
  refine ⟨max C_mean (7 * D₀ * C_sq * cD ^ (K ^ 2 - 1)), by positivity,
    fun x M N α r q A B hx hM hN hMN hq hcop hα hA hB hAsupp hBsupp ↦ ?_⟩
  have hlog2x_gt : 1 < Real.log (2 * x) :=
    (one_lt_log_of_three_le hx).trans_le (Real.log_le_log (by linarith) (by linarith))
  have hlog2x_pos : 0 < Real.log (2 * x) := by linarith
  have hq_pos : (0 : ℝ) < q := by positivity
  by_cases hM1 : M < 1
  · have hA0 : A = 0 := ArithmeticFunction.ext fun m ↦ by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · exact hAsupp m (hM1.trans_le (by exact_mod_cast Nat.pos_of_ne_zero hm0))
    rw [hA0, zero_mul]
    simp only [zero_apply, zero_mul, Finset.sum_const_zero, norm_zero]; positivity
  by_cases hN1 : N < 1
  · have hB0 : B = 0 := ArithmeticFunction.ext fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · exact hBsupp n (hN1.trans_le (by exact_mod_cast Nat.pos_of_ne_zero hn0))
    rw [hB0, mul_zero]
    simp only [zero_apply, zero_mul, Finset.sum_const_zero, norm_zero]; positivity
  push Not at hM1 hN1
  by_cases hqx : x < (q : ℝ)
  · have hconv_le : ∀ n : ℕ, ‖(A * B) n‖ ≤ (tauFunc (2 * K) n : ℝ) := fun n ↦ by
      rw [ArithmeticFunction.mul_apply, show 2 * K = K + K by omega, tauFunc_add,
        ArithmeticFunction.mul_apply, Nat.cast_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
      rw [norm_mul, Nat.cast_mul]
      exact mul_le_mul (hA p.1) (hB p.2) (norm_nonneg _) (Nat.cast_nonneg _)
    have hlog_le : (Real.log (2 * x)) ^ (2 * K - 1) ≤
        (Real.log (2 * x)) ^ typeIIDivisorLogExp K := by
      rw [← Real.rpow_natCast, typeIIDivisorLogExp_def]
      exact Real.rpow_le_rpow_of_exponent_le hlog2x_gt.le
        (le_trans (by exact_mod_cast Nat.sub_le (2 * K) 1) (le_max_right _ _))
    have hx_le : x ≤ Real.sqrt x * Real.sqrt ((q : ℝ) + M + N + x / (q : ℝ)) := by
      have hdiv_nn : 0 ≤ x / (q : ℝ) := by positivity
      exact (Real.mul_self_sqrt (by linarith)).symm.trans_le
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg x))
    calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (A * B) n * CircleMethod.stdExp ((n : ℝ) * α)‖
        ≤ C_mean * x * (Real.log (2 * x)) ^ (2 * K - 1) :=
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul, CircleMethod.norm_stdExp, mul_one]; exact hconv_le n)).trans
            (htau_mean x (by linarith))
      _ ≤ max C_mean (7 * D₀ * C_sq * cD ^ (K ^ 2 - 1)) *
            (Real.sqrt x * Real.sqrt ((q : ℝ) + M + N + x / (q : ℝ))) *
            (Real.log (2 * x)) ^ typeIIDivisorLogExp K :=
          mul_le_mul (mul_le_mul (le_max_left _ _) hx_le (by linarith) (by positivity))
            hlog_le (by positivity) (by positivity)
      _ = _ := by ring
  · push Not at hqx
    have hlogD : Real.log (2 * (D₀ * x)) ≤ cD * Real.log (2 * x) := by
      rw [show 2 * (D₀ * x) = D₀ * (2 * x) by ring, Real.log_mul (by linarith) (by linarith)]
      dsimp only [cD]; nlinarith [Real.log_nonneg hD₀]
    have hA2 := sum_sq_le_tau_log hC_sq hM1
      ((Real.log_le_log (by linarith) (by nlinarith)).trans hlogD) hA (htau_sq M hM1)
    have hB2 := sum_sq_le_tau_log hC_sq hN1
      ((Real.log_le_log (by linarith) (by nlinarith)).trans hlogD) hB (htau_sq N hN1)
    have hsqrt_AB : Real.sqrt (∑ m ∈ Finset.Icc 1 ⌊M⌋₊, ‖A m‖ ^ 2) *
          Real.sqrt (∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ‖B n‖ ^ 2) ≤
        C_sq * cD ^ (K ^ 2 - 1) * Real.sqrt D₀ * Real.sqrt x *
          (Real.log (2 * x)) ^ (K ^ 2 - 1) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      have hmul : (∑ m ∈ Finset.Icc 1 ⌊M⌋₊, ‖A m‖ ^ 2) * (∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ‖B n‖ ^ 2) ≤
          (C_sq * cD ^ (K ^ 2 - 1) * (Real.log (2 * x)) ^ (K ^ 2 - 1)) ^ 2 * (D₀ * x) := by
        refine (mul_le_mul hA2 hB2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (by positivity)).trans ?_
        rw [show (C_sq * cD ^ (K ^ 2 - 1) * M * (Real.log (2 * x)) ^ (K ^ 2 - 1)) *
            (C_sq * cD ^ (K ^ 2 - 1) * N * (Real.log (2 * x)) ^ (K ^ 2 - 1)) =
          (C_sq * cD ^ (K ^ 2 - 1) * (Real.log (2 * x)) ^ (K ^ 2 - 1)) ^ 2 * (M * N) by ring]
        exact mul_le_mul_of_nonneg_left hMN (sq_nonneg _)
      exact (Real.sqrt_le_sqrt hmul).trans_eq (by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
          Real.sqrt_mul (by linarith)]; ring)
    have hsqrt_P : Real.sqrt ((q : ℝ) + M + N + M * N / (q : ℝ)) ≤
        Real.sqrt D₀ * Real.sqrt ((q : ℝ) + M + N + x / (q : ℝ)) := by
      rw [← Real.sqrt_mul (by linarith)]; refine Real.sqrt_le_sqrt ?_
      have : M * N / (q : ℝ) ≤ D₀ * (x / (q : ℝ)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hMN hq_pos.le
      nlinarith
    have hsqrt_logq : Real.sqrt (Real.log (2 * (q : ℝ))) ≤ Real.log (2 * x) :=
      (Real.sqrt_le_sqrt ((Real.log_le_log (by positivity)
        (by linarith : 2 * (q : ℝ) ≤ 2 * x)).trans
        (by nlinarith : Real.log (2 * x) ≤ (Real.log (2 * x)) ^ 2))).trans_eq
        (Real.sqrt_sq hlog2x_pos.le)
    have hlog_final : Real.log (2 * x) * (Real.log (2 * x)) ^ (K ^ 2 - 1) ≤
        (Real.log (2 * x)) ^ typeIIDivisorLogExp K := by
      have hK2 : 1 ≤ K ^ 2 := by nlinarith
      rw [← pow_succ', show K ^ 2 - 1 + 1 = K ^ 2 by omega, ← Real.rpow_natCast,
        typeIIDivisorLogExp_def]
      exact Real.rpow_le_rpow_of_exponent_le hlog2x_gt.le
        (le_trans (by push_cast; exact le_rfl) (le_max_left _ _))
    have hraw := norm_sum_conv_stdExp_le_explicit A B (x := x) hM1 hN1 hAsupp hBsupp hq hcop hα
    rw [mul_assoc (7 * Real.sqrt ((q : ℝ) + M + N + M * N / (q : ℝ)) *
      Real.sqrt (Real.log (2 * (q : ℝ))))] at hraw
    calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (A * B) n * CircleMethod.stdExp ((n : ℝ) * α)‖
        ≤ 7 * (Real.sqrt D₀ * Real.sqrt ((q : ℝ) + M + N + x / (q : ℝ))) * Real.log (2 * x) *
            (C_sq * cD ^ (K ^ 2 - 1) * Real.sqrt D₀ * Real.sqrt x *
              (Real.log (2 * x)) ^ (K ^ 2 - 1)) := hraw.trans (by gcongr)
      _ = (7 * D₀ * C_sq * cD ^ (K ^ 2 - 1)) * Real.sqrt x *
            Real.sqrt ((q : ℝ) + M + N + x / (q : ℝ)) *
            (Real.log (2 * x) * (Real.log (2 * x)) ^ (K ^ 2 - 1)) := by
          have hDsq := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ D₀)
          linear_combination (7 * C_sq * cD ^ (K ^ 2 - 1) * Real.sqrt x *
            Real.sqrt ((q : ℝ) + M + N + x / (q : ℝ)) *
            (Real.log (2 * x) * (Real.log (2 * x)) ^ (K ^ 2 - 1))) * hDsq
      _ ≤ _ := by gcongr; exact le_max_right _ _

private lemma sqrt_mul_le_rpow_four_fifths {x D₀ Z : ℝ} (hx : 3 ≤ x) (hD₀ : 0 ≤ D₀)
    (hZ : Z ≤ D₀ * x ^ ((3 : ℝ) / 5)) :
    Real.sqrt (x * Z) ≤ Real.sqrt D₀ * x ^ ((4 : ℝ) / 5) := by
  have hpow : (x ^ ((4 : ℝ) / 5)) ^ 2 = x * x ^ ((3 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ x),
      show ((4 : ℝ) / 5) * (2 : ℕ) = 1 + (3 : ℝ) / 5 by norm_num,
      Real.rpow_add (by linarith : (0 : ℝ) < x), Real.rpow_one]
  have hle : x * Z ≤ D₀ * (x ^ ((4 : ℝ) / 5)) ^ 2 := by rw [hpow]; nlinarith
  exact (Real.sqrt_le_sqrt hle).trans_eq
    (by rw [Real.sqrt_mul hD₀, Real.sqrt_sq (Real.rpow_nonneg (by linarith) _)])

/-- Window-range Type II estimate (`cor:type-II-divisor`, `eq:type-II-final-range`). -/
theorem cor_typeII_divisor_window {K : ℕ} (hK : 1 ≤ K) {D₀ : ℝ} (hD₀ : 1 ≤ D₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x M N α : ℝ) (r : ℤ) (q : ℕ) (A B : ArithmeticFunction ℂ),
      3 ≤ x → x ^ ((2 : ℝ) / 5) ≤ M → M ≤ D₀ * x ^ ((3 : ℝ) / 5) →
      0 ≤ N → N ≤ D₀ * x ^ ((3 : ℝ) / 5) → M * N ≤ D₀ * x → 1 ≤ q →
      IsCoprime r (q : ℤ) → |α - (r : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
      (∀ m : ℕ, ‖A m‖ ≤ (tauFunc K m : ℝ)) →
      (∀ n : ℕ, ‖B n‖ ≤ (tauFunc K n : ℝ)) →
      (∀ m : ℕ, M < (m : ℝ) → A m = 0) →
      (∀ n : ℕ, N < (n : ℝ) → B n = 0) →
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (A * B) n * CircleMethod.stdExp ((n : ℝ) * α)‖ ≤
        C * (x / Real.sqrt (q : ℝ) + x ^ ((4 : ℝ) / 5) + Real.sqrt (x * (q : ℝ))) *
          (Real.log (2 * x)) ^ typeIIDivisorLogExp K := by
  obtain ⟨C₀, hC₀, hII⟩ := cor_typeII_divisor hK hD₀
  refine ⟨C₀ * (2 * Real.sqrt D₀), by positivity,
    fun x M N α r q A B hx hMlo hMhi hN hNhi hMN hq hcop hα hA hB hAsupp hBsupp ↦ ?_⟩
  have hM : 0 ≤ M := (Real.rpow_nonneg (by linarith) _).trans hMlo
  have hsqrt_xM := sqrt_mul_le_rpow_four_fifths hx (by linarith) hMhi
  have hsqrt_xN := sqrt_mul_le_rpow_four_fifths hx (by linarith) hNhi
  have hfac : Real.sqrt x * Real.sqrt ((q : ℝ) + M + N + x / (q : ℝ)) ≤
      2 * Real.sqrt D₀ * (x / Real.sqrt (q : ℝ) + x ^ ((4 : ℝ) / 5) + Real.sqrt (x * (q : ℝ))) := by
    rw [← Real.sqrt_mul (by linarith : (0 : ℝ) ≤ x),
      show x * ((q : ℝ) + M + N + x / (q : ℝ)) =
        (x ^ 2 / (q : ℝ) + x * (q : ℝ)) + x * M + x * N by ring]
    have h1 := sqrt_add_three_le (a := x ^ 2 / (q : ℝ) + x * (q : ℝ)) (b := x * M) (c := x * N)
      (by positivity) (by positivity) (by positivity)
    have h2 : Real.sqrt (x ^ 2 / (q : ℝ) + x * (q : ℝ)) ≤
        x / Real.sqrt (q : ℝ) + Real.sqrt (x * (q : ℝ)) := by
      have h0 := sqrt_add_three_le (a := x ^ 2 / (q : ℝ)) (b := x * (q : ℝ)) (c := 0)
        (by positivity) (by positivity) le_rfl
      simp only [add_zero, Real.sqrt_zero] at h0
      rwa [Real.sqrt_div (sq_nonneg x), Real.sqrt_sq (by linarith : (0 : ℝ) ≤ x)] at h0
    have : 1 ≤ Real.sqrt D₀ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hD₀
    have : 0 ≤ x / Real.sqrt (q : ℝ) := by positivity
    nlinarith [Real.sqrt_nonneg (x * (q : ℝ))]
  have hbase := hII x M N α r q A B hx hM hN hMN hq hcop hα hA hB hAsupp hBsupp
  have hlog_nn : 0 ≤ (Real.log (2 * x)) ^ typeIIDivisorLogExp K :=
    Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
  rw [mul_assoc C₀ (Real.sqrt x)] at hbase
  calc _ ≤ C₀ * (2 * Real.sqrt D₀ * (x / Real.sqrt (q : ℝ) + x ^ ((4 : ℝ) / 5) +
        Real.sqrt (x * (q : ℝ)))) * (Real.log (2 * x)) ^ typeIIDivisorLogExp K :=
        hbase.trans (by gcongr)
    _ = _ := by ring

end Papers.arxiv_2608_07198
