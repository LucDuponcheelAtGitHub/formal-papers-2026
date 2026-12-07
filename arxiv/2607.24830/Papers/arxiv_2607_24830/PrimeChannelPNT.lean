module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taebong Kim, Youngsik Hong, Minsik Kim,
   Sunyoung Choi, Jaewon Jang, Minseo Kim, "A Numerical Realization of Suzuki's
   Weil-Quadratic-Form Operator: The Archimedean Spectral Law, its Universality, and an Operator
   Form of Weil's Positivity Criterion", arXiv:2607.24830 (v3),
   https://arxiv.org/abs/2607.24830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import Papers.arxiv_2607_24830.WeilForm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation
import TauCeti.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Prime-Channel Spectral Strength and Prime Number Theorem Limit

Formalizes the total prime-channel spectral strength `S(a)` and proves its unconditional Prime
Number Theorem asymptotic `S(a) / ((2a)³ / 6) → 1` as `a → ∞` from Kim, Hong, Kim, Choi, Jang,
and Kim (`arXiv:2607.24830v3`, Section 3.4, Result R3).

## Main declarations

* `primeChannelStrength`, `primeChannelStrength_def`, `primeChannelStrength_apply`: total
  prime-channel spectral strength `S(a) = ∑_{2 ≤ n ≤ exp(2a)} (Λ(n)² / n) * (2a - log n)`.
* `primeChannelStrength_eq_zero_of_two_mul_lt_log_two`: vanishing of `S(a)` in the prime-free
  window `2a < log 2`.
* `primeChannelStrength_nonneg`, `primeChannelStrength_mono`: nonnegativity and monotonicity on
  `[0, ∞)`.
* `integral_log_div_mul_sub_log`: exact comparison integral
  `∫ t in 1..exp(2a), (log t / t) * (2a - log t) = (2a)³ / 6`.
* `tendsto_primeChannelStrength_div_cube`: unconditional PNT limit
  `primeChannelStrength a / ((2 * a) ^ 3 / 6) → 1` as `a → ∞`.

## Source correspondence (`arXiv:2607.24830v3`)

* Section 3.4 (Result R3): `primeChannelStrength` through
  `tendsto_primeChannelStrength_div_cube`.
-/

public section

namespace Papers.arxiv_2607_24830

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped BigOperators Interval Topology

/-! ### Prime-channel spectral strength and PNT limit (Result R3) -/

section PrimeChannelPNT

/-- Total prime-channel spectral strength
`S(a) = ∑_{2 ≤ n ≤ exp(2a)} (Λ(n)² / n) * (2a - log n)`. -/
noncomputable def primeChannelStrength (a : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 ⌊Real.exp (2 * a)⌋₊,
    (ArithmeticFunction.vonMangoldt n ^ 2 / n) * (2 * a - Real.log n)

/-- Definitional unfolding of `primeChannelStrength`. -/
theorem primeChannelStrength_def (a : ℝ) : primeChannelStrength a =
    ∑ n ∈ Finset.Icc 2 ⌊Real.exp (2 * a)⌋₊,
      (ArithmeticFunction.vonMangoldt n ^ 2 / n) * (2 * a - Real.log n) := by rfl

/-- Pointwise evaluation of `primeChannelStrength`. -/
@[simp, grind =]
theorem primeChannelStrength_apply (a : ℝ) : primeChannelStrength a =
    ∑ n ∈ Finset.Icc 2 ⌊Real.exp (2 * a)⌋₊,
      (ArithmeticFunction.vonMangoldt n ^ 2 / n) * (2 * a - Real.log n) := by rfl

/-- In the prime-free window `2 * a < Real.log 2`, `primeChannelStrength a = 0`. -/
theorem primeChannelStrength_eq_zero_of_two_mul_lt_log_two {a : ℝ} (ha : 2 * a < Real.log 2) :
    primeChannelStrength a = 0 := by
  have hexp : Real.exp (2 * a) < 2 :=
    (Real.exp_lt_exp.mpr ha).trans_eq (Real.exp_log zero_lt_two)
  have hfl : ⌊Real.exp (2 * a)⌋₊ < 2 :=
    (Nat.floor_lt (Real.exp_pos (2 * a)).le).mpr (by exact_mod_cast hexp)
  rw [primeChannelStrength_apply, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

private lemma primeChannelStrength_term_nonneg {a : ℝ} {n : ℕ}
    (hn : n ∈ Finset.Icc 2 ⌊Real.exp (2 * a)⌋₊) :
    0 ≤ (ArithmeticFunction.vonMangoldt n ^ 2 / n) * (2 * a - Real.log n) := by
  obtain ⟨hn2, hnfl⟩ := Finset.mem_Icc.mp hn
  have hnx : (n : ℝ) ≤ Real.exp (2 * a) := (Nat.le_floor_iff (Real.exp_pos (2 * a)).le).mp hnfl
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : Real.log n ≤ 2 * a := (Real.log_le_log hn_pos hnx).trans_eq (Real.log_exp (2 * a))
  exact mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg n)) (sub_nonneg.mpr hlog)

/-- For `0 ≤ a`, `primeChannelStrength a` is nonnegative. -/
theorem primeChannelStrength_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ primeChannelStrength a := by
  have hexp1 : 1 ≤ Real.exp (2 * a) := Real.one_le_exp (by linarith)
  exact Finset.sum_nonneg fun _ hn ↦ primeChannelStrength_term_nonneg hn

/-- `primeChannelStrength` is monotone on `[0, ∞)`. -/
theorem primeChannelStrength_mono : MonotoneOn primeChannelStrength (Set.Ici 0) := by
  intro a _ b _ hab
  have hsub : Finset.Icc 2 ⌊Real.exp (2 * a)⌋₊ ⊆ Finset.Icc 2 ⌊Real.exp (2 * b)⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono (Real.exp_le_exp.mpr (by linarith)))
  refine (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (by linarith)
    (div_nonneg (sq_nonneg _) (Nat.cast_nonneg n))).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ ↦ primeChannelStrength_term_nonneg hn)

/-- Exact comparison integral `∫ t in 1..exp(2a), (log t / t) * (2a - log t) = (2a)³ / 6` for
`0 ≤ a`. -/
theorem integral_log_div_mul_sub_log {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in (1 : ℝ)..Real.exp (2 * a), (Real.log t / t) * (2 * a - Real.log t) =
      (2 * a) ^ 3 / 6 := by
  have h1e : (1 : ℝ) ≤ Real.exp (2 * a) := Real.one_le_exp (by linarith)
  let F : ℝ → ℝ := fun t ↦ a * Real.log t ^ 2 - Real.log t ^ 3 / 3
  have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) (Real.exp (2 * a)),
      HasDerivAt F ((Real.log t / t) * (2 * a - Real.log t)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le h1e] at ht
    have ht_ne : t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht.1).ne'
    have hlog := Real.hasDerivAt_log ht_ne
    exact ((hlog.pow 2).const_mul a).sub ((hlog.pow 3).div_const 3) |>.congr_deriv
      (by field_simp [ht_ne]; ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ (Real.log t / t) * (2 * a - Real.log t))
      volume 1 (Real.exp (2 * a)) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le h1e]
    have hne : ∀ t ∈ Set.Icc (1 : ℝ) (Real.exp (2 * a)), t ≠ 0 :=
      fun t ht ↦ (lt_of_lt_of_le zero_lt_one ht.1).ne'
    exact ((Real.continuousOn_log.mono hne).div continuousOn_id hne).mul
      (continuousOn_const.sub (Real.continuousOn_log.mono hne))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, Real.log_exp, Real.log_one]; ring

private lemma sum_Icc_zero_eq_sum_Icc_two {g : ℕ → ℝ} (h0 : g 0 = 0) (h1 : g 1 = 0) (N : ℕ) :
    ∑ k ∈ Finset.Icc 0 N, g k = ∑ k ∈ Finset.Icc 2 N, g k := by
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by norm_num)) fun k hk hk2 ↦ ?_
  simp only [Finset.mem_Icc, not_and, not_le] at hk hk2
  have hk_lt : k < 2 := by omega
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk_lt with hk0 | rfl
  · obtain rfl : k = 0 := by omega
    exact h0
  · exact h1

private noncomputable def primeSqPartial (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n ^ 2 / n

private noncomputable def primeLogPartial (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n * Real.log n) / n

private lemma integrableOn_primeSqPartial_div {u v : ℝ} (hu : 2 ≤ u) :
    IntegrableOn (fun t : ℝ ↦ primeSqPartial t / t) (Set.Icc u v) volume := by
  have hg : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Set.Icc u v) volume :=
    (continuousOn_inv₀.mono (fun t (ht : t ∈ Set.Icc u v) ↦
      (lt_of_lt_of_le two_pos (hu.trans ht.1)).ne')).integrableOn_Icc
  have hi := integrableOn_mul_sum_Icc (m := 2)
    (fun n : ℕ ↦ ArithmeticFunction.vonMangoldt n ^ 2 / n) (by linarith : 0 ≤ u) hg
  exact hi.congr_fun (fun t _ ↦ by simp only [primeSqPartial, div_eq_mul_inv, mul_comm])
    measurableSet_Icc

private lemma primeChannelStrength_eq_integral {a : ℝ} (ha : 2 ≤ Real.exp (2 * a)) :
    primeChannelStrength a = ∫ t in (2 : ℝ)..Real.exp (2 * a), primeSqPartial t / t := by
  set x : ℝ := Real.exp (2 * a)
  let c : ℕ → ℝ := fun n ↦ ArithmeticFunction.vonMangoldt n ^ 2 / n
  let f : ℝ → ℝ := fun t ↦ 2 * a - Real.log t
  have hf_diff : ∀ t ∈ Set.Icc 2 x, DifferentiableAt ℝ f t := fun t ht ↦
    (differentiableAt_const (2 * a)).sub
      (Real.differentiableAt_log (lt_of_lt_of_le two_pos ht.1).ne')
  have hf_deriv : ∀ t ∈ Set.Icc 2 x, deriv f t = -t⁻¹ := fun t ht ↦ by
    simp [f, (lt_of_lt_of_le two_pos ht.1).ne']
  have hf_int : IntegrableOn (deriv f) (Set.Icc 2 x) volume :=
    (continuousOn_inv₀.mono (fun t (ht : t ∈ Set.Icc 2 x) ↦
      (lt_of_lt_of_le two_pos ht.1).ne')).neg.integrableOn_Icc.congr_fun
      (fun t ht ↦ (hf_deriv t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ c (by simp [c]) (by simp [c]) x hf_diff hf_int
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, f k * c k = primeChannelStrength a := by
    rw [sum_Icc_zero_eq_sum_Icc_two (by simp [c]) (by simp [c]), primeChannelStrength_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [f, c]; ring
  have hint_eq : (∫ t in Set.Ioc 2 x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =
      -∫ t in (2 : ℝ)..x, primeSqPartial t / t := by
    rw [intervalIntegral.integral_of_le ha, ← MeasureTheory.integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hf_deriv t (Set.Ioc_subset_Icc_self ht),
      sum_Icc_zero_eq_sum_Icc_two (by simp [c]) (by simp [c]) ⌊t⌋₊]
    dsimp only [primeSqPartial, c]; ring
  rw [hlhs, show f x = 0 by simp [f, x], zero_mul, zero_sub, hint_eq, neg_neg] at habel
  exact habel

private noncomputable def nonprimeVonMangoldtSum : ℝ :=
  ∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / n

private lemma sub_primeSqPartial_le {x : ℝ} (hx : 2 ≤ x) :
    0 ≤ primeLogPartial x - primeSqPartial x ∧
      primeLogPartial x - primeSqPartial x ≤ nonprimeVonMangoldtSum * Real.log x := by
  have hx_pos : 0 < x := lt_of_lt_of_le two_pos hx
  rw [primeLogPartial, primeSqPartial, ← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun n hn ↦ ?_, ?_⟩
  · have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hle := ArithmeticFunction.vonMangoldt_le_log (n := n)
    have hvm : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    rw [← sub_div]; exact div_nonneg (by nlinarith) hn_pos.le
  · have hterm : ∀ n ∈ Finset.Icc 2 ⌊x⌋₊,
        (ArithmeticFunction.vonMangoldt n * Real.log n) / n -
          ArithmeticFunction.vonMangoldt n ^ 2 / n ≤
          ((if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / n) * Real.log x := by
      intro n hn
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlogn : Real.log n ≤ Real.log x :=
        Real.log_le_log hn_pos ((Nat.le_floor_iff hx_pos.le).mp (Finset.mem_Icc.mp hn).2)
      by_cases hp : n.Prime
      · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp, sq]
      · simp only [hp, ↓reduceIte, ← sub_div, div_mul_eq_mul_div]
        have hvm : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
        exact div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
    have hsum_le : (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
          (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / n) ≤
        nonprimeVonMangoldtSum :=
      ArithmeticFunction.vonMangoldt.summable_nonprime_div.sum_le_tsum _ fun n _ ↦ by
        split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
    calc ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
            ((ArithmeticFunction.vonMangoldt n * Real.log n) / n -
              ArithmeticFunction.vonMangoldt n ^ 2 / n)
        ≤ (∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
            (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / n) * Real.log x := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
      _ ≤ nonprimeVonMangoldtSum * Real.log x :=
          mul_le_mul_of_nonneg_right hsum_le (Real.log_nonneg (by linarith))

private lemma integrableOn_log_deriv_mul_psi_sub {u v : ℝ} (hu : 2 ≤ u) :
    IntegrableOn (fun t : ℝ ↦ ((1 - Real.log t) / t ^ 2) * (Chebyshev.psi t - t))
      (Set.Icc u v) volume := by
  have hne : ∀ t ∈ Set.Icc u v, t ≠ 0 := fun t ht ↦ (lt_of_lt_of_le two_pos (hu.trans ht.1)).ne'
  have hg_cont : ContinuousOn (fun t : ℝ ↦ (1 - Real.log t) / t ^ 2) (Set.Icc u v) :=
    (continuousOn_const.sub (Real.continuousOn_log.mono hne)).div
      (continuousOn_id.pow 2) fun t ht ↦ pow_ne_zero 2 (hne t ht)
  have hi := integrableOn_mul_sum_Icc (m := 0) ArithmeticFunction.vonMangoldt
    (by linarith : 0 ≤ u) hg_cont.integrableOn_Icc
  have h1 : IntegrableOn (fun t : ℝ ↦ ((1 - Real.log t) / t ^ 2) * Chebyshev.psi t)
      (Set.Icc u v) volume :=
    hi.congr_fun (fun t _ ↦ by rw [Chebyshev.psi_eq_sum_Icc]) measurableSet_Icc
  exact (h1.sub (hg_cont.mul continuousOn_id).integrableOn_Icc).congr_fun
    (fun t _ ↦ by simp only [Pi.sub_apply, Pi.mul_apply, id_eq]; ring) measurableSet_Icc

private lemma primeLogPartial_sub_half_log_sq {x : ℝ} (hx : 2 ≤ x) :
    primeLogPartial x - Real.log x ^ 2 / 2 =
      (Real.log 2 - Real.log 2 ^ 2 / 2) +
        (Real.log x / x) * (Chebyshev.psi x - x) -
        ∫ t in (2 : ℝ)..x, ((1 - Real.log t) / t ^ 2) * (Chebyshev.psi t - t) := by
  let f : ℝ → ℝ := fun t ↦ Real.log t / t
  have hne : ∀ t ∈ Set.Icc (2 : ℝ) x, t ≠ 0 := fun t ht ↦ (lt_of_lt_of_le two_pos ht.1).ne'
  have hf_diff : ∀ t ∈ Set.Icc 2 x, DifferentiableAt ℝ f t := fun t ht ↦
    (Real.differentiableAt_log (hne t ht)).div differentiableAt_id (hne t ht)
  have hf_deriv : ∀ t ∈ Set.Icc 2 x, deriv f t = (1 - Real.log t) / t ^ 2 := fun t ht ↦
    ((Real.hasDerivAt_log (hne t ht)).div (hasDerivAt_id' t) (hne t ht)).deriv.trans
      (by field_simp [hne t ht])
  have hg_cont : ContinuousOn (fun t : ℝ ↦ (1 - Real.log t) / t ^ 2) (Set.Icc 2 x) :=
    (continuousOn_const.sub (Real.continuousOn_log.mono hne)).div
      (continuousOn_id.pow 2) fun t ht ↦ pow_ne_zero 2 (hne t ht)
  have hf_int : IntegrableOn (deriv f) (Set.Icc 2 x) volume :=
    hg_cont.integrableOn_Icc.congr_fun
      (fun t (ht : t ∈ Set.Icc 2 x) ↦ (hf_deriv t ht).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ ArithmeticFunction.vonMangoldt
    (by simp) (by simp) x hf_diff hf_int
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, f k * ArithmeticFunction.vonMangoldt k =
      primeLogPartial x := by
    rw [sum_Icc_zero_eq_sum_Icc_two (by simp) (by simp), primeLogPartial]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [f]; ring
  have hi_raw := integrableOn_mul_sum_Icc (m := 0) ArithmeticFunction.vonMangoldt
    (by norm_num : (0 : ℝ) ≤ 2) hg_cont.integrableOn_Icc
  have hpsi_int : IntegrableOn (fun t : ℝ ↦ ((1 - Real.log t) / t ^ 2) * Chebyshev.psi t)
      (Set.Ioc 2 x) volume :=
    (hi_raw.mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun t _ ↦ by rw [Chebyshev.psi_eq_sum_Icc]) measurableSet_Ioc
  have ht_int : IntegrableOn (fun t : ℝ ↦ ((1 - Real.log t) / t ^ 2) * t)
      (Set.Ioc 2 x) volume :=
    ((hg_cont.mul continuousOn_id).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun
      (fun t _ ↦ by simp only [Pi.mul_apply, id_eq]) measurableSet_Ioc
  have hint_sub : (∫ t in (2 : ℝ)..x, ((1 - Real.log t) / t ^ 2) * (Chebyshev.psi t - t)) =
      (∫ t in Set.Ioc 2 x, ((1 - Real.log t) / t ^ 2) * Chebyshev.psi t) -
        ∫ t in Set.Ioc 2 x, ((1 - Real.log t) / t ^ 2) * t := by
    rw [intervalIntegral.integral_of_le hx, ← integral_sub hpsi_int ht_int]
    exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by ring
  have hint_split : (∫ t in Set.Ioc 2 x, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊,
        ArithmeticFunction.vonMangoldt k) =
      (∫ t in (2 : ℝ)..x, ((1 - Real.log t) / t ^ 2) * (Chebyshev.psi t - t)) +
        ∫ t in (2 : ℝ)..x, ((1 - Real.log t) / t ^ 2) * t := by
    rw [hint_sub, intervalIntegral.integral_of_le hx, sub_add_cancel]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [hf_deriv t (Set.Ioc_subset_Icc_self ht), ← Chebyshev.psi_eq_sum_Icc t]
  have hmain_int : ∫ t in (2 : ℝ)..x, ((1 - Real.log t) / t ^ 2) * t =
      (Real.log x - Real.log x ^ 2 / 2) - (Real.log 2 - Real.log 2 ^ 2 / 2) := by
    let G : ℝ → ℝ := fun t ↦ Real.log t - Real.log t ^ 2 / 2
    have hGd : ∀ t ∈ Set.uIcc (2 : ℝ) x,
        HasDerivAt G (((1 - Real.log t) / t ^ 2) * t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le hx] at ht
      have hlog := Real.hasDerivAt_log (hne t ht)
      exact (hlog.sub ((hlog.pow 2).div_const 2)).congr_deriv (by field_simp [hne t ht]; ring)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hGd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr ht_int)
  rw [hlhs, ← Chebyshev.psi_eq_sum_Icc x, hint_split, hmain_int] at habel
  have hdiv : Real.log x / x * x = Real.log x :=
    div_mul_cancel₀ _ (lt_of_lt_of_le two_pos hx).ne'
  dsimp only [f] at habel
  linear_combination habel + 1 * hdiv

private lemma integral_log_pow_div_eq (k : ℕ) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ∫ t in u..v, Real.log t ^ k / t =
      Real.log v ^ (k + 1) / (k + 1) - Real.log u ^ (k + 1) / (k + 1) := by
  let F : ℝ → ℝ := fun t ↦ Real.log t ^ (k + 1) / (k + 1)
  have hderiv : ∀ t ∈ Set.uIcc u v, HasDerivAt F (Real.log t ^ k / t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le huv] at ht
    have ht_ne : t ≠ 0 := (lt_of_lt_of_le hu ht.1).ne'
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    exact ((Real.hasDerivAt_log ht_ne).pow (k + 1)).div_const ((k : ℝ) + 1) |>.congr_deriv
      (by push_cast; field_simp [ht_ne, hk1])
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.log t ^ k / t) volume u v := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le huv]
    have hne : ∀ t ∈ Set.Icc u v, t ≠ 0 := fun t ht ↦ (lt_of_lt_of_le hu ht.1).ne'
    exact ((Real.continuousOn_log.mono hne).pow k).div continuousOn_id hne
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma intervalIntegrable_const_mul_inv {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (c : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ c * t⁻¹) volume u v := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le huv]
  exact continuousOn_const.mul (continuousOn_inv₀.mono fun t ht ↦ (lt_of_lt_of_le hu ht.1).ne')

private lemma intervalIntegrable_const_mul_log_div {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (c : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ c * (Real.log t / t)) volume u v := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le huv]
  have hne : ∀ t ∈ Set.Icc u v, t ≠ 0 := fun t ht ↦ (lt_of_lt_of_le hu ht.1).ne'
  exact continuousOn_const.mul ((Real.continuousOn_log.mono hne).div continuousOn_id hne)

private lemma exists_primeSqPartial_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ T₀ M_A K_A : ℝ, 2 ≤ T₀ ∧ 0 ≤ M_A ∧ 0 ≤ K_A ∧
      ∀ x : ℝ, T₀ ≤ x →
        |primeSqPartial x - Real.log x ^ 2 / 2| ≤
          M_A + K_A * Real.log x + (δ / 2) * Real.log x ^ 2 := by
  obtain ⟨c_p, C_p, hc_p, hC_p, hpsi⟩ := Chebyshev.exists_abs_psi_sub_self_le_exp_sqrt_log
  have htend : Tendsto (fun t : ℝ ↦ C_p * Real.exp (-c_p * Real.sqrt (Real.log t)))
      atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun t : ℝ ↦ c_p * Real.sqrt (Real.log t)) atTop atTop :=
      Tendsto.const_mul_atTop hc_p (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
    simpa only [mul_zero, Function.comp_apply, neg_mul] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsqrt)).const_mul C_p
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (htend.eventually (Metric.ball_mem_nhds 0 hδ))
  set T₀ : ℝ := max 2 T₁
  have hT₀2 : 2 ≤ T₀ := le_max_left 2 T₁
  have hpsi_small : ∀ t : ℝ, T₀ ≤ t → |Chebyshev.psi t - t| ≤ δ * t := fun t ht ↦ by
    have hball := hT₁ t ((le_max_right 2 T₁).trans ht)
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hball
    calc |Chebyshev.psi t - t|
        ≤ C_p * t * Real.exp (-c_p * Real.sqrt (Real.log t)) := hpsi t (hT₀2.trans ht)
      _ = (C_p * Real.exp (-c_p * Real.sqrt (Real.log t))) * t := by ring
      _ ≤ δ * t := mul_le_mul_of_nonneg_right hball.le (by linarith)
  set M_low : ℝ := |∫ t in (2 : ℝ)..T₀, ((1 - Real.log t) / t ^ 2) * (Chebyshev.psi t - t)|
  set M_A : ℝ := |Real.log 2 - Real.log 2 ^ 2 / 2| + M_low
  set K_A : ℝ := 2 * δ + nonprimeVonMangoldtSum
  have hnp_nn : 0 ≤ nonprimeVonMangoldtSum := tsum_nonneg fun n ↦ by
    split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
  refine ⟨T₀, M_A, K_A, hT₀2, by positivity, by positivity, fun x hx ↦ ?_⟩
  have hx2 : 2 ≤ x := hT₀2.trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hT₀_pos : 0 < T₀ := by linarith
  have hlogT₀_nn : 0 ≤ Real.log T₀ := Real.log_nonneg (by linarith)
  have hterm1 : |(Real.log x / x) * (Chebyshev.psi x - x)| ≤ δ * Real.log x := by
    rw [abs_mul, abs_div, abs_of_nonneg hlogx_nn, abs_of_pos hx_pos]
    calc (Real.log x / x) * |Chebyshev.psi x - x|
        ≤ (Real.log x / x) * (δ * x) :=
          mul_le_mul_of_nonneg_left (hpsi_small x hx) (div_nonneg hlogx_nn hx_pos.le)
      _ = δ * Real.log x := by field_simp [hx_pos.ne']
  have hint2T₀ : IntervalIntegrable
      (fun t : ℝ ↦ ((1 - Real.log t) / t ^ 2) * (Chebyshev.psi t - t)) volume 2 T₀ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT₀2).mpr
      (integrableOn_log_deriv_mul_psi_sub le_rfl)
  have hintT₀x : IntervalIntegrable
      (fun t : ℝ ↦ ((1 - Real.log t) / t ^ 2) * (Chebyshev.psi t - t)) volume T₀ x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (integrableOn_log_deriv_mul_psi_sub hT₀2)
  have hadj : (∫ t in (2 : ℝ)..x, ((1 - Real.log t) / t ^ 2) * (Chebyshev.psi t - t)) =
      (∫ t in (2 : ℝ)..T₀, ((1 - Real.log t) / t ^ 2) * (Chebyshev.psi t - t)) +
        ∫ t in T₀..x, ((1 - Real.log t) / t ^ 2) * (Chebyshev.psi t - t) :=
    (intervalIntegral.integral_add_adjacent_intervals hint2T₀ hintT₀x).symm
  have hinv_int := intervalIntegrable_const_mul_inv hT₀_pos hx δ
  have hlogdiv_int := intervalIntegrable_const_mul_log_div hT₀_pos hx δ
  have htail_bound : |∫ t in T₀..x, ((1 - Real.log t) / t ^ 2) * (Chebyshev.psi t - t)| ≤
      δ * Real.log x + (δ / 2) * Real.log x ^ 2 := by
    calc |∫ t in T₀..x, ((1 - Real.log t) / t ^ 2) * (Chebyshev.psi t - t)|
        ≤ ∫ t in T₀..x, |((1 - Real.log t) / t ^ 2) * (Chebyshev.psi t - t)| :=
          intervalIntegral.abs_integral_le_integral_abs hx
      _ ≤ ∫ t in T₀..x, (δ * t⁻¹ + δ * (Real.log t / t)) := by
          refine intervalIntegral.integral_mono_on hx hintT₀x.abs (hinv_int.add hlogdiv_int)
            fun t ht ↦ ?_
          have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos ht.1
          rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
          have h1log : |1 - Real.log t| ≤ 1 + Real.log t :=
            (abs_sub 1 (Real.log t)).trans
              (by rw [abs_one, abs_of_nonneg (Real.log_nonneg (by linarith [ht.1, hT₀2]))])
          calc (|1 - Real.log t| / t ^ 2) * |Chebyshev.psi t - t|
              ≤ ((1 + Real.log t) / t ^ 2) * (δ * t) := by
                have hnonneg : 0 ≤ (1 + Real.log t) / t ^ 2 :=
                  div_nonneg
                    (by linarith [Real.log_nonneg (by linarith [ht.1, hT₀2] : (1 : ℝ) ≤ t)])
                    (sq_nonneg t)
                exact mul_le_mul (div_le_div_of_nonneg_right h1log (sq_nonneg t))
                  (hpsi_small t ht.1) (abs_nonneg _) hnonneg
            _ = δ * t⁻¹ + δ * (Real.log t / t) := by field_simp [ht_pos.ne']
      _ = δ * (Real.log x - Real.log T₀) + δ * (Real.log x ^ 2 / 2 - Real.log T₀ ^ 2 / 2) := by
          have hld := integral_log_pow_div_eq 1 hT₀_pos hx
          norm_num at hld
          rw [intervalIntegral.integral_add hinv_int hlogdiv_int,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            integral_inv_of_pos hT₀_pos hx_pos, Real.log_div hx_pos.ne' hT₀_pos.ne', hld]
      _ ≤ δ * Real.log x + (δ / 2) * Real.log x ^ 2 := by
          have h1 : 0 ≤ δ * Real.log T₀ := mul_nonneg hδ.le hlogT₀_nn
          have h2 : 0 ≤ δ * (Real.log T₀ ^ 2 / 2) := by positivity
          linarith
  have hlog_err : |primeLogPartial x - Real.log x ^ 2 / 2| ≤
      M_A + 2 * δ * Real.log x + (δ / 2) * Real.log x ^ 2 := by
    rw [primeLogPartial_sub_half_log_sq hx2, hadj]
    have htri1 := abs_sub ((Real.log 2 - Real.log 2 ^ 2 / 2) +
      (Real.log x / x) * (Chebyshev.psi x - x))
      ((∫ t in (2 : ℝ)..T₀, ((1 - Real.log t) / t ^ 2) * (Chebyshev.psi t - t)) +
        ∫ t in T₀..x, ((1 - Real.log t) / t ^ 2) * (Chebyshev.psi t - t))
    have htri2 := abs_add_le (Real.log 2 - Real.log 2 ^ 2 / 2)
      ((Real.log x / x) * (Chebyshev.psi x - x))
    have htri3 := abs_add_le
      (∫ t in (2 : ℝ)..T₀, ((1 - Real.log t) / t ^ 2) * (Chebyshev.psi t - t))
      (∫ t in T₀..x, ((1 - Real.log t) / t ^ 2) * (Chebyshev.psi t - t))
    dsimp only [M_A, M_low]; linarith
  obtain ⟨hdiff_nn, hdiff_le⟩ := sub_primeSqPartial_le hx2
  have hdiff_abs : |primeLogPartial x - primeSqPartial x| ≤ nonprimeVonMangoldtSum * Real.log x :=
    (abs_of_nonneg hdiff_nn).trans_le hdiff_le
  have htri_final := abs_sub (primeLogPartial x - Real.log x ^ 2 / 2)
    (primeLogPartial x - primeSqPartial x)
  rw [show (primeLogPartial x - Real.log x ^ 2 / 2) - (primeLogPartial x - primeSqPartial x) =
    primeSqPartial x - Real.log x ^ 2 / 2 by ring] at htri_final
  dsimp only [K_A]; linarith

/-- Unconditional Prime Number Theorem limit for prime-channel spectral strength:
`primeChannelStrength a / ((2 * a) ^ 3 / 6) → 1` as `a → ∞`. -/
theorem tendsto_primeChannelStrength_div_cube :
    Tendsto (fun a : ℝ ↦ primeChannelStrength a / ((2 * a) ^ 3 / 6)) atTop (𝓝 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (1 / 2) (ε / 5)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have h4δ : 4 * δ < ε := by linarith [min_le_right (1 / 2 : ℝ) (ε / 5)]
  obtain ⟨T₀, M_A, K_A, hT₀2, hM_A, hK_A, hbound⟩ := exists_primeSqPartial_bound hδ
  have hT₀_pos : 0 < T₀ := by linarith
  have hlogT₀_nn : 0 ≤ Real.log T₀ := Real.log_nonneg (by linarith)
  set C₀ : ℝ := |∫ t in (2 : ℝ)..T₀, primeSqPartial t / t| + Real.log T₀ ^ 3 / 6
  have hC₀ : 0 ≤ C₀ := by positivity
  set A₁ : ℝ := max (Real.log T₀ / 2) (max 1 (max (6 * C₀ / δ) (max (6 * M_A / δ) (3 * K_A / δ))))
  refine ⟨A₁, fun a ha ↦ ?_⟩
  have ha_log : Real.log T₀ / 2 ≤ a := (le_max_left _ _).trans ha
  have ha1 : 1 ≤ a := ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  have hcube_pos : 0 < (2 * a) ^ 3 / 6 := by positivity
  set x : ℝ := Real.exp (2 * a)
  have hT₀x : T₀ ≤ x := (Real.exp_log hT₀_pos).symm.trans_le (Real.exp_le_exp.mpr (by linarith))
  have hx2 : 2 ≤ x := hT₀2.trans hT₀x
  have hx_pos : 0 < x := by linarith
  have hint2T₀ : IntervalIntegrable (fun t : ℝ ↦ primeSqPartial t / t) volume 2 T₀ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT₀2).mpr
      (integrableOn_primeSqPartial_div le_rfl)
  have hintT₀x : IntervalIntegrable (fun t : ℝ ↦ primeSqPartial t / t) volume T₀ x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT₀x).mpr
      (integrableOn_primeSqPartial_div hT₀2)
  have hmain_int : IntervalIntegrable (fun t : ℝ ↦ Real.log t ^ 2 / (2 * t)) volume T₀ x := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hT₀x]
    have hne : ∀ t ∈ Set.Icc T₀ x, t ≠ 0 := fun t ht ↦ (lt_of_lt_of_le hT₀_pos ht.1).ne'
    exact ((Real.continuousOn_log.mono hne).pow 2).div
      (continuousOn_const.mul continuousOn_id) fun t ht ↦ mul_ne_zero two_ne_zero (hne t ht)
  have herr_int : IntervalIntegrable
      (fun t : ℝ ↦ (primeSqPartial t - Real.log t ^ 2 / 2) / t) volume T₀ x :=
    (hintT₀x.sub hmain_int).congr fun t _ ↦ by ring
  have h1_int := intervalIntegrable_const_mul_inv hT₀_pos hT₀x M_A
  have h2_int := intervalIntegrable_const_mul_log_div hT₀_pos hT₀x K_A
  have hlog2_int := integral_log_pow_div_eq 1 hT₀_pos hT₀x
  have hlog3_int := integral_log_pow_div_eq 2 hT₀_pos hT₀x
  norm_num at hlog2_int hlog3_int
  have hlog3_half : (∫ t in T₀..x, Real.log t ^ 2 / (2 * t)) =
      Real.log x ^ 3 / 6 - Real.log T₀ ^ 3 / 6 := by
    have heq : (fun t : ℝ ↦ Real.log t ^ 2 / (2 * t)) =
        fun t : ℝ ↦ (1 / 2 : ℝ) * (Real.log t ^ 2 / t) := funext fun t ↦ by ring
    rw [heq, intervalIntegral.integral_const_mul, hlog3_int]; ring
  have herr_bound : |∫ t in T₀..x, (primeSqPartial t - Real.log t ^ 2 / 2) / t| ≤
      M_A * (2 * a) + (K_A / 2) * (2 * a) ^ 2 + δ * ((2 * a) ^ 3 / 6) := by
    calc |∫ t in T₀..x, (primeSqPartial t - Real.log t ^ 2 / 2) / t|
        ≤ ∫ t in T₀..x, |(primeSqPartial t - Real.log t ^ 2 / 2) / t| :=
          intervalIntegral.abs_integral_le_integral_abs hT₀x
      _ ≤ ∫ t in T₀..x, (M_A * t⁻¹ + K_A * (Real.log t / t) + δ * (Real.log t ^ 2 / (2 * t))) := by
          refine intervalIntegral.integral_mono_on hT₀x herr_int.abs
            ((h1_int.add h2_int).add (hmain_int.const_mul δ)) fun t ht ↦ ?_
          have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos ht.1
          rw [abs_div, abs_of_pos ht_pos]
          exact (div_le_div_of_nonneg_right (hbound t ht.1) ht_pos.le).trans_eq (by ring)
      _ = M_A * (Real.log x - Real.log T₀) + K_A * (Real.log x ^ 2 / 2 - Real.log T₀ ^ 2 / 2) +
            δ * (Real.log x ^ 3 / 6 - Real.log T₀ ^ 3 / 6) := by
          rw [intervalIntegral.integral_add (h1_int.add h2_int) (hmain_int.const_mul δ),
            intervalIntegral.integral_add h1_int h2_int, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            integral_inv_of_pos hT₀_pos hx_pos, Real.log_div hx_pos.ne' hT₀_pos.ne',
            hlog2_int, hlog3_half]
      _ ≤ M_A * (2 * a) + (K_A / 2) * (2 * a) ^ 2 + δ * ((2 * a) ^ 3 / 6) := by
          rw [show Real.log x = 2 * a from Real.log_exp (2 * a)]
          have h1 : 0 ≤ M_A * Real.log T₀ := mul_nonneg hM_A hlogT₀_nn
          have h2 : 0 ≤ K_A * (Real.log T₀ ^ 2 / 2) := by positivity
          have h3 : 0 ≤ δ * (Real.log T₀ ^ 3 / 6) := by positivity
          linarith
  have hS_split : primeChannelStrength a - (2 * a) ^ 3 / 6 =
      ((∫ t in (2 : ℝ)..T₀, primeSqPartial t / t) - Real.log T₀ ^ 3 / 6) +
        ∫ t in T₀..x, (primeSqPartial t - Real.log t ^ 2 / 2) / t := by
    rw [primeChannelStrength_eq_integral hx2,
      ← intervalIntegral.integral_add_adjacent_intervals hint2T₀ hintT₀x]
    have hsplit2 : (∫ t in T₀..x, primeSqPartial t / t) =
        (∫ t in T₀..x, Real.log t ^ 2 / (2 * t)) +
          ∫ t in T₀..x, (primeSqPartial t - Real.log t ^ 2 / 2) / t := by
      rw [← intervalIntegral.integral_add hmain_int herr_int]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hsplit2, hlog3_half, show Real.log x = 2 * a from Real.log_exp (2 * a)]; ring
  have hS_abs : |primeChannelStrength a - (2 * a) ^ 3 / 6| ≤
      C₀ + M_A * (2 * a) + (K_A / 2) * (2 * a) ^ 2 + δ * ((2 * a) ^ 3 / 6) := by
    rw [hS_split]
    have htri := abs_add_le
      ((∫ t in (2 : ℝ)..T₀, primeSqPartial t / t) - Real.log T₀ ^ 3 / 6)
      (∫ t in T₀..x, (primeSqPartial t - Real.log t ^ 2 / 2) / t)
    have hhead : |(∫ t in (2 : ℝ)..T₀, primeSqPartial t / t) - Real.log T₀ ^ 3 / 6| ≤ C₀ :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity : 0 ≤ Real.log T₀ ^ 3 / 6)])
    linarith
  have hdiv_eq : primeChannelStrength a / ((2 * a) ^ 3 / 6) - 1 =
      (primeChannelStrength a - (2 * a) ^ 3 / 6) / ((2 * a) ^ 3 / 6) := by
    field_simp [hcube_pos.ne']
  rw [Real.dist_eq, hdiv_eq, abs_div, abs_of_pos hcube_pos, div_lt_iff₀ hcube_pos]
  have haC : 6 * C₀ ≤ δ * a := (div_le_iff₀' hδ).mp
    (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ha)
  have haM : 6 * M_A ≤ δ * a := (div_le_iff₀' hδ).mp
    (((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans ha)
  have haK : 3 * K_A ≤ δ * a := (div_le_iff₀' hδ).mp
    (((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _)))).trans ha)
  have ha_cube : a ≤ (2 * a) ^ 3 := by nlinarith
  have ha2_cube : a * (2 * a) ≤ (2 * a) ^ 3 := by nlinarith
  have ha3_cube : a * (2 * a) ^ 2 ≤ (2 * a) ^ 3 := by nlinarith
  have hc1 : C₀ ≤ δ * ((2 * a) ^ 3 / 6) := by
    have : δ * a ≤ δ * (2 * a) ^ 3 := mul_le_mul_of_nonneg_left ha_cube hδ.le
    linarith
  have hc2 : M_A * (2 * a) ≤ δ * ((2 * a) ^ 3 / 6) := by
    have h1 : (6 * M_A) * (2 * a) ≤ (δ * a) * (2 * a) :=
      mul_le_mul_of_nonneg_right haM (by positivity)
    have h2 : (δ * a) * (2 * a) ≤ δ * (2 * a) ^ 3 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ha2_cube hδ.le
    linarith
  have hc3 : (K_A / 2) * (2 * a) ^ 2 ≤ δ * ((2 * a) ^ 3 / 6) := by
    have h1 : (3 * K_A) * (2 * a) ^ 2 ≤ (δ * a) * (2 * a) ^ 2 :=
      mul_le_mul_of_nonneg_right haK (by positivity)
    have h2 : (δ * a) * (2 * a) ^ 2 ≤ δ * (2 * a) ^ 3 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ha3_cube hδ.le
    linarith
  have hlt : 4 * δ * ((2 * a) ^ 3 / 6) < ε * ((2 * a) ^ 3 / 6) :=
    mul_lt_mul_of_pos_right h4δ hcube_pos
  linarith

end PrimeChannelPNT

end Papers.arxiv_2607_24830
