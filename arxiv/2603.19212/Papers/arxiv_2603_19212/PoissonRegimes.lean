module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Schlitt, "Multiplication Tables for
   Integers with Restricted Prime Factors", arXiv:2603.19212v2, https://arxiv.org/abs/2603.19212.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2603_19212.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Papers.arxiv_2603_19212.PoissonSaddlepoint

/-!
# Asymptotic Regimes for the Weighted Poisson Sum (Section 5)

Formalization of the exact algebraic identity, the two halving-step claims, and the five asymptotic
regimes `(i)`–`(v)` of Section 5 of Jeremy Schlitt, *Multiplication tables for integers with
restricted prime factors* (`arXiv:2603.19212v2`), together with shared elementary logarithm and
Stirling comparison estimates used to assemble Proposition 1.5 and the supercritical Stirling
conversion in `PoissonTransition.lean`.

## Main declarations

- `Papers.arxiv_2603_19212.poissonWeightedSum_eq`: exact algebraic identity
  `\label{poisson key identity}`.
- `Papers.arxiv_2603_19212.halvingStep`, `Papers.arxiv_2603_19212.halvingStep_bounds`:
  Section 5 Claim 1.
- `Papers.arxiv_2603_19212.halvingSeq`, `Papers.arxiv_2603_19212.halvingSeq_poisson_le`:
  Section 5 Claim 2 (geometric decay of Poisson terms across halving intervals).
- `Papers.arxiv_2603_19212.poissonWeightedSum_regime_i` through
  `Papers.arxiv_2603_19212.poissonWeightedSum_regime_v`: the five asymptotic regimes `(i)`–`(v)`
  of Section 5 (proving `(v)` before `(iii)` with zero circularity).
- `Papers.arxiv_2603_19212.poisson_term_stirling_bounds` and
  `Papers.arxiv_2603_19212.poisson_term_critical_window_asymp`: two-sided Stirling comparisons
  for `λ^v / v!`.

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`):
- Section 5 (`\label{poisson key identity}`, Claim 2, regimes `(i)`–`(v)`):
  `poissonWeightedSum_eq`, `halvingStep_bounds`,
  `halvingSeq_poisson_le`, `poissonWeightedSum_regime_i`, `poissonWeightedSum_regime_ii`,
  `poissonWeightedSum_regime_iii`, `poissonWeightedSum_regime_iv`, `poissonWeightedSum_regime_v`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_19212

open Filter Finset
open scoped Asymptotics Topology

/-! ### Elementary Helpers -/

private lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring

private lemma inv_log_four_bounds :
    (71 / 100 : ℝ) < 1 / Real.log 4 ∧ 1 / Real.log 4 < (73 / 100 : ℝ) := by
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have h4pos : 0 < Real.log 4 := by linarith [log_four_eq]
  exact ⟨(lt_div_iff₀ h4pos).mpr (by linarith [log_four_eq]),
    (div_lt_iff₀ h4pos).mpr (by linarith [log_four_eq])⟩

private lemma log_log_gt {a y : ℝ} (hy : Real.exp (Real.exp a) < y) :
    a < Real.log (Real.log y) := by
  have h1 : Real.exp a < Real.log y := by
    have := Real.log_lt_log (Real.exp_pos _) hy; rwa [Real.log_exp] at this
  have h2 := Real.log_lt_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2

private lemma thresholdIdx_bounds {y : ℝ} (hL : 4 ≤ Real.log (Real.log y)) :
    let L := Real.log (Real.log y); let v := thresholdIdx y
    L / Real.log 2 - 1 < (v : ℝ) ∧ (v : ℝ) ≤ L / Real.log 2 ∧
      L ≤ (v : ℝ) ∧ (v : ℝ) + 1 ≤ 2 * L ∧ 1 ≤ v := by
  intro L v
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2lo := Real.log_two_gt_d9; have h2hi := Real.log_two_lt_d9
  have hv_le : (v : ℝ) ≤ L / Real.log 2 := by
    dsimp only [v]; rw [thresholdIdx_def]; exact Nat.floor_le (by positivity)
  have hv_gt : L / Real.log 2 - 1 < (v : ℝ) := by
    dsimp only [v]; rw [thresholdIdx_def]; linarith [Nat.lt_floor_add_one (L / Real.log 2)]
  have hlo : (4 / 3) * L ≤ L / Real.log 2 := (le_div_iff₀ hlog2).mpr (by nlinarith)
  have hhi : L / Real.log 2 ≤ (3 / 2) * L := (div_le_iff₀ hlog2).mpr (by nlinarith)
  have hLv : L ≤ (v : ℝ) := by linarith
  exact ⟨hv_gt, hv_le, hLv, by linarith, by exact_mod_cast (by linarith : (1 : ℝ) ≤ (v : ℝ))⟩

private lemma quad_le_exp {x : ℝ} (hx : 0 ≤ x) : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hx 3

private lemma log_div_ge_half {lam v : ℝ} (hv : 0 < v) (hvl : v ≤ lam)
    (hfrac : (lam - v) / v ≤ 1 / 10) : (lam - v) / (2 * v) ≤ Real.log (lam / v) := by
  set u := (lam - v) / v
  have hu_nn : 0 ≤ u := div_nonneg (by linarith) hv.le
  have h1u : 1 + u = lam / v := by dsimp only [u]; field_simp [hv.ne']; ring
  have htay := (abs_le.mp (abs_log_one_add_sub_le (by rw [abs_of_nonneg hu_nn]; linarith))).1
  rw [h1u, abs_of_nonneg hu_nn] at htay
  rw [show (lam - v) / (2 * v) = u / 2 by dsimp only [u]; ring]; nlinarith

private lemma poisson_sum_Icc_le_exp {lam : ℝ} (hlam : 0 ≤ lam) (v : ℕ) :
    ∑ k ∈ Finset.Icc 1 v, lam ^ k / (k.factorial : ℝ) ≤ Real.exp lam :=
  (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Icc 1 v) (t := Finset.range (v + 1))
    (fun _ hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
    (fun _ _ _ ↦ by positivity)).trans (Real.sum_le_exp_of_nonneg hlam (v + 1))

private lemma poisson_term_mono {lam : ℝ} {a b : ℕ} (hlam : 0 ≤ lam) (hab : a ≤ b)
    (hb : (b : ℝ) ≤ lam) : lam ^ a / (a.factorial : ℝ) ≤ lam ^ b / (b.factorial : ℝ) := by
  induction b with
  | zero => simp [Nat.le_zero.mp hab]
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · refine (ih (Nat.lt_succ_iff.mp hlt) (by push_cast at hb; linarith)).trans ?_
      rw [pow_succ, Nat.factorial_succ]; push_cast
      have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
      rw [div_le_div_iff₀ hfac (mul_pos (by positivity) hfac)]
      have h1 := mul_le_mul_of_nonneg_left (by push_cast at hb; linarith :
        (m : ℝ) + 1 ≤ lam) (pow_nonneg hlam m)
      linarith [mul_le_mul_of_nonneg_right h1 hfac.le]

private lemma factorial_div_le_pow (v j : ℕ) (hj : j ≤ v) :
    (v.factorial : ℝ) / ((v - j).factorial : ℝ) ≤ (v : ℝ) ^ j := by
  induction j with
  | zero => simp [div_self (by positivity : (v.factorial : ℝ) ≠ 0)]
  | succ m ih =>
    have hfac : ((v - m).factorial : ℝ) =
        (((v - (m + 1) : ℕ) : ℝ) + 1) * ((v - (m + 1)).factorial : ℝ) := by
      rw [show v - m = (v - (m + 1)) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hrew : (v.factorial : ℝ) / ((v - (m + 1)).factorial : ℝ) =
        ((v.factorial : ℝ) / ((v - m).factorial : ℝ)) * (((v - (m + 1) : ℕ) : ℝ) + 1) := by
      rw [hfac]; field_simp [(by positivity : ((v - (m + 1)).factorial : ℝ) ≠ 0)]
    rw [hrew, pow_succ]
    exact mul_le_mul (ih (by omega)) (by exact_mod_cast (by omega : v - (m + 1) + 1 ≤ v))
      (by positivity) (by positivity)

private lemma factorial_div_ge_pow_sub (k x : ℕ) (hx : x ≤ k) :
    ((k - x : ℕ) : ℝ) ^ x ≤ (k.factorial : ℝ) / ((k - x).factorial : ℝ) := by
  suffices ∀ m ≤ x, ((k - x : ℕ) : ℝ) ^ m ≤ (k.factorial : ℝ) / ((k - m).factorial : ℝ) from
    this x le_rfl
  intro m hm; induction m with
  | zero => simp [div_self (by positivity : (k.factorial : ℝ) ≠ 0)]
  | succ r ih =>
    have hfac : ((k - r).factorial : ℝ) =
        (((k - (r + 1) : ℕ) : ℝ) + 1) * ((k - (r + 1)).factorial : ℝ) := by
      rw [show k - r = (k - (r + 1)) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hrew : (k.factorial : ℝ) / ((k - (r + 1)).factorial : ℝ) =
        ((k.factorial : ℝ) / ((k - r).factorial : ℝ)) * (((k - (r + 1) : ℕ) : ℝ) + 1) := by
      rw [hfac]; field_simp [(by positivity : ((k - (r + 1)).factorial : ℝ) ≠ 0)]
    rw [hrew, pow_succ]
    exact mul_le_mul (ih (by omega)) (by exact_mod_cast (by omega : k - x ≤ k - (r + 1) + 1))
      (by positivity) (by positivity)

private lemma sum_arith_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * r ^ j ≤ 1 / (1 - r) ^ 2 := by
  have hid : (1 - r) * (∑ j ∈ Finset.range n, ((j : ℝ) + 1) * r ^ j) =
      (∑ j ∈ Finset.range n, r ^ j) - (n : ℝ) * r ^ n := by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hgeom : ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) := by
    rw [geom_sum_eq hr1.ne, show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
      field_simp [sub_ne_zero.mpr hr1.ne, sub_ne_zero.mpr hr1.ne']; ring]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) (by linarith)
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have h1 : (1 - r) * (∑ j ∈ Finset.range n, ((j : ℝ) + 1) * r ^ j) ≤ 1 / (1 - r) := by
    linarith [show (0 : ℝ) ≤ (n : ℝ) * r ^ n by positivity]
  rw [le_div_iff₀ (pow_pos hpos 2)]; nlinarith [(le_div_iff₀ hpos).mp h1]

/-- Explicit two-sided Stirling bounds for `λ^v / v!` in exponential-logarithmic form. -/
lemma poisson_term_stirling_bounds {lam : ℝ} {v : ℕ} (hlam : 0 < lam) (hv : 1 ≤ v) :
    (Real.exp (-(1 / 12 : ℝ)) / Real.sqrt (2 * Real.pi * (v : ℝ))) *
        Real.exp ((v : ℝ) + (v : ℝ) * Real.log (lam / (v : ℝ))) ≤
      lam ^ v / (v.factorial : ℝ) ∧
    lam ^ v / (v.factorial : ℝ) ≤
      (1 / Real.sqrt (2 * Real.pi * (v : ℝ))) *
        Real.exp ((v : ℝ) + (v : ℝ) * Real.log (lam / (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
  have hpow_eq : (Real.exp 1 * lam / (v : ℝ)) ^ v =
      Real.exp ((v : ℝ) + (v : ℝ) * Real.log (lam / (v : ℝ))) := by
    rw [← Real.exp_log (pow_pos (by positivity : 0 < Real.exp 1 * lam / (v : ℝ)) v),
      Real.log_pow, show Real.exp 1 * lam / (v : ℝ) = Real.exp 1 * (lam / (v : ℝ)) by ring,
      Real.log_mul (Real.exp_pos 1).ne' (div_pos hlam hv_pos).ne', Real.log_exp]
    congr 1; ring
  have hrew : ∀ c : ℝ, 0 < c →
      lam ^ v / (Real.sqrt (2 * Real.pi * (v : ℝ)) * ((v : ℝ) / Real.exp 1) ^ v * c) =
        (1 / (c * Real.sqrt (2 * Real.pi * (v : ℝ)))) * (Real.exp 1 * lam / (v : ℝ)) ^ v := by
    intro c hc; rw [div_pow, div_pow]
    field_simp [hc.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * (v : ℝ))).ne',
      (pow_pos hv_pos v).ne', (pow_pos (Real.exp_pos 1) v).ne']; ring
  constructor
  · have hv1_r : (1 : ℝ) ≤ (v : ℝ) := Nat.one_le_cast.mpr hv
    have hexp_12 : Real.exp (1 / (12 * (v : ℝ))) ≤ Real.exp (1 / 12) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    have h1 := div_le_div_of_nonneg_left (pow_nonneg hlam.le v) (by positivity)
      ((factorial_le_stirling_mul_exp hv).trans (mul_le_mul_of_nonneg_left hexp_12 (by positivity)))
    rw [hrew (Real.exp (1 / 12)) (Real.exp_pos _), hpow_eq] at h1
    refine (le_of_eq ?_).trans h1
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos (1 / 12 : ℝ)).ne',
      (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * (v : ℝ))).ne']
  · have h1 := div_le_div_of_nonneg_left (pow_nonneg hlam.le v) (by positivity)
      (Stirling.le_factorial_stirling v)
    have hrew1 := hrew 1 one_pos; simp only [mul_one, one_mul] at hrew1
    rwa [hrew1, hpow_eq] at h1

/-- Consequence of Lemma 5.1 at `z = 0`: for large `λ`, `∑_{k=1}^{⌊λ⌋} λ^k / k! ≥ (1/4) e^λ`. -/
private lemma poisson_partial_sum_lower_half :
    ∃ Λ₀ : ℝ, 4 ≤ Λ₀ ∧ ∀ {lam : ℝ}, Λ₀ ≤ lam →
      (1 / 4) * Real.exp lam ≤ ∑ k ∈ Finset.Icc 1 ⌊lam⌋₊, lam ^ k / (k.factorial : ℝ) := by
  have heq := poisson_saddlepoint_isEquivalent
    (Asymptotics.isLittleO_const_left.mpr (Or.inl rfl) :
      (fun _ : ℝ ↦ (0 : ℝ)) =o[atTop] fun lam : ℝ ↦ lam ^ ((2 : ℝ) / 3))
  obtain ⟨Λ₁, hΛ₁⟩ := Filter.eventually_atTop.mp (heq.bound (by norm_num : (0 : ℝ) < 1 / 4))
  refine ⟨max 4 Λ₁, le_max_left _ _, fun {lam} hlam ↦ ?_⟩
  have hlam4 : 4 ≤ lam := (le_max_left _ _).trans hlam
  have hbd := hΛ₁ lam ((le_max_right _ _).trans hlam)
  simp only [Pi.sub_apply, add_zero, zero_div, integral_gaussian_Iic_zero, Real.norm_eq_abs] at hbd
  have hrhs_eq : (Real.exp lam / Real.sqrt (2 * Real.pi)) * (Real.sqrt (2 * Real.pi) / 2) =
      Real.exp lam / 2 := by
    field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne']
  rw [hrhs_eq, abs_of_pos (by positivity : 0 < Real.exp lam / 2)] at hbd
  have hlo := (abs_le.mp hbd).1
  have hsplit : ∑ k ∈ Finset.range (⌊lam⌋₊ + 1), lam ^ k / (k.factorial : ℝ) =
      1 + ∑ k ∈ Finset.Icc 1 ⌊lam⌋₊, lam ^ k / (k.factorial : ℝ) := by
    have hEq : Finset.range (⌊lam⌋₊ + 1) = insert 0 (Finset.Icc 1 ⌊lam⌋₊) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hEq, Finset.sum_insert (by simp), pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  have hexp8 : (8 : ℝ) ≤ Real.exp lam := by
    have := quad_le_exp (by linarith : 0 ≤ lam); nlinarith
  linarith

/-! ### Key Algebraic Identity -/

/-- Exact algebraic identity rewriting the weighted Poisson sum
in terms of the unweighted partial sum and the boundary term `λ^v / v!`. -/
theorem poissonWeightedSum_eq (lam : ℝ) {v : ℕ} (hv : 1 ≤ v) :
    poissonWeightedSum lam v =
      ((v : ℝ) - lam + 1) / (v : ℝ) * (∑ k ∈ Finset.Icc 1 v, lam ^ k / (k.factorial : ℝ)) +
        (lam / (v : ℝ)) * (lam ^ v / (v.factorial : ℝ) - 1) := by
  have hv_ne : (v : ℝ) ≠ 0 := by positivity
  have hsplit : poissonWeightedSum lam v =
      (1 + 1 / (v : ℝ)) * (∑ k ∈ Finset.Icc 1 v, lam ^ k / (k.factorial : ℝ)) -
        (1 / (v : ℝ)) * (∑ k ∈ Finset.Icc 1 v, (k : ℝ) * (lam ^ k / (k.factorial : ℝ))) := by
    rw [poissonWeightedSum_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Nat.cast_add, Nat.cast_sub (Finset.mem_Icc.mp hk).2, Nat.cast_one]; field_simp [hv_ne]; ring
  have hk_sum : ∑ k ∈ Finset.Icc 1 v, (k : ℝ) * (lam ^ k / (k.factorial : ℝ)) =
      lam * (1 + (∑ k ∈ Finset.Icc 1 v, lam ^ k / (k.factorial : ℝ)) -
        lam ^ v / (v.factorial : ℝ)) := by
    have hshift : ∑ k ∈ Finset.Icc 1 v, (k : ℝ) * (lam ^ k / (k.factorial : ℝ)) =
        lam * ∑ j ∈ Finset.range v, lam ^ j / (j.factorial : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (· - 1)
        (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
        (fun a ha b hb h ↦ by
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega)
        (fun j hj ↦ by
          simp only [Finset.mem_coe, Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, hj⟩),
            Nat.add_sub_cancel j 1⟩)
        (fun k hk ↦ by
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := (Finset.mem_Icc.mp hk).1; omega⟩
          simp only [Nat.add_sub_cancel, pow_succ, Nat.factorial_succ]; push_cast
          field_simp [(by positivity : ((m : ℝ) + 1) ≠ 0)])
    have h1 := Finset.sum_range_succ (fun j ↦ lam ^ j / (j.factorial : ℝ)) v
    have h2 : ∑ j ∈ Finset.range (v + 1), lam ^ j / (j.factorial : ℝ) =
        1 + ∑ k ∈ Finset.Icc 1 v, lam ^ k / (k.factorial : ℝ) := by
      have hEq : Finset.range (v + 1) = insert 0 (Finset.Icc 1 v) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hEq, Finset.sum_insert (by simp), pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [hshift]; congr 1; linarith
  rw [hsplit, hk_sum]; field_simp [hv_ne]; ring

/-! ### Regimes (i), (ii), and (v) of Section 5 -/

/-- **Regime (i)** of Section 5: uniformly for `δ ∈ [c, 1 / log 4 - ε]`,
`poissonWeightedSum λ v ≍_{c, ε} exp λ`. -/
theorem poissonWeightedSum_regime_i {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ y₀ C₁ C₂ : ℝ, Real.exp (Real.exp 1) < y₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {y δ : ℝ}, y₀ < y → c ≤ δ → δ ≤ 1 / Real.log 4 - ε →
        C₁ * Real.exp (poissonParam δ y) ≤
            poissonWeightedSum (poissonParam δ y) (thresholdIdx y) ∧
          poissonWeightedSum (poissonParam δ y) (thresholdIdx y) ≤
            C₂ * Real.exp (poissonParam δ y) := by
  obtain ⟨Λ₀, _, hhalf⟩ := poisson_partial_sum_lower_half
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C₁ := ε * Real.log 2 / 8
  have hC₁_pos : 0 < C₁ := by positivity
  have hc2 : 0 < 2 * c := by positivity
  let L₀ := max (max 4 (1 / ε)) (max (Λ₀ / (2 * c)) (Real.log (1 / C₁) / (2 * c) + 1))
  have hL₀4 : 4 ≤ L₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨Real.exp (Real.exp L₀), C₁, 1,
    Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by linarith)), hC₁_pos, one_pos,
    fun {y δ} hy hcδ hδε ↦ ?_⟩
  set L := Real.log (Real.log y)
  have hL_gt : L₀ < L := log_log_gt hy
  have hL_pos : 0 < L := by linarith
  have ⟨hv_gt, hv_le, _, _, hv1⟩ := thresholdIdx_bounds (by linarith : 4 ≤ L)
  set lam := poissonParam δ y; set v := thresholdIdx y
  have hlam_eq : lam = 2 * δ * L := poissonParam_def δ y
  have hδ_pos : 0 < δ := by linarith
  have hlam_pos : 0 < lam := by rw [hlam_eq]; positivity
  have hlam_ge : Λ₀ ≤ lam := by
    have h1 := (div_le_iff₀ hc2).mp (((le_max_left _ _).trans (le_max_right _ _)).trans hL_gt.le)
    rw [hlam_eq]; nlinarith
  have hεL : 1 ≤ ε * L := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp (((le_max_right _ _).trans (le_max_left _ _)).trans hL_gt.le)
  have hdiff_ge : ε * L ≤ (v : ℝ) - lam := by
    have h2 : 1 / Real.log 2 = 2 * (1 / Real.log 4) := by rw [log_four_eq]; field_simp [hlog2.ne']
    have h3 : 2 * ε * L ≤ L / Real.log 2 - 2 * δ * L := by
      rw [show L / Real.log 2 - 2 * δ * L = (1 / Real.log 2 - 2 * δ) * L by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) hL_pos.le
    rw [hlam_eq]; linarith
  have hv_gt_lam : lam < (v : ℝ) := by linarith [mul_pos hε hL_pos]
  have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
  constructor
  · rw [poissonWeightedSum_eq lam hv1]
    have hsum_ge : (1 / 4) * Real.exp lam ≤ ∑ k ∈ Finset.Icc 1 v, lam ^ k / (k.factorial : ℝ) :=
      (hhalf hlam_ge).trans (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Icc 1 ⌊lam⌋₊)
        (fun k hk ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
          (Finset.mem_Icc.mp hk).2.trans (Nat.floor_le_of_le hv_gt_lam.le)⟩)
        (fun _ _ _ ↦ by positivity))
    have hcoef : ε * Real.log 2 ≤ ((v : ℝ) - lam + 1) / (v : ℝ) := by
      rw [le_div_iff₀ hv_pos]
      have h1 := mul_le_mul_of_nonneg_left hv_le (by positivity : 0 ≤ ε * Real.log 2)
      rw [show ε * Real.log 2 * (L / Real.log 2) = ε * L by field_simp [hlog2.ne']] at h1
      linarith
    have hterm1 : (2 * C₁) * Real.exp lam ≤
        ((v : ℝ) - lam + 1) / (v : ℝ) * (∑ k ∈ Finset.Icc 1 v, lam ^ k / (k.factorial : ℝ)) :=
      (by dsimp only [C₁]; ring :
        (2 * C₁) * Real.exp lam = (ε * Real.log 2) * ((1 / 4) * Real.exp lam)).trans_le
        (mul_le_mul hcoef hsum_ge (by positivity) (by positivity))
    have hterm2 : -1 ≤ (lam / (v : ℝ)) * (lam ^ v / (v.factorial : ℝ) - 1) := by
      have hlv : lam / (v : ℝ) ≤ 1 := (div_le_one hv_pos).mpr hv_gt_lam.le
      nlinarith [div_nonneg hlam_pos.le hv_pos.le,
        (by positivity : 0 ≤ lam ^ v / (v.factorial : ℝ))]
    have hexp_ge : 1 ≤ C₁ * Real.exp lam := by
      have h1 : Real.log (1 / C₁) / (2 * c) ≤ L := by
        have := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_gt.le; linarith
      have h2 : Real.log (1 / C₁) ≤ 2 * c * L := by
        rw [mul_comm (2 * c)]; exact (div_le_iff₀ hc2).mp h1
      have h3 : 1 / C₁ ≤ Real.exp lam := by
        rw [← Real.exp_log (div_pos one_pos hC₁_pos)]
        exact Real.exp_le_exp.mpr (by rw [hlam_eq]; nlinarith)
      exact ((div_le_iff₀ hC₁_pos).mp h3).trans_eq (mul_comm _ _)
    linarith
  · rw [one_mul, poissonWeightedSum_def]
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (poisson_sum_Icc_le_exp hlam_pos.le v)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hle1 : (((v - k + 1 : ℕ) : ℝ)) / (v : ℝ) ≤ 1 := by
      rw [div_le_one hv_pos]; exact_mod_cast (by omega : v - k + 1 ≤ v)
    simpa using mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ lam ^ k / (k.factorial : ℝ))

/-- **Regime (ii)** of Section 5: uniformly for `δ ∈ [1 / log 4 + ε, 1]`,
`poissonWeightedSum λ v ≍_ε λ^v / (v + 1)!`. -/
theorem poissonWeightedSum_regime_ii {ε : ℝ} (hε : 0 < ε) :
    ∃ y₀ C₁ C₂ : ℝ, Real.exp (Real.exp 1) < y₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {y δ : ℝ}, y₀ < y → 1 / Real.log 4 + ε ≤ δ → δ ≤ 1 →
        let lam := poissonParam δ y
        let v := thresholdIdx y
        C₁ * (lam ^ v / ((v + 1).factorial : ℝ)) ≤ poissonWeightedSum lam v ∧
          poissonWeightedSum lam v ≤ C₂ * (lam ^ v / ((v + 1).factorial : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let C₂ := 2 * (1 + ε) ^ 2 / ε ^ 2
  refine ⟨Real.exp (Real.exp 4), 1, C₂,
    Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by norm_num)), one_pos, by positivity,
    fun {y δ} hy hδε _ ↦ ?_⟩
  set L := Real.log (Real.log y)
  have hL_gt : (4 : ℝ) < L := log_log_gt hy
  have hL_pos : 0 < L := by linarith
  have ⟨_, hv_le, _, _, hv1⟩ := thresholdIdx_bounds hL_gt.le
  set lam := poissonParam δ y; set v := thresholdIdx y
  have hlam_eq : lam = 2 * δ * L := poissonParam_def δ y
  have hδ_pos : 0 < δ := by linarith [div_pos one_pos hlog4]
  have hlam_pos : 0 < lam := by rw [hlam_eq]; positivity
  have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
  have hav_eq : (lam ^ v / (v.factorial : ℝ)) * (1 / (v : ℝ)) =
      (((v : ℝ) + 1) / (v : ℝ)) * (lam ^ v / ((v + 1).factorial : ℝ)) := by
    rw [Nat.factorial_succ]; push_cast
    field_simp [hv_pos.ne', (by positivity : (v.factorial : ℝ) ≠ 0),
      (by positivity : ((v : ℝ) + 1) ≠ 0)]
  constructor
  · rw [one_mul, poissonWeightedSum_def]
    have hsingle := Finset.single_le_sum (f := fun k ↦ (lam ^ k / (k.factorial : ℝ)) *
      ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ))) (fun _ _ ↦ by positivity) (Finset.right_mem_Icc.mpr hv1)
    simp only [Nat.sub_self, zero_add, Nat.cast_one] at hsingle
    rw [hav_eq] at hsingle
    have hge1 : 1 ≤ ((v : ℝ) + 1) / (v : ℝ) := by rw [one_le_div hv_pos]; linarith
    exact ((one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right hge1 (by positivity))).trans hsingle
  · set r := (v : ℝ) / lam
    have hr_le : r ≤ 1 / (1 + ε) := by
      have h1 : (v : ℝ) / (2 * δ * L) ≤ (L / Real.log 2) / (2 * δ * L) :=
        div_le_div_of_nonneg_right hv_le (by positivity)
      have h2 : (L / Real.log 2) / (2 * δ * L) = 1 / (δ * Real.log 4) := by
        rw [log_four_eq]; field_simp [hlog2.ne', hL_pos.ne', hδ_pos.ne']
      have h3 : 1 + ε ≤ δ * Real.log 4 := by
        have h4 := mul_le_mul_of_nonneg_right hδε hlog4.le
        rw [add_mul, one_div_mul_cancel hlog4.ne'] at h4
        nlinarith [log_four_eq, Real.log_two_gt_d9]
      dsimp only [r]; rw [hlam_eq]
      exact h1.trans (h2.le.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) h3))
    have hr1 : r < 1 := hr_le.trans_lt (by rw [div_lt_one (by positivity)]; linarith)
    have hreindex : poissonWeightedSum lam v =
        ((lam ^ v / (v.factorial : ℝ)) * (1 / (v : ℝ))) *
          ∑ j ∈ Finset.range v, ((j : ℝ) + 1) *
            ((v.factorial : ℝ) / ((v - j).factorial : ℝ) / lam ^ j) := by
      rw [poissonWeightedSum_def, Finset.mul_sum]
      refine Finset.sum_nbij (fun k ↦ v - k)
        (fun k hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
        (fun a ha b hb h ↦ by
          simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega)
        (fun j hj ↦ by
          simp only [Finset.mem_coe, Finset.mem_range] at hj
          exact ⟨v - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le v j⟩),
            Nat.sub_sub_self hj.le⟩)
        (fun k hk ↦ by
          have hkv : k ≤ v := (Finset.mem_Icc.mp hk).2
          rw [Nat.sub_sub_self hkv,
            show lam ^ v = lam ^ k * lam ^ (v - k) by rw [← pow_add, Nat.add_sub_of_le hkv],
            Nat.cast_add, Nat.cast_one]
          field_simp [hv_pos.ne', (by positivity : (k.factorial : ℝ) ≠ 0),
            (by positivity : (v.factorial : ℝ) ≠ 0), (pow_pos hlam_pos (v - k)).ne'])
    rw [hreindex, hav_eq]
    have hsum_le : ∑ j ∈ Finset.range v, ((j : ℝ) + 1) *
        ((v.factorial : ℝ) / ((v - j).factorial : ℝ) / lam ^ j) ≤ (1 + ε) ^ 2 / ε ^ 2 := by
      calc _ ≤ ∑ j ∈ Finset.range v, ((j : ℝ) + 1) * r ^ j := Finset.sum_le_sum fun j hj ↦ by
              rw [show r ^ j = (v : ℝ) ^ j / lam ^ j by dsimp only [r]; rw [div_pow]]
              exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (factorial_div_le_pow v j (Finset.mem_range.mp hj).le) (by positivity))
                (by positivity)
        _ ≤ 1 / (1 - r) ^ 2 := sum_arith_geom_le (by positivity) hr1 v
        _ ≤ 1 / (1 - 1 / (1 + ε)) ^ 2 := by
            have hden : 0 < 1 - 1 / (1 + ε) := by rw [sub_pos, div_lt_one (by positivity)]; linarith
            exact div_le_div_of_nonneg_left zero_le_one (pow_pos hden 2)
              (pow_le_pow_left₀ hden.le (by linarith) 2)
        _ = (1 + ε) ^ 2 / ε ^ 2 := by field_simp [(by positivity : (1 + ε) ≠ 0), hε.ne']; ring
    have hv_ratio : ((v : ℝ) + 1) / (v : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hv_pos]; have : (1 : ℝ) ≤ (v : ℝ) := Nat.one_le_cast.mpr hv1; linarith
    calc (((v : ℝ) + 1) / (v : ℝ)) * (lam ^ v / ((v + 1).factorial : ℝ)) * _
        ≤ 2 * (lam ^ v / ((v + 1).factorial : ℝ)) * ((1 + ε) ^ 2 / ε ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hv_ratio (by positivity)) hsum_le
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = C₂ * (lam ^ v / ((v + 1).factorial : ℝ)) := by dsimp only [C₂]; ring

/-! ### Halving-Step Construction and Regime (v) -/

private lemma exists_halving_step {lam : ℝ} {k : ℕ} (hlam : 2 ≤ lam) (hk1 : 1 ≤ k)
    (hklam : (k : ℝ) ≤ lam) :
    ∃ n : ℕ, n ≤ k ∧
      lam ^ (k - n) / ((k - n).factorial : ℝ) ≤ (1 / 2) * (lam ^ k / (k.factorial : ℝ)) := by
  refine ⟨k, le_rfl, ?_⟩
  have h1 := poisson_term_mono (by linarith) hk1 hklam
  simp only [Nat.sub_self, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, div_one] at h1 ⊢
  linarith

/-- The paper's halving step `h_k = min {n ≤ k : λ^{k-n}/(k-n)! ≤ (1/2) λ^k/k!}`. -/
noncomputable def halvingStep (lam : ℝ) (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, n ≤ k ∧
      lam ^ (k - n) / ((k - n).factorial : ℝ) ≤ (1 / 2) * (lam ^ k / (k.factorial : ℝ))
    then Nat.find h else 1

/-- Specification of `halvingStep`: for `2 ≤ lam` and `1 ≤ k ≤ lam`, `halvingStep lam k` is the
least positive integer `h ≤ k` with `lam^(k - h) / (k - h)! ≤ (1 / 2) * (lam^k / k!)`. -/
lemma halvingStep_spec {lam : ℝ} {k : ℕ} (hlam : 2 ≤ lam) (hk1 : 1 ≤ k)
    (hklam : (k : ℝ) ≤ lam) :
    halvingStep lam k ≤ k ∧ 1 ≤ halvingStep lam k ∧
      lam ^ (k - halvingStep lam k) / ((k - halvingStep lam k).factorial : ℝ) ≤
        (1 / 2) * (lam ^ k / (k.factorial : ℝ)) ∧
      ∀ n < halvingStep lam k,
        (1 / 2) * (lam ^ k / (k.factorial : ℝ)) < lam ^ (k - n) / ((k - n).factorial : ℝ) := by
  classical
  have hex := exists_halving_step hlam hk1 hklam
  have heq : halvingStep lam k = Nat.find hex := by
    unfold halvingStep; split_ifs with h
    · rfl
    · exact absurd hex h
  rw [heq]; have hspec := Nat.find_spec hex
  have hmin : ∀ n < Nat.find hex,
      (1 / 2) * (lam ^ k / (k.factorial : ℝ)) < lam ^ (k - n) / ((k - n).factorial : ℝ) := by
    intro n hn; by_contra hle; push Not at hle
    exact Nat.find_min hex hn ⟨hn.le.trans hspec.1, hle⟩
  have hpos : 1 ≤ Nat.find hex := by
    by_contra h0; have hz : Nat.find hex = 0 := by omega
    have hbad := hspec.2; rw [hz, Nat.sub_zero] at hbad
    linarith [show (0 : ℝ) < lam ^ k / (k.factorial : ℝ) by positivity]
  exact ⟨hspec.1, hpos, hspec.2, hmin⟩

/-- **Claim 1 of Section 5 (regime (v))**: for `k ∈ (v/100, v]` in
regime (v), `(1 / 100) / log(λ/k) ≤ h_k ≤ 10 / log(λ/k)`. -/
theorem halvingStep_bounds {lam : ℝ} {v k : ℕ} (hlam : 10 ^ 6 ≤ lam)
    (hlo : Real.sqrt lam ≤ lam - (v : ℝ)) (hhi : lam - (v : ℝ) ≤ (1 / 20) * lam)
    (hk_lo : v / 100 < k) (hk_hi : k ≤ v) :
    (1 / 100) / Real.log (lam / (k : ℝ)) ≤ (halvingStep lam k : ℝ) ∧
      (halvingStep lam k : ℝ) ≤ 10 / Real.log (lam / (k : ℝ)) := by
  have hlam_pos : 0 < lam := by linarith
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hsq1000 : 1000 ≤ Real.sqrt lam := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]; exact Real.sqrt_le_sqrt (by linarith)
  have hv_ge : (19 / 20) * lam ≤ (v : ℝ) := by linarith
  have hv_lt : (v : ℝ) < lam := by linarith
  have hv_pos : (0 : ℝ) < (v : ℝ) := by linarith
  have hθ_pos : 0 < lam - (v : ℝ) := by linarith
  have hk_ge_lam : lam / 200 ≤ (k : ℝ) := by
    have h1 : (v : ℝ) < (((v / 100 : ℕ) : ℝ) + 1) * 100 := by
      exact_mod_cast (by omega : v < (v / 100 + 1) * 100)
    have h2 : ((v / 100 : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : v / 100 + 1 ≤ k)
    linarith
  have hk1 : 1 ≤ k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_lt_lam : (k : ℝ) < lam := lt_of_le_of_lt (by exact_mod_cast hk_hi) hv_lt
  have hlog_pos : 0 < Real.log (lam / (k : ℝ)) := Real.log_pos ((one_lt_div hk_pos).mpr hk_lt_lam)
  have ⟨hh_lek, hh_ge1, hhalve, hh_min⟩ := halvingStep_spec (by linarith) hk1 hk_lt_lam.le
  constructor
  · set x := ⌊(1 / 100 : ℝ) / Real.log (lam / (k : ℝ))⌋₊
    by_cases hx0 : x = 0
    · have hlt := Nat.lt_floor_add_one ((1 / 100 : ℝ) / Real.log (lam / (k : ℝ)))
      have hlt1 : (1 / 100 : ℝ) / Real.log (lam / (k : ℝ)) < 1 := by
        change _ < (x : ℝ) + 1 at hlt
        rw [hx0, Nat.cast_zero, zero_add] at hlt
        exact hlt
      exact hlt1.le.trans (Nat.one_le_cast.mpr hh_ge1)
    · have hlog_v_ge := log_div_ge_half hv_pos hv_lt.le ((div_le_iff₀ hv_pos).mpr (by linarith))
      have hlog_v : Real.log (lam / (v : ℝ)) ≤ Real.log (lam / (k : ℝ)) :=
        Real.log_le_log (div_pos hlam_pos hv_pos)
          (div_le_div_of_nonneg_left hlam_pos.le hk_pos (by exact_mod_cast hk_hi))
      have hx_le_real : (x : ℝ) ≤ (1 / 100) / Real.log (lam / (k : ℝ)) :=
        Nat.floor_le (by positivity)
      have hx_le_sq : (x : ℝ) ≤ (1 / 50) * Real.sqrt lam := by
        calc (x : ℝ) ≤ (1 / 100) / ((lam - (v : ℝ)) / (2 * (v : ℝ))) :=
              hx_le_real.trans (div_le_div_of_nonneg_left (by norm_num)
                (div_pos hθ_pos (by positivity)) (hlog_v_ge.trans hlog_v))
          _ = (1 / 50) * (v : ℝ) / (lam - (v : ℝ)) := by field_simp [hv_pos.ne', hθ_pos.ne']; ring
          _ ≤ (1 / 50) * lam / Real.sqrt lam := by rw [div_le_div_iff₀ hθ_pos hsq_pos]; nlinarith
          _ = (1 / 50) * Real.sqrt lam := by field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hlam_pos.le]
      have hxk_le : (x : ℝ) / (k : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hk_pos]; nlinarith [Real.sq_sqrt hlam_pos.le]
      have hx_lt_k : x < k := by
        exact_mod_cast (by linarith [(div_le_iff₀ hk_pos).mp hxk_le] : (x : ℝ) < (k : ℝ))
      have hratio_lt2 : lam ^ x * (((k - x).factorial : ℝ) / (k.factorial : ℝ)) < 2 := by
        have h1mx : (0 : ℝ) < 1 - (x : ℝ) / (k : ℝ) := by linarith
        have hkx_eq : ((k - x : ℕ) : ℝ) = (k : ℝ) * (1 - (x : ℝ) / (k : ℝ)) := by
          rw [Nat.cast_sub hx_lt_k.le]; field_simp [hk_pos.ne']
        have hinv_fac : ((k - x).factorial : ℝ) / (k.factorial : ℝ) ≤
            1 / ((k : ℝ) ^ x * (1 - (x : ℝ) / (k : ℝ)) ^ x) := by
          rw [← mul_pow, ← hkx_eq]
          simpa [one_div_div] using div_le_div_of_nonneg_left zero_le_one
            (pow_pos (by rw [hkx_eq]; positivity) x) (factorial_div_ge_pow_sub k x hx_lt_k.le)
        have hbd1 : lam ^ x * (((k - x).factorial : ℝ) / (k.factorial : ℝ)) ≤
            Real.exp ((x : ℝ) * Real.log (lam / (k : ℝ)) -
              (x : ℝ) * Real.log (1 - (x : ℝ) / (k : ℝ))) := by
          calc _ ≤ lam ^ x * (1 / ((k : ℝ) ^ x * (1 - (x : ℝ) / (k : ℝ)) ^ x)) := by gcongr
            _ = (lam / (k : ℝ)) ^ x / (1 - (x : ℝ) / (k : ℝ)) ^ x := by rw [div_pow]; ring
            _ = _ := by
                rw [Real.exp_sub, mul_comm (x : ℝ), Real.exp_mul,
                  Real.exp_log (div_pos hlam_pos hk_pos), mul_comm (x : ℝ), Real.exp_mul,
                  Real.exp_log h1mx, Real.rpow_natCast, Real.rpow_natCast]
        have hpart1 : (x : ℝ) * Real.log (lam / (k : ℝ)) ≤ 1 / 100 :=
          (le_div_iff₀ hlog_pos).mp hx_le_real
        have hneg_log : -Real.log (1 - (x : ℝ) / (k : ℝ)) ≤ 2 * ((x : ℝ) / (k : ℝ)) := by
          set q := (x : ℝ) / (k : ℝ); have hq : 0 ≤ q := by positivity
          have hlog_bd := (abs_le.mp (abs_log_one_add_sub_le (u := -q)
            (by rw [abs_neg, abs_of_nonneg hq]; exact hxk_le))).1
          rw [abs_neg, abs_of_nonneg hq, neg_sq] at hlog_bd
          rw [show 1 - q = 1 + -q by ring]
          have hq2 : q ^ 2 ≤ (1 / 2) * q := by nlinarith
          have hq3 : q ^ 3 ≤ (1 / 4) * q := by nlinarith
          linarith
        have hpart2 : -((x : ℝ) * Real.log (1 - (x : ℝ) / (k : ℝ))) ≤ 16 / 100 := by
          have h1 : -((x : ℝ) * Real.log (1 - (x : ℝ) / (k : ℝ))) ≤ 2 * (x : ℝ) ^ 2 / (k : ℝ) := by
            have h2 := mul_le_mul_of_nonneg_left hneg_log (Nat.cast_nonneg (α := ℝ) x)
            linarith only [h2, show (x : ℝ) * (2 * ((x : ℝ) / (k : ℝ))) =
              2 * (x : ℝ) ^ 2 / (k : ℝ) by ring]
          have hxsq : (x : ℝ) ^ 2 ≤ (1 / 2500) * lam := by
            have := pow_le_pow_left₀ (by positivity) hx_le_sq 2
            rw [mul_pow, Real.sq_sqrt hlam_pos.le] at this; linarith
          exact h1.trans ((div_le_iff₀ hk_pos).mpr (by nlinarith))
        exact hbd1.trans_lt ((Real.exp_lt_exp.mpr
          (by linarith [Real.log_two_gt_d9] : _ < Real.log 2)).trans_eq (Real.exp_log two_pos))
      have hfail : (1 / 2) * (lam ^ k / (k.factorial : ℝ)) <
          lam ^ (k - x) / ((k - x).factorial : ℝ) := by
        rw [show lam ^ k / (k.factorial : ℝ) = (lam ^ (k - x) / ((k - x).factorial : ℝ)) *
            (lam ^ x * (((k - x).factorial : ℝ) / (k.factorial : ℝ))) by
          rw [show lam ^ k = lam ^ (k - x) * lam ^ x by
            rw [← pow_add, Nat.sub_add_cancel hx_lt_k.le]]
          field_simp [(by positivity : ((k - x).factorial : ℝ) ≠ 0),
            (by positivity : (k.factorial : ℝ) ≠ 0)]]
        nlinarith [show (0 : ℝ) < lam ^ (k - x) / ((k - x).factorial : ℝ) by positivity]
      have hx_lt_h : x < halvingStep lam k := by
        by_contra hle; push Not at hle
        have hmono := poisson_term_mono hlam_pos.le (Nat.sub_le_sub_left hle k)
          ((by exact_mod_cast Nat.sub_le k (halvingStep lam k) :
            ((k - halvingStep lam k : ℕ) : ℝ) ≤ (k : ℝ)).trans hk_lt_lam.le)
        linarith only [hfail, hmono, hhalve]
      have h1 : (1 / 100 : ℝ) / Real.log (lam / (k : ℝ)) < (x : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (x : ℝ) + 1 ≤ (halvingStep lam k : ℝ) := by exact_mod_cast hx_lt_h
      linarith only [h1, h2]
  · set m := ⌊10 / Real.log (lam / (k : ℝ))⌋₊
    by_cases hmk : m ≤ k
    · have hm_gt : 10 / Real.log (lam / (k : ℝ)) - 1 < (m : ℝ) := by
        linarith [Nat.lt_floor_add_one (10 / Real.log (lam / (k : ℝ)))]
      have hpow_le : ((k : ℝ) / lam) ^ m ≤ Real.exp (-10) * (lam / (k : ℝ)) := by
        have h1 : ((k : ℝ) / lam) ^ m = Real.exp (-(m : ℝ) * Real.log (lam / (k : ℝ))) := by
          rw [← Real.exp_log (pow_pos (div_pos hk_pos hlam_pos) m), Real.log_pow,
            Real.log_div hk_pos.ne' hlam_pos.ne', Real.log_div hlam_pos.ne' hk_pos.ne']
          congr 1; ring
        have h2 : Real.exp (-10) * (lam / (k : ℝ)) = Real.exp (-10 + Real.log (lam / (k : ℝ))) := by
          rw [Real.exp_add, Real.exp_log (div_pos hlam_pos hk_pos)]
        rw [h1, h2]; apply Real.exp_le_exp.mpr
        have h3 := mul_le_mul_of_nonneg_right hm_gt.le hlog_pos.le
        rw [sub_mul, div_mul_cancel₀ _ hlog_pos.ne', one_mul] at h3; linarith only [h3]
      have hexp10 : Real.exp (-10) * (lam / (k : ℝ)) ≤ 1 / 2 := by
        have hlk : lam / (k : ℝ) ≤ 200 := (div_le_iff₀ hk_pos).mpr (by linarith only [hk_ge_lam])
        have h1024 : (1024 : ℝ) ≤ Real.exp 10 := by
          have h1 := pow_le_pow_left₀ zero_le_two
            (by linarith only [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1) 10
          rw [← Real.exp_nat_mul] at h1; norm_num at h1; exact h1
        rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos 10)]
        linarith only [hlk, h1024]
      have hcond_m : lam ^ (k - m) / ((k - m).factorial : ℝ) ≤
          (1 / 2) * (lam ^ k / (k.factorial : ℝ)) := by
        rw [show lam ^ (k - m) / ((k - m).factorial : ℝ) =
            ((k.factorial : ℝ) / ((k - m).factorial : ℝ) / lam ^ m) *
              (lam ^ k / (k.factorial : ℝ)) by
          rw [show lam ^ k = lam ^ (k - m) * lam ^ m by rw [← pow_add, Nat.sub_add_cancel hmk]]
          field_simp [(by positivity : (k.factorial : ℝ) ≠ 0),
            (by positivity : ((k - m).factorial : ℝ) ≠ 0), (pow_pos hlam_pos m).ne']]
        have hfac_m : (k.factorial : ℝ) / ((k - m).factorial : ℝ) / lam ^ m ≤
            ((k : ℝ) / lam) ^ m := by
          rw [div_pow]
          exact div_le_div_of_nonneg_right (factorial_div_le_pow k m hmk) (by positivity)
        exact mul_le_mul_of_nonneg_right (hfac_m.trans (hpow_le.trans hexp10)) (by positivity)
      have hh_lem : halvingStep lam k ≤ m := by
        by_contra hgt; push Not at hgt; linarith only [hh_min m hgt, hcond_m]
      exact (by exact_mod_cast hh_lem : (halvingStep lam k : ℝ) ≤ (m : ℝ)).trans
        (Nat.floor_le (by positivity))
    · push Not at hmk
      exact (by exact_mod_cast hh_lek : (halvingStep lam k : ℝ) ≤ (k : ℝ)).trans
        ((by exact_mod_cast hmk.le : (k : ℝ) ≤ (m : ℝ)).trans (Nat.floor_le (by positivity)))

/-- The paper's halving sequence `v_0 = v`, `v_{j+1} = v_j - h_{v_j}`. -/
noncomputable def halvingSeq (lam : ℝ) (v : ℕ) : ℕ → ℕ
  | 0 => v
  | j + 1 => halvingSeq lam v j - halvingStep lam (halvingSeq lam v j)

/-- **Claim 2 of Section 5 (regime (v))**: for every `j ≥ 0` and every `k ∈ (v_{j+1}, v_j]`,
`λ^k / k! ≤ 2^{-j} * (λ^v / v!)`. -/
theorem halvingSeq_poisson_le {lam : ℝ} {v : ℕ} (hlam : 2 ≤ lam) (hv_le : (v : ℝ) ≤ lam)
    {j k : ℕ} (hk : k ∈ Finset.Ioc (halvingSeq lam v (j + 1)) (halvingSeq lam v j)) :
    lam ^ k / (k.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ j * (lam ^ v / (v.factorial : ℝ)) := by
  have hanti : Antitone (halvingSeq lam v) := antitone_nat_of_succ_le fun _ ↦ Nat.sub_le _ _
  have hs_le_v : ∀ r, halvingSeq lam v r ≤ v := fun r ↦ hanti (Nat.zero_le r)
  have hk_lo : halvingSeq lam v (j + 1) < k := (Finset.mem_Ioc.mp hk).1
  have hk_hi : k ≤ halvingSeq lam v j := (Finset.mem_Ioc.mp hk).2
  have hsj_pos : 1 ≤ halvingSeq lam v j := by omega
  have hbound : ∀ r ≤ j,
      lam ^ (halvingSeq lam v r) / ((halvingSeq lam v r).factorial : ℝ) ≤
        (1 / 2 : ℝ) ^ r * (lam ^ v / (v.factorial : ℝ)) := by
    intro r hr
    induction r with
    | zero => simp [halvingSeq]
    | succ m ih =>
      have hm1 : 1 ≤ halvingSeq lam v m := hsj_pos.trans (hanti (by omega))
      have hm_le : (halvingSeq lam v m : ℝ) ≤ lam :=
        (Nat.cast_le.mpr (hs_le_v m)).trans hv_le
      have ⟨_, _, hstep, _⟩ := halvingStep_spec hlam hm1 hm_le
      rw [pow_succ', mul_assoc]
      exact hstep.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))
  have hmono := poisson_term_mono (by linarith) hk_hi
    ((Nat.cast_le.mpr (hs_le_v j)).trans hv_le)
  exact hmono.trans (hbound j le_rfl)

/-- Exact arithmetic-progression sum `\label{eq: sum the AP}` over `(a, b] ⊆ [1, v]`. -/
private lemma sum_Ioc_sub_add_one {v a b : ℕ} (hab : a ≤ b) (hbv : b ≤ v) :
    ∑ k ∈ Finset.Ioc a b, (((v - k + 1 : ℕ) : ℝ)) =
      (((b - a : ℕ) : ℝ) / 2) * (2 * ((v - b : ℕ) : ℝ) + ((b - a : ℕ) : ℝ) + 1) := by
  have hrew : ∑ k ∈ Finset.Ioc a b, (((v - k + 1 : ℕ) : ℝ)) =
      ∑ i ∈ Finset.range (b - a), (((v - b : ℕ) : ℝ) + ((i : ℝ) + 1)) := by
    refine Finset.sum_nbij (fun k ↦ b - k)
      (fun k hk ↦ by simp only [Finset.mem_Ioc, Finset.mem_range] at hk ⊢; omega)
      (fun x hx y hy h ↦ by
        simp only [Finset.mem_coe, Finset.mem_Ioc] at hx hy; dsimp only at h; omega)
      (fun i hi ↦ by
        simp only [Finset.mem_coe, Finset.mem_range] at hi
        exact ⟨b - i, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, Nat.sub_le b i⟩),
          Nat.sub_sub_self (by omega)⟩)
      (fun k hk ↦ by
        simp only [Finset.mem_Ioc] at hk
        rw [show v - k + 1 = (v - b) + (b - k + 1) by omega]; push_cast; ring)
  rw [hrew]
  suffices ∀ n : ℕ, ∀ c : ℝ,
      ∑ i ∈ Finset.range n, (c + ((i : ℝ) + 1)) = ((n : ℝ) / 2) * (2 * c + (n : ℝ) + 1) from
    this (b - a) ((v - b : ℕ) : ℝ)
  intro n c; induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    linarith [Finset.sum_nonneg (s := t a ∩ s.biUnion t) fun b _ ↦ hf b]

/-- **Regime (v)** of Section 5: for `λ - v ≥ √λ` and `|λ - v| ≤ λ / 20`,
`poissonWeightedSum λ v ≍ (λ^v / v!) * (v / (λ - v)^2)`. Proved before (iii) via the
halving-step sequence `v_j` so that regime (iii) invokes it without circularity. -/
theorem poissonWeightedSum_regime_v :
    ∃ Λ₀ C₁ C₂ : ℝ, 100 ≤ Λ₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {lam : ℝ} {v : ℕ}, Λ₀ ≤ lam →
        Real.sqrt lam ≤ lam - (v : ℝ) → |lam - (v : ℝ)| ≤ (1 / 20) * lam →
        let rhs := (lam ^ v / (v.factorial : ℝ)) * ((v : ℝ) / (lam - (v : ℝ)) ^ 2)
        C₁ * rhs ≤ poissonWeightedSum lam v ∧ poissonWeightedSum lam v ≤ C₂ * rhs := by
  refine ⟨10 ^ 6, 1 / 40000, 1601, by norm_num, by norm_num, by norm_num,
    fun {lam v} hlam hlo habs ↦ ?_⟩
  have hhi : lam - (v : ℝ) ≤ (1 / 20) * lam := (abs_le.mp habs).2
  have hlam_pos : 0 < lam := by linarith
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hsq1000 : 1000 ≤ Real.sqrt lam := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]; exact Real.sqrt_le_sqrt (by linarith)
  have hθ_pos : 0 < lam - (v : ℝ) := lt_of_lt_of_le hsq_pos hlo
  have hv_ge : (19 / 20) * lam ≤ (v : ℝ) := by linarith
  have hv_lt : (v : ℝ) < lam := by linarith
  have hv1000 : 1000 ≤ v := by exact_mod_cast (by linarith : (1000 : ℝ) ≤ (v : ℝ))
  have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
  have hlogv_pos : 0 < Real.log (lam / (v : ℝ)) := Real.log_pos ((one_lt_div hv_pos).mpr hv_lt)
  have hlogv_le : Real.log (lam / (v : ℝ)) ≤ (lam - (v : ℝ)) / (v : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hlam_pos hv_pos)
    rwa [show lam / (v : ℝ) - 1 = (lam - (v : ℝ)) / (v : ℝ) by field_simp [hv_pos.ne']] at h1
  have hlogv_ge := log_div_ge_half hv_pos hv_lt.le ((div_le_iff₀ hv_pos).mpr (by linarith))
  have hv_gt_v100 : v / 100 < v := by omega
  have ⟨hhv_lo, hhv_hi⟩ := halvingStep_bounds hlam hlo hhi hv_gt_v100 le_rfl
  have ⟨hhv_lev, hhv_ge1, _, hhv_min⟩ := halvingStep_spec (by linarith) (by omega) hv_lt.le
  constructor
  · set hv0 := halvingStep lam v; set v₁ := v - hv0
    have hhv0_le_sq : (hv0 : ℝ) ≤ 20 * Real.sqrt lam := by
      calc (hv0 : ℝ) ≤ 10 / ((lam - (v : ℝ)) / (2 * (v : ℝ))) :=
            hhv_hi.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogv_ge)
        _ = 20 * (v : ℝ) / (lam - (v : ℝ)) := by field_simp [hv_pos.ne', hθ_pos.ne']; ring
        _ ≤ 20 * lam / Real.sqrt lam := by rw [div_le_div_iff₀ hθ_pos hsq_pos]; nlinarith
        _ = 20 * Real.sqrt lam := by field_simp [hsq_pos.ne']; rw [Real.sq_sqrt hlam_pos.le]
    have hv₁_pos : 1 ≤ v₁ := by
      have : hv0 + 1 ≤ v := by exact_mod_cast (by nlinarith [Real.sq_sqrt hlam_pos.le] :
        (hv0 : ℝ) + 1 ≤ (v : ℝ))
      omega
    have hsum_ge : ((1 / 2) * (lam ^ v / (v.factorial : ℝ)) / (v : ℝ)) *
        ∑ k ∈ Finset.Ioc v₁ v, (((v - k + 1 : ℕ) : ℝ)) ≤ poissonWeightedSum lam v := by
      rw [poissonWeightedSum_def]
      refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Ioc v₁ v)
        (fun k hk ↦ by simp only [Finset.mem_Ioc] at hk; exact Finset.mem_Icc.mpr ⟨by omega, hk.2⟩)
        fun _ _ _ ↦ by positivity)
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      have hfail := hhv_min (hv0 - 1) (by omega)
      rw [show v - (hv0 - 1) = v₁ + 1 by omega] at hfail
      have htk := hfail.le.trans (poisson_term_mono hlam_pos.le (Finset.mem_Ioc.mp hk).1
        ((by exact_mod_cast (Finset.mem_Ioc.mp hk).2 : (k : ℝ) ≤ (v : ℝ)).trans hv_lt.le))
      exact (by ring : _ = ((1 / 2) * (lam ^ v / (v.factorial : ℝ))) *
        ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ))).trans_le (by gcongr)
    have hap := sum_Ioc_sub_add_one (Nat.sub_le v hv0) le_rfl
    rw [Nat.sub_sub_self hhv_lev, Nat.sub_self, Nat.cast_zero, mul_zero, zero_add] at hap
    have hap_ge : (hv0 : ℝ) ^ 2 / 2 ≤ ∑ k ∈ Finset.Ioc v₁ v, (((v - k + 1 : ℕ) : ℝ)) := by
      rw [hap]; nlinarith [Nat.cast_nonneg (α := ℝ) hv0]
    have hhv0_ge : (1 / 100) * ((v : ℝ) / (lam - (v : ℝ))) ≤ (hv0 : ℝ) :=
      ((by field_simp [hv_pos.ne', hθ_pos.ne'] :
          _ = (1 / 100) / ((lam - (v : ℝ)) / (v : ℝ))).trans_le
        (div_le_div_of_nonneg_left (by norm_num) hlogv_pos hlogv_le)).trans hhv_lo
    have hsq_ge : (1 / 10000) * ((v : ℝ) ^ 2 / (lam - (v : ℝ)) ^ 2) ≤ (hv0 : ℝ) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hhv0_ge 2
      rw [mul_pow, div_pow, div_pow] at h1; norm_num at h1; exact h1
    exact ((by field_simp [hv_pos.ne', hθ_pos.ne']; ring :
      (1 / 40000) * ((lam ^ v / (v.factorial : ℝ)) * ((v : ℝ) / (lam - (v : ℝ)) ^ 2)) =
        ((1 / 2) * (lam ^ v / (v.factorial : ℝ)) / (v : ℝ)) *
          ((1 / 10000) * ((v : ℝ) ^ 2 / (lam - (v : ℝ)) ^ 2) / 2)).trans_le
      (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hsq_ge zero_le_two).trans hap_ge)
        (by positivity))).trans hsum_ge
  · have hsplit_sum : poissonWeightedSum lam v =
        (∑ k ∈ Finset.Icc 1 (v / 100),
          (lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ))) +
        (∑ k ∈ Finset.Ioc (v / 100) v,
          (lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ))) := by
      rw [poissonWeightedSum_def, ← Finset.sum_union]
      · congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
      · rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hsmall : ∑ k ∈ Finset.Icc 1 (v / 100),
        (lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ)) ≤
        (lam ^ v / (v.factorial : ℝ)) * ((v : ℝ) / (lam - (v : ℝ)) ^ 2) := by
      set m := v / 100
      have hmlam : (m : ℝ) ≤ lam :=
        (by exact_mod_cast (by omega : m ≤ v) : (m : ℝ) ≤ (v : ℝ)).trans hv_lt.le
      have hsum_m : ∑ k ∈ Finset.Icc 1 m,
          (lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ)) ≤
          (v : ℝ) * (lam ^ m / (m.factorial : ℝ)) := by
        have h1 : ∑ k ∈ Finset.Icc 1 m,
            (lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ)) ≤
            ∑ _ ∈ Finset.Icc 1 m, (lam ^ m / (m.factorial : ℝ)) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hk1 := (Finset.mem_Icc.mp hk).1; have hkm := (Finset.mem_Icc.mp hk).2
            have hwt : (((v - k + 1 : ℕ) : ℝ)) / (v : ℝ) ≤ 1 := by
              rw [div_le_one hv_pos]; exact_mod_cast (by omega : v - k + 1 ≤ v)
            have hstep := mul_le_mul_of_nonneg_left hwt
              (by positivity : 0 ≤ lam ^ k / (k.factorial : ℝ))
            rw [mul_one] at hstep; exact hstep.trans (poisson_term_mono hlam_pos.le hkm hmlam)
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m ≤ v))
          (by positivity))
      have hhalf_step : ∀ n ≤ v / 2 - m, (2 : ℝ) ^ n * (lam ^ m / (m.factorial : ℝ)) ≤
          lam ^ (m + n) / ((m + n).factorial : ℝ) := by
        intro n hn; induction n with
        | zero => simp
        | succ r ih =>
          have hcast : ((m : ℝ) + (r : ℝ) + 1) * 2 ≤ (v : ℝ) := by
            exact_mod_cast (by omega : (m + r + 1) * 2 ≤ v)
          have hstep : 2 * (lam ^ (m + r) / ((m + r).factorial : ℝ)) ≤
              lam ^ (m + r + 1) / ((m + r + 1).factorial : ℝ) := by
            rw [pow_succ, Nat.factorial_succ]; push_cast
            have hfac : (0 : ℝ) < ((m + r).factorial : ℝ) := by positivity
            rw [mul_div_assoc', div_le_div_iff₀ hfac (mul_pos (by positivity) hfac)]
            have h1 := mul_le_mul_of_nonneg_left (by linarith : 2 * ((m : ℝ) + (r : ℝ) + 1) ≤ lam)
              (pow_nonneg hlam_pos.le (m + r))
            linarith [mul_le_mul_of_nonneg_right h1 hfac.le]
          rw [pow_succ', mul_assoc, ← Nat.add_assoc]
          exact (mul_le_mul_of_nonneg_left (ih (by omega)) zero_le_two).trans hstep
      have hpow_comp : (2 : ℝ) ^ (v / 2 - m) * (lam ^ m / (m.factorial : ℝ)) ≤
          lam ^ v / (v.factorial : ℝ) := by
        have h1 := hhalf_step (v / 2 - m) le_rfl
        rw [show m + (v / 2 - m) = v / 2 by omega] at h1
        exact h1.trans (poisson_term_mono hlam_pos.le (by omega) hv_lt.le)
      have h2pow : ∀ n : ℕ, 4 ≤ n → (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ n := by
        intro n hn; induction n with
        | zero => omega
        | succ r ih =>
          rcases lt_or_ge r 4 with hr | hr4
          · obtain rfl : r = 3 := by omega
            norm_num
          · have h4r : (4 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr4
            have hih := ih hr4
            rw [pow_succ' (2 : ℝ) r]; push_cast
            have hsq : ((r : ℝ) + 1) ^ 2 ≤ 2 * (r : ℝ) ^ 2 := by nlinarith
            linarith
      have hv_sq_le : 2 * (v : ℝ) ^ 2 ≤ (2 : ℝ) ^ (v / 2 - m) := by
        set d := v / 2 - m - 5
        have h5_pow : (2 : ℝ) ^ (v / 2 - m) = 32 * (2 : ℝ) ^ d := by
          rw [show v / 2 - m = 5 + d by omega, pow_add]; norm_num
        have hsq : (v : ℝ) ^ 2 ≤ 16 * (d : ℝ) ^ 2 := by
          have h2 := pow_le_pow_left₀ hv_pos.le (Nat.cast_le.mpr (by omega : v ≤ 4 * d)) 2
          push_cast at h2; linarith
        linarith [h2pow d (by omega)]
      have hratio_ge : 1 / (2 * (v : ℝ)) ≤ (v : ℝ) / (lam - (v : ℝ)) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (pow_pos hθ_pos 2)]
        nlinarith [sq_nonneg (lam - (v : ℝ))]
      have hcoef_m : (v : ℝ) / (2 : ℝ) ^ (v / 2 - m) ≤ 1 / (2 * (v : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      exact (hsum_m.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity)).mpr hpow_comp)
        hv_pos.le)).trans ((by ring : _ = ((v : ℝ) / (2 : ℝ) ^ (v / 2 - m)) *
          (lam ^ v / (v.factorial : ℝ))).trans_le ((mul_le_mul_of_nonneg_right
            (hcoef_m.trans hratio_ge) (by positivity)).trans_eq (by ring)))
    have hmain : ∑ k ∈ Finset.Ioc (v / 100) v,
        (lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ)) ≤
        1600 * ((lam ^ v / (v.factorial : ℝ)) * ((v : ℝ) / (lam - (v : ℝ)) ^ 2)) := by
      let s := halvingSeq lam v
      have hs_mono : ∀ j : ℕ, s (j + 1) ≤ s j := fun _ ↦ Nat.sub_le _ _
      have hs_le_v : ∀ j : ℕ, s j ≤ v := fun j ↦ by
        induction j with | zero => exact le_rfl | succ r ih => exact (hs_mono r).trans ih
      have hex_stop : ∃ J : ℕ, s (J + 1) ≤ v / 100 := by
        refine ⟨v, ?_⟩; by_contra hgt; push Not at hgt
        have hanti : Antitone s := antitone_nat_of_succ_le hs_mono
        have hdrop : ∀ j ≤ v + 1, s j + j ≤ v := fun j hj ↦ by
          induction j with
          | zero => simp [s, halvingSeq]
          | succ r ih =>
            have hr_gt : v / 100 < s r := lt_of_lt_of_le hgt (hanti (by omega))
            have ⟨_, hge1, _, _⟩ := halvingStep_spec (by linarith) (by omega)
              ((by exact_mod_cast hs_le_v r : (s r : ℝ) ≤ (v : ℝ)).trans hv_lt.le)
            have : s (r + 1) < s r := by change s r - halvingStep lam (s r) < s r; omega
            have := ih (by omega); omega
        have := hdrop (v + 1) le_rfl; omega
      classical
      let J := Nat.find hex_stop
      have hJ_stop : s (J + 1) ≤ v / 100 := Nat.find_spec hex_stop
      have hJ_gt : ∀ j ≤ J, v / 100 < s j := fun j hj ↦ by
        by_cases hj0 : j = 0
        · subst hj0; exact hv_gt_v100
        · by_contra hle; push Not at hle
          exact Nat.find_min hex_stop (by omega : j - 1 < J)
            (by rwa [Nat.sub_add_cancel (by omega)])
      have hhalve_j : ∀ j ≤ J,
          lam ^ (s j) / ((s j).factorial : ℝ) ≤
            (1 / 2 : ℝ) ^ j * (lam ^ v / (v.factorial : ℝ)) := fun j hj ↦ by
        induction j with
        | zero => simp [s, halvingSeq]
        | succ r ih =>
          have hsr_gt := hJ_gt r (by omega)
          have ⟨_, _, hstep, _⟩ := halvingStep_spec (by linarith) (by omega)
            ((by exact_mod_cast hs_le_v r : (s r : ℝ) ≤ (v : ℝ)).trans hv_lt.le)
          rw [pow_succ', mul_assoc]
          exact hstep.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num))
      set H := 10 / Real.log (lam / (v : ℝ))
      have hH_ge1 : 1 ≤ H := by
        rw [one_le_div hlogv_pos]; exact hlogv_le.trans ((div_le_iff₀ hv_pos).mpr (by linarith))
      have hstep_le_H : ∀ i ≤ J, (halvingStep lam (s i) : ℝ) ≤ H := fun i hi ↦ by
        have hgt := hJ_gt i hi; have hle := hs_le_v i
        have hsi_pos : (0 : ℝ) < (s i : ℝ) := by exact_mod_cast (by omega : 0 < s i)
        have hlog_mono : Real.log (lam / (v : ℝ)) ≤ Real.log (lam / (s i : ℝ)) :=
          Real.log_le_log (div_pos hlam_pos hv_pos)
            (div_le_div_of_nonneg_left hlam_pos.le hsi_pos (by exact_mod_cast hle))
        exact (halvingStep_bounds hlam hlo hhi hgt hle).2.trans
          (div_le_div_of_nonneg_left (by norm_num) hlogv_pos hlog_mono)
      have hsub_le : ∀ j ≤ J, ((v - s j : ℕ) : ℝ) ≤ (j : ℝ) * H := fun j hj ↦ by
        induction j with
        | zero => simp [s, halvingSeq]
        | succ r ih =>
          have hsr_gt := hJ_gt r (by omega)
          have ⟨_, _, _, _⟩ := halvingStep_spec (by linarith) (by omega)
            ((by exact_mod_cast hs_le_v r : (s r : ℝ) ≤ (v : ℝ)).trans hv_lt.le)
          have hdiff : v - s (r + 1) = (v - s r) + halvingStep lam (s r) := by
            have := hs_le_v r; change v - (s r - halvingStep lam (s r)) = _; omega
          rw [hdiff, Nat.cast_add]; push_cast; linarith [ih (by omega), hstep_le_H r (by omega)]
      have hblock_le : ∀ j ∈ Finset.range (J + 1),
          ∑ k ∈ Finset.Ioc (s (j + 1)) (s j),
              (lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ)) ≤
            ((lam ^ v / (v.factorial : ℝ)) * (H ^ 2 / (v : ℝ))) *
              (((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j) := fun j hj ↦ by
        have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hsj_lam : (s j : ℝ) ≤ lam :=
          (by exact_mod_cast hs_le_v j : (s j : ℝ) ≤ (v : ℝ)).trans hv_lt.le
        have ⟨hlev, _, _, _⟩ := halvingStep_spec (by linarith) (by have := hJ_gt j hjJ; omega)
          hsj_lam
        have hsum1 : ∑ k ∈ Finset.Ioc (s (j + 1)) (s j),
            (lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ)) ≤
            ((1 / 2 : ℝ) ^ j * (lam ^ v / (v.factorial : ℝ)) / (v : ℝ)) *
              ∑ k ∈ Finset.Ioc (s (j + 1)) (s j), (((v - k + 1 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
          have htk := (poisson_term_mono hlam_pos.le (Finset.mem_Ioc.mp hk).2 hsj_lam).trans
            (hhalve_j j hjJ)
          exact (mul_le_mul_of_nonneg_right htk (by positivity)).trans_eq (by ring)
        have hap := sum_Ioc_sub_add_one (hs_mono j) (hs_le_v j)
        rw [show s j - s (j + 1) = halvingStep lam (s j) by
          change s j - (s j - halvingStep lam (s j)) = _; exact Nat.sub_sub_self hlev] at hap
        have hap_le : ∑ k ∈ Finset.Ioc (s (j + 1)) (s j), (((v - k + 1 : ℕ) : ℝ)) ≤
            ((j : ℝ) + 1) * H ^ 2 := by
          rw [hap]; have h1 := hstep_le_H j hjJ
          have h2 : 2 * ((v - s j : ℕ) : ℝ) + (halvingStep lam (s j) : ℝ) + 1 ≤
              2 * ((j : ℝ) + 1) * H := by linarith [hsub_le j hjJ, hH_ge1]
          exact (mul_le_mul (by linarith : (halvingStep lam (s j) : ℝ) / 2 ≤ H / 2) h2
            (by positivity) (by positivity)).trans_eq (by ring)
        exact (hsum1.trans (mul_le_mul_of_nonneg_left hap_le (by positivity))).trans_eq (by ring)
      have hcover : Finset.Ioc (v / 100) v ⊆
          (Finset.range (J + 1)).biUnion (fun j ↦ Finset.Ioc (s (j + 1)) (s j)) := by
        intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_biUnion]
        have hex_k : ∃ j, s (j + 1) < k := ⟨J, by omega⟩
        let j₀ := Nat.find hex_k
        have hk_le : k ≤ s j₀ := by
          rcases Nat.eq_zero_or_pos j₀ with h0 | hpos
          · rw [h0]; exact hk.2
          · by_contra hgt; push Not at hgt
            exact Nat.find_min hex_k (by omega : j₀ - 1 < j₀)
              (by rwa [Nat.sub_add_cancel hpos])
        exact ⟨j₀, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.find_min' hex_k (by omega))),
          Finset.mem_Ioc.mpr ⟨Nat.find_spec hex_k, hk_le⟩⟩
      have hH_le : H ≤ 20 * (v : ℝ) / (lam - (v : ℝ)) :=
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogv_ge).trans_eq
          (by field_simp [hv_pos.ne', hθ_pos.ne']; ring)
      have hH_sq : H ^ 2 / (v : ℝ) ≤ 400 * ((v : ℝ) / (lam - (v : ℝ)) ^ 2) :=
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hH_le 2) hv_pos.le).trans_eq
          (by rw [div_pow, mul_pow]; field_simp [hv_pos.ne', hθ_pos.ne']; ring)
      have hgeom4 : ∑ j ∈ Finset.range (J + 1), ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j ≤ 4 := by
        have h := sum_arith_geom_le (r := 1 / 2) (by norm_num) (by norm_num) (J + 1)
        norm_num at h; exact h
      have hsum_cover : ∑ k ∈ Finset.Ioc (v / 100) v,
            (lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ)) ≤
          ∑ j ∈ Finset.range (J + 1), ∑ k ∈ Finset.Ioc (s (j + 1)) (s j),
            (lam ^ k / (k.factorial : ℝ)) * ((((v - k + 1 : ℕ) : ℝ)) / (v : ℝ)) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hcover
          fun _ _ _ ↦ by positivity).trans (sum_biUnion_le_of_nonneg fun _ ↦ by positivity)
      calc _ ≤ ((lam ^ v / (v.factorial : ℝ)) * (H ^ 2 / (v : ℝ))) *
              ∑ j ∈ Finset.range (J + 1), ((j : ℝ) + 1) * (1 / 2 : ℝ) ^ j := by
            rw [Finset.mul_sum]
            exact hsum_cover.trans (Finset.sum_le_sum hblock_le)
        _ ≤ ((lam ^ v / (v.factorial : ℝ)) * (400 * ((v : ℝ) / (lam - (v : ℝ)) ^ 2))) * 4 := by
            gcongr
        _ = 1600 * ((lam ^ v / (v.factorial : ℝ)) * ((v : ℝ) / (lam - (v : ℝ)) ^ 2)) := by ring
    linarith

/-! ### Regimes (iii) and (iv) of Section 5 -/

/-- Stirling comparison in the critical window `|λ - v| ≤ 2 √λ`: `λ^v / v! ≍ e^λ / √λ`. -/
lemma poisson_term_critical_window_asymp {lam : ℝ} {v : ℕ} (hlam : 100 ≤ lam)
    (hwin : |lam - (v : ℝ)| ≤ 2 * Real.sqrt lam) :
    (Real.exp (-(61 / 12 : ℝ)) / Real.sqrt (12 * Real.pi / 5)) * (Real.exp lam / Real.sqrt lam) ≤
        lam ^ v / (v.factorial : ℝ) ∧
      lam ^ v / (v.factorial : ℝ) ≤
        (Real.exp 5 / Real.sqrt (8 * Real.pi / 5)) * (Real.exp lam / Real.sqrt lam) := by
  have hlam_pos : 0 < lam := by linarith
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hsq10 : 10 ≤ Real.sqrt lam := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]; exact Real.sqrt_le_sqrt (by linarith)
  have hsq_le : 2 * Real.sqrt lam ≤ (1 / 5) * lam := by nlinarith [Real.sq_sqrt hlam_pos.le]
  have hv_lo : (4 / 5) * lam ≤ (v : ℝ) := by linarith [(abs_le.mp hwin).2]
  have hv_hi : (v : ℝ) ≤ (6 / 5) * lam := by linarith [(abs_le.mp hwin).1]
  have hv1 : 1 ≤ v := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (v : ℝ))
  have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
  set u := (lam - (v : ℝ)) / (v : ℝ)
  have hu_le4 : |u| ≤ 1 / 4 := by
    have h1 : |u| ≤ (5 / 2) / Real.sqrt lam := by
      dsimp only [u]; rw [abs_div, abs_of_pos hv_pos, div_le_div_iff₀ hv_pos hsq_pos]
      nlinarith [Real.sq_sqrt hlam_pos.le]
    exact h1.trans (by rw [div_le_div_iff₀ hsq_pos (by norm_num)]; linarith)
  have h1u : 1 + u = lam / (v : ℝ) := by dsimp only [u]; field_simp [hv_pos.ne']; ring
  have htay := abs_log_one_add_sub_le (hu_le4.trans (by norm_num)); rw [h1u] at htay
  have hvu_sq : (v : ℝ) * u ^ 2 ≤ 5 := by
    dsimp only [u]; rw [div_pow,
      show (v : ℝ) * ((lam - (v : ℝ)) ^ 2 / (v : ℝ) ^ 2) = (lam - (v : ℝ)) ^ 2 / (v : ℝ) by
        field_simp [hv_pos.ne'], div_le_iff₀ hv_pos]
    have hnum := pow_le_pow_left₀ (abs_nonneg _) hwin 2
    rw [sq_abs, mul_pow, Real.sq_sqrt hlam_pos.le] at hnum; linarith
  have hdiff : |(v : ℝ) + (v : ℝ) * Real.log (lam / (v : ℝ)) - lam| ≤ 5 := by
    have hvu : (v : ℝ) * u = lam - (v : ℝ) := by dsimp only [u]; field_simp [hv_pos.ne']
    rw [show (v : ℝ) + (v : ℝ) * Real.log (lam / (v : ℝ)) - lam =
      (v : ℝ) * (Real.log (lam / (v : ℝ)) - (u - u ^ 2 / 2)) - (v : ℝ) * u ^ 2 / 2 by linarith]
    have htri := abs_sub ((v : ℝ) * (Real.log (lam / (v : ℝ)) - (u - u ^ 2 / 2)))
      ((v : ℝ) * u ^ 2 / 2)
    have h1 : |(v : ℝ) * (Real.log (lam / (v : ℝ)) - (u - u ^ 2 / 2))| ≤ 5 / 2 := by
      rw [abs_mul, abs_of_pos hv_pos]
      have hcu : |u| ^ 3 ≤ (1 / 4) * u ^ 2 := by rw [pow_succ, sq_abs]; nlinarith [sq_nonneg u]
      nlinarith [mul_le_mul_of_nonneg_left htay hv_pos.le]
    have h2 : |(v : ℝ) * u ^ 2 / 2| ≤ 5 / 2 := by rw [abs_of_nonneg (by positivity)]; linarith
    linarith
  have ⟨hst_lo, hst_hi⟩ := poisson_term_stirling_bounds hlam_pos hv1
  constructor
  · have hsq_v : Real.sqrt (2 * Real.pi * (v : ℝ)) ≤
        Real.sqrt (12 * Real.pi / 5) * Real.sqrt lam := by
      rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
    calc (Real.exp (-(61 / 12 : ℝ)) / Real.sqrt (12 * Real.pi / 5)) *
            (Real.exp lam / Real.sqrt lam)
        = (Real.exp (-(1 / 12 : ℝ)) / (Real.sqrt (12 * Real.pi / 5) * Real.sqrt lam)) *
            Real.exp (lam - 5) := by
          rw [show lam - 5 = lam + -5 by ring, Real.exp_add,
            show -(61 / 12 : ℝ) = -(1 / 12 : ℝ) + -5 by ring, Real.exp_add]; ring
      _ ≤ (Real.exp (-(1 / 12 : ℝ)) / Real.sqrt (2 * Real.pi * (v : ℝ))) *
            Real.exp ((v : ℝ) + (v : ℝ) * Real.log (lam / (v : ℝ))) :=
          mul_le_mul (div_le_div_of_nonneg_left (Real.exp_pos _).le
            (Real.sqrt_pos.mpr (by positivity)) hsq_v)
            (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hdiff).1]))
            (Real.exp_pos _).le (by positivity)
      _ ≤ lam ^ v / (v.factorial : ℝ) := hst_lo
  · have hsq_v : Real.sqrt (8 * Real.pi / 5) * Real.sqrt lam ≤
        Real.sqrt (2 * Real.pi * (v : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
    calc lam ^ v / (v.factorial : ℝ)
        ≤ (1 / Real.sqrt (2 * Real.pi * (v : ℝ))) *
            Real.exp ((v : ℝ) + (v : ℝ) * Real.log (lam / (v : ℝ))) := hst_hi
      _ ≤ (1 / (Real.sqrt (8 * Real.pi / 5) * Real.sqrt lam)) * Real.exp (lam + 5) :=
          mul_le_mul (div_le_div_of_nonneg_left zero_le_one
            (mul_pos (Real.sqrt_pos.mpr (by positivity)) hsq_pos) hsq_v)
            (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hdiff).2]))
            (Real.exp_pos _).le (by positivity)
      _ = (Real.exp 5 / Real.sqrt (8 * Real.pi / 5)) * (Real.exp lam / Real.sqrt lam) := by
          rw [Real.exp_add]; ring

private lemma poissonWeightedSum_mono_right {lam : ℝ} {v₁ v₂ : ℕ} (hlam : 0 ≤ lam)
    (hv₁ : 1 ≤ v₁) (hv : v₁ ≤ v₂) : poissonWeightedSum lam v₁ ≤ poissonWeightedSum lam v₂ := by
  rw [poissonWeightedSum_def, poissonWeightedSum_def]
  refine le_trans (Finset.sum_le_sum fun k hk ↦ ?_) (Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega) fun _ _ _ ↦ by positivity)
  have hk1 := (Finset.mem_Icc.mp hk).1; have hkv₁ := (Finset.mem_Icc.mp hk).2
  have hv₁_pos : (0 : ℝ) < (v₁ : ℝ) := by positivity
  have hv₂_pos : (0 : ℝ) < (v₂ : ℝ) := by exact_mod_cast (by omega : 0 < v₂)
  have hwt : (((v₁ - k + 1 : ℕ) : ℝ)) / (v₁ : ℝ) ≤ (((v₂ - k + 1 : ℕ) : ℝ)) / (v₂ : ℝ) := by
    rw [div_le_div_iff₀ hv₁_pos hv₂_pos, Nat.cast_add, Nat.cast_sub hkv₁, Nat.cast_add,
      Nat.cast_sub (hkv₁.trans hv), Nat.cast_one]
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have : (v₁ : ℝ) ≤ (v₂ : ℝ) := by exact_mod_cast hv
    nlinarith
  exact mul_le_mul_of_nonneg_left hwt (by positivity)

/-- **Regime (iii)** of Section 5: for `|λ - v| ≤ √λ`,
`poissonWeightedSum λ v ≍ e^λ / √λ`. Uses regime (v) in the case `λ - v > 1/2`. -/
theorem poissonWeightedSum_regime_iii :
    ∃ Λ₀ C₁ C₂ : ℝ, 100 ≤ Λ₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {lam : ℝ} {v : ℕ}, Λ₀ ≤ lam → |lam - (v : ℝ)| ≤ Real.sqrt lam →
        let rhs := Real.exp lam / Real.sqrt lam
        C₁ * rhs ≤ poissonWeightedSum lam v ∧ poissonWeightedSum lam v ≤ C₂ * rhs := by
  obtain ⟨Λ_v, C₁_v, _, _, hC₁v_pos, _, hreg_v⟩ := poissonWeightedSum_regime_v
  set c_st1 := Real.exp (-(61 / 12 : ℝ)) / Real.sqrt (12 * Real.pi / 5)
  set c_st2 := Real.exp 5 / Real.sqrt (8 * Real.pi / 5)
  have hc_st1_pos : 0 < c_st1 := by positivity
  let C₁ := min (c_st1 / 3) (C₁_v * c_st1 / 5)
  let C₂ := 5 / 2 + (5 / 4) * c_st2
  let Λ₀ := max (max Λ_v 1600) (4 * (2 / c_st1) ^ 2 + 4)
  refine ⟨Λ₀, C₁, C₂, le_trans (by norm_num : (100 : ℝ) ≤ 1600)
      (le_trans (le_max_right _ _) (le_max_left _ _)),
    lt_min (by positivity) (by positivity), by positivity, fun {lam v} hlam hwin ↦ ?_⟩
  have hlam_v : Λ_v ≤ lam := ((le_max_left _ _).trans (le_max_left _ _)).trans hlam
  have hlam1600 : 1600 ≤ lam := ((le_max_right _ _).trans (le_max_left _ _)).trans hlam
  have hlam_big : 4 * (2 / c_st1) ^ 2 + 4 ≤ lam := (le_max_right _ _).trans hlam
  have hlam_pos : 0 < lam := by linarith only [hlam1600]
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hsq40 : 40 ≤ Real.sqrt lam := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 40)]
    exact Real.sqrt_le_sqrt (by linarith only [hlam1600])
  have ⟨hst_lo, hst_hi⟩ := poisson_term_critical_window_asymp (by linarith only [hlam1600])
    (hwin.trans (by linarith only [hsq_pos]))
  have hv_lo : (4 / 5) * lam ≤ (v : ℝ) := by
    nlinarith only [(abs_le.mp hwin).2, Real.sq_sqrt hlam_pos.le, hsq40]
  have hv_hi : (v : ℝ) ≤ (6 / 5) * lam := by
    nlinarith only [(abs_le.mp hwin).1, Real.sq_sqrt hlam_pos.le, hsq40]
  have hv1 : 1 ≤ v := by exact_mod_cast (by linarith only [hlam1600, hv_lo] : (1 : ℝ) ≤ (v : ℝ))
  have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
  constructor
  · by_cases hθ : lam - (v : ℝ) ≤ 1 / 2
    · rw [poissonWeightedSum_eq lam hv1]
      have hterm1_nn : 0 ≤ ((v : ℝ) - lam + 1) / (v : ℝ) *
          (∑ k ∈ Finset.Icc 1 v, lam ^ k / (k.factorial : ℝ)) :=
        mul_nonneg (div_nonneg (by linarith only [hθ]) hv_pos.le)
          (Finset.sum_nonneg fun _ _ ↦ by positivity)
      have hlv : 5 / 6 ≤ lam / (v : ℝ) := by rw [le_div_iff₀ hv_pos]; linarith only [hv_hi]
      have hexp_dom : 1 ≤ (c_st1 / 2) * (Real.exp lam / Real.sqrt lam) := by
        have hexp_ge := quad_le_exp hlam_pos.le
        have hsq_ge : 2 * (2 / c_st1) ≤ Real.sqrt lam := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (2 / c_st1))]
          exact Real.sqrt_le_sqrt (by nlinarith only [hlam_big])
        have h1 : 2 / c_st1 ≤ Real.exp lam / Real.sqrt lam := by
          rw [le_div_iff₀ hsq_pos]
          have hmul : (2 / c_st1) * Real.sqrt lam ≤ lam / 2 := by
            nlinarith only [hsq_ge, Real.sq_sqrt hlam_pos.le, hsq_pos]
          nlinarith only [hexp_ge, hmul, sq_nonneg lam, hlam_pos]
        linarith only [(div_le_iff₀ hc_st1_pos).mp h1]
      have hterm2_ge : (c_st1 / 3) * (Real.exp lam / Real.sqrt lam) ≤
          (lam / (v : ℝ)) * (lam ^ v / (v.factorial : ℝ) - 1) := by
        have hsub_ge : (c_st1 / 2) * (Real.exp lam / Real.sqrt lam) ≤
            lam ^ v / (v.factorial : ℝ) - 1 := by linarith only [hst_lo, hexp_dom]
        exact (by nlinarith only [hc_st1_pos, div_pos (Real.exp_pos lam) hsq_pos] :
          (c_st1 / 3) * (Real.exp lam / Real.sqrt lam) ≤
            (5 / 6) * ((c_st1 / 2) * (Real.exp lam / Real.sqrt lam))).trans
          (mul_le_mul hlv hsub_ge (by positivity) (by positivity))
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (by linarith only [hterm1_nn, hterm2_ge])
    · push Not at hθ
      set v' := ⌊lam - Real.sqrt lam⌋₊
      have hv'_le : (v' : ℝ) ≤ lam - Real.sqrt lam :=
        Nat.floor_le (by nlinarith only [Real.sq_sqrt hlam_pos.le, hsq40])
      have hv'_gt : lam - Real.sqrt lam - 1 < (v' : ℝ) := by
        linarith [Nat.lt_floor_add_one (lam - Real.sqrt lam)]
      have hv'_lo_sq : Real.sqrt lam ≤ lam - (v' : ℝ) := by linarith only [hv'_le]
      have hv'_hi_2sq : lam - (v' : ℝ) ≤ 2 * Real.sqrt lam := by linarith only [hv'_gt, hsq40]
      have hv'_abs : |lam - (v' : ℝ)| ≤ (1 / 20) * lam := by
        rw [abs_of_nonneg (by linarith only [hv'_lo_sq, hsq_pos])]
        nlinarith only [hv'_hi_2sq, Real.sq_sqrt hlam_pos.le, hsq40]
      have hv'_ge : (4 / 5) * lam ≤ (v' : ℝ) := by
        nlinarith only [hv'_hi_2sq, Real.sq_sqrt hlam_pos.le, hsq40]
      have hv'1 : 1 ≤ v' := by
        exact_mod_cast (by linarith only [hlam1600, hv'_ge] : (1 : ℝ) ≤ (v' : ℝ))
      have hmono := poissonWeightedSum_mono_right hlam_pos.le hv'1
        (Nat.floor_le_of_le (by linarith only [(abs_le.mp hwin).2]))
      have hrv := (hreg_v hlam_v hv'_lo_sq hv'_abs).1
      have ⟨hst'_lo, _⟩ := poisson_term_critical_window_asymp (lam := lam) (v := v')
        (by linarith only [hlam1600])
        (by rwa [abs_of_nonneg (by linarith only [hv'_lo_sq, hsq_pos])])
      have hfrac_ge : (1 / 5 : ℝ) ≤ (v' : ℝ) / (lam - (v' : ℝ)) ^ 2 := by
        rw [le_div_iff₀ (pow_pos (by linarith only [hv'_lo_sq, hsq_pos]) 2)]
        have hsq_le := pow_le_pow_left₀ (by linarith only [hv'_lo_sq, hsq_pos]) hv'_hi_2sq 2
        rw [mul_pow, Real.sq_sqrt hlam_pos.le] at hsq_le; linarith only [hsq_le, hv'_ge]
      exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
        (by ring)).trans ((mul_le_mul_of_nonneg_left
          (mul_le_mul hst'_lo hfrac_ge (by norm_num) (by positivity)) hC₁v_pos.le).trans
          (hrv.trans hmono))
  · rw [poissonWeightedSum_eq lam hv1]
    have hcoef : ((v : ℝ) - lam + 1) / (v : ℝ) ≤ (5 / 2) / Real.sqrt lam := by
      rw [div_le_div_iff₀ hv_pos hsq_pos]
      have h1 : (v : ℝ) - lam + 1 ≤ 2 * Real.sqrt lam := by
        linarith only [(abs_le.mp hwin).1, hsq40]
      nlinarith only [h1, hv_lo, Real.sq_sqrt hlam_pos.le, hsq_pos]
    have hterm1 : ((v : ℝ) - lam + 1) / (v : ℝ) *
        (∑ k ∈ Finset.Icc 1 v, lam ^ k / (k.factorial : ℝ)) ≤
        (5 / 2) * (Real.exp lam / Real.sqrt lam) :=
      (mul_le_mul hcoef (poisson_sum_Icc_le_exp hlam_pos.le v)
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans_eq (by ring)
    have hlv : lam / (v : ℝ) ≤ 5 / 4 := (div_le_iff₀ hv_pos).mpr (by linarith only [hv_lo])
    have hterm2 : (lam / (v : ℝ)) * (lam ^ v / (v.factorial : ℝ) - 1) ≤
        ((5 / 4) * c_st2) * (Real.exp lam / Real.sqrt lam) := by
      have h1 : (lam / (v : ℝ)) * (lam ^ v / (v.factorial : ℝ) - 1) ≤
          (lam / (v : ℝ)) * (lam ^ v / (v.factorial : ℝ)) := by
        nlinarith only [div_nonneg hlam_pos.le hv_pos.le]
      have h2 := mul_le_mul hlv hst_hi (by positivity) (by norm_num)
      linarith only [h1, h2, show (5 / 4) * (c_st2 * (Real.exp lam / Real.sqrt lam)) =
        ((5 / 4) * c_st2) * (Real.exp lam / Real.sqrt lam) by ring]
    have hC₂_eq : C₂ * (Real.exp lam / Real.sqrt lam) =
        (5 / 2) * (Real.exp lam / Real.sqrt lam) +
          ((5 / 4) * c_st2) * (Real.exp lam / Real.sqrt lam) := by dsimp only [C₂]; ring
    linarith only [hterm1, hterm2, hC₂_eq]

/-- **Regime (iv)** of Section 5: for `λ - v ≤ -√λ` and `|λ - v| ≤ λ / 20`,
`poissonWeightedSum λ v ≍ |λ - v| * e^λ / λ`. -/
theorem poissonWeightedSum_regime_iv :
    ∃ Λ₀ C₁ C₂ : ℝ, 100 ≤ Λ₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {lam : ℝ} {v : ℕ}, Λ₀ ≤ lam →
        lam - (v : ℝ) ≤ -Real.sqrt lam → |lam - (v : ℝ)| ≤ (1 / 20) * lam →
        let rhs := |lam - (v : ℝ)| * Real.exp lam / lam
        C₁ * rhs ≤ poissonWeightedSum lam v ∧ poissonWeightedSum lam v ≤ C₂ * rhs := by
  obtain ⟨Λ_h, _, hhalf⟩ := poisson_partial_sum_lower_half
  refine ⟨max Λ_h 400, 1 / 10, 3, le_trans (by norm_num) (le_max_right _ _),
    by norm_num, by norm_num, fun {lam v} hlam hneg habs ↦ ?_⟩
  have hlam_h : Λ_h ≤ lam := (le_max_left _ _).trans hlam
  have hlam400 : 400 ≤ lam := (le_max_right _ _).trans hlam
  have hlam_pos : 0 < lam := by linarith
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hsq20 : 20 ≤ Real.sqrt lam := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20)]; exact Real.sqrt_le_sqrt (by linarith)
  have hv_gt_lam : lam < (v : ℝ) := by linarith
  have hv_le : (v : ℝ) ≤ (21 / 20) * lam := by linarith [(abs_le.mp habs).1]
  have hv1 : 1 ≤ v := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (v : ℝ))
  have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
  have habs_eq : |lam - (v : ℝ)| = (v : ℝ) - lam := by rw [abs_of_neg (by linarith)]; ring
  have hdiff_ge : Real.sqrt lam ≤ (v : ℝ) - lam := by linarith
  rw [habs_eq, poissonWeightedSum_eq lam hv1]
  constructor
  · have hsum_ge : (1 / 4) * Real.exp lam ≤ ∑ k ∈ Finset.Icc 1 v, lam ^ k / (k.factorial : ℝ) :=
      (hhalf hlam_h).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ by have := Nat.floor_le_of_le hv_gt_lam.le
                       simp only [Finset.mem_Icc] at hk ⊢; omega) (fun _ _ _ ↦ by positivity))
    have hcoef_ge : (20 / 21) * (((v : ℝ) - lam) / lam) ≤ ((v : ℝ) - lam + 1) / (v : ℝ) := by
      rw [mul_div_assoc', div_le_div_iff₀ hlam_pos hv_pos]; nlinarith
    have hterm1 : (5 / 21) * (((v : ℝ) - lam) * Real.exp lam / lam) ≤
        ((v : ℝ) - lam + 1) / (v : ℝ) * (∑ k ∈ Finset.Icc 1 v, lam ^ k / (k.factorial : ℝ)) :=
      (by ring : _ = ((20 / 21) * (((v : ℝ) - lam) / lam)) * ((1 / 4) * Real.exp lam)).trans_le
        (mul_le_mul hcoef_ge hsum_ge (by positivity) (by positivity))
    have hterm2 : -1 ≤ (lam / (v : ℝ)) * (lam ^ v / (v.factorial : ℝ) - 1) := by
      have hlv : lam / (v : ℝ) ≤ 1 := (div_le_one hv_pos).mpr hv_gt_lam.le
      nlinarith [div_nonneg hlam_pos.le hv_pos.le,
        (by positivity : 0 ≤ lam ^ v / (v.factorial : ℝ))]
    have hexp_dom : 1 ≤ (1 / 10) * (((v : ℝ) - lam) * Real.exp lam / lam) := by
      have hexp_ge := quad_le_exp hlam_pos.le
      rw [show (1 / 10) * (((v : ℝ) - lam) * Real.exp lam / lam) =
        ((v : ℝ) - lam) * Real.exp lam / (10 * lam) by ring, one_le_div (by positivity)]
      nlinarith [Real.sq_sqrt hlam_pos.le]
    linarith
  · have hcoef_le : ((v : ℝ) - lam + 1) / (v : ℝ) ≤ 2 * (((v : ℝ) - lam) / lam) := by
      rw [mul_div_assoc', div_le_div_iff₀ hv_pos hlam_pos]; nlinarith
    have hterm1 : ((v : ℝ) - lam + 1) / (v : ℝ) *
        (∑ k ∈ Finset.Icc 1 v, lam ^ k / (k.factorial : ℝ)) ≤
        2 * (((v : ℝ) - lam) * Real.exp lam / lam) :=
      (mul_le_mul hcoef_le (poisson_sum_Icc_le_exp hlam_pos.le v)
        (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans_eq (by ring)
    have hlog_le : (v : ℝ) + (v : ℝ) * Real.log (lam / (v : ℝ)) ≤ lam := by
      have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hlam_pos hv_pos))
        hv_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hv_pos.ne', mul_one] at h2; linarith
    have hsq_ge : Real.sqrt lam ≤ Real.sqrt (2 * Real.pi * (v : ℝ)) :=
      Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
    have hterm_v : lam ^ v / (v.factorial : ℝ) ≤ ((v : ℝ) - lam) * Real.exp lam / lam := by
      calc lam ^ v / (v.factorial : ℝ)
          ≤ (1 / Real.sqrt (2 * Real.pi * (v : ℝ))) *
              Real.exp ((v : ℝ) + (v : ℝ) * Real.log (lam / (v : ℝ))) :=
            (poisson_term_stirling_bounds hlam_pos hv1).2
        _ ≤ (1 / Real.sqrt lam) * Real.exp lam :=
            mul_le_mul (div_le_div_of_nonneg_left zero_le_one hsq_pos hsq_ge)
              (Real.exp_le_exp.mpr hlog_le) (Real.exp_pos _).le (by positivity)
        _ = (Real.sqrt lam / lam) * Real.exp lam := by
            congr 1
            rw [div_eq_div_iff hsq_pos.ne' hlam_pos.ne', one_mul, Real.mul_self_sqrt hlam_pos.le]
        _ ≤ (((v : ℝ) - lam) / lam) * Real.exp lam := by gcongr
        _ = ((v : ℝ) - lam) * Real.exp lam / lam := by ring
    have hlv : lam / (v : ℝ) ≤ 1 := (div_le_one hv_pos).mpr hv_gt_lam.le
    have hterm2 : (lam / (v : ℝ)) * (lam ^ v / (v.factorial : ℝ) - 1) ≤
        ((v : ℝ) - lam) * Real.exp lam / lam := by
      have h1 : (lam / (v : ℝ)) * (lam ^ v / (v.factorial : ℝ) - 1) ≤
          (lam / (v : ℝ)) * (lam ^ v / (v.factorial : ℝ)) := by
        nlinarith [div_nonneg hlam_pos.le hv_pos.le]
      have h2 := mul_le_mul_of_nonneg_right hlv (by positivity : 0 ≤ lam ^ v / (v.factorial : ℝ))
      linarith
    linarith

end Papers.arxiv_2603_19212
