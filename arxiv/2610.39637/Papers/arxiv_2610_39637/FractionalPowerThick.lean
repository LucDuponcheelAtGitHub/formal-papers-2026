module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.Syndetic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2610_39637.Defs

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.OuterMeasure.AE

/-!
# Fractional-Power Sets, Thick Sumsets, Divided Differences, and Taylor Blocks (`Q413`)

This module formalizes the fractional-power Diophantine sets
`A_x(γ) = {n ∈ ℕ_{≥ 1} : n = 1 ∨ {n^γ x} ≤ 1 / log n}` (`fracPowerSet γ x`), the thick-set sumset
lemma (`lem_thick`), the divided-difference proof of the integer-exponent irrational obstruction
(`thm_413_b`), the rational-parameter remark (`fracPowerSet_rational_sumset`), the Lagrange-form
Taylor expansion (`taylor_rpow`), the dyadic block inclusion lemma (`lem_En`), and the
Borel–Cantelli reduction of almost-everywhere thickness to dyadic bad-set measure decay from
Section 11 (`sections/integers_B.tex`,
lines 308–418 and 511–517) of Shisheng Li and Yong Su, *Solutions to several problems on infinite
sumset configurations* (`arXiv:2610.39637v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_39637.fracPowerSet`: the set
  `{n ∈ ℕ_{≥ 1} : n = 1 ∨ {n^γ x} ≤ 1 / log n}`.
* `Papers.arxiv_2610_39637.lem_thick`: every thick set `A ⊆ ℕ` (`Set.IsThick A`) contains
  `sumset B C` for infinite subsets `B, C ⊆ posNatSet`.
* `Papers.arxiv_2610_39637.divided_difference_pow`: the `d`-th divided difference of
  `c ↦ (b + c)^d` at `d + 1` distinct integer nodes equals `1`.
* `Papers.arxiv_2610_39637.thm_413_b`: for `d ∈ ℕ` and irrational `x`, `fracPowerSet d x`
  contains no `B + F` with `B ⊆ posNatSet` infinite and `F ⊆ ℤ`, `|F| = d + 1`, and in particular
  no infinite sumset `B + C`.
* `Papers.arxiv_2610_39637.fracPowerSet_rational_sumset`: for integer `d ≥ 1` and rational
  `x = p / q` (`q ≥ 1`), `fracPowerSet d (p / q)` contains `B + C` for infinite `B, C ⊆ posNatSet`.
* `Papers.arxiv_2610_39637.lem_En`: for `γ ∈ ℝ`, `L ≥ 1`, and `X₀ ∈ ℝ`, large dyadic good
  events `fracPowerGoodEvent γ L N n` on `[-X₀, X₀]` place `{n, ..., n + L - 1}` inside
  `fracPowerSet γ x`.
* `Papers.arxiv_2610_39637.ae_isThick_fracPowerSet_of_tendsto_badSet`: reduction of
  almost-everywhere thickness of `fracPowerSet γ x` to measure decay of `fracPowerBadSet`.

## Source correspondence

* `sections/integers_B.tex` (`\label{IB:q:413}`, lines 316–418, 511–517).

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Polynomial Real Set Topology

namespace Papers.arxiv_2610_39637

/-! ### Fractional-power Diophantine sets `A_x(γ)` -/

/-- The fractional-power Diophantine set
`A_x(γ) = {n ∈ ℕ_{≥ 1} : n = 1 ∨ {n^γ x} ≤ 1 / log n}`. Setting `1 ∈ A_x(γ)` avoids the undefined
expression `1 / log 1` and does not affect containment of sumsets `B + C` with `B, C ⊆ ℕ_{≥ 1}`. -/
noncomputable def fracPowerSet (γ x : ℝ) : Set ℕ :=
  {n ∈ posNatSet | n = 1 ∨ Int.fract ((n : ℝ) ^ γ * x) ≤ 1 / Real.log (n : ℝ)}

lemma fracPowerSet_def (γ x : ℝ) :
    fracPowerSet γ x =
      {n ∈ posNatSet | n = 1 ∨ Int.fract ((n : ℝ) ^ γ * x) ≤ 1 / Real.log (n : ℝ)} := by
  rfl

@[simp, grind =]
lemma mem_fracPowerSet_iff {γ x : ℝ} {n : ℕ} :
    n ∈ fracPowerSet γ x ↔
      1 ≤ n ∧ (n = 1 ∨ Int.fract ((n : ℝ) ^ γ * x) ≤ 1 / Real.log (n : ℝ)) := by
  rw [fracPowerSet_def]
  simp [mem_posNatSet_iff]

lemma mem_fracPowerSet_iff_two_le {γ x : ℝ} {n : ℕ} :
    n ∈ fracPowerSet γ x ↔
      1 ≤ n ∧ (2 ≤ n → Int.fract ((n : ℝ) ^ γ * x) ≤ 1 / Real.log (n : ℝ)) := by
  rw [mem_fracPowerSet_iff]
  constructor
  · rintro ⟨hn1, rfl | hfr⟩
    · exact ⟨hn1, fun h2 ↦ absurd h2 (by omega)⟩
    · exact ⟨hn1, fun _ ↦ hfr⟩
  · rintro ⟨hn1, hfr⟩
    rcases eq_or_ne n 1 with rfl | hne
    · exact ⟨hn1, Or.inl rfl⟩
    · exact ⟨hn1, Or.inr (hfr (by omega))⟩

lemma fracPowerSet_subset_posNatSet (γ x : ℝ) : fracPowerSet γ x ⊆ posNatSet := by
  intro _ hn
  rw [mem_posNatSet_iff]
  exact (mem_fracPowerSet_iff.mp hn).1

lemma one_mem_fracPowerSet (γ x : ℝ) : 1 ∈ fracPowerSet γ x := by
  rw [mem_fracPowerSet_iff]
  exact ⟨le_rfl, Or.inl rfl⟩

/-! ### Thick sets contain infinite sumsets (`lem_thick`) -/

private lemma isThick_exists_gt {A : Set ℕ} (hA : A.IsThick) (M L : ℕ) :
    ∃ n : ℕ, M < n ∧ ∀ h ≤ L, n + h ∈ A := by
  obtain ⟨a, ha⟩ := Set.isThick_iff.mp hA (M + 1 + L + 1)
  refine ⟨a + (M + 1), by omega, fun h hh ↦ ?_⟩
  rw [add_assoc]
  exact ha (M + 1 + h) (by omega)

/-- Every thick set `A ⊆ ℕ` (`Set.IsThick A`) contains `B + C` for infinite subsets
`B, C ⊆ posNatSet`. -/
theorem lem_thick {A : Set ℕ} (hA : A.IsThick) :
    ∃ B C : Set ℕ,
      B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧ sumset B C ⊆ A := by
  choose nb hnb using fun c : ℕ ↦ isThick_exists_gt hA c c
  let seq : ℕ → ℕ × ℕ := fun j ↦
    Nat.rec (nb 0, nb (nb 0)) (fun _ p ↦ (nb p.2, nb (nb p.2))) j
  have hs : ∀ j, seq (j + 1) = (nb (seq j).2, nb (nb (seq j).2)) := fun _ ↦ rfl
  let b : ℕ → ℕ := fun j ↦ (seq j).1
  let c : ℕ → ℕ := fun j ↦ (seq j).2
  have hcb : ∀ j, c j = nb (b j) := by
    intro j
    cases j with
    | zero => rfl
    | succ j => simp only [c, b, hs]
  have hbc : ∀ j, b (j + 1) = nb (c j) := fun j ↦ by simp only [b, c, hs]
  have hb_lt_c : ∀ j, b j < c j := fun j ↦ by
    rw [hcb]
    exact (hnb (b j)).1
  have hc_lt_b : ∀ j, c j < b (j + 1) := fun j ↦ by
    rw [hbc]
    exact (hnb (c j)).1
  have hbmono : StrictMono b :=
    strictMono_nat_of_lt_succ fun j ↦ (hb_lt_c j).trans (hc_lt_b j)
  have hcmono : StrictMono c :=
    strictMono_nat_of_lt_succ fun j ↦ (hc_lt_b j).trans (hb_lt_c (j + 1))
  have hb_pos : Set.range b ⊆ posNatSet := by
    rintro _ ⟨j, rfl⟩
    rw [mem_posNatSet_iff]
    cases j with
    | zero =>
      have h0 : 0 < nb 0 := (hnb 0).1
      exact h0
    | succ j =>
      have h1 : c j < b (j + 1) := hc_lt_b j
      omega
  have hc_pos : Set.range c ⊆ posNatSet := by
    rintro _ ⟨j, rfl⟩
    rw [mem_posNatSet_iff]
    have h1 : b j < c j := hb_lt_c j
    omega
  have hIb : ∀ j, ∀ h ≤ c j, b (j + 1) + h ∈ A := fun j ↦ by
    rw [hbc]
    exact (hnb (c j)).2
  have hIc : ∀ j, ∀ h ≤ b j, c j + h ∈ A := fun j ↦ by
    rw [hcb]
    exact (hnb (b j)).2
  refine ⟨Set.range b, Set.range c, hb_pos, hc_pos,
    Set.infinite_range_of_injective hbmono.injective,
    Set.infinite_range_of_injective hcmono.injective, ?_⟩
  rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
  rcases lt_or_ge i j with hij | hij
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact hIb j' (c i) (hcmono.monotone (by omega))
  · rw [add_comm]
    exact hIc i (b j) (hbmono.monotone hij)

/-! ### Divided differences and integer-exponent obstruction (`thm_413_b`) -/

/-- The `d`-th divided difference of `c ↦ (b + c)^d` at `d + 1` distinct integer nodes equals its
leading coefficient `1`. -/
theorem divided_difference_pow (d : ℕ) (F : Finset ℤ) (hF : F.card = d + 1) (b : ℝ) :
    ∑ c ∈ F, (b + (c : ℝ)) ^ d / ∏ j ∈ F.erase c, ((c : ℝ) - (j : ℝ)) = 1 := by
  have hinj : Set.InjOn (fun c : ℤ ↦ (c : ℝ)) (F : Set ℤ) := fun _ _ _ _ h ↦
    Int.cast_injective h
  have hdeg : ((Polynomial.X + Polynomial.C b) ^ d : ℝ[X]).degree < F.card := by
    rw [hF, degree_pow, degree_X_add_C, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.lt_succ_self d
  have h := Lagrange.coeff_eq_sum hinj hdeg
  rw [hF, Nat.add_sub_cancel] at h
  have h1 : ((Polynomial.X + Polynomial.C b) ^ d : ℝ[X]).coeff d = 1 := by
    have hm := (monic_X_add_C b).pow d
    simpa [natDegree_pow, natDegree_X_add_C] using hm.coeff_natDegree
  rw [h1] at h
  rw [h]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp [eval_pow, add_comm]

/-- Common integer denominator `∏_{c ∈ F} ∏_{j ∈ F \ {c}} (c - j)` of the Lagrange weights on `F`.
-/
def dividedDiffDenom (F : Finset ℤ) : ℤ :=
  ∏ c ∈ F, ∏ j ∈ F.erase c, (c - j)

lemma dividedDiffDenom_def (F : Finset ℤ) :
    dividedDiffDenom F = ∏ c ∈ F, ∏ j ∈ F.erase c, (c - j) := by
  rfl

/-- Cleared-denominator integer Lagrange weight `∏_{c' ∈ F \ {c}} ∏_{j ∈ F \ {c'}} (c' - j)`. -/
def dividedDiffWeight (F : Finset ℤ) (c : ℤ) : ℤ :=
  ∏ c' ∈ F.erase c, ∏ j ∈ F.erase c', (c' - j)

lemma dividedDiffWeight_def (F : Finset ℤ) (c : ℤ) :
    dividedDiffWeight F c = ∏ c' ∈ F.erase c, ∏ j ∈ F.erase c', (c' - j) := by
  rfl

private lemma prod_erase_sub_ne_zero (F : Finset ℤ) (c : ℤ) :
    ∏ j ∈ F.erase c, ((c : ℝ) - (j : ℝ)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  have hne : j ≠ c := Finset.ne_of_mem_erase hj
  rw [sub_ne_zero]
  exact_mod_cast hne.symm

lemma dividedDiffDenom_ne_zero (F : Finset ℤ) : dividedDiffDenom F ≠ 0 := by
  have hR : ((dividedDiffDenom F : ℤ) : ℝ) ≠ 0 := by
    rw [dividedDiffDenom_def]
    push_cast
    rw [Finset.prod_ne_zero_iff]
    exact fun c _ ↦ prod_erase_sub_ne_zero F c
  exact_mod_cast hR

private lemma dividedDiffWeight_cast_eq (F : Finset ℤ) {c : ℤ} (hc : c ∈ F) :
    (dividedDiffWeight F c : ℝ) =
      (dividedDiffDenom F : ℝ) / ∏ j ∈ F.erase c, ((c : ℝ) - (j : ℝ)) := by
  rw [eq_div_iff (prod_erase_sub_ne_zero F c), dividedDiffWeight_def, dividedDiffDenom_def]
  push_cast
  exact Finset.prod_erase_mul F (fun c' ↦ ∏ j ∈ F.erase c', ((c' : ℝ) - (j : ℝ))) hc

/-- Integer-weight form of `divided_difference_pow`:
`∑_{c ∈ F} dividedDiffWeight F c * (b + c)^d = dividedDiffDenom F`. -/
lemma sum_dividedDiffWeight (d : ℕ) (F : Finset ℤ) (hF : F.card = d + 1) (b : ℝ) :
    ∑ c ∈ F, (dividedDiffWeight F c : ℝ) * (b + (c : ℝ)) ^ d = dividedDiffDenom F := by
  have h := divided_difference_pow d F hF b
  calc
    ∑ c ∈ F, (dividedDiffWeight F c : ℝ) * (b + (c : ℝ)) ^ d
      = ∑ c ∈ F, (dividedDiffDenom F : ℝ) *
          ((b + (c : ℝ)) ^ d / ∏ j ∈ F.erase c, ((c : ℝ) - (j : ℝ))) := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [dividedDiffWeight_cast_eq F hc]
        ring
    _ = dividedDiffDenom F := by
        rw [← Finset.mul_sum, h, mul_one]

private lemma min_fract_le_abs_sub_int {y : ℝ} (m : ℤ) :
    min (Int.fract y) (1 - Int.fract y) ≤ |y - (m : ℝ)| := by
  have hf := Int.floor_add_fract y
  rcases le_or_gt m ⌊y⌋ with h | h
  · have hm : (m : ℝ) ≤ ⌊y⌋ := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith [Int.fract_nonneg y])]
    exact (min_le_left _ _).trans (by linarith)
  · have hm : (⌊y⌋ : ℝ) + 1 ≤ m := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith [Int.fract_lt_one y])]
    exact (min_le_right _ _).trans (by linarith)

private lemma min_fract_pos_of_irrational {y : ℝ} (hy : Irrational y) :
    0 < min (Int.fract y) (1 - Int.fract y) := by
  have h0 : Int.fract y ≠ 0 := by
    intro h
    rw [Int.fract, sub_eq_zero] at h
    exact hy.ne_int ⌊y⌋ h
  exact lt_min (lt_of_le_of_ne (Int.fract_nonneg y) h0.symm) (by linarith [Int.fract_lt_one y])

/-- Finset version of `thm_413_b`: for `d ∈ ℕ` and irrational `x`, `fracPowerSet d x` contains no
shifted infinite set `B + F` with `B ⊆ ℕ` infinite and `F : Finset ℤ`, `F.card = d + 1`. -/
theorem thm_413_b_finset (d : ℕ) {x : ℝ} (hx : Irrational x) {B : Set ℕ} (hB : B.Infinite)
    (F : Finset ℤ) (hF : F.card = d + 1) :
    ¬ sumset (((↑) : ℕ → ℤ) '' B) (F : Set ℤ) ⊆ ((↑) : ℕ → ℤ) '' fracPowerSet (d : ℝ) x := by
  intro hsub
  set D := dividedDiffDenom F
  have hD : D ≠ 0 := dividedDiffDenom_ne_zero F
  have hDx : Irrational ((D : ℝ) * x) := hx.intCast_mul hD
  set ε := min (Int.fract ((D : ℝ) * x)) (1 - Int.fract ((D : ℝ) * x))
  have hε : 0 < ε := min_fract_pos_of_irrational hDx
  set K : ℝ := ∑ c ∈ F, |(dividedDiffWeight F c : ℝ)|
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set η : ℝ := ε / (K + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  set T : ℝ := Real.exp (1 / η) + 2 + ∑ c ∈ F, |(c : ℝ)|
  obtain ⟨b, hbB, hbT⟩ := hB.exists_gt ⌈T⌉₊
  have hbT' : T < (b : ℝ) := by
    have hceil := Nat.le_ceil T
    have hbR : (⌈T⌉₊ : ℝ) < (b : ℝ) := by exact_mod_cast hbT
    linarith
  have hfr : ∀ c ∈ F, Int.fract (((b : ℝ) + (c : ℝ)) ^ d * x) ≤ η := by
    intro c hc
    have hcabs : |(c : ℝ)| ≤ ∑ c' ∈ F, |(c' : ℝ)| :=
      Finset.single_le_sum (f := fun c' : ℤ ↦ |(c' : ℝ)|) (fun _ _ ↦ abs_nonneg _) hc
    have hcge : -(∑ c' ∈ F, |(c' : ℝ)|) ≤ (c : ℝ) := by
      have hneg := neg_abs_le (c : ℝ)
      linarith
    have hbig : Real.exp (1 / η) + 2 ≤ (b : ℝ) + (c : ℝ) := by linarith
    obtain ⟨n, hn, hneq⟩ := hsub ⟨(b : ℤ), ⟨b, hbB, rfl⟩, c, hc, rfl⟩
    have hnR : (n : ℝ) = (b : ℝ) + (c : ℝ) := by exact_mod_cast hneq
    have hexp := Real.exp_pos (1 / η)
    have hn2 : 2 ≤ n := by
      have h2R : (2 : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast h2R
    have hcond := (mem_fracPowerSet_iff_two_le.mp hn).2 hn2
    rw [Real.rpow_natCast, hnR] at hcond
    have hlog : 1 / η ≤ Real.log ((b : ℝ) + (c : ℝ)) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith
    calc
      Int.fract (((b : ℝ) + (c : ℝ)) ^ d * x) ≤ 1 / Real.log ((b : ℝ) + (c : ℝ)) := hcond
      _ ≤ 1 / (1 / η) := one_div_le_one_div_of_le (by positivity) hlog
      _ = η := one_div_one_div η
  set m : ℤ := ∑ c ∈ F, dividedDiffWeight F c * ⌊((b : ℝ) + (c : ℝ)) ^ d * x⌋
  have hsum : (D : ℝ) * x - (m : ℝ) =
      ∑ c ∈ F, (dividedDiffWeight F c : ℝ) * Int.fract (((b : ℝ) + (c : ℝ)) ^ d * x) := by
    have h1 := sum_dividedDiffWeight d F hF (b : ℝ)
    have h2 : (D : ℝ) * x =
        ∑ c ∈ F, (dividedDiffWeight F c : ℝ) * (((b : ℝ) + (c : ℝ)) ^ d * x) := by
      rw [← h1, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h2]
    simp only [m]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Int.fract]
    ring
  have hle : |(D : ℝ) * x - (m : ℝ)| ≤ K * η := by
    rw [hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun c hc ↦ ?_
    rw [abs_mul, abs_of_nonneg (Int.fract_nonneg (((b : ℝ) + (c : ℝ)) ^ d * x))]
    exact mul_le_mul_of_nonneg_left (hfr c hc) (abs_nonneg _)
  have hKη : K * η < ε := by
    have heq : K * η = ε * (K / (K + 1)) := by
      simp only [η]
      field_simp
    rw [heq]
    have hlt1 : K / (K + 1) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    nlinarith
  have hdist := min_fract_le_abs_sub_int (y := (D : ℝ) * x) m
  linarith

/-- Set-cardinality version of `thm_413_b`: for `d ∈ ℕ` and irrational `x`, `fracPowerSet d x`
contains no `B + F` with `B ⊆ ℕ` infinite and `F : Set ℤ`, `F.ncard = d + 1`. -/
theorem thm_413_b_set (d : ℕ) {x : ℝ} (hx : Irrational x) {B : Set ℕ} (hB : B.Infinite)
    {F : Set ℤ} (hF : F.ncard = d + 1) :
    ¬ sumset (((↑) : ℕ → ℤ) '' B) F ⊆ ((↑) : ℕ → ℤ) '' fracPowerSet (d : ℝ) x := by
  have hFfin : F.Finite := Set.finite_of_ncard_ne_zero (by omega)
  have hcard : hFfin.toFinset.card = d + 1 := by
    rw [← Set.ncard_eq_toFinset_card F hFfin]
    exact hF
  simpa [hFfin.coe_toFinset] using thm_413_b_finset d hx hB hFfin.toFinset hcard

/-- Infinite-sumset clause of `thm_413_b`: for `d ∈ ℕ` and irrational `x`, `fracPowerSet d x`
contains no sumset `B + C` with `B, C ⊆ ℕ` infinite. -/
theorem thm_413_b_sumset (d : ℕ) {x : ℝ} (hx : Irrational x) {B C : Set ℕ} (hB : B.Infinite)
    (hC : C.Infinite) : ¬ sumset B C ⊆ fracPowerSet (d : ℝ) x := by
  intro hsub
  obtain ⟨F₀, hF₀C, hF₀card⟩ := hC.exists_subset_card_eq (d + 1)
  set F : Finset ℤ := F₀.map Nat.castEmbedding
  have hF : F.card = d + 1 := by simp [F, hF₀card]
  refine thm_413_b_finset d hx hB F hF ?_
  rintro z ⟨_, ⟨b, hb, rfl⟩, c, hc, rfl⟩
  simp only [F, Finset.coe_map, Set.mem_image, Finset.mem_coe] at hc
  obtain ⟨c', hc', rfl⟩ := hc
  exact ⟨b + c', hsub ⟨b, hb, c', hF₀C hc', rfl⟩, by simp⟩

/-- **Integer-exponent irrational obstruction (`thm_413_b`)**: for `d ∈ ℕ` and
irrational `x ∈ ℝ`, `fracPowerSet d x` contains no `B + F` with `B ⊆ posNatSet` infinite and
`F ⊆ ℤ`, `F.ncard = d + 1`; in particular, it contains no infinite sumset `B + C` with
`B, C ⊆ posNatSet` infinite. -/
theorem thm_413_b (d : ℕ) {x : ℝ} (hx : Irrational x) :
    (∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite →
      ∀ F : Set ℤ, F.ncard = d + 1 →
        ¬ sumset (((↑) : ℕ → ℤ) '' B) F ⊆ ((↑) : ℕ → ℤ) '' fracPowerSet (d : ℝ) x) ∧
      ∀ B C : Set ℕ, B ⊆ posNatSet → C ⊆ posNatSet → B.Infinite → C.Infinite →
        ¬ sumset B C ⊆ fracPowerSet (d : ℝ) x := by
  exact ⟨fun _ _ hB _ hF ↦ thm_413_b_set d hx hB hF,
    fun _ _ _ _ hB hC ↦ thm_413_b_sumset d hx hB hC⟩

/-! ### Rational-parameter remark (`qℕ ⊆ A_{p/q}(d)`) -/

/-- For integer `d ≥ 1` and rational `x = p / q` (`q ≥ 1`), every positive multiple `q * k` lies in
`fracPowerSet d (p / q)`. -/
theorem fracPowerSet_rational_mem {d : ℕ} (hd : 1 ≤ d) (p : ℤ) {q : ℕ} (hq : 1 ≤ q) {k : ℕ}
    (hk : 1 ≤ k) : q * k ∈ fracPowerSet (d : ℝ) ((p : ℝ) / (q : ℝ)) := by
  rw [mem_fracPowerSet_iff_two_le]
  refine ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), fun _ ↦ ?_⟩
  rw [Real.rpow_natCast]
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hint : ((q * k : ℕ) : ℝ) ^ (e + 1) * ((p : ℝ) / (q : ℝ)) =
      (((q : ℤ) ^ e * (k : ℤ) ^ (e + 1) * p : ℤ) : ℝ) := by
    push_cast
    field_simp
    ring
  rw [hint, Int.fract_intCast]
  exact div_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q * k)))

/-- For integer `d ≥ 1` and rational `x = p / q` (`q ≥ 1`), `fracPowerSet d (p / q)` contains
`sumset B C` for infinite subsets `B = C = {q * k | k ≥ 1} ⊆ posNatSet`. -/
theorem fracPowerSet_rational_sumset {d : ℕ} (hd : 1 ≤ d) (p : ℤ) {q : ℕ} (hq : 1 ≤ q) :
    ∃ B C : Set ℕ,
      B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
        sumset B C ⊆ fracPowerSet (d : ℝ) ((p : ℝ) / (q : ℝ)) := by
  set Q : Set ℕ := {n | ∃ k, 1 ≤ k ∧ n = q * k}
  have hQpos : Q ⊆ posNatSet := by
    rintro _ ⟨k, hk, rfl⟩
    rw [mem_posNatSet_iff]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hQinf : Q.Infinite := by
    have hsub : Set.range (fun k : ℕ ↦ q * (k + 1)) ⊆ Q := by
      rintro _ ⟨k, rfl⟩
      exact ⟨k + 1, by omega, rfl⟩
    refine Set.Infinite.mono hsub (Set.infinite_range_of_injective fun a b h ↦ ?_)
    have hab := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) h
    omega
  refine ⟨Q, Q, hQpos, hQpos, hQinf, hQinf, ?_⟩
  rintro _ ⟨_, ⟨k, hk, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
  rw [← mul_add]
  exact fracPowerSet_rational_mem hd p hq (by omega)

/-! ### Taylor expansion, dyadic good events, and `lem_En` -/

/-- Generalized binomial coefficient `binom(γ, j) = γ (γ - 1) ⋯ (γ - j + 1) / j!`. -/
noncomputable def genBinom (γ : ℝ) (j : ℕ) : ℝ :=
  (descPochhammer ℝ j).eval γ / (j.factorial : ℝ)

lemma genBinom_def (γ : ℝ) (j : ℕ) :
    genBinom γ j = (descPochhammer ℝ j).eval γ / (j.factorial : ℝ) := by
  rfl

/-- Taylor coefficient `c_j(s) = binom(γ, j) s^{γ - j}` of `t ↦ t^γ` at `s`. -/
noncomputable def fracPowerCoeff (γ : ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  genBinom γ j * s ^ (γ - (j : ℝ))

lemma fracPowerCoeff_def (γ : ℝ) (j : ℕ) (s : ℝ) :
    fracPowerCoeff γ j s = genBinom γ j * s ^ (γ - (j : ℝ)) := by
  rfl

/-- Taylor's formula with Lagrange remainder for `t ↦ t^γ` (`\eqref{IB:eq:taylor}`): for `s > 0`
and `h ≥ 0`, there exists `ξ ∈ [s, s + h]` with
`(s + h)^γ = ∑_{j ≤ k} c_j(s) h^j + binom(γ, k + 1) ξ^{γ - (k + 1)} h^{k + 1}`. -/
lemma taylor_rpow (γ : ℝ) (k : ℕ) {s h : ℝ} (hs : 0 < s) (hh : 0 ≤ h) :
    ∃ ξ ∈ Set.Icc s (s + h), (s + h) ^ γ =
      ∑ j ∈ Finset.range (k + 1), fracPowerCoeff γ j s * h ^ j +
        genBinom γ (k + 1) * ξ ^ (γ - ((k + 1 : ℕ) : ℝ)) * h ^ (k + 1) := by
  rcases hh.eq_or_lt with rfl | hh
  · refine ⟨s, ⟨le_rfl, by simp⟩, ?_⟩
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun j _ ↦ by simp]
    simp [fracPowerCoeff_def, genBinom_def]
  set f : ℝ → ℝ := fun x ↦ x ^ γ
  have hne : s ≠ s + h := by linarith
  have hsub : Set.uIcc s (s + h) ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le (by linarith)]
    exact fun x hx ↦ lt_of_lt_of_le hs hx.1
  have hcd : ContDiffOn ℝ (k + 1 : ℕ) f (Set.uIcc s (s + h)) := fun x hx ↦
    (Real.contDiffAt_rpow_const_of_ne (ne_of_gt (hsub hx))).contDiffWithinAt
  obtain ⟨ξ, hξ, hT⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv hne (by exact_mod_cast hcd)
  rw [Set.uIoo_of_le (by linarith)] at hξ
  refine ⟨ξ, ⟨hξ.1.le, hξ.2.le⟩, ?_⟩
  have hu : UniqueDiffOn ℝ (Set.uIcc s (s + h)) := uniqueDiffOn_uIcc hne
  have hmem : s ∈ Set.uIcc s (s + h) := Set.left_mem_uIcc
  rw [taylor_within_apply] at hT
  have hterm : ∀ j ∈ Finset.range (k + 1),
      ((j.factorial : ℝ)⁻¹ * (s + h - s) ^ j) •
          iteratedDerivWithin j f (Set.uIcc s (s + h)) s =
        fracPowerCoeff γ j s * h ^ j := by
    intro j _
    rw [iteratedDerivWithin_eq_iteratedDeriv hu
      (Real.contDiffAt_rpow_const_of_ne (ne_of_gt hs)) hmem,
      iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, smul_eq_mul,
      fracPowerCoeff_def, genBinom_def]
    ring_nf
  rw [Finset.sum_congr rfl hterm, iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const] at hT
  rw [genBinom_def]
  have hsh : s + h - s = h := by ring
  rw [hsh] at hT
  push_cast at hT ⊢
  field_simp at hT ⊢
  linarith

/-- Dyadic window scale `η_N = 1 / log (4 N)`. -/
noncomputable def fracPowerEta (N : ℕ) : ℝ :=
  1 / Real.log (4 * (N : ℝ))

lemma fracPowerEta_def (N : ℕ) : fracPowerEta N = 1 / Real.log (4 * (N : ℝ)) := by
  rfl

lemma fracPowerEta_pos {N : ℕ} (hN : 1 ≤ N) : 0 < fracPowerEta N := by
  rw [fracPowerEta_def]
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact one_div_pos.mpr (Real.log_pos (by linarith))

lemma fracPowerEta_lt_one {N : ℕ} (hN : 1 ≤ N) : fracPowerEta N < 1 := by
  rw [fracPowerEta_def]
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h4 : (4 : ℝ) ≤ 4 * (N : ℝ) := by linarith
  have hl : 1 < Real.log (4 * (N : ℝ)) := by
    have hle : Real.log 4 ≤ Real.log (4 * (N : ℝ)) := Real.log_le_log (by norm_num) h4
    have h4e : 1 < Real.log 4 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have hexp := Real.exp_one_lt_three
      linarith
    linarith
  rwa [div_lt_one (by linarith)]

/-- Higher-order Diophantine tolerance `ρ_N = η_N / (16 (⌊γ⌋₊ + 1) L^{⌊γ⌋₊})`. -/
noncomputable def fracPowerRho (γ : ℝ) (L N : ℕ) : ℝ :=
  fracPowerEta N / (16 * ((⌊γ⌋₊ : ℝ) + 1) * (L : ℝ) ^ ⌊γ⌋₊)

lemma fracPowerRho_def (γ : ℝ) (L N : ℕ) :
    fracPowerRho γ L N = fracPowerEta N / (16 * ((⌊γ⌋₊ : ℝ) + 1) * (L : ℝ) ^ ⌊γ⌋₊) := by
  rfl

lemma fracPowerRho_pos {γ : ℝ} {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N) :
    0 < fracPowerRho γ L N := by
  rw [fracPowerRho_def]
  have hη := fracPowerEta_pos hN
  have hL' : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  positivity

lemma fracPowerRho_le_eta_div_eight {γ : ℝ} {L N : ℕ} (hL : 1 ≤ L) (hN : 1 ≤ N) :
    fracPowerRho γ L N ≤ fracPowerEta N / 8 := by
  rw [fracPowerRho_def]
  have hη := fracPowerEta_pos hN
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ ⌊γ⌋₊ := one_le_pow₀ (by exact_mod_cast hL)
  have hk : (0 : ℝ) ≤ (⌊γ⌋₊ : ℝ) := Nat.cast_nonneg _
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hden : (8 : ℝ) ≤ 16 * ((⌊γ⌋₊ : ℝ) + 1) * (L : ℝ) ^ ⌊γ⌋₊ := by nlinarith
  nlinarith

/-- The dyadic good event `E_n`: points `x ∈ ℝ` with `{c_0(n) x} ∈ [η_N / 4, η_N / 2]` and
`‖c_j(n) x‖ = |c_j(n) x - round (c_j(n) x)| ≤ ρ_N` for `1 ≤ j ≤ ⌊γ⌋₊`. -/
def fracPowerGoodEvent (γ : ℝ) (L N n : ℕ) : Set ℝ :=
  {x : ℝ |
    Int.fract (fracPowerCoeff γ 0 (n : ℝ) * x) ∈
        Set.Icc (fracPowerEta N / 4) (fracPowerEta N / 2) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ ⌊γ⌋₊ →
        |fracPowerCoeff γ j (n : ℝ) * x -
          (round (fracPowerCoeff γ j (n : ℝ) * x) : ℝ)| ≤ fracPowerRho γ L N}

lemma fracPowerGoodEvent_def (γ : ℝ) (L N n : ℕ) :
    fracPowerGoodEvent γ L N n =
      {x : ℝ |
        Int.fract (fracPowerCoeff γ 0 (n : ℝ) * x) ∈
            Set.Icc (fracPowerEta N / 4) (fracPowerEta N / 2) ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ ⌊γ⌋₊ →
            |fracPowerCoeff γ j (n : ℝ) * x -
              (round (fracPowerCoeff γ j (n : ℝ) * x) : ℝ)| ≤ fracPowerRho γ L N} := by
  rfl

private lemma tendsto_rpow_mul_log_four {s : ℝ} (hs : s < 0) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ s * Real.log (4 * (N : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ s) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (y := -s) (by linarith)
  have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (-s)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by linarith : 0 < -s)).tendsto_div_nhds_zero
  have h3 : Tendsto (fun x : ℝ ↦ x ^ s * Real.log 4 + Real.log x / x ^ (-s)) atTop (𝓝 0) := by
    simpa using (h1.mul_const (Real.log 4)).add h2
  have h4 : Tendsto (fun x : ℝ ↦ x ^ s * Real.log (4 * x)) atTop (𝓝 0) := by
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.log_mul (by norm_num) hx.ne', Real.rpow_neg hx.le, div_eq_mul_inv, inv_inv]
    ring
  exact h4.comp tendsto_natCast_atTop_atTop

/-- **Dyadic block inclusion (`lem_En`)**: for `γ ∈ ℝ`, `L ≥ 1`, and
`X₀ ∈ ℝ`, there exists `N₀` such that whenever `N ≥ N₀`, `N ≤ n < 2 N`,
`x ∈ fracPowerGoodEvent γ L N n`, and `|x| ≤ X₀`, every `n + h` (`0 ≤ h < L`) belongs to
`fracPowerSet γ x`. -/
theorem lem_En (γ : ℝ) {L : ℕ} (hL : 1 ≤ L) (X₀ : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ n : ℕ, N ≤ n → n < 2 * N →
      ∀ x ∈ fracPowerGoodEvent γ L N n, |x| ≤ X₀ → ∀ h < L, n + h ∈ fracPowerSet γ x := by
  set k := ⌊γ⌋₊ with hk
  have hγk : γ < (k : ℝ) + 1 := Nat.lt_floor_add_one γ
  set ς := γ - (k : ℝ) with hς
  have hς1 : ς - 1 < 0 := by
    rw [hς]
    linarith
  set gb := genBinom γ (k + 1)
  set K₁ : ℝ := (|X₀| + 1) * |gb| * (L : ℝ) ^ (k + 1) with hK₁
  have hev := (tendsto_rpow_mul_log_four hς1).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (16 * (K₁ + 1)) by positivity))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
  refine ⟨max N₁ (max L 2), fun N hN n hNn hn2N x hx hxX h hh ↦ ?_⟩
  rw [fracPowerGoodEvent_def] at hx
  have hN1 : N₁ ≤ N := le_of_max_le_left hN
  have hNL : L ≤ N := (le_max_left _ _).trans (le_of_max_le_right hN)
  have hN2 : 2 ≤ N := (le_max_right _ _).trans (le_of_max_le_right hN)
  have hNr : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hnr : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hNn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  set η := fracPowerEta N with hη
  have hη0 : 0 < η := fracPowerEta_pos (by omega)
  have hη1 : η < 1 := fracPowerEta_lt_one (by omega)
  have hlog : 0 < Real.log (4 * (N : ℝ)) := Real.log_pos (by linarith)
  obtain ⟨ξ, hξ, hT⟩ := taylor_rpow γ k hnpos (Nat.cast_nonneg h : (0 : ℝ) ≤ (h : ℝ))
  set R := gb * ξ ^ (γ - ((k + 1 : ℕ) : ℝ)) * (h : ℝ) ^ (k + 1) with hR
  have hhL : (h : ℝ) ≤ (L : ℝ) := by exact_mod_cast hh.le
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hRb : |R * x| ≤ η / 16 := by
    have hexp : γ - ((k + 1 : ℕ) : ℝ) = ς - 1 := by
      rw [hς]
      push_cast
      ring
    have hξpos : 0 < ξ := lt_of_lt_of_le hnpos hξ.1
    have h1 : ξ ^ (ς - 1) ≤ (N : ℝ) ^ (ς - 1) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (hnr.trans hξ.1) hς1.le
    have h2 : (h : ℝ) ^ (k + 1) ≤ (L : ℝ) ^ (k + 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hhL _
    have h3 := hN₁ N hN1
    have hNs : 0 ≤ (N : ℝ) ^ (ς - 1) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h4 : K₁ * (N : ℝ) ^ (ς - 1) ≤ η / 16 := by
      have hlt : (N : ℝ) ^ (ς - 1) * Real.log (4 * (N : ℝ)) * (16 * (K₁ + 1)) < 1 := by
        rwa [lt_div_iff₀ (by positivity)] at h3
      have h5 : K₁ * (N : ℝ) ^ (ς - 1) * (16 * Real.log (4 * (N : ℝ))) ≤ 1 := by
        nlinarith [mul_nonneg hNs hlog.le]
      have hη16 : η / 16 = 1 / (16 * Real.log (4 * (N : ℝ))) := by
        rw [hη, fracPowerEta_def]
        field_simp
      rw [hη16, le_div_iff₀ (by positivity)]
      exact h5
    rw [hR, hexp, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hξpos.le (ς - 1)),
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ (h : ℝ)) (k + 1))]
    calc
      |gb| * ξ ^ (ς - 1) * (h : ℝ) ^ (k + 1) * |x|
        ≤ |gb| * (N : ℝ) ^ (ς - 1) * (L : ℝ) ^ (k + 1) * (|X₀| + 1) := by
          gcongr
          exact hxX.trans ((le_abs_self X₀).trans (by linarith))
      _ = K₁ * (N : ℝ) ^ (ς - 1) := by
          rw [hK₁]
          ring
      _ ≤ η / 16 := h4
  set a : ℕ → ℝ := fun j ↦ fracPowerCoeff γ (j + 1) (n : ℝ) * x with ha
  have hθb :
      |∑ j ∈ Finset.range k, (a j - (round (a j) : ℝ)) * (h : ℝ) ^ (j + 1)| ≤ η / 16 := by
    have hρ : fracPowerRho γ L N * (k : ℝ) * (L : ℝ) ^ k ≤ η / 16 := by
      rw [fracPowerRho_def, ← hk, ← hη]
      have hLk : 0 < (L : ℝ) ^ k := by positivity
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hk1 : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hk1 (mul_nonneg hη0.le hLk.le)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ j ∈ Finset.range k, |(a j - (round (a j) : ℝ)) * (h : ℝ) ^ (j + 1)|
        ≤ ∑ _j ∈ Finset.range k, fracPowerRho γ L N * (L : ℝ) ^ k := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [abs_mul,
            abs_of_nonneg (pow_nonneg (Nat.cast_nonneg h : (0 : ℝ) ≤ (h : ℝ)) (j + 1))]
          have hxj := hx.2 (j + 1) (by omega) (by omega)
          refine mul_le_mul hxj ?_ (by positivity) ((abs_nonneg _).trans hxj)
          exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hhL _).trans
            (pow_le_pow_right₀ hL1 (by omega))
      _ = fracPowerRho γ L N * (k : ℝ) * (L : ℝ) ^ k := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ η / 16 := hρ
  set θ₀ := Int.fract (fracPowerCoeff γ 0 (n : ℝ) * x)
  set δ := ∑ j ∈ Finset.range k, (a j - (round (a j) : ℝ)) * (h : ℝ) ^ (j + 1) + R * x with hδ
  set M : ℤ :=
    ⌊fracPowerCoeff γ 0 (n : ℝ) * x⌋ + ∑ j ∈ Finset.range k, round (a j) * (h : ℤ) ^ (j + 1)
    with hM
  have hdec : ((n : ℝ) + (h : ℝ)) ^ γ * x = (M : ℝ) + (θ₀ + δ) := by
    rw [hT, Finset.sum_range_succ']
    have e1 : ∑ j ∈ Finset.range k, a j * (h : ℝ) ^ (j + 1) =
        ∑ j ∈ Finset.range k, (round (a j) : ℝ) * (h : ℝ) ^ (j + 1) +
          ∑ j ∈ Finset.range k, (a j - (round (a j) : ℝ)) * (h : ℝ) ^ (j + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have e2 :
        (∑ j ∈ Finset.range k, fracPowerCoeff γ (j + 1) (n : ℝ) * (h : ℝ) ^ (j + 1) +
            fracPowerCoeff γ 0 (n : ℝ) * (h : ℝ) ^ 0 + R) * x =
          fracPowerCoeff γ 0 (n : ℝ) * x +
            ∑ j ∈ Finset.range k, a j * (h : ℝ) ^ (j + 1) + R * x := by
      simp only [ha, pow_zero, mul_one]
      rw [add_mul, add_mul, Finset.sum_mul]
      have hcomm : ∀ j ∈ Finset.range k,
          fracPowerCoeff γ (j + 1) (n : ℝ) * (h : ℝ) ^ (j + 1) * x =
            fracPowerCoeff γ (j + 1) (n : ℝ) * x * (h : ℝ) ^ (j + 1) := fun _ _ ↦ by ring
      rw [Finset.sum_congr rfl hcomm]
      ring
    rw [e2, e1, hδ, hM]
    have hfl := Int.floor_add_fract (fracPowerCoeff γ 0 (n : ℝ) * x)
    push_cast
    linarith
  have hθ₀ := hx.1
  have hδb : |δ| ≤ η / 8 := by
    rw [hδ]
    refine (abs_add_le _ _).trans ?_
    linarith
  have hlo : η / 8 ≤ θ₀ + δ := by
    have hneg := neg_abs_le δ
    linarith [hθ₀.1]
  have hhi : θ₀ + δ ≤ 5 * η / 8 := by
    have hle := le_abs_self δ
    linarith [hθ₀.2]
  have hfr : Int.fract (((n : ℝ) + (h : ℝ)) ^ γ * x) = θ₀ + δ := by
    rw [Int.fract_eq_iff]
    refine ⟨by linarith, by linarith, M, ?_⟩
    rw [hdec]
    ring
  rw [mem_fracPowerSet_iff_two_le]
  refine ⟨by omega, fun _ ↦ ?_⟩
  push_cast
  rw [hfr]
  have hnh2 : (2 : ℝ) ≤ (n : ℝ) + (h : ℝ) := by
    have hn2R : (2 : ℝ) ≤ (n : ℝ) := hNr.trans hnr
    linarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ (h : ℝ))]
  have hnh4 : (n : ℝ) + (h : ℝ) ≤ 4 * (N : ℝ) := by
    have h1 : (n : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast hn2N
    have h2 : (L : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNL
    linarith
  have hlognh : 0 < Real.log ((n : ℝ) + (h : ℝ)) := Real.log_pos (by linarith)
  have hle : η ≤ 1 / Real.log ((n : ℝ) + (h : ℝ)) := by
    rw [hη, fracPowerEta_def]
    exact one_div_le_one_div_of_le hlognh (Real.log_le_log (by linarith) hnh4)
  linarith

/-! ### Dyadic bad sets and Borel–Cantelli passage to almost-everywhere thickness -/

/-- The dyadic bad set on `[-X₀, X₀]` at scale `N = 2^r`: points `x ∈ [-X₀, X₀]` avoiding
`fracPowerGoodEvent γ L (2^r) n` for all `2^r ≤ n < 2^{r + 1}`. -/
def fracPowerBadSet (γ : ℝ) (L : ℕ) (X₀ : ℝ) (r : ℕ) : Set ℝ :=
  {x : ℝ |
    x ∈ Set.Icc (-X₀) X₀ ∧
      ∀ n : ℕ, 2 ^ r ≤ n → n < 2 ^ (r + 1) → x ∉ fracPowerGoodEvent γ L (2 ^ r) n}

lemma fracPowerBadSet_def (γ : ℝ) (L : ℕ) (X₀ : ℝ) (r : ℕ) :
    fracPowerBadSet γ L X₀ r =
      {x : ℝ |
        x ∈ Set.Icc (-X₀) X₀ ∧
          ∀ n : ℕ, 2 ^ r ≤ n → n < 2 ^ (r + 1) → x ∉ fracPowerGoodEvent γ L (2 ^ r) n} := by
  rfl

/-- If `volume (fracPowerBadSet γ L X₀ r) → 0` as `r → ∞`, then almost every `x ∈ [-X₀, X₀]`
admits a length-`L` block `{n, ..., n + L - 1} ⊆ fracPowerSet γ x`. -/
lemma ae_mem_block_of_tendsto_badSet (γ : ℝ) {L : ℕ} (hL : 1 ≤ L) (X₀ : ℝ)
    (htend : Tendsto (fun r ↦ volume (fracPowerBadSet γ L X₀ r)) atTop (𝓝 0)) :
    ∀ᵐ x : ℝ, x ∈ Set.Icc (-X₀) X₀ → ∃ n : ℕ, ∀ h < L, n + h ∈ fracPowerSet γ x := by
  set S : Set ℝ := ⋃ R : ℕ, ⋂ r ∈ Set.Ici R, fracPowerBadSet γ L X₀ r
  have hS0 : volume S = 0 := by
    refine measure_iUnion_null fun R ↦ ?_
    refine le_antisymm (ge_of_tendsto htend ?_) zero_le
    filter_upwards [eventually_ge_atTop R] with r hr
    exact measure_mono (Set.biInter_subset_of_mem (Set.mem_Ici.mpr hr))
  obtain ⟨N₀, hN₀⟩ := lem_En γ hL X₀
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS0] with x hxS hxI
  have hfreq : ∃ᶠ r in atTop, x ∉ fracPowerBadSet γ L X₀ r := by
    rw [Filter.frequently_atTop]
    intro R
    by_contra hcon
    push Not at hcon
    exact hxS (Set.mem_iUnion.mpr ⟨R, Set.mem_iInter₂.mpr fun r hr ↦ hcon r hr⟩)
  obtain ⟨r, hr, hrN⟩ := (hfreq.and_eventually (eventually_ge_atTop N₀)).exists
  have hN : N₀ ≤ 2 ^ r := hrN.trans Nat.lt_two_pow_self.le
  have hex : ∃ n : ℕ, 2 ^ r ≤ n ∧ n < 2 ^ (r + 1) ∧ x ∈ fracPowerGoodEvent γ L (2 ^ r) n := by
    by_contra hcon
    push Not at hcon
    rw [fracPowerBadSet_def] at hr
    exact hr ⟨hxI, fun n h1 h2 hxE ↦ hcon n h1 h2 hxE⟩
  obtain ⟨n, hn1, hn2, hxE⟩ := hex
  exact ⟨n, hN₀ (2 ^ r) hN n hn1 (by rw [pow_succ] at hn2; omega) x hxE (abs_le.mpr hxI)⟩

/-- Deduction of almost-everywhere thickness (`Set.IsThick (fracPowerSet γ x)`) from dyadic
bad-set measure decay across all block lengths `L ≥ 1` and radii `X₀ > 0`. -/
theorem ae_isThick_fracPowerSet_of_tendsto_badSet (γ : ℝ)
    (hSM : ∀ L : ℕ, 1 ≤ L → ∀ X₀ : ℝ, 0 < X₀ →
      Tendsto (fun r ↦ volume (fracPowerBadSet γ L X₀ r)) atTop (𝓝 0)) :
    ∀ᵐ x : ℝ, (fracPowerSet γ x).IsThick := by
  have h : ∀ᵐ x : ℝ, ∀ L : ℕ, ∀ X : ℕ,
      x ∈ Set.Icc (-((X : ℝ) + 1)) ((X : ℝ) + 1) →
        ∃ n : ℕ, ∀ h < L + 1, n + h ∈ fracPowerSet γ x := by
    rw [ae_all_iff]
    intro L
    rw [ae_all_iff]
    intro X
    exact ae_mem_block_of_tendsto_badSet γ (by omega : 1 ≤ L + 1) ((X : ℝ) + 1)
      (hSM (L + 1) (by omega) ((X : ℝ) + 1) (by positivity))
  filter_upwards [h] with x hx
  rw [Set.isThick_iff]
  intro L
  have hxI : x ∈ Set.Icc (-((⌈|x|⌉₊ : ℝ) + 1)) ((⌈|x|⌉₊ : ℝ) + 1) := by
    have hceil := Nat.le_ceil |x|
    exact abs_le.mp (by linarith)
  obtain ⟨n, hn⟩ := hx L ⌈|x|⌉₊ hxI
  exact ⟨n, fun h hh ↦ hn h (by omega)⟩

/-- Deduction of almost-everywhere infinite-sumset containment in `fracPowerSet γ x` from dyadic
bad-set measure decay, combining `ae_isThick_fracPowerSet_of_tendsto_badSet` with `lem_thick`. -/
theorem ae_sumset_fracPowerSet_of_tendsto_badSet (γ : ℝ)
    (hSM : ∀ L : ℕ, 1 ≤ L → ∀ X₀ : ℝ, 0 < X₀ →
      Tendsto (fun r ↦ volume (fracPowerBadSet γ L X₀ r)) atTop (𝓝 0)) :
    ∀ᵐ x : ℝ, ∃ B C : Set ℕ,
      B ⊆ posNatSet ∧ C ⊆ posNatSet ∧ B.Infinite ∧ C.Infinite ∧
        sumset B C ⊆ fracPowerSet γ x := by
  filter_upwards [ae_isThick_fracPowerSet_of_tendsto_badSet γ hSM] with x hx
  exact lem_thick hx

end Papers.arxiv_2610_39637
