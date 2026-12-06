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

public import PaperLib.Combinatorics.Additive.UnrestrictedSumsetDensity
public import Papers.arxiv_2610_39637.LogEquidistLemmas

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-!
# Kousek–Radić Counterexample to Question 3.24 (`prop_KR`)

This module formalizes the Kousek–Radić set `A_{\mathrm{KR}}` and proves its natural density,
sumset avoidance, and linear-phase logarithmic equidistribution from Subsection 9.3
(`sections/integers_A2.tex`, lines 667–700)
of Shisheng Li and Yong Su, *Solutions to several problems on infinite sumset configurations*
(`arXiv:2610.39637v1`), under standard Lean axioms:

* **Kousek–Radić set (`kousekRadicA1`, `kousekRadicA2`, `kousekRadicSet`)**:
  `A^{(1)} = ⋃_{n ≥ 1} [4^n, (2 - 1/n) 4^n)`, `A^{(2)} = ⋃_{n ≥ 1} [(2 + 1/n) 4^n, 4^{n+1})`, and
  `A_{\mathrm{KR}} = (A^{(1)} ∩ 2ℕ) ∪ (A^{(2)} ∩ (2ℕ + 1)) ⊆ ℕ_{≥ 1}`, approximated up to the
  sparse transition union `W = ⋃_{n ≥ 1} [(2 - 1/n) 4^n, (2 + 1/n) 4^n]` by the dyadic parity
  model `A^*` (`kousekRadicModelSet`).
* **Natural density `1/2`**: exact limit `|A_{\mathrm{KR}} ∩ [1, N]| / N → 1/2`, hence
  `Dynamics.upperNaturalDensity kousekRadicSet = 1 / 2` and
  `Dynamics.lowerNaturalDensity kousekRadicSet = 1 / 2`.
* **Avoidance of shifted sumsets `B + B + t`**: `A_{\mathrm{KR}}` contains no `B + B + t` for any
  `t ∈ ℤ` (in particular any `t : ℕ`) and any infinite `B ⊆ ℕ`.
* **Logarithmic equidistribution (`prop_KR`, `not_question324_of_KR`)**: `A_{\mathrm{KR}}`
  satisfies `IsLogEquidistributed kousekRadicSet (1 / 2)` via `lem_logsum` applied to the disjoint
  interval decompositions of `{x ≥ 0 : {x / 2} ∈ V_i}` and `{x ≥ 0 : {θ' x} ∈ (a, b)}`, yielding a
  negative answer to `Question324`.

## Main declarations

* `Papers.arxiv_2610_39637.kousekRadicA1`, `Papers.arxiv_2610_39637.kousekRadicA2`,
  `Papers.arxiv_2610_39637.kousekRadicSet`: the Kousek–Radić set `A_{\mathrm{KR}}`.
* `Papers.arxiv_2610_39637.linearFractSet`, `Papers.arxiv_2610_39637.linearFractPiece`,
  `Papers.arxiv_2610_39637.linearFractPiece_endpoint_count_le`: disjoint-interval decomposition
  of `{x ≥ 0 : {θ' x} ∈ (a, b)}`.
* `Papers.arxiv_2610_39637.prop_KR`: natural density `1/2`, `B + B + t` avoidance, and
  linear-phase logarithmic equidistribution of `kousekRadicSet`.
* `Papers.arxiv_2610_39637.not_question324_of_KR`: negative resolution of `Question324`.

## Source correspondence

* `sections/integers_A2.tex` (`\label{IA:prop:KR}`, lines 667–700):
  `kousekRadicSet`, `prop_KR`, `not_question324_of_KR`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Finset Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Kousek–Radić Set, Model Set `A^*`, and Transition Set `W` -/

/-- Lower dyadic union `A^{(1)} = ⋃_{n ≥ 1} [4^n, (2 - 1 / n) 4^n)` in `ℕ_{≥ 1}`. -/
def kousekRadicA1 : Set ℕ :=
  {m ∈ posNatSet | ∃ n : ℕ, 1 ≤ n ∧ 4 ^ n ≤ m ∧ (m : ℝ) < (2 - 1 / (n : ℝ)) * (4 : ℝ) ^ n}

theorem kousekRadicA1_def :
    kousekRadicA1 =
      {m ∈ posNatSet |
        ∃ n : ℕ, 1 ≤ n ∧ 4 ^ n ≤ m ∧ (m : ℝ) < (2 - 1 / (n : ℝ)) * (4 : ℝ) ^ n} := by
  rfl

/-- Upper dyadic union `A^{(2)} = ⋃_{n ≥ 1} [(2 + 1 / n) 4^n, 4^{n + 1})` in `ℕ_{≥ 1}`. -/
def kousekRadicA2 : Set ℕ :=
  {m ∈ posNatSet |
    ∃ n : ℕ, 1 ≤ n ∧ (2 + 1 / (n : ℝ)) * (4 : ℝ) ^ n ≤ (m : ℝ) ∧ m < 4 ^ (n + 1)}

theorem kousekRadicA2_def :
    kousekRadicA2 =
      {m ∈ posNatSet |
        ∃ n : ℕ, 1 ≤ n ∧ (2 + 1 / (n : ℝ)) * (4 : ℝ) ^ n ≤ (m : ℝ) ∧ m < 4 ^ (n + 1)} := by
  rfl

/-- The Kousek–Radić set `A_{\mathrm{KR}} = (A^{(1)} ∩ 2ℕ) ∪ (A^{(2)} ∩ (2ℕ + 1))` in `ℕ_{≥ 1}`. -/
def kousekRadicSet : Set ℕ :=
  (kousekRadicA1 ∩ {m ∈ posNatSet | Even m}) ∪ (kousekRadicA2 ∩ {m ∈ posNatSet | Odd m})

theorem kousekRadicSet_def :
    kousekRadicSet =
      (kousekRadicA1 ∩ {m ∈ posNatSet | Even m}) ∪
        (kousekRadicA2 ∩ {m ∈ posNatSet | Odd m}) := by
  rfl

/-- `kousekRadicSet` consists of positive integers. -/
theorem kousekRadicSet_subset_posNatSet : kousekRadicSet ⊆ posNatSet := by
  rintro m (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm.1

/-- Dyadic parity model set
`A^* = {n ∈ 2ℕ_{≥ 1} : {(1/2) log₂ n} ∈ [0, 1/2)} ∪ {n ∈ 2ℕ + 1 : {(1/2) log₂ n} ∈ [1/2, 1)}`
from the proof of `prop_KR`. -/
def kousekRadicModelSet : Set ℕ :=
  {n ∈ posNatSet |
    (Even n ∧ Int.fract ((1 / 2 : ℝ) * Real.logb 2 (n : ℝ)) ∈ Set.Ico 0 (1 / 2)) ∨
      (Odd n ∧ Int.fract ((1 / 2 : ℝ) * Real.logb 2 (n : ℝ)) ∈ Set.Ico (1 / 2) 1)}

theorem kousekRadicModelSet_def :
    kousekRadicModelSet =
      {n ∈ posNatSet |
        (Even n ∧ Int.fract ((1 / 2 : ℝ) * Real.logb 2 (n : ℝ)) ∈ Set.Ico 0 (1 / 2)) ∨
          (Odd n ∧ Int.fract ((1 / 2 : ℝ) * Real.logb 2 (n : ℝ)) ∈ Set.Ico (1 / 2) 1)} := by
  rfl

/-- Sparse transition set `W = ⋃_{n ≥ 1} [(2 - 1 / n) 4^n, (2 + 1 / n) 4^n]` in `ℕ_{≥ 1}`. -/
def kousekRadicTransitionSet : Set ℕ :=
  {m ∈ posNatSet |
    ∃ n : ℕ, 1 ≤ n ∧
      (2 - 1 / (n : ℝ)) * (4 : ℝ) ^ n ≤ (m : ℝ) ∧ (m : ℝ) ≤ (2 + 1 / (n : ℝ)) * (4 : ℝ) ^ n}

theorem kousekRadicTransitionSet_def :
    kousekRadicTransitionSet =
      {m ∈ posNatSet |
        ∃ n : ℕ, 1 ≤ n ∧
          (2 - 1 / (n : ℝ)) * (4 : ℝ) ^ n ≤ (m : ℝ) ∧
            (m : ℝ) ≤ (2 + 1 / (n : ℝ)) * (4 : ℝ) ^ n} := by
  rfl

/-! ### 2. Avoidance of `B + B + t` (`kousekRadicSet_not_contains_sumset_int`) -/

private lemma exists_infinite_mod_two {B : Set ℕ} (hB : B.Infinite) :
    ∃ r < 2, {b ∈ B | b % 2 = r}.Infinite := by
  by_contra h
  push Not at h
  refine hB (((Set.finite_lt_nat 2).biUnion fun r hr ↦ h r hr).subset ?_)
  intro b hb
  exact Set.mem_biUnion (Nat.mod_lt b two_pos) ⟨hb, rfl⟩

private lemma exists_four_pow_ge_linear (C : ℝ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 4 * (n : ℝ) * |C| ≤ (4 : ℝ) ^ n := by
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (4 * |C|) one_lt_two
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have h1 : (2 : ℝ) ^ n₀ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ one_le_two hn
  have h2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  rw [h4]
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := n.cast_nonneg
  nlinarith [abs_nonneg C]

private lemma kousekRadicA1_gap (C : ℝ) :
    ∃ X : ℝ, ∀ x y : ℕ, X ≤ (x : ℝ) → (y : ℝ) = (x : ℝ) / 2 + C →
      x ∈ kousekRadicA1 → y ∉ kousekRadicA1 := by
  obtain ⟨n₀, hn₀⟩ := exists_four_pow_ge_linear C
  refine ⟨2 * (4 : ℝ) ^ n₀, fun x y hX hy ⟨_, n, hn1, hxl, hxu⟩ ⟨_, m, hm1, hyl, hyu⟩ ↦ ?_⟩
  have hxl' : (4 : ℝ) ^ n ≤ (x : ℝ) := by exact_mod_cast hxl
  have hyl' : (4 : ℝ) ^ m ≤ (y : ℝ) := by exact_mod_cast hyl
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hm : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hnn : n₀ ≤ n := by
    by_contra hcon
    have hpow : (4 : ℝ) ^ n ≤ (4 : ℝ) ^ n₀ := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ n := by positivity
    have h0 : 0 ≤ 1 / (n : ℝ) := by positivity
    nlinarith
  have hC := hn₀ n hnn
  have h4n : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hCle : C ≤ (4 : ℝ) ^ n / (4 * (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [le_abs_self C]
  have hCge : -((4 : ℝ) ^ n / (4 * (n : ℝ))) ≤ C := by
    have hneg : -C ≤ (4 : ℝ) ^ n / (4 * (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [neg_abs_le C]
    linarith
  have hfrac : (4 : ℝ) ^ n / (n : ℝ) = 4 * ((4 : ℝ) ^ n / (4 * (n : ℝ))) := by field_simp
  rcases lt_or_ge m n with hmn | hmn
  · rcases lt_or_ge m (n - 1) with hmn' | hmn'
    · have h1 : (4 : ℝ) ^ (m + 2) ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : (2 - 1 / (m : ℝ)) * (4 : ℝ) ^ m ≤ 2 * (4 : ℝ) ^ m := by
        have h0m : 0 ≤ 1 / (m : ℝ) := by positivity
        have h4m : (0 : ℝ) ≤ (4 : ℝ) ^ m := by positivity
        nlinarith
      have h3 : (4 : ℝ) ^ (m + 2) = 16 * (4 : ℝ) ^ m := by ring
      have h4 : (4 : ℝ) ^ n / (4 * (n : ℝ)) ≤ (4 : ℝ) ^ n / 4 :=
        div_le_div_of_nonneg_left h4n.le (by norm_num) (by linarith)
      linarith
    · have hm' : m = n - 1 := by omega
      have e4 : (4 : ℝ) ^ n = 4 * (4 : ℝ) ^ m := by rw [hm', ← pow_succ']; congr 1; omega
      have hmr : (m : ℝ) = (n : ℝ) - 1 := by rw [hm', Nat.cast_sub hn1]; ring
      have h5 : (4 : ℝ) ^ n / (4 * (n : ℝ)) ≤ (4 : ℝ) ^ m / (m : ℝ) := by
        rw [e4, div_le_div_iff₀ (by positivity) (by positivity)]
        have h4m : (0 : ℝ) ≤ (4 : ℝ) ^ m := by positivity
        nlinarith
      have h6 : (2 - 1 / (m : ℝ)) * (4 : ℝ) ^ m = (4 : ℝ) ^ n / 2 - (4 : ℝ) ^ m / (m : ℝ) := by
        rw [e4]; field_simp; ring
      linarith
  · have h1 : (4 : ℝ) ^ n ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hmn
    have h2 : (2 - 1 / (n : ℝ)) * (4 : ℝ) ^ n = 2 * (4 : ℝ) ^ n - (4 : ℝ) ^ n / (n : ℝ) := by ring
    linarith

private lemma kousekRadicA2_gap (C : ℝ) :
    ∃ X : ℝ, ∀ x y : ℕ, X ≤ (x : ℝ) → (y : ℝ) = (x : ℝ) / 2 + C →
      x ∈ kousekRadicA2 → y ∉ kousekRadicA2 := by
  obtain ⟨n₀, hn₀⟩ := exists_four_pow_ge_linear C
  refine ⟨(4 : ℝ) ^ (n₀ + 1), fun x y hX hy ⟨_, n, hn1, hxl, hxu⟩ ⟨_, m, hm1, hyl, hyu⟩ ↦ ?_⟩
  have hxu' : (x : ℝ) < (4 : ℝ) ^ (n + 1) := by exact_mod_cast hxu
  have hyu' : (y : ℝ) < (4 : ℝ) ^ (m + 1) := by exact_mod_cast hyu
  have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hm : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hnn : n₀ ≤ n := by
    by_contra hcon
    have hpow : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ (n₀ + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hC := hn₀ n hnn
  have h4n : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
  have hCle : C ≤ (4 : ℝ) ^ n / (4 * (n : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [le_abs_self C]
  have hCge : -((4 : ℝ) ^ n / (4 * (n : ℝ))) ≤ C := by
    have hneg : -C ≤ (4 : ℝ) ^ n / (4 * (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [neg_abs_le C]
    linarith
  have hq : (4 : ℝ) ^ n / (4 * (n : ℝ)) ≤ (4 : ℝ) ^ n / 4 :=
    div_le_div_of_nonneg_left h4n.le (by norm_num) (by linarith)
  have hq2 : (4 : ℝ) ^ n / (4 * (n : ℝ)) ≤ (4 : ℝ) ^ n / (2 * (n : ℝ)) :=
    div_le_div_of_nonneg_left h4n.le (by positivity) (by linarith)
  rcases lt_or_ge m n with hmn | hmn
  · have h1 : (4 : ℝ) ^ (m + 1) ≤ (4 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have e : (2 + 1 / (n : ℝ)) * (4 : ℝ) ^ n / 2 =
        (4 : ℝ) ^ n + (4 : ℝ) ^ n / (2 * (n : ℝ)) := by field_simp
    linarith
  · rcases eq_or_lt_of_le hmn with hmn_eq | hmn'
    · rw [← hmn_eq] at hyl hyu'
      have e : (2 + 1 / (n : ℝ)) * (4 : ℝ) ^ n =
          2 * (4 : ℝ) ^ n + 4 * ((4 : ℝ) ^ n / (4 * (n : ℝ))) := by field_simp
      have e2 : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by ring
      have hpos : (0 : ℝ) < (4 : ℝ) ^ n / (4 * (n : ℝ)) := by positivity
      linarith
    · have h1 : (4 : ℝ) ^ (n + 1) ≤ (4 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hmn'
      have h2 : 2 * (4 : ℝ) ^ m ≤ (2 + 1 / (m : ℝ)) * (4 : ℝ) ^ m := by
        have h0m : 0 ≤ 1 / (m : ℝ) := by positivity
        have h4m : (0 : ℝ) ≤ (4 : ℝ) ^ m := by positivity
        nlinarith
      have e2 : (4 : ℝ) ^ (n + 1) = 4 * (4 : ℝ) ^ n := by ring
      linarith

/-- For every integer shift `t : ℤ` and every infinite subset `B ⊆ ℕ`, `kousekRadicSet` does not
contain `B + B + t`. -/
theorem kousekRadicSet_not_contains_sumset_int (t : ℤ) {B : Set ℕ} (hB : B.Infinite) :
    ¬ ∀ b₁ ∈ B, ∀ b₂ ∈ B, ∃ m ∈ kousekRadicSet, (m : ℤ) = (b₁ : ℤ) + (b₂ : ℤ) + t := by
  intro hS
  obtain ⟨r, _, hB'⟩ := exists_infinite_mod_two hB
  obtain ⟨b₁, hb₁B, hb₁r⟩ := hB'.nonempty
  set C : ℝ := (b₁ : ℝ) + (t : ℝ) / 2 with hC
  obtain ⟨X1, hX1⟩ := kousekRadicA1_gap C
  obtain ⟨X2, hX2⟩ := kousekRadicA2_gap C
  obtain ⟨b, ⟨hbB, hbr⟩, hbX⟩ := hB'.exists_gt (⌈max X1 X2⌉₊ + t.natAbs)
  obtain ⟨x, hxA, hx⟩ := hS b hbB b hbB
  obtain ⟨y, hyA, hy⟩ := hS b hbB b₁ hb₁B
  have hxy : (y : ℝ) = (x : ℝ) / 2 + C := by
    have hx' : (x : ℝ) = (b : ℝ) + (b : ℝ) + (t : ℝ) := by exact_mod_cast hx
    have hy' : (y : ℝ) = (b : ℝ) + (b₁ : ℝ) + (t : ℝ) := by exact_mod_cast hy
    rw [hx', hy', hC]; ring
  have hXx : max X1 X2 ≤ (x : ℝ) := by
    have h1 : max X1 X2 ≤ (⌈max X1 X2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈max X1 X2⌉₊ : ℤ) + t.natAbs < (b : ℤ) := by exact_mod_cast hbX
    have h3 : (⌈max X1 X2⌉₊ : ℤ) ≤ (x : ℤ) := by
      have habs := Int.le_natAbs (a := -t)
      rw [Int.natAbs_neg] at habs
      omega
    have h4 : ((⌈max X1 X2⌉₊ : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h3
    linarith
  have hpar : Even x ↔ Even y := by
    have hx2 : (x : ℤ) % 2 = t % 2 := by rw [hx]; omega
    have hy2 : (y : ℤ) % 2 = t % 2 := by rw [hy]; omega
    rw [Nat.even_iff, Nat.even_iff]
    omega
  rcases hxA with ⟨hx1, _, hxe⟩ | ⟨hx2, _, hxo⟩
  · rcases hyA with ⟨hy1, _, _⟩ | ⟨_, _, hyo⟩
    · exact hX1 x y ((le_max_left _ _).trans hXx) hxy hx1 hy1
    · exact (Nat.not_even_iff_odd.mpr hyo) (hpar.mp hxe)
  · rcases hyA with ⟨_, _, hye⟩ | ⟨hy2, _, _⟩
    · exact (Nat.not_even_iff_odd.mpr hxo) (hpar.mpr hye)
    · exact hX2 x y ((le_max_right _ _).trans hXx) hxy hx2 hy2

/-- Natural-number shift corollary: for every `t : ℕ` and infinite `B ⊆ ℕ_{≥ 1}`, `kousekRadicSet`
does not contain `B + B + t`. -/
theorem kousekRadicSet_not_contains_sumset_nat (t : ℕ) {B : Set ℕ} (hB : B.Infinite) :
    ¬ ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ + b₂ + t ∈ kousekRadicSet := by
  intro hS
  exact kousekRadicSet_not_contains_sumset_int (t : ℤ) hB fun b₁ hb₁ b₂ hb₂ ↦
    ⟨b₁ + b₂ + t, hS b₁ hb₁ b₂ hb₂, by push_cast; ring⟩

/-! ### 3. Dyadic Parity Characterization of `A^*` and Transition Error Bounds -/

private lemma natLog_two_bounds {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) ∧
      Real.logb 2 (n : ℝ) < (Nat.log 2 n : ℝ) + 1 := by
  set L := Nat.log 2 n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlow_nat : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hup_nat : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  refine ⟨?_, ?_⟩
  · have hlow_real : (2 : ℝ) ^ (L : ℝ) ≤ (n : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hlow_nat
    have hl := Real.logb_le_logb_of_le one_lt_two (by positivity) hlow_real
    rwa [Real.logb_rpow two_pos (by norm_num)] at hl
  · rw [Real.logb_lt_iff_lt_rpow one_lt_two hn_pos]
    have hpow : (2 : ℝ) ^ ((L : ℝ) + 1) = ((2 ^ (L + 1) : ℕ) : ℝ) := by
      rw [show (L : ℝ) + 1 = ((L + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      push_cast; rfl
    rw [hpow]
    exact_mod_cast hup_nat

private lemma fract_half_logb_mem_Ico_iff {n : ℕ} (hn : 1 ≤ n) :
    (Int.fract ((1 / 2 : ℝ) * Real.logb 2 (n : ℝ)) ∈ Set.Ico 0 (1 / 2) ↔
        Even (Nat.log 2 n)) ∧
      (Int.fract ((1 / 2 : ℝ) * Real.logb 2 (n : ℝ)) ∈ Set.Ico (1 / 2) 1 ↔
        Odd (Nat.log 2 n)) := by
  obtain ⟨hL1, hL2⟩ := natLog_two_bounds hn
  rcases Nat.even_or_odd' (Nat.log 2 n) with ⟨j, hj | hj⟩
  · have hfr : Int.fract ((1 / 2 : ℝ) * Real.logb 2 (n : ℝ)) =
        (1 / 2 : ℝ) * Real.logb 2 (n : ℝ) - (j : ℝ) := by
      rw [Int.fract_eq_iff]
      rw [hj, Nat.cast_mul, Nat.cast_ofNat] at hL1 hL2
      refine ⟨by linarith, by linarith, (j : ℤ), by push_cast; ring⟩
    have hev : Even (Nat.log 2 n) := hj ▸ even_two_mul j
    have hnodd : ¬ Odd (Nat.log 2 n) := Nat.not_odd_iff_even.mpr hev
    rw [hj, Nat.cast_mul, Nat.cast_ofNat] at hL1 hL2
    rw [hfr]
    refine ⟨⟨fun _ ↦ hev, fun _ ↦ ⟨by linarith, by linarith⟩⟩,
      ⟨fun ⟨hge, _⟩ ↦ by linarith, fun ho ↦ absurd ho hnodd⟩⟩
  · have hfr : Int.fract ((1 / 2 : ℝ) * Real.logb 2 (n : ℝ)) =
        (1 / 2 : ℝ) * Real.logb 2 (n : ℝ) - (j : ℝ) := by
      rw [Int.fract_eq_iff]
      rw [hj, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hL1 hL2
      refine ⟨by linarith, by linarith, (j : ℤ), by push_cast; ring⟩
    have hodd : Odd (Nat.log 2 n) := hj ▸ odd_two_mul_add_one j
    have hnev : ¬ Even (Nat.log 2 n) := Nat.not_even_iff_odd.mpr hodd
    rw [hj, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hL1 hL2
    rw [hfr]
    refine ⟨⟨fun ⟨_, hlt⟩ ↦ by linarith, fun he ↦ absurd he hnev⟩,
      ⟨fun _ ↦ hodd, fun _ ↦ ⟨by linarith, by linarith⟩⟩⟩

private lemma mem_kousekRadicModelSet_iff_natLog {n : ℕ} :
    n ∈ kousekRadicModelSet ↔ 1 ≤ n ∧ (Even n ↔ Even (Nat.log 2 n)) := by
  rw [kousekRadicModelSet_def, Set.mem_sep_iff, mem_posNatSet_iff]
  constructor
  · rintro ⟨hn, ⟨hev, h0⟩ | ⟨hodd, h1⟩⟩
    · have heL := (fract_half_logb_mem_Ico_iff hn).1.mp h0
      exact ⟨hn, ⟨fun _ ↦ heL, fun _ ↦ hev⟩⟩
    · have hoL := (fract_half_logb_mem_Ico_iff hn).2.mp h1
      exact ⟨hn, ⟨fun he ↦ absurd he (Nat.not_even_iff_odd.mpr hodd),
        fun heL ↦ absurd heL (Nat.not_even_iff_odd.mpr hoL)⟩⟩
  · rintro ⟨hn, hiff⟩
    refine ⟨hn, ?_⟩
    rcases Nat.even_or_odd n with hev | hodd
    · exact Or.inl ⟨hev, (fract_half_logb_mem_Ico_iff hn).1.mpr (hiff.mp hev)⟩
    · have hoL : Odd (Nat.log 2 n) := by
        rw [← Nat.not_even_iff_odd]
        exact fun heL ↦ (Nat.not_even_iff_odd.mpr hodd) (hiff.mpr heL)
      exact Or.inr ⟨hodd, (fract_half_logb_mem_Ico_iff hn).2.mpr hoL⟩

private lemma kousekRadicSet_subset_modelSet : kousekRadicSet ⊆ kousekRadicModelSet := by
  have h4pow : ∀ k : ℕ, 4 ^ k = 2 ^ (2 * k) := fun k ↦ by rw [pow_mul]; norm_num
  rintro m (⟨⟨hm1, n, hn1, h1, h2⟩, _, hme⟩ | ⟨⟨hm1, n, hn1, h1, h2⟩, _, hmo⟩)
  · have hm_lt : m < 2 * 4 ^ n := by
      have hr : (m : ℝ) < 2 * (4 : ℝ) ^ n := by
        have hpos : 0 ≤ 1 / (n : ℝ) * (4 : ℝ) ^ n := by positivity
        nlinarith
      exact_mod_cast hr
    have hlog : Nat.log 2 m = 2 * n :=
      (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)).mpr
        ⟨h4pow n ▸ h1, by rw [pow_succ, ← h4pow]; omega⟩
    exact mem_kousekRadicModelSet_iff_natLog.mpr
      ⟨hm1, hlog ▸ ⟨fun _ ↦ even_two_mul n, fun _ ↦ hme⟩⟩
  · have hm_ge : 2 * 4 ^ n ≤ m := by
      have hr : 2 * (4 : ℝ) ^ n ≤ (m : ℝ) := by
        have hpos : 0 ≤ 1 / (n : ℝ) * (4 : ℝ) ^ n := by positivity
        nlinarith
      exact_mod_cast hr
    have hlog : Nat.log 2 m = 2 * n + 1 :=
      (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)).mpr
        ⟨by rw [pow_succ, ← h4pow]; omega,
          by rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, ← h4pow]; exact h2⟩
    refine mem_kousekRadicModelSet_iff_natLog.mpr ⟨hm1, ?_⟩
    rw [hlog]
    exact ⟨fun he ↦ absurd he (Nat.not_even_iff_odd.mpr hmo),
      fun he ↦ absurd he (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one n))⟩

private lemma symmDiff_kousekRadicSet_modelSet_subset :
    symmDiff kousekRadicSet kousekRadicModelSet ⊆ Set.Ico 1 4 ∪ kousekRadicTransitionSet := by
  have h4pow : ∀ k : ℕ, 4 ^ k = 2 ^ (2 * k) := fun k ↦ by rw [pow_mul]; norm_num
  rintro m (⟨hmKR, hmMod⟩ | ⟨hmMod, hmKR⟩)
  · exact absurd (kousekRadicSet_subset_modelSet hmKR) hmMod
  · obtain ⟨hm1, hpar⟩ := mem_kousekRadicModelSet_iff_natLog.mp hmMod
    rcases lt_or_ge m 4 with hm4 | hm4
    · exact Or.inl ⟨hm1, hm4⟩
    · right
      set L := Nat.log 2 m
      have hL1 : 2 ^ L ≤ m := Nat.pow_log_le_self 2 (by omega)
      have hL2 : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two m
      have hL_ge2 : 2 ≤ L := by
        have hlog4 : Nat.log 2 4 = 2 :=
          (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)).mpr ⟨by norm_num, by norm_num⟩
        exact hlog4 ▸ Nat.log_mono_right hm4
      rcases Nat.even_or_odd' L with ⟨k, hk | hk⟩
      · have hk1 : 1 ≤ k := by omega
        have hme : Even m := hpar.mpr (hk ▸ even_two_mul k)
        rw [hk, ← h4pow] at hL1
        rw [hk, pow_succ, ← h4pow] at hL2
        have hge : (2 - 1 / (k : ℝ)) * (4 : ℝ) ^ k ≤ (m : ℝ) := by
          by_contra hlt
          push Not at hlt
          exact hmKR (Or.inl ⟨⟨hm1, k, hk1, hL1, hlt⟩, hm1, hme⟩)
        have hle : (m : ℝ) ≤ (2 + 1 / (k : ℝ)) * (4 : ℝ) ^ k := by
          have hm_lt : (m : ℝ) < (4 : ℝ) ^ k * 2 := by exact_mod_cast hL2
          have hpos : 0 ≤ 1 / (k : ℝ) * (4 : ℝ) ^ k := by positivity
          nlinarith
        exact ⟨hm1, k, hk1, hge, hle⟩
      · have hk1 : 1 ≤ k := by omega
        have hmo : Odd m := by
          rw [← Nat.not_even_iff_odd]
          exact fun he ↦ (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)) (hk ▸ hpar.mp he)
        rw [hk, pow_succ, ← h4pow] at hL1
        rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, ← h4pow] at hL2
        have hle : (m : ℝ) ≤ (2 + 1 / (k : ℝ)) * (4 : ℝ) ^ k := by
          by_contra hgt
          push Not at hgt
          exact hmKR (Or.inr ⟨⟨hm1, k, hk1, hgt.le, hL2⟩, hm1, hmo⟩)
        have hge : (2 - 1 / (k : ℝ)) * (4 : ℝ) ^ k ≤ (m : ℝ) := by
          have hm_ge : (4 : ℝ) ^ k * 2 ≤ (m : ℝ) := by exact_mod_cast hL1
          have hpos : 0 ≤ 1 / (k : ℝ) * (4 : ℝ) ^ k := by positivity
          nlinarith
        exact ⟨hm1, k, hk1, hge, hle⟩

private lemma card_filter_real_Icc_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (s : Finset ℕ) :
    ((s.filter fun n : ℕ ↦ x ≤ (n : ℝ) ∧ (n : ℝ) ≤ y).card : ℝ) ≤ y - x + 1 := by
  classical
  have hy0 : 0 ≤ y := hx.trans hxy
  have hsub : s.filter (fun n : ℕ ↦ x ≤ (n : ℝ) ∧ (n : ℝ) ≤ y) ⊆ Finset.Icc ⌈x⌉₊ ⌊y⌋₊ := by
    intro n hn
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩
  have hcard := Finset.card_le_card hsub
  rcases lt_or_ge ⌊y⌋₊ ⌈x⌉₊ with hlt | hle
  · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.card_empty, Nat.le_zero] at hcard
    rw [hcard, Nat.cast_zero]
    linarith
  · rw [Nat.card_Icc] at hcard
    have hcast : ((s.filter fun n : ℕ ↦ x ≤ (n : ℝ) ∧ (n : ℝ) ≤ y).card : ℝ) ≤
        ((⌊y⌋₊ + 1 - ⌈x⌉₊ : ℕ) : ℝ) := by exact_mod_cast hcard
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hcast
    linarith [Nat.le_ceil x, Nat.floor_le hy0]

private def transitionPiece (k : ℕ) : Set ℕ :=
  {m : ℕ | (2 - 1 / (k : ℝ)) * (4 : ℝ) ^ k ≤ (m : ℝ) ∧
    (m : ℝ) ≤ (2 + 1 / (k : ℝ)) * (4 : ℝ) ^ k}

private lemma transition_piece_index_le_log {N m k : ℕ} (hmN : m ≤ N) (hk1 : 1 ≤ k)
    (hmem : m ∈ transitionPiece k) : k ≤ Nat.log 4 N := by
  have hk_inv : 1 / (k : ℝ) ≤ 1 := div_le_one (by positivity) |>.mpr (by exact_mod_cast hk1)
  have h4k_le : (4 : ℝ) ^ k ≤ (m : ℝ) := by
    have h40 : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
    nlinarith [hmem.1]
  have h4k_nat : 4 ^ k ≤ N := le_trans (by exact_mod_cast h4k_le) hmN
  exact Nat.le_log_of_pow_le (by norm_num) h4k_nat

private lemma natLog_four_le_log (N : ℕ) : (Nat.log 4 N : ℝ) ≤ Real.log (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · set K := Nat.log 4 N
    have hpow : (4 : ℝ) ^ K ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 4 hN.ne'
    have hlog : (K : ℝ) * Real.log 4 ≤ Real.log (N : ℝ) := by
      have h := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at h
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      have hexp : Real.exp 1 ≤ 4 := by
        have hmul := Real.exp_add 1 (-1)
        rw [add_neg_cancel, Real.exp_zero] at hmul
        have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
        have h2 := Real.add_one_le_exp (-1 / 2 : ℝ)
        have hsq : Real.exp (-1 / 2) * Real.exp (-1 / 2) = Real.exp (-1) := by
          rw [← Real.exp_add]; ring_nf
        have hq : (1 / 4 : ℝ) ≤ Real.exp (-1) := by nlinarith [h2, hsq]
        nlinarith [hmul, he_pos, hq]
      exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
    nlinarith [K.cast_nonneg (α := ℝ)]

private lemma card_filter_transitionPiece_le {k : ℕ} (hk : 1 ≤ k) (N : ℕ)
    [DecidablePred (· ∈ transitionPiece k)] :
    (((Finset.Icc 1 N).filter (· ∈ transitionPiece k)).card : ℝ) ≤
      2 / (k : ℝ) * (4 : ℝ) ^ k + 1 := by
  classical
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx0 : 0 ≤ (2 - 1 / (k : ℝ)) * (4 : ℝ) ^ k := by
    have hinv : 1 / (k : ℝ) ≤ 1 := div_le_one (by positivity) |>.mpr hk1
    nlinarith [show (0 : ℝ) ≤ (4 : ℝ) ^ k by positivity]
  have hxy : (2 - 1 / (k : ℝ)) * (4 : ℝ) ^ k ≤ (2 + 1 / (k : ℝ)) * (4 : ℝ) ^ k := by
    have h0 : 0 ≤ 1 / (k : ℝ) * (4 : ℝ) ^ k := by positivity
    nlinarith
  have hc := card_filter_real_Icc_le hx0 hxy (Finset.Icc 1 N)
  have heq : (2 + 1 / (k : ℝ)) * (4 : ℝ) ^ k - (2 - 1 / (k : ℝ)) * (4 : ℝ) ^ k + 1 =
      2 / (k : ℝ) * (4 : ℝ) ^ k + 1 := by ring
  have hf : ((Finset.Icc 1 N).filter (· ∈ transitionPiece k)).card =
      ((Finset.Icc 1 N).filter (fun n : ℕ ↦
        (2 - 1 / (k : ℝ)) * (4 : ℝ) ^ k ≤ (n : ℝ) ∧
          (n : ℝ) ≤ (2 + 1 / (k : ℝ)) * (4 : ℝ) ^ k)).card := by
    congr 1; ext n; simp [transitionPiece]
  rw [hf]
  exact hc.trans_eq heq

/-- Harmonic sum of `kousekRadicTransitionSet` is `o(log N)`. -/
theorem tendsto_harmonicRatio_kousekRadicTransitionSet :
    Tendsto (fun N : ℕ ↦ harmonicPrefixSum kousekRadicTransitionSet N / Real.log (N : ℝ))
      atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (6 / ε)
  have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := lt_of_le_of_lt (by positivity) hk₀
  have hK_tend : Tendsto (fun N : ℕ ↦ (3 * (k₀ : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hK_tend.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨max N₁ 2, fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_right N₁ 2).trans hN
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
  have hN₁' := hN₁ N ((le_max_left N₁ 2).trans hN)
  set K := Nat.log 4 N
  have hpiece_bd : ∀ k : ℕ, 1 ≤ k →
      harmonicPrefixSum (transitionPiece k) N ≤ 3 / (k : ℝ) := by
    intro k hk
    rw [harmonicPrefixSum_def]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h4k_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have hterm : ∀ m ∈ Finset.Icc 1 N,
        (transitionPiece k).indicator (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) m ≤
          if m ∈ transitionPiece k then 1 / (4 : ℝ) ^ k else 0 := by
      intro m _
      split_ifs with hm
      · rw [Set.indicator_of_mem hm]
        have hm4 : (4 : ℝ) ^ k ≤ (m : ℝ) := by
          have hinv : 1 / (k : ℝ) ≤ 1 := div_le_one (by positivity) |>.mpr hk1
          nlinarith [hm.1]
        exact div_le_div_of_nonneg_left zero_le_one h4k_pos hm4
      · rw [Set.indicator_of_notMem hm]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcard := card_filter_transitionPiece_le hk N
    have hk_le_4k : (k : ℝ) ≤ (4 : ℝ) ^ k := by
      exact_mod_cast (Nat.lt_pow_self (a := 4) (by norm_num) (n := k)).le
    calc ((Finset.Icc 1 N).filter (· ∈ transitionPiece k)).card * (1 / (4 : ℝ) ^ k)
        ≤ (2 / (k : ℝ) * (4 : ℝ) ^ k + 1) * (1 / (4 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 / (k : ℝ) + 1 / (4 : ℝ) ^ k := by field_simp
      _ ≤ 2 / (k : ℝ) + 1 / (k : ℝ) :=
          add_le_add_right (div_le_div_of_nonneg_left zero_le_one (by positivity) hk_le_4k) _
      _ = 3 / (k : ℝ) := by ring
  have hsum_le : harmonicPrefixSum kousekRadicTransitionSet N ≤
      ∑ k ∈ Finset.Icc 1 K, harmonicPrefixSum (transitionPiece k) N := by
    simp_rw [harmonicPrefixSum_def]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    by_cases hmW : m ∈ kousekRadicTransitionSet
    · have ⟨_, k, hk1, hge, hle⟩ := hmW
      have hkK : k ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr
        ⟨hk1, transition_piece_index_le_log (Finset.mem_Icc.mp hm).2 hk1 ⟨hge, hle⟩⟩
      have hmk : m ∈ transitionPiece k := ⟨hge, hle⟩
      rw [Set.indicator_of_mem hmW, ← Set.indicator_of_mem (s := transitionPiece k)
        (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) hmk]
      exact Finset.single_le_sum
        (f := fun j ↦ (transitionPiece j).indicator (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) m)
        (fun j _ ↦ Set.indicator_nonneg (fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)) m)
        hkK
    · rw [Set.indicator_of_notMem hmW]
      exact Finset.sum_nonneg fun j _ ↦
        Set.indicator_nonneg (fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _)) m
  have hsplit : ∑ k ∈ Finset.Icc 1 K, harmonicPrefixSum (transitionPiece k) N ≤
      3 * (k₀ : ℝ) + (ε / 2) * Real.log (N : ℝ) := by
    have hterm2 : ∀ k ∈ Finset.Icc 1 K, harmonicPrefixSum (transitionPiece k) N ≤
        (if k < k₀ then (3 : ℝ) else 0) + 3 / (k₀ : ℝ) := by
      intro k hk
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      refine (hpiece_bd k (Finset.mem_Icc.mp hk).1).trans ?_
      split_ifs with hlt
      · have h3 : 3 / (k : ℝ) ≤ 3 := div_le_iff₀ (by positivity) |>.mpr (by linarith)
        linarith [show (0 : ℝ) ≤ 3 / (k₀ : ℝ) by positivity]
      · rw [zero_add]
        exact div_le_div_of_nonneg_left (by norm_num) hk₀_pos (by exact_mod_cast not_lt.mp hlt)
    have h2 := Finset.sum_le_sum hterm2
    rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h2
    have hcard_lt : (((Finset.Icc 1 K).filter (· < k₀)).card : ℝ) ≤ (k₀ : ℝ) := by
      have hsub : (Finset.Icc 1 K).filter (· < k₀) ⊆ Finset.range k₀ := fun j hj ↦
        Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_range k₀).le
    have hcard_K : ((Finset.Icc 1 K).card : ℝ) ≤ Real.log (N : ℝ) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact natLog_four_le_log N
    have h3k0 : 3 / (k₀ : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hk₀_pos]
      rw [div_lt_iff₀ hε] at hk₀
      linarith
    nlinarith [h2, hcard_lt, hcard_K, hlog_pos]
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (harmonicPrefixSum_nonneg _ N),
    abs_of_pos hlog_pos, div_lt_iff₀ hlog_pos]
  rw [div_lt_iff₀ hlog_pos] at hN₁'
  linarith [hsum_le.trans hsplit]

private lemma tendsto_harmonicRatio_symmDiff_KR_model :
    Tendsto
      (fun N : ℕ ↦ harmonicPrefixSum (symmDiff kousekRadicSet kousekRadicModelSet) N /
        Real.log (N : ℝ))
      atTop (𝓝 0) := by
  have hIco : Tendsto (fun N : ℕ ↦ harmonicPrefixSum (Set.Ico 1 4) N / Real.log (N : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    filter_upwards [eventually_ge_atTop 2] with N hN2
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (harmonicPrefixSum_nonneg _ N),
      abs_of_pos hlog_pos]
    refine div_le_div_of_nonneg_right ?_ hlog_pos.le
    classical
    rw [harmonicPrefixSum_def]
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        (Set.Ico 1 4).indicator (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) n ≤
          if n < 4 then 1 else 0 := by
      intro n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      split_ifs with h4
      · by_cases hm : n ∈ Set.Ico 1 4
        · rw [Set.indicator_of_mem hm]; exact div_le_one (by positivity) |>.mpr hn1
        · rw [Set.indicator_of_notMem hm]; norm_num
      · rw [Set.indicator_of_notMem (fun hm : n ∈ Set.Ico 1 4 ↦ h4 hm.2)]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Finset.Icc 1 N).filter (· < 4) ⊆ {1, 2, 3} := by
      intro n hn
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
      have h1' := (Finset.mem_Icc.mp h1).1
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    exact_mod_cast (Finset.card_le_card hsub).trans (by decide : ({1, 2, 3} : Finset ℕ).card ≤ 3)
  have hsum := hIco.add tendsto_harmonicRatio_kousekRadicTransitionSet
  rw [add_zero] at hsum
  refine squeeze_zero_norm' ?_ hsum
  filter_upwards [eventually_ge_atTop 2] with N hN2
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (harmonicPrefixSum_nonneg _ N),
    abs_of_pos hlog_pos, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hlog_pos.le
  classical
  simp only [harmonicPrefixSum_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hnn : ∀ k : ℕ, (0 : ℝ) ≤ 1 / (k : ℝ) := fun k ↦ div_nonneg zero_le_one k.cast_nonneg
  by_cases hs : n ∈ symmDiff kousekRadicSet kousekRadicModelSet
  · rw [Set.indicator_of_mem hs]
    rcases symmDiff_kousekRadicSet_modelSet_subset hs with h1 | h2
    · rw [Set.indicator_of_mem h1]
      linarith [Set.indicator_nonneg (s := kousekRadicTransitionSet) (fun k _ ↦ hnn k) n]
    · rw [Set.indicator_of_mem h2]
      linarith [Set.indicator_nonneg (s := Set.Ico 1 4) (fun k _ ↦ hnn k) n]
  · rw [Set.indicator_of_notMem hs]
    exact add_nonneg (Set.indicator_nonneg (fun k _ ↦ hnn k) n)
      (Set.indicator_nonneg (fun k _ ↦ hnn k) n)

/-! ### 4. Natural Density `1 / 2` of `kousekRadicSet` -/

private lemma natLog_two_mul_add_one {m : ℕ} (hm : 1 ≤ m) :
    Nat.log 2 (2 * m + 1) = Nat.log 2 (2 * m) := by
  set L := Nat.log 2 (2 * m)
  have h1 : 2 ^ L ≤ 2 * m := Nat.pow_log_le_self 2 (by omega)
  have h2 : 2 * m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self one_lt_two (2 * m)
  have hL1 : 1 ≤ L := by
    have hlog2 : Nat.log 2 2 = 1 :=
      (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)).mpr ⟨by norm_num, by norm_num⟩
    exact hlog2 ▸ Nat.log_mono_right (by omega : 2 ≤ 2 * m)
  have hev : 2 ∣ 2 ^ (L + 1) := ⟨2 ^ L, by ring⟩
  obtain ⟨q, hq⟩ := hev
  exact (Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩)).mpr ⟨by omega, by omega⟩

private lemma prefixCardIcc_kousekRadicModelSet_odd (M : ℕ) :
    Dynamics.prefixCardIcc kousekRadicModelSet (2 * M + 1) = M := by
  induction M with
  | zero =>
    rw [Dynamics.prefixCardIcc_def]
    have hemp : kousekRadicModelSet ∩ Set.Icc 1 1 = ∅ := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hmod, h1, h2⟩
      have hn1 : n = 1 := by omega
      subst hn1
      obtain ⟨_, hiff⟩ := mem_kousekRadicModelSet_iff_natLog.mp hmod
      simp at hiff
    rw [hemp, Set.ncard_empty]
  | succ M ih =>
    rw [Dynamics.prefixCardIcc_def] at ih ⊢
    have hsplit : kousekRadicModelSet ∩ Set.Icc 1 (2 * (M + 1) + 1) =
        (kousekRadicModelSet ∩ Set.Icc 1 (2 * M + 1)) ∪
          (kousekRadicModelSet ∩ {2 * M + 2, 2 * M + 3}) := by
      ext n
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hm, h1, h2⟩
        rcases le_or_gt n (2 * M + 1) with hle | hgt
        · exact Or.inl ⟨hm, h1, hle⟩
        · exact Or.inr ⟨hm, by omega⟩
      · rintro (⟨hm, h1, h2⟩ | ⟨hm, rfl | rfl⟩)
        · exact ⟨hm, h1, by omega⟩
        · exact ⟨hm, by omega, by omega⟩
        · exact ⟨hm, by omega, by omega⟩
    have hdisj : Disjoint (kousekRadicModelSet ∩ Set.Icc 1 (2 * M + 1))
        (kousekRadicModelSet ∩ {2 * M + 2, 2 * M + 3}) := by
      rw [Set.disjoint_left]
      rintro n ⟨_, _, hle⟩ ⟨_, rfl | rfl⟩ <;> omega
    have hpair_card : (kousekRadicModelSet ∩ {2 * M + 2, 2 * M + 3}).ncard = 1 := by
      have hlog_eq : Nat.log 2 (2 * (M + 1) + 1) = Nat.log 2 (2 * (M + 1)) :=
        natLog_two_mul_add_one (Nat.succ_pos M)
      have he1 : 2 * M + 2 = 2 * (M + 1) := by ring
      have he2 : 2 * M + 3 = 2 * (M + 1) + 1 := by ring
      rcases Nat.even_or_odd (Nat.log 2 (2 * (M + 1))) with heL | hoL
      · have hm_in : 2 * M + 2 ∈ kousekRadicModelSet := by
          rw [mem_kousekRadicModelSet_iff_natLog, he1]
          exact ⟨by omega, ⟨fun _ ↦ heL, fun _ ↦ even_two_mul (M + 1)⟩⟩
        have hm_out : 2 * M + 3 ∉ kousekRadicModelSet := by
          rw [mem_kousekRadicModelSet_iff_natLog, he2, hlog_eq]
          rintro ⟨_, hiff⟩
          exact (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one (M + 1))) (hiff.mpr heL)
        have hset : kousekRadicModelSet ∩ {2 * M + 2, 2 * M + 3} = {2 * M + 2} := by
          ext n
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hn, h⟩ ↦ h.resolve_right (fun r ↦ hm_out (r ▸ hn)),
            fun r ↦ ⟨r ▸ hm_in, Or.inl r⟩⟩
        rw [hset, Set.ncard_singleton]
      · have hm_out : 2 * M + 2 ∉ kousekRadicModelSet := by
          rw [mem_kousekRadicModelSet_iff_natLog, he1]
          rintro ⟨_, hiff⟩
          exact (Nat.not_even_iff_odd.mpr hoL) (hiff.mp (even_two_mul (M + 1)))
        have hm_in : 2 * M + 3 ∈ kousekRadicModelSet := by
          rw [mem_kousekRadicModelSet_iff_natLog, he2, hlog_eq]
          exact ⟨by omega, ⟨fun he ↦ absurd he
            (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one (M + 1))),
            fun he ↦ absurd he (Nat.not_even_iff_odd.mpr hoL)⟩⟩
        have hset : kousekRadicModelSet ∩ {2 * M + 2, 2 * M + 3} = {2 * M + 3} := by
          ext n
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hn, h⟩ ↦ h.resolve_left (fun r ↦ hm_out (r ▸ hn)),
            fun r ↦ ⟨r ▸ hm_in, Or.inr r⟩⟩
        rw [hset, Set.ncard_singleton]
    have hfin1 : (kousekRadicModelSet ∩ Set.Icc 1 (2 * M + 1)).Finite :=
      (Set.finite_Icc 1 (2 * M + 1)).subset Set.inter_subset_right
    have hfin2 : (kousekRadicModelSet ∩ {2 * M + 2, 2 * M + 3}).Finite :=
      ((Set.finite_singleton _).insert _).subset Set.inter_subset_right
    rw [hsplit, Set.ncard_union_eq hdisj hfin1 hfin2, ih, hpair_card]

private lemma tendsto_prefixCardIcc_kousekRadicModelSet :
    Tendsto (fun N : ℕ ↦ (Dynamics.prefixCardIcc kousekRadicModelSet N : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / 2)) := by
  have hbd : ∀ N : ℕ,
      |(Dynamics.prefixCardIcc kousekRadicModelSet N : ℝ) - (N : ℝ) / 2| ≤ 1 := by
    intro N
    rcases Nat.even_or_odd' N with ⟨M, rfl | rfl⟩
    · rcases M with _ | m
      · simp
      · have hle1 : 2 * m + 1 ≤ 2 * (m + 1) := by omega
        have hle2 : 2 * (m + 1) ≤ 2 * (m + 1) + 1 := by omega
        have hlow : m ≤ Dynamics.prefixCardIcc kousekRadicModelSet (2 * (m + 1)) := by
          conv_lhs => rw [← prefixCardIcc_kousekRadicModelSet_odd m]
          rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def]
          exact Set.ncard_le_ncard
            (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc_right hle1))
            ((Set.finite_Icc 1 _).subset Set.inter_subset_right)
        have hup : Dynamics.prefixCardIcc kousekRadicModelSet (2 * (m + 1)) ≤ m + 1 := by
          conv_rhs => rw [← prefixCardIcc_kousekRadicModelSet_odd (m + 1)]
          rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def]
          exact Set.ncard_le_ncard
            (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc_right hle2))
            ((Set.finite_Icc 1 _).subset Set.inter_subset_right)
        have hlow' : (m : ℝ) ≤ (Dynamics.prefixCardIcc kousekRadicModelSet (2 * (m + 1)) : ℝ) :=
          by exact_mod_cast hlow
        have hup' : (Dynamics.prefixCardIcc kousekRadicModelSet (2 * (m + 1)) : ℝ) ≤
            (m : ℝ) + 1 := by exact_mod_cast hup
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, abs_le]
        constructor <;> linarith
    · rw [prefixCardIcc_kousekRadicModelSet_odd M, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one, abs_le]
      constructor <;> linarith
  have herr : Tendsto
      (fun N : ℕ ↦ ((Dynamics.prefixCardIcc kousekRadicModelSet N : ℝ) - (N : ℝ) / 2) / (N : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat 1)
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right (hbd N) hN_pos.le
  have hlim := herr.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  field_simp
  ring

private lemma tendsto_prefixCardIcc_kousekRadicTransitionSet :
    Tendsto (fun N : ℕ ↦ (Dynamics.prefixCardIcc kousekRadicTransitionSet N : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (16 / (3 * ε))
  have hk₀1 : 1 ≤ k₀ := by
    have hk_pos : (0 : ℝ) < (k₀ : ℝ) := lt_of_le_of_lt (by positivity) hk₀
    exact_mod_cast hk_pos
  have hlog_little : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) + 1 ≤ (ε / 4) * (N : ℝ) + 1 := by
    have h := (Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop).def
      (c := ε / 4) (by positivity)
    filter_upwards [h, eventually_ge_atTop 1] with N hN _
    simp only [Function.comp_apply, id_eq, Real.norm_eq_abs] at hN
    rw [abs_of_nonneg (Real.log_natCast_nonneg N), abs_of_nonneg N.cast_nonneg] at hN
    linarith
  have hconst_tend : Tendsto (fun N : ℕ ↦ ((4 : ℝ) ^ k₀ + 2) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hlog_little
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hconst_tend.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))
  refine ⟨max (max N₁ N₂) 1, fun N hN ↦ ?_⟩
  have hN_ge1 : 1 ≤ N := (le_max_right _ 1).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_ge1
  have hlogN := hN₁ N (((le_max_left N₁ N₂).trans (le_max_left _ 1)).trans hN)
  have hconstN := hN₂ N (((le_max_right N₁ N₂).trans (le_max_left _ 1)).trans hN)
  set K := Nat.log 4 N
  have hW_card : (Dynamics.prefixCardIcc kousekRadicTransitionSet N : ℝ) ≤
      (4 : ℝ) ^ k₀ + 8 / (3 * (k₀ : ℝ)) * (N : ℝ) + (Real.log (N : ℝ) + 1) := by
    have hcoe : kousekRadicTransitionSet ∩ Set.Icc 1 N =
        (↑((Finset.Icc 1 N).filter (· ∈ kousekRadicTransitionSet)) : Set ℕ) := by
      ext m
      simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      exact and_comm
    rw [Dynamics.prefixCardIcc_def, hcoe, Set.ncard_coe_finset]
    have hsub : (Finset.Icc 1 N).filter (· ∈ kousekRadicTransitionSet) ⊆
        (Finset.Icc 1 K).biUnion (fun k ↦ (Finset.Icc 1 N).filter (· ∈ transitionPiece k)) := by
      intro m hm
      obtain ⟨hmI, _, k, hk1, hge, hle⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_Icc.mpr ⟨hk1,
          transition_piece_index_le_log (Finset.mem_Icc.mp hmI).2 hk1 ⟨hge, hle⟩⟩,
          Finset.mem_filter.mpr ⟨hmI, hge, hle⟩⟩
    have h1 : (((Finset.Icc 1 N).filter (· ∈ kousekRadicTransitionSet)).card : ℝ) ≤
        ∑ k ∈ Finset.Icc 1 K, (((Finset.Icc 1 N).filter (· ∈ transitionPiece k)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hsum2 := h1.trans (Finset.sum_le_sum fun k hk ↦
      card_filter_transitionPiece_le (Finset.mem_Icc.mp hk).1 N)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
      Nat.add_sub_cancel] at hsum2
    have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, (4 : ℝ) ^ j ≤ (4 : ℝ) ^ m / 3 := by
      intro m
      rw [geom_sum_eq (by norm_num)]
      have hm4 : (0 : ℝ) < (4 : ℝ) ^ m := by positivity
      linarith
    have hsum_pow : ∑ k ∈ Finset.Icc 1 K, 2 / (k : ℝ) * (4 : ℝ) ^ k ≤
        (4 : ℝ) ^ k₀ + 8 / (3 * (k₀ : ℝ)) * (4 : ℝ) ^ K := by
      have hsplit_k : ∀ k ∈ Finset.Icc 1 K, 2 / (k : ℝ) * (4 : ℝ) ^ k ≤
          (if k < k₀ then 2 * (4 : ℝ) ^ k else 0) + 2 / (k₀ : ℝ) * (4 : ℝ) ^ k := by
        intro k hk
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        split_ifs with hlt
        · have h2k : 2 / (k : ℝ) ≤ 2 := div_le_iff₀ (by positivity) |>.mpr (by linarith)
          have h4k : (0 : ℝ) ≤ (4 : ℝ) ^ k := by positivity
          have hpos : 0 ≤ 2 / (k₀ : ℝ) * (4 : ℝ) ^ k := by positivity
          nlinarith
        · rw [zero_add]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hk₀1)
              (by exact_mod_cast not_lt.mp hlt)) (by positivity)
      refine (Finset.sum_le_sum hsplit_k).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have ha : ∑ k ∈ Finset.Icc 1 K, (if k < k₀ then 2 * (4 : ℝ) ^ k else 0) ≤
          (4 : ℝ) ^ k₀ := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
        have hsub_r : (Finset.Icc 1 K).filter (· < k₀) ⊆ Finset.range k₀ := fun j hj ↦
          Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
        have hle_r := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun k ↦ (4 : ℝ) ^ k) hsub_r fun _ _ _ ↦ by positivity
        linarith [hle_r, hgeom k₀, show (0 : ℝ) ≤ (4 : ℝ) ^ k₀ by positivity]
      have hb : ∑ k ∈ Finset.Icc 1 K, (4 : ℝ) ^ k ≤ (4 : ℝ) ^ (K + 1) / 3 := by
        have hsub_K : Finset.Icc 1 K ⊆ Finset.range (K + 1) := fun j hj ↦
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
        exact (Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun k ↦ (4 : ℝ) ^ k) hsub_K fun _ _ _ ↦ by positivity).trans (hgeom (K + 1))
      have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast hk₀1
      have hmul_b : 2 / (k₀ : ℝ) * ∑ k ∈ Finset.Icc 1 K, (4 : ℝ) ^ k ≤
          8 / (3 * (k₀ : ℝ)) * (4 : ℝ) ^ K := by
        calc 2 / (k₀ : ℝ) * ∑ k ∈ Finset.Icc 1 K, (4 : ℝ) ^ k
            ≤ 2 / (k₀ : ℝ) * ((4 : ℝ) ^ (K + 1) / 3) :=
              mul_le_mul_of_nonneg_left hb (by positivity)
          _ = 8 / (3 * (k₀ : ℝ)) * (4 : ℝ) ^ K := by rw [pow_succ]; field_simp; ring
      linarith
    have h4K_le : (4 : ℝ) ^ K ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 4 (by omega : N ≠ 0)
    have hK_log : (K : ℝ) ≤ Real.log (N : ℝ) := natLog_four_le_log N
    have h8 : 8 / (3 * (k₀ : ℝ)) * (4 : ℝ) ^ K ≤ 8 / (3 * (k₀ : ℝ)) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left h4K_le (by positivity)
    linarith
  have h8_eps : 8 / (3 * (k₀ : ℝ)) ≤ ε / 2 := by
    have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by exact_mod_cast hk₀1
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hk₀
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hN_pos,
    div_lt_iff₀ hN_pos]
  rw [div_lt_iff₀ hN_pos] at hconstN
  have hmulN : 8 / (3 * (k₀ : ℝ)) * (N : ℝ) ≤ (ε / 2) * (N : ℝ) :=
    mul_le_mul_of_nonneg_right h8_eps hN_pos.le
  linarith

/-- `kousekRadicSet` has exact natural density `1 / 2`. -/
theorem tendsto_prefixCardIcc_kousekRadicSet :
    Tendsto (fun N : ℕ ↦ (Dynamics.prefixCardIcc kousekRadicSet N : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / 2)) := by
  have herr : Tendsto
      (fun N : ℕ ↦
        ((Dynamics.prefixCardIcc kousekRadicModelSet N : ℝ) -
          (Dynamics.prefixCardIcc kousekRadicSet N : ℝ)) / (N : ℝ))
      atTop (𝓝 0) := by
    have hub : Tendsto
        (fun N : ℕ ↦ 3 / (N : ℝ) +
          (Dynamics.prefixCardIcc kousekRadicTransitionSet N : ℝ) / (N : ℝ))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat 3).add
        tendsto_prefixCardIcc_kousekRadicTransitionSet
    refine squeeze_zero_norm' ?_ hub
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hle_mod : Dynamics.prefixCardIcc kousekRadicSet N ≤
        Dynamics.prefixCardIcc kousekRadicModelSet N :=
      Dynamics.prefixCardIcc_mono kousekRadicSet_subset_modelSet N
    have hdiff_le : Dynamics.prefixCardIcc kousekRadicModelSet N -
        Dynamics.prefixCardIcc kousekRadicSet N ≤
        3 + Dynamics.prefixCardIcc kousekRadicTransitionSet N := by
      rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def]
      have hcov : kousekRadicModelSet ∩ Set.Icc 1 N ⊆
          (kousekRadicSet ∩ Set.Icc 1 N) ∪
            (Set.Ico 1 4 ∪ (kousekRadicTransitionSet ∩ Set.Icc 1 N)) := by
        rintro m ⟨hmM, hmI⟩
        by_cases hmK : m ∈ kousekRadicSet
        · exact Or.inl ⟨hmK, hmI⟩
        · rcases symmDiff_kousekRadicSet_modelSet_subset (Or.inr ⟨hmM, hmK⟩) with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr ⟨h2, hmI⟩)
      have hfinU : ((kousekRadicSet ∩ Set.Icc 1 N) ∪
          (Set.Ico 1 4 ∪ (kousekRadicTransitionSet ∩ Set.Icc 1 N))).Finite :=
        ((Set.finite_Icc 1 N).subset Set.inter_subset_right).union
          ((Set.finite_Ico 1 4).union ((Set.finite_Icc 1 N).subset Set.inter_subset_right))
      have hIco3 : (Set.Ico 1 4).ncard = 3 := by
        rw [show Set.Ico (1 : ℕ) 4 = (↑({1, 2, 3} : Finset ℕ) : Set ℕ) by
          ext x; simp [Set.mem_Ico]; omega, Set.ncard_coe_finset]
        decide
      have hcov_le := (Set.ncard_le_ncard hcov hfinU).trans
        ((Set.ncard_union_le _ _).trans
          (Nat.add_le_add_left (Set.ncard_union_le _ _) _))
      rw [hIco3] at hcov_le
      omega
    have hnonneg : 0 ≤ (Dynamics.prefixCardIcc kousekRadicModelSet N : ℝ) -
        (Dynamics.prefixCardIcc kousekRadicSet N : ℝ) :=
      sub_nonneg.mpr (by exact_mod_cast hle_mod)
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hnonneg, abs_of_pos hN_pos, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    have hcast : ((Dynamics.prefixCardIcc kousekRadicModelSet N -
        Dynamics.prefixCardIcc kousekRadicSet N : ℕ) : ℝ) ≤
        3 + (Dynamics.prefixCardIcc kousekRadicTransitionSet N : ℝ) := by exact_mod_cast hdiff_le
    rwa [Nat.cast_sub hle_mod] at hcast
  have hlim := tendsto_prefixCardIcc_kousekRadicModelSet.sub herr
  rw [sub_zero] at hlim
  exact hlim.congr fun N ↦ by ring

/-- Upper and lower natural densities of `kousekRadicSet` both equal `1 / 2`. -/
theorem naturalDensity_kousekRadicSet :
    Dynamics.upperNaturalDensity kousekRadicSet = 1 / 2 ∧
      Dynamics.lowerNaturalDensity kousekRadicSet = 1 / 2 := by
  rw [Dynamics.upperNaturalDensity_def, Dynamics.lowerNaturalDensity_def]
  exact ⟨tendsto_prefixCardIcc_kousekRadicSet.limsup_eq,
    tendsto_prefixCardIcc_kousekRadicSet.liminf_eq⟩

/-! ### 5. Disjoint-Interval Decomposition of Linear Fractional Parts and `prop_KR` -/

/-- Set `{x ≥ 0 | {θ' x} ∈ (a, b)}` of nonnegative reals with linear phase in `(a, b)`. -/
def linearFractSet (θ' a b : ℝ) : Set ℝ :=
  {x : ℝ | 0 ≤ x ∧ Int.fract (θ' * x) ∈ Set.Ioo a b}

theorem linearFractSet_def (θ' a b : ℝ) :
    linearFractSet θ' a b = {x : ℝ | 0 ≤ x ∧ Int.fract (θ' * x) ∈ Set.Ioo a b} := by
  rfl

/-- `m`-th interval component `[0, ∞) ∩ ((m + a) / θ', (m + b) / θ')` of `linearFractSet θ' a b`. -/
noncomputable def linearFractPiece (θ' a b : ℝ) (m : ℤ) : Set ℝ :=
  Set.Ici (0 : ℝ) ∩ Set.Ioo (((m : ℝ) + a) / θ') (((m : ℝ) + b) / θ')

theorem linearFractPiece_def (θ' a b : ℝ) (m : ℤ) :
    linearFractPiece θ' a b m =
      Set.Ici (0 : ℝ) ∩ Set.Ioo (((m : ℝ) + a) / θ') (((m : ℝ) + b) / θ') := by
  rfl

/-- Interval-union decomposition and linear endpoint-count bound for `linearFractSet θ' a b`. -/
theorem linearFractPiece_endpoint_count_le {θ' a b : ℝ} (hθ' : 0 < θ')
    (ha : 0 ≤ a) (_hab : a < b) (hb : b ≤ 1) :
    linearFractSet θ' a b = ⋃ m : ℤ, linearFractPiece θ' a b m ∧
      (∀ m : ℤ, linearFractPiece θ' a b m ⊆ Set.Ici 0) ∧
      (∀ m : ℤ, (linearFractPiece θ' a b m).OrdConnected) ∧
      Pairwise (Disjoint on linearFractPiece θ' a b) ∧
      ∀ L : ℝ, 0 ≤ L →
        {m : ℤ | (linearFractPiece θ' a b m).Nonempty ∧
          sInf (linearFractPiece θ' a b m) ≤ L}.Finite ∧
          ({m : ℤ | (linearFractPiece θ' a b m).Nonempty ∧
            sInf (linearFractPiece θ' a b m) ≤ L}.ncard : ℝ) ≤ (θ' + 1) * (L + 1) := by
  have hfl_eq : ∀ {m : ℤ} {x : ℝ}, x ∈ linearFractPiece θ' a b m → ⌊θ' * x⌋ = m := by
    intro m x ⟨_, h1, h2⟩
    rw [div_lt_iff₀ hθ'] at h1
    rw [lt_div_iff₀ hθ'] at h2
    exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
  refine ⟨?_, fun _ ↦ Set.inter_subset_left,
    fun _ ↦ Set.ordConnected_Ici.inter Set.ordConnected_Ioo, ?_, fun L hL ↦ ?_⟩
  · ext x
    simp only [linearFractSet_def, Set.mem_ofPred, Set.mem_iUnion, linearFractPiece_def,
      Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioo]
    constructor
    · rintro ⟨hx0, hxa, hxb⟩
      refine ⟨⌊θ' * x⌋, hx0, ?_, ?_⟩
      · rw [div_lt_iff₀ hθ']; linarith [Int.floor_add_fract (θ' * x)]
      · rw [lt_div_iff₀ hθ']; linarith [Int.floor_add_fract (θ' * x)]
    · rintro ⟨m, hx0, h1, h2⟩
      have hfm : ⌊θ' * x⌋ = m := hfl_eq ⟨hx0, h1, h2⟩
      rw [div_lt_iff₀ hθ'] at h1
      rw [lt_div_iff₀ hθ'] at h2
      rw [Int.fract, hfm]
      exact ⟨hx0, by linarith, by linarith⟩
  · intro m₁ m₂ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hne ((hfl_eq hx₁).symm.trans (hfl_eq hx₂))
  · set M : ℤ := ⌊θ' * L⌋
    have hM0 : 0 ≤ M := Int.floor_nonneg.mpr (by positivity)
    have hsub : {m : ℤ | (linearFractPiece θ' a b m).Nonempty ∧
        sInf (linearFractPiece θ' a b m) ≤ L} ⊆ ↑(Finset.Icc (0 : ℤ) M) := by
      rintro m ⟨⟨x, hx0, h1, h2⟩, hsL⟩
      rw [Finset.mem_coe, Finset.mem_Icc]
      change 0 ≤ x at hx0
      have hxθ : 0 ≤ x * θ' := mul_nonneg hx0 hθ'.le
      have hm_gt : -1 < (m : ℝ) := by
        rw [lt_div_iff₀ hθ'] at h2
        linarith
      have hm0 : (0 : ℤ) ≤ m := by
        have hlt : (-1 : ℤ) < m := by exact_mod_cast hm_gt
        omega
      have hu_le : ((m : ℝ) + a) / θ' ≤ sInf (linearFractPiece θ' a b m) :=
        le_csInf ⟨x, hx0, h1, h2⟩ fun z ⟨_, hz1, _⟩ ↦ hz1.le
      have hm_le_real : (m : ℝ) ≤ θ' * L := by
        have hdiv := hu_le.trans hsL
        rw [div_le_iff₀ hθ'] at hdiv
        linarith
      exact ⟨hm0, Int.le_floor.mpr hm_le_real⟩
    have hfin := (Finset.Icc (0 : ℤ) M).finite_toSet.subset hsub
    refine ⟨hfin, ?_⟩
    have hcard_le : {m : ℤ | (linearFractPiece θ' a b m).Nonempty ∧
        sInf (linearFractPiece θ' a b m) ≤ L}.ncard ≤ (Finset.Icc (0 : ℤ) M).card := by
      have h := Set.ncard_le_ncard hsub (Finset.Icc (0 : ℤ) M).finite_toSet
      rwa [Set.ncard_coe_finset] at h
    have hIcc_card : ((Finset.Icc (0 : ℤ) M).card : ℝ) = (M : ℝ) + 1 := by
      rw [Int.card_Icc, sub_zero]
      have hto : (M + 1).toNat = M.toNat + 1 := by omega
      have hMc : (M.toNat : ℝ) = (M : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hM0
      rw [hto, Nat.cast_add, Nat.cast_one, hMc]
    have hM_le : (M : ℝ) ≤ θ' * L := Int.floor_le (θ' * L)
    calc ({m : ℤ | _}.ncard : ℝ)
        ≤ ((Finset.Icc (0 : ℤ) M).card : ℝ) := by exact_mod_cast hcard_le
      _ = (M : ℝ) + 1 := hIcc_card
      _ ≤ θ' * L + 1 := by linarith
      _ ≤ (θ' + 1) * (L + 1) := by nlinarith

private lemma natFloor_cast_eq_intFloor {y : ℝ} (hy : 0 ≤ y) : (⌊y⌋₊ : ℤ) = ⌊y⌋ :=
  (Int.floor_eq_iff.mpr ⟨Nat.floor_le hy, Nat.lt_floor_add_one y⟩).symm

private lemma volume_linearFractSet_inter_Icc_approx {θ' a b : ℝ} (hθ' : 0 < θ')
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) {L : ℝ} (hL : 0 ≤ L) :
    |volume.real (linearFractSet θ' a b ∩ Set.Icc 0 L) - (b - a) * L| ≤ 2 / θ' := by
  obtain ⟨hU, _, _, hdisj, _⟩ := linearFractPiece_endpoint_count_le hθ' ha hab hb
  set K := ⌊θ' * L⌋₊
  set U_low := ⋃ j ∈ Finset.range K, linearFractPiece θ' a b (j : ℤ)
  have hpiece_eq : ∀ j ∈ Finset.range K,
      linearFractPiece θ' a b (j : ℤ) =
        Set.Ioo (((j : ℝ) + a) / θ') (((j : ℝ) + b) / θ') ∧
      linearFractPiece θ' a b (j : ℤ) ⊆ Set.Icc 0 L := by
    intro j hj
    have hjK : (j : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
    have hKL : (K : ℝ) ≤ θ' * L := Nat.floor_le (by positivity)
    have hlow0 : 0 ≤ ((j : ℝ) + a) / θ' := div_nonneg (by positivity) hθ'.le
    have hupL : ((j : ℝ) + b) / θ' ≤ L := by rw [div_le_iff₀ hθ']; linarith
    refine ⟨Set.inter_eq_right.mpr fun z hz ↦ hlow0.trans hz.1.le,
      fun z ⟨_, hz1, hz2⟩ ↦ ⟨hlow0.trans hz1.le, hz2.le.trans hupL⟩⟩
  have hlow_sub : U_low ⊆ linearFractSet θ' a b ∩ Set.Icc 0 L := by
    intro z hz
    rw [Set.mem_iUnion₂] at hz
    obtain ⟨j, hj, hzj⟩ := hz
    exact ⟨hU ▸ Set.mem_iUnion.mpr ⟨(j : ℤ), hzj⟩, (hpiece_eq j hj).2 hzj⟩
  have hvol_low : volume.real U_low = (K : ℝ) * ((b - a) / θ') := by
    have hdisj' : (↑(Finset.range K) : Set ℕ).PairwiseDisjoint
        (fun j : ℕ ↦ linearFractPiece θ' a b (j : ℤ)) :=
      fun j₁ _ j₂ _ hne ↦ hdisj (Int.ofNat_inj.not.mpr hne)
    have hmeas' : ∀ j ∈ Finset.range K, MeasurableSet (linearFractPiece θ' a b (j : ℤ)) :=
      fun _ _ ↦ measurableSet_Ici.inter measurableSet_Ioo
    have hfin' : ∀ j ∈ Finset.range K, volume (linearFractPiece θ' a b (j : ℤ)) ≠ ⊤ := by
      intro j hj; rw [(hpiece_eq j hj).1]; exact measure_Ioo_lt_top.ne
    rw [Measure.real, measure_biUnion_finset hdisj' hmeas', ENNReal.toReal_sum hfin']
    have hterm : ∀ j ∈ Finset.range K,
        (volume (linearFractPiece θ' a b (j : ℤ))).toReal = (b - a) / θ' := by
      intro j hj
      rw [(hpiece_eq j hj).1, Real.volume_Ioo, ENNReal.toReal_ofReal (by
        have h : ((j : ℝ) + b) / θ' - ((j : ℝ) + a) / θ' = (b - a) / θ' := by ring
        rw [h]; positivity)]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hub_sub : linearFractSet θ' a b ∩ Set.Icc 0 L ⊆
      U_low ∪ Set.Icc ((K : ℝ) / θ') L := by
    rintro x ⟨⟨hx0, hxfr⟩, _, hxL⟩
    rcases lt_or_ge (θ' * x) (K : ℝ) with hlt | hge
    · left
      set j := ⌊θ' * x⌋₊
      have hj_lt : j < K := by
        have h1 : (j : ℝ) < (K : ℝ) := (Nat.floor_le (by positivity)).trans_lt hlt
        exact_mod_cast h1
      have hfl_eq : ⌊θ' * x⌋ = (j : ℤ) := (natFloor_cast_eq_intFloor (by positivity)).symm
      have hfr := Int.floor_add_fract (θ' * x)
      rw [hfl_eq] at hfr
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, hx0,
        (div_lt_iff₀ hθ').mpr (by linarith [hxfr.1]),
        (lt_div_iff₀ hθ').mpr (by linarith [hxfr.2])⟩
    · exact Or.inr ⟨(div_le_iff₀ hθ').mpr (by linarith), hxL⟩
  have hfinS : volume (linearFractSet θ' a b ∩ Set.Icc 0 L) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top).ne
  have hvol_ge : volume.real U_low ≤ volume.real (linearFractSet θ' a b ∩ Set.Icc 0 L) := by
    rw [Measure.real, Measure.real]
    exact ENNReal.toReal_mono hfinS (measure_mono hlow_sub)
  have hK_le : (K : ℝ) ≤ θ' * L := Nat.floor_le (by positivity)
  have hK_gt : θ' * L - 1 < (K : ℝ) := by linarith [Nat.lt_floor_add_one (θ' * L)]
  have hvol_le : volume.real (linearFractSet θ' a b ∩ Set.Icc 0 L) ≤
      volume.real U_low + 1 / θ' := by
    have hfin_low : volume U_low ≠ ⊤ := ne_top_of_le_ne_top hfinS (measure_mono hlow_sub)
    have h1 : volume (linearFractSet θ' a b ∩ Set.Icc 0 L) ≤
        volume U_low + volume (Set.Icc ((K : ℝ) / θ') L) :=
      (measure_mono hub_sub).trans (measure_union_le _ _)
    have h2 : volume.real (linearFractSet θ' a b ∩ Set.Icc 0 L) ≤
        volume.real U_low + volume.real (Set.Icc ((K : ℝ) / θ') L) := by
      rw [Measure.real, Measure.real, Measure.real,
        ← ENNReal.toReal_add hfin_low measure_Icc_lt_top.ne]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_low, measure_Icc_lt_top.ne⟩) h1
    have hrem : volume.real (Set.Icc ((K : ℝ) / θ') L) ≤ 1 / θ' := by
      rcases le_or_gt ((K : ℝ) / θ') L with hKL' | hKL'
      · rw [Real.volume_real_Icc_of_le hKL', sub_le_iff_le_add, ← add_div, le_div_iff₀ hθ']
        linarith
      · rw [Set.Icc_eq_empty_of_lt hKL', Measure.real, measure_empty, ENNReal.toReal_zero]
        positivity
    linarith
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hba_le1 : b - a ≤ 1 := by linarith
  have hlow_approx : (b - a) * L - 1 / θ' ≤ (K : ℝ) * ((b - a) / θ') := by
    have h1 : (θ' * L - 1) * ((b - a) / θ') ≤ (K : ℝ) * ((b - a) / θ') :=
      mul_le_mul_of_nonneg_right hK_gt.le (by positivity)
    have h2 : (θ' * L - 1) * ((b - a) / θ') = (b - a) * L - (b - a) / θ' := by field_simp
    have h3 : (b - a) / θ' ≤ 1 / θ' := div_le_div_of_nonneg_right hba_le1 hθ'.le
    linarith
  have hup_approx : (K : ℝ) * ((b - a) / θ') ≤ (b - a) * L := by
    calc (K : ℝ) * ((b - a) / θ') ≤ (θ' * L) * ((b - a) / θ') :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = (b - a) * L := by field_simp
  rw [hvol_low] at hvol_ge hvol_le
  rw [abs_le]
  have hinv_pos : 0 < 1 / θ' := by positivity
  have h2_eq : 2 / θ' = 1 / θ' + 1 / θ' := by ring
  constructor <;> linarith

private def dyadicHalfPiece (i : Fin 2) (j : ℕ) : Set ℝ :=
  Set.Ico (2 * (j : ℝ) + (i.1 : ℝ)) (2 * (j : ℝ) + (i.1 : ℝ) + 1)

private def dyadicHalfUnion (i : Fin 2) : Set ℝ :=
  ⋃ j : ℕ, dyadicHalfPiece i j

private lemma dyadicHalfPiece_props (i : Fin 2) :
    (∀ j : ℕ, dyadicHalfPiece i j ⊆ Set.Ici 0) ∧
      (∀ j : ℕ, (dyadicHalfPiece i j).OrdConnected) ∧
      Pairwise (Disjoint on dyadicHalfPiece i) ∧
      ∀ L : ℝ, 0 ≤ L →
        {j : ℕ | (dyadicHalfPiece i j).Nonempty ∧ sInf (dyadicHalfPiece i j) ≤ L}.Finite ∧
          ({j : ℕ | (dyadicHalfPiece i j).Nonempty ∧
            sInf (dyadicHalfPiece i j) ≤ L}.ncard : ℝ) ≤ 1 * (L + 1) := by
  refine ⟨fun j z hz ↦ le_trans (by positivity : (0 : ℝ) ≤ 2 * (j : ℝ) + (i.1 : ℝ)) hz.1,
    fun _ ↦ Set.ordConnected_Ico, ?_, fun L hL ↦ ?_⟩
  · intro j₁ j₂ hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hj_le : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hlt
    have hi_le : (i.1 : ℝ) ≤ 1 := by fin_cases i <;> norm_num
    have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    linarith [hx₁.2, hx₂.1]
  · have hsub : {j : ℕ | (dyadicHalfPiece i j).Nonempty ∧ sInf (dyadicHalfPiece i j) ≤ L} ⊆
        ↑(Finset.range (⌊L⌋₊ + 1)) := by
      rintro j ⟨_, hsL⟩
      rw [Finset.mem_coe, Finset.mem_range]
      have hs_eq : sInf (dyadicHalfPiece i j) = 2 * (j : ℝ) + (i.1 : ℝ) :=
        csInf_Ico (by linarith)
      have hjL : (j : ℝ) ≤ L := by
        rw [hs_eq] at hsL
        linarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) i.1]
      exact Nat.lt_succ_of_le (Nat.le_floor hjL)
    have hfin := (Finset.range (⌊L⌋₊ + 1)).finite_toSet.subset hsub
    refine ⟨hfin, ?_⟩
    have hcard : {j : ℕ | (dyadicHalfPiece i j).Nonempty ∧
        sInf (dyadicHalfPiece i j) ≤ L}.ncard ≤ ⌊L⌋₊ + 1 := by
      have h := Set.ncard_le_ncard hsub (Finset.range (⌊L⌋₊ + 1)).finite_toSet
      rwa [Set.ncard_coe_finset, Finset.card_range] at h
    calc ({j : ℕ | _}.ncard : ℝ) ≤ ((⌊L⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      _ = (⌊L⌋₊ : ℝ) + 1 := by push_cast; ring
      _ ≤ 1 * (L + 1) := by linarith [Nat.floor_le hL]

private lemma mem_dyadicHalfUnion_iff {x : ℝ} (hx : 0 ≤ x) :
    (x ∈ dyadicHalfUnion 0 ↔ Int.fract ((1 / 2 : ℝ) * x) ∈ Set.Ico 0 (1 / 2)) ∧
      (x ∈ dyadicHalfUnion 1 ↔ Int.fract ((1 / 2 : ℝ) * x) ∈ Set.Ico (1 / 2) 1) := by
  have hfl : ⌊(1 / 2 : ℝ) * x⌋ = (⌊(1 / 2 : ℝ) * x⌋₊ : ℤ) :=
    (natFloor_cast_eq_intFloor (by positivity)).symm
  have hfr0 := Int.floor_add_fract ((1 / 2 : ℝ) * x)
  rw [hfl, Int.cast_natCast] at hfr0
  have h0 : x ∈ dyadicHalfUnion 0 ↔ Int.fract ((1 / 2 : ℝ) * x) ∈ Set.Ico 0 (1 / 2) := by
    simp only [dyadicHalfUnion, dyadicHalfPiece, Fin.val_zero, Nat.cast_zero, add_zero,
      Set.mem_iUnion, Set.mem_Ico]
    constructor
    · rintro ⟨j, h1, h2⟩
      have hfr : Int.fract ((1 / 2 : ℝ) * x) = (1 / 2 : ℝ) * x - (j : ℝ) :=
        Int.fract_eq_iff.mpr ⟨by linarith, by linarith, (j : ℤ), by push_cast; ring⟩
      rw [hfr]; exact ⟨by linarith, by linarith⟩
    · rintro ⟨_, hlt⟩
      exact ⟨⌊(1 / 2 : ℝ) * x⌋₊,
        by linarith [Nat.floor_le (show 0 ≤ (1 / 2 : ℝ) * x by positivity)], by linarith⟩
  have h1 : x ∈ dyadicHalfUnion 1 ↔ Int.fract ((1 / 2 : ℝ) * x) ∈ Set.Ico (1 / 2) 1 := by
    simp only [dyadicHalfUnion, dyadicHalfPiece, Fin.val_one, Nat.cast_one, Set.mem_iUnion,
      Set.mem_Ico]
    constructor
    · rintro ⟨j, hge, hlt⟩
      have hfr : Int.fract ((1 / 2 : ℝ) * x) = (1 / 2 : ℝ) * x - (j : ℝ) :=
        Int.fract_eq_iff.mpr ⟨by linarith, by linarith, (j : ℤ), by push_cast; ring⟩
      rw [hfr]; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hge, _⟩
      exact ⟨⌊(1 / 2 : ℝ) * x⌋₊, by linarith, by linarith [Int.fract_lt_one ((1 / 2 : ℝ) * x)]⟩
  exact ⟨h0, h1⟩

private lemma harmonicPrefixSum_kousekRadicModelSet_inter_isBigO {κ : Type*} [Countable κ]
    {S : Set ℝ} {B : κ → Set ℝ} {C : ℝ}
    (hS : S = ⋃ m, B m) (hB0 : ∀ m, B m ⊆ Set.Ici 0) (hBord : ∀ m, (B m).OrdConnected)
    (hBmeas : ∀ m, MeasurableSet (B m)) (hBdisj : Pairwise (Disjoint on B))
    (hBcount : ∀ L : ℝ, 0 ≤ L →
      {m : κ | (B m).Nonempty ∧ sInf (B m) ≤ L}.Finite ∧
        ({m : κ | (B m).Nonempty ∧ sInf (B m) ≤ L}.ncard : ℝ) ≤ C * (L + 1)) :
    (fun N : ℕ ↦
      harmonicPrefixSum {n ∈ kousekRadicModelSet | Real.logb 2 (n : ℝ) ∈ S} N -
        (1 / 2 : ℝ) * Real.log 2 * volume.real (S ∩ Set.Icc 0 (Real.logb 2 (N : ℝ))))
      =O[atTop] (1 : ℕ → ℝ) := by
  let F : Fin 2 → Set ℝ := fun i ↦ dyadicHalfUnion i ∩ S
  have hFi_bigO : ∀ i : Fin 2,
      (fun N : ℕ ↦
        harmonicPrefixSum
          {n ∈ posNatSet | (n : ℤ) ≡ (i.1 : ℤ) [ZMOD 2] ∧ Real.logb 2 (n : ℝ) ∈ F i} N -
          (1 / 2 : ℝ) * Real.log 2 * volume.real (F i ∩ Set.Icc 0 (Real.logb 2 (N : ℝ))))
        =O[atTop] (1 : ℕ → ℝ) := by
    intro i
    obtain ⟨hA0, hAord, hAdisj, hAcount⟩ := dyadicHalfPiece_props i
    let I : ℕ × κ → Set ℝ := fun p ↦ dyadicHalfPiece i p.1 ∩ B p.2
    have hFi_eq : F i = ⋃ p : ℕ × κ, I p := by
      ext x
      simp only [F, dyadicHalfUnion, hS, Set.mem_inter_iff, Set.mem_iUnion, I, Prod.exists]
      tauto
    have hI_disj : Pairwise (Disjoint on I) := by
      rintro ⟨j₁, m₁⟩ ⟨j₂, m₂⟩ hne
      by_cases hj : j₁ = j₂
      · subst hj
        have hm : m₁ ≠ m₂ := fun h ↦ hne (congrArg _ h)
        exact (hBdisj hm).mono Set.inter_subset_right Set.inter_subset_right
      · exact (hAdisj hj).mono Set.inter_subset_left Set.inter_subset_left
    have hlog := lem_logsum_of_family (C := 2 * 1 + 2 * C) hFi_eq
      (fun p ↦ Set.inter_subset_left.trans (hA0 p.1))
      (fun p ↦ (hAord p.1).inter (hBord p.2)) hI_disj
      (fun L hL ↦ inter_interval_endpoint_count_le hA0 hAord hAdisj hAcount
        hB0 hBord hBdisj hBcount hL)
      (by norm_num : 1 ≤ 2) (i.1 : ℤ)
    have hsum := hlog.2.add (hlog.1.const_mul_left (1 / 2 : ℝ))
    refine hsum.congr' (Eventually.of_forall fun N ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    push_cast
    ring
  have hsum01 := (hFi_bigO 0).add (hFi_bigO 1)
  refine hsum01.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_ge_atTop 1] with N hN
  set L := Real.logb 2 (N : ℝ)
  set KM := {n ∈ kousekRadicModelSet | Real.logb 2 (n : ℝ) ∈ S}
  set K0 := {n ∈ posNatSet | (n : ℤ) ≡ 0 [ZMOD 2] ∧ Real.logb 2 (n : ℝ) ∈ F 0}
  set K1 := {n ∈ posNatSet | (n : ℤ) ≡ 1 [ZMOD 2] ∧ Real.logb 2 (n : ℝ) ∈ F 1}
  have hmem_iff : ∀ n : ℕ, 1 ≤ n → ((n ∈ KM ↔ n ∈ K0 ∨ n ∈ K1) ∧ ¬ (n ∈ K0 ∧ n ∈ K1)) := by
    intro n hn1
    have hl0 : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hn1)
    have hev_mod : Even n ↔ (n : ℤ) ≡ 0 [ZMOD 2] := by
      rw [Nat.even_iff]; change n % 2 = 0 ↔ (n : ℤ) % 2 = 0 % 2; omega
    have hodd_mod : Odd n ↔ (n : ℤ) ≡ 1 [ZMOD 2] := by
      rw [Nat.odd_iff]; change n % 2 = 1 ↔ (n : ℤ) % 2 = 1 % 2; omega
    have hm0 := (mem_dyadicHalfUnion_iff hl0).1
    have hm1 := (mem_dyadicHalfUnion_iff hl0).2
    have hdisj : ¬ (n ∈ K0 ∧ n ∈ K1) := by
      rintro ⟨⟨_, h0, _⟩, ⟨_, h1, _⟩⟩
      change (n : ℤ) % 2 = 0 % 2 at h0
      change (n : ℤ) % 2 = 1 % 2 at h1
      omega
    refine ⟨⟨?_, ?_⟩, hdisj⟩
    · rintro ⟨⟨_, ⟨hev, hf0⟩ | ⟨hodd, hf1⟩⟩, hnS⟩
      · exact Or.inl ⟨hn1, hev_mod.mp hev, hm0.mpr hf0, hnS⟩
      · exact Or.inr ⟨hn1, hodd_mod.mp hodd, hm1.mpr hf1, hnS⟩
    · rintro (⟨_, hm_ev, hg0, hnS⟩ | ⟨_, hm_od, hg1, hnS⟩)
      · exact ⟨⟨hn1, Or.inl ⟨hev_mod.mpr hm_ev, hm0.mp hg0⟩⟩, hnS⟩
      · exact ⟨⟨hn1, Or.inr ⟨hodd_mod.mpr hm_od, hm1.mp hg1⟩⟩, hnS⟩
  have hharm_eq : harmonicPrefixSum KM N = harmonicPrefixSum K0 N + harmonicPrefixSum K1 N := by
    classical
    simp only [harmonicPrefixSum_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨hiff, hnot⟩ := hmem_iff n (Finset.mem_Icc.mp hn).1
    by_cases h0 : n ∈ K0 <;> by_cases h1 : n ∈ K1
    · exact absurd ⟨h0, h1⟩ hnot
    · have hkm : n ∈ KM := hiff.mpr (Or.inl h0)
      simp [h0, h1, hkm]
    · have hkm : n ∈ KM := hiff.mpr (Or.inr h1)
      simp [h0, h1, hkm]
    · have hkm : n ∉ KM := fun hk ↦ (hiff.mp hk).elim h0 h1
      simp [h0, h1, hkm]
  have hvol_eq : volume.real (S ∩ Set.Icc 0 L) =
      volume.real (F 0 ∩ Set.Icc 0 L) + volume.real (F 1 ∩ Set.Icc 0 L) := by
    have hunion : (F 0 ∩ Set.Icc 0 L) ∪ (F 1 ∩ Set.Icc 0 L) = S ∩ Set.Icc 0 L := by
      ext x
      simp only [F, Set.mem_union, Set.mem_inter_iff, Set.mem_Icc]
      constructor
      · rintro (⟨⟨_, hxS⟩, hxI⟩ | ⟨⟨_, hxS⟩, hxI⟩) <;> exact ⟨hxS, hxI⟩
      · rintro ⟨hxS, hx0, hxL⟩
        rcases lt_or_ge (Int.fract ((1 / 2 : ℝ) * x)) (1 / 2) with hlt | hge
        · exact Or.inl ⟨⟨(mem_dyadicHalfUnion_iff hx0).1.mpr
            ⟨Int.fract_nonneg _, hlt⟩, hxS⟩, hx0, hxL⟩
        · exact Or.inr ⟨⟨(mem_dyadicHalfUnion_iff hx0).2.mpr
            ⟨hge, Int.fract_lt_one _⟩, hxS⟩, hx0, hxL⟩
    have hdisj01 : Disjoint (F 0 ∩ Set.Icc 0 L) (F 1 ∩ Set.Icc 0 L) := by
      rw [Set.disjoint_left]
      rintro x ⟨⟨hx0, _⟩, hxI⟩ ⟨⟨hx1, _⟩, _⟩
      have hfr0 := (mem_dyadicHalfUnion_iff hxI.1).1.mp hx0
      have hfr1 := (mem_dyadicHalfUnion_iff hxI.1).2.mp hx1
      linarith [hfr0.2, hfr1.1]
    have hmeas1 : MeasurableSet (F 1 ∩ Set.Icc 0 L) :=
      ((MeasurableSet.iUnion fun _ ↦ measurableSet_Ico).inter
        (hS ▸ MeasurableSet.iUnion hBmeas)).inter measurableSet_Icc
    have hf0 : volume (F 0 ∩ Set.Icc 0 L) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top).ne
    have hf1 : volume (F 1 ∩ Set.Icc 0 L) ≠ ⊤ :=
      ((measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top).ne
    rw [← hunion, Measure.real, measure_union hdisj01 hmeas1, ENNReal.toReal_add hf0 hf1]
    rfl
  simp only [Fin.val_zero, Fin.val_one]
  change harmonicPrefixSum K0 N - _ + (harmonicPrefixSum K1 N - _) =
    harmonicPrefixSum KM N - _
  rw [hharm_eq, hvol_eq]
  ring

/-- `kousekRadicSet` satisfies `IsLogEquidistributed kousekRadicSet (1 / 2)`. -/
theorem isLogEquidistributed_kousekRadicSet :
    IsLogEquidistributed kousekRadicSet (1 / 2) := by
  rw [isLogEquidistributed_congr_symmDiff tendsto_harmonicRatio_symmDiff_KR_model,
    isLogEquidistributed_iff]
  refine ⟨?_, fun θ hθ a b ha hab hb ↦ ?_⟩
  · have hbigO := harmonicPrefixSum_kousekRadicModelSet_inter_isBigO (κ := Unit) (S := Set.Ici 0)
      (B := fun _ ↦ Set.Ici 0) (C := 1) (Set.iUnion_const _).symm (fun _ ↦ Set.Subset.rfl)
      (fun _ ↦ Set.ordConnected_Ici) (fun _ ↦ measurableSet_Ici)
      (fun u v hne ↦ absurd (Subsingleton.elim u v) hne)
      (fun L hL ↦ ⟨Set.toFinite _, by
        have h1 : {m : Unit | (Set.Ici (0 : ℝ)).Nonempty ∧ sInf (Set.Ici (0 : ℝ)) ≤ L}.ncard ≤ 1 :=
          (Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans (by simp)
        have h2 : ({m : Unit | (Set.Ici (0 : ℝ)).Nonempty ∧
            sInf (Set.Ici (0 : ℝ)) ≤ L}.ncard : ℝ) ≤ 1 := by exact_mod_cast h1
        linarith⟩)
    refine hasHarmonicLogDensity_of_isBigO_one (hbigO.congr' ?_ (Eventually.of_forall fun _ ↦ rfl))
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hset : {n ∈ kousekRadicModelSet | Real.logb 2 (n : ℝ) ∈ Set.Ici 0} =
        kousekRadicModelSet := by
      ext n
      simp only [Set.mem_sep_iff, Set.mem_Ici, and_iff_left_iff_imp]
      intro hn
      exact Real.logb_nonneg one_lt_two
        (Nat.one_le_cast.mpr (mem_kousekRadicModelSet_iff_natLog.mp hn).1)
    have hL0 : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hN)
    have hinter : Set.Ici (0 : ℝ) ∩ Set.Icc 0 (Real.logb 2 (N : ℝ)) =
        Set.Icc 0 (Real.logb 2 (N : ℝ)) :=
      Set.inter_eq_right.mpr fun _ hz ↦ hz.1
    have hlog_eq : Real.log 2 * Real.logb 2 (N : ℝ) = Real.log (N : ℝ) := by
      rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
    rw [hset, hinter, Real.volume_real_Icc_of_le hL0, sub_zero, mul_assoc, hlog_eq]
  · set θ' := θ * Real.log 2
    have hθ' : 0 < θ' := mul_pos hθ (Real.log_pos one_lt_two)
    obtain ⟨hS_eq, hB0, hBord, hBdisj, hBcount⟩ := linearFractPiece_endpoint_count_le hθ' ha hab hb
    have hbigO := harmonicPrefixSum_kousekRadicModelSet_inter_isBigO hS_eq hB0 hBord
      (fun _ ↦ measurableSet_Ici.inter measurableSet_Ioo) hBdisj hBcount
    have hvol_bigO : (fun N : ℕ ↦
        (1 / 2 : ℝ) * Real.log 2 *
          (volume.real (linearFractSet θ' a b ∩ Set.Icc 0 (Real.logb 2 (N : ℝ))) -
            (b - a) * Real.logb 2 (N : ℝ)))
        =O[atTop] (1 : ℕ → ℝ) := by
      refine isBigO_iff.mpr ⟨(1 / 2 : ℝ) * Real.log 2 * (2 / θ'), ?_⟩
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hL0 : 0 ≤ Real.logb 2 (N : ℝ) := Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hN)
      simp only [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num), abs_of_pos (Real.log_pos one_lt_two)]
      exact mul_le_mul_of_nonneg_left
        (volume_linearFractSet_inter_Icc_approx hθ' ha hab hb hL0) (by positivity)
    have htot := hbigO.add hvol_bigO
    refine hasHarmonicLogDensity_of_isBigO_one (htot.congr' ?_ (Eventually.of_forall fun _ ↦ rfl))
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hset_eq : {n ∈ kousekRadicModelSet |
        Real.logb 2 (n : ℝ) ∈ linearFractSet θ' a b} =
        {n ∈ kousekRadicModelSet | Int.fract (θ * Real.log (n : ℝ)) ∈ Set.Ioo a b} := by
      ext n
      simp only [Set.mem_sep_iff, linearFractSet_def]
      refine and_congr_right fun hn ↦ ?_
      change (0 ≤ Real.logb 2 (n : ℝ) ∧ _) ↔ _
      have hn1 : 1 ≤ n := (mem_kousekRadicModelSet_iff_natLog.mp hn).1
      have hl0 : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hn1)
      have hmul : θ' * Real.logb 2 (n : ℝ) = θ * Real.log (n : ℝ) := by
        dsimp [θ']
        rw [Real.logb, mul_assoc, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
      rw [hmul]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hl0, h⟩⟩
    have hlog_eq : Real.log 2 * Real.logb 2 (N : ℝ) = Real.log (N : ℝ) := by
      rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
    rw [hset_eq, ← hlog_eq]
    ring

/-- **Kousek–Radić counterexample (`prop_KR`)**: `kousekRadicSet` has natural density `1 / 2`
(`Dynamics.upperNaturalDensity = 1 / 2` and `Dynamics.lowerNaturalDensity = 1 / 2`), contains no
`B + B + t` with `t : ℕ` and `B ⊆ ℕ_{≥ 1}` infinite, and satisfies `IsLogEquidistributed` with
logarithmic density `1 / 2`. -/
theorem prop_KR :
    (Tendsto (fun N : ℕ ↦ (Dynamics.prefixCardIcc kousekRadicSet N : ℝ) / (N : ℝ))
        atTop (𝓝 (1 / 2)) ∧
      Dynamics.upperNaturalDensity kousekRadicSet = 1 / 2 ∧
      Dynamics.lowerNaturalDensity kousekRadicSet = 1 / 2) ∧
    (∀ B : Set ℕ, B ⊆ posNatSet → B.Infinite → ∀ t : ℕ,
      ¬ ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ + b₂ + t ∈ kousekRadicSet) ∧
    IsLogEquidistributed kousekRadicSet (1 / 2) :=
  ⟨⟨tendsto_prefixCardIcc_kousekRadicSet, naturalDensity_kousekRadicSet.1,
      naturalDensity_kousekRadicSet.2⟩,
    fun _ _ hB t ↦ kousekRadicSet_not_contains_sumset_nat t hB,
    isLogEquidistributed_kousekRadicSet⟩

/-- Negative resolution of Question 3.24 witnessed by `kousekRadicSet` (`prop_KR`). -/
theorem not_question324_of_KR : ¬ Question324 := by
  intro hQ
  rw [question324_def] at hQ
  obtain ⟨B, hBpos, hBinf, t, hsub⟩ := hQ kousekRadicSet kousekRadicSet_subset_posNatSet
    (1 / 2) (by norm_num) isLogEquidistributed_kousekRadicSet
  exact prop_KR.2.1 B hBpos hBinf t hsub

end Papers.arxiv_2610_39637
