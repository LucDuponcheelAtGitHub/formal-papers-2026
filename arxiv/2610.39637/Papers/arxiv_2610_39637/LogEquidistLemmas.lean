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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Int.ModEq
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Papers.arxiv_2610_39637.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Logarithmic Equidistribution and Disjoint-Interval Harmonic Sums

This module develops the logarithmic density, linear-phase logarithmic equidistribution, and
disjoint-interval harmonic summation lemmas from Subsection 9.3 (`sections/integers_A2.tex`) of
Shisheng Li and Yong Su, *Solutions to several problems on infinite sumset configurations*
(`arXiv:2610.39637v1`):

* **Exact harmonic logarithmic density (`HasHarmonicLogDensity`)**: convergence of
  `harmonicPrefixSum A N / Real.log N` to `d`, proved equivalent to simultaneous agreement
  `upperHarmonicLogDensity A = d ∧ lowerHarmonicLogDensity A = d` on `Defs.lean` carriers, together
  with symmetric-difference stability and `O(1)` error criteria.
* **Linear-phase logarithmic equidistribution (`IsLogEquidistributed`, `Question324`)**: the
  equidistribution condition `d_log({n ∈ A : {θ log n} ∈ (a, b)}) = d_log(A) · (b - a)` across all
  `θ > 0` and open subintervals `(a, b) ⊆ [0, 1)`, and the formal statement of Question 3.24 of
  Kra, Moreira, Richter, and Robertson.
* **Disjoint-interval harmonic and modular harmonic sums (`lem_logsum`)**: for any union
  `F = ⋃ i, J i ⊆ [0, ∞)` of pairwise disjoint nonempty intervals whose left endpoints `sInf (J i)`
  have linearly bounded counting function `#{i | sInf (J i) ≤ L} ≤ C * (L + 1)`, both
  `∑_{n ≤ N, log₂ n ∈ F} 1/n = log 2 · |F ∩ [0, log₂ N]| + O(1)` and the arithmetic-progression
  refinement `∑_{n ≤ N, n ≡ j (mod k), log₂ n ∈ F} 1/n = (1/k) ∑_{n ≤ N, log₂ n ∈ F} 1/n + O(1)`
  hold under standard Lean axioms, along with closure of linearly bounded interval unions under
  pairwise intersection.

## Main declarations

* `Papers.arxiv_2610_39637.HasHarmonicLogDensity`,
  `Papers.arxiv_2610_39637.hasHarmonicLogDensity_iff_upper_lower`: exact logarithmic density and
  its equivalence with `upperHarmonicLogDensity A = d ∧ lowerHarmonicLogDensity A = d`.
* `Papers.arxiv_2610_39637.IsLogEquidistributed`,
  `Papers.arxiv_2610_39637.isLogEquidistributed_iff_Ioo_subset_Ico`,
  `Papers.arxiv_2610_39637.Question324`: linear-phase logarithmic equidistribution and
  Question 3.24.
* `Papers.arxiv_2610_39637.lem_logsum`,
  `Papers.arxiv_2610_39637.lem_logsum_of_family`,
  `Papers.arxiv_2610_39637.inter_interval_endpoint_count_le`: disjoint-interval harmonic sum
  asymptotics and intersection endpoint bounds.

## Source correspondence

* `sections/integers_A2.tex` (`\label{IA:sec:q324}`, lines 622–665):
  * `\label{IA:q:324}` and `\eqref{IA:eq:324}` (lines 622–628): `HasHarmonicLogDensity`,
    `IsLogEquidistributed`, `Question324`.
  * `\label{IA:lem:logsum}` (lines 645–665): `lem_logsum`, `lem_logsum_of_family`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Finset Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Exact Harmonic Logarithmic Density and Linear-Phase Equidistribution -/

/-- Exact harmonic logarithmic density `d_log(A) = d`, meaning
`(1 / log N) ∑_{n ∈ A ∩ [1, N]} 1 / n → d` as `N → ∞`. -/
def HasHarmonicLogDensity (A : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ harmonicPrefixSum A N / Real.log (N : ℝ)) atTop (𝓝 d)

theorem hasHarmonicLogDensity_def (A : Set ℕ) (d : ℝ) :
    HasHarmonicLogDensity A d =
      Tendsto (fun N : ℕ ↦ harmonicPrefixSum A N / Real.log (N : ℝ)) atTop (𝓝 d) := by
  rfl

@[simp, grind =]
lemma hasHarmonicLogDensity_iff {A : Set ℕ} {d : ℝ} :
    HasHarmonicLogDensity A d ↔
      Tendsto (fun N : ℕ ↦ harmonicPrefixSum A N / Real.log (N : ℝ)) atTop (𝓝 d) :=
  Iff.rfl

/-- Elementary integral-comparison bounds for the harmonic sum over `[a, b]` (`1 ≤ a ≤ b`):
`log((b + 1) / a) ≤ ∑_{n=a}^b 1 / n ≤ 1 / a + log(b / a)`. -/
theorem harmonic_sum_Icc_bounds {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (((b : ℝ) + 1) / (a : ℝ)) ≤ ∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ) ∧
      ∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ) ≤
        1 / (a : ℝ) + Real.log ((b : ℝ) / (a : ℝ)) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  refine Nat.le_induction ?_ ?_ b hab
  · simp only [Finset.Icc_self, Finset.sum_singleton]
    refine ⟨?_, ?_⟩
    · have h1 : 0 < ((a : ℝ) + 1) / (a : ℝ) := by positivity
      have h2 := Real.log_le_sub_one_of_pos h1
      have heq : ((a : ℝ) + 1) / (a : ℝ) - 1 = 1 / (a : ℝ) := by field_simp; ring
      linarith
    · rw [div_self ha_pos.ne', Real.log_one, add_zero]
  · intro m hm ihm
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le ha_pos (Nat.cast_le.mpr hm)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm), Nat.cast_add, Nat.cast_one]
    refine ⟨?_, ?_⟩
    · have hstep : Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1)) ≤ 1 / ((m : ℝ) + 1) := by
        have hpos : 0 < ((m : ℝ) + 2) / ((m : ℝ) + 1) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hpos
        have heq : ((m : ℝ) + 2) / ((m : ℝ) + 1) - 1 = 1 / ((m : ℝ) + 1) := by
          field_simp; ring
        linarith
      have hlog_add :
          Real.log (((m : ℝ) + 1 + 1) / (a : ℝ)) =
            Real.log (((m : ℝ) + 1) / (a : ℝ)) +
              Real.log (((m : ℝ) + 2) / ((m : ℝ) + 1)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1
        field_simp
        ring
      linarith [ihm.1]
    · have hstep : 1 / ((m : ℝ) + 1) ≤ Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
        have hpos : 0 < ((m : ℝ) + 1) / (m : ℝ) := by positivity
        have hlog := Real.one_sub_inv_le_log_of_pos hpos
        have heq : 1 - (((m : ℝ) + 1) / (m : ℝ))⁻¹ = 1 / ((m : ℝ) + 1) := by
          field_simp; ring
        linarith
      have hlog_add :
          Real.log (((m : ℝ) + 1) / (a : ℝ)) =
            Real.log ((m : ℝ) / (a : ℝ)) + Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1
        field_simp
      linarith [ihm.2]

/-- `harmonicPrefixSum A N` is bounded above by `1 + Real.log N` for every `N ≥ 1`. -/
theorem harmonicPrefixSum_le_one_add_log (A : Set ℕ) {N : ℕ} (hN : 1 ≤ N) :
    harmonicPrefixSum A N ≤ 1 + Real.log (N : ℝ) := by
  classical
  rw [harmonicPrefixSum_def]
  have hle : ∑ n ∈ Finset.Icc 1 N, A.indicator (fun k : ℕ ↦ (1 : ℝ) / (k : ℝ)) n ≤
      ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [Set.indicator_apply]
    split_ifs
    · exact le_rfl
    · positivity
  have hub := (harmonic_sum_Icc_bounds le_rfl hN).2
  simp only [Nat.cast_one, div_one] at hub
  linarith

private lemma log_pos_of_two_le {N : ℕ} (hN : 2 ≤ N) : 0 < Real.log (N : ℝ) :=
  Real.log_pos (by exact_mod_cast hN)

private lemma harmonicRatio_bounds (A : Set ℕ) {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ harmonicPrefixSum A N / Real.log (N : ℝ) ∧
      harmonicPrefixSum A N / Real.log (N : ℝ) ≤ 1 / Real.log 2 + 1 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogN : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log two_pos hN2
  have hlog0 : 0 < Real.log (N : ℝ) := hlog2.trans_le hlogN
  refine ⟨div_nonneg (harmonicPrefixSum_nonneg A N) hlog0.le, ?_⟩
  calc harmonicPrefixSum A N / Real.log (N : ℝ)
      ≤ (1 + Real.log (N : ℝ)) / Real.log (N : ℝ) :=
        div_le_div_of_nonneg_right (harmonicPrefixSum_le_one_add_log A (by omega)) hlog0.le
    _ = 1 / Real.log (N : ℝ) + 1 := by rw [add_div, div_self hlog0.ne']
    _ ≤ 1 / Real.log 2 + 1 := add_le_add_left (one_div_le_one_div_of_le hlog2 hlogN) 1

/-- Boundedness above of `harmonicPrefixSum A N / Real.log N` along `Filter.atTop`. -/
theorem isBoundedUnder_le_harmonicRatio (A : Set ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (fun N : ℕ ↦ harmonicPrefixSum A N / Real.log (N : ℝ)) :=
  ⟨1 / Real.log 2 + 1, eventually_atTop.mpr ⟨2, fun _N hN ↦ (harmonicRatio_bounds A hN).2⟩⟩

/-- Boundedness below of `harmonicPrefixSum A N / Real.log N` along `Filter.atTop`. -/
theorem isBoundedUnder_ge_harmonicRatio (A : Set ℕ) :
    IsBoundedUnder (· ≥ ·) atTop (fun N : ℕ ↦ harmonicPrefixSum A N / Real.log (N : ℝ)) :=
  ⟨0, eventually_atTop.mpr ⟨2, fun _N hN ↦ (harmonicRatio_bounds A hN).1⟩⟩

/-- **Bridge to `Defs.lean`**: `HasHarmonicLogDensity A d` holds if and only if both
`upperHarmonicLogDensity A = d` and `lowerHarmonicLogDensity A = d`. -/
theorem hasHarmonicLogDensity_iff_upper_lower (A : Set ℕ) (d : ℝ) :
    HasHarmonicLogDensity A d ↔
      upperHarmonicLogDensity A = d ∧ lowerHarmonicLogDensity A = d := by
  rw [hasHarmonicLogDensity_iff, upperHarmonicLogDensity_def, lowerHarmonicLogDensity_def]
  constructor
  · intro h
    exact ⟨h.limsup_eq, h.liminf_eq⟩
  · rintro ⟨hsup, hinf⟩
    exact tendsto_of_liminf_eq_limsup hinf hsup
      (isBoundedUnder_le_harmonicRatio A) (isBoundedUnder_ge_harmonicRatio A)

/-- Uniqueness of harmonic logarithmic density. -/
theorem HasHarmonicLogDensity.unique {A : Set ℕ} {d₁ d₂ : ℝ}
    (h₁ : HasHarmonicLogDensity A d₁) (h₂ : HasHarmonicLogDensity A d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Every harmonic logarithmic density lies in `[0, 1]`. -/
theorem HasHarmonicLogDensity.bounds {A : Set ℕ} {d : ℝ} (h : HasHarmonicLogDensity A d) :
    0 ≤ d ∧ d ≤ 1 := by
  refine ⟨ge_of_tendsto h (eventually_atTop.mpr ⟨2, fun _N hN ↦ (harmonicRatio_bounds A hN).1⟩),
    ?_⟩
  have hub : Tendsto (fun N : ℕ ↦ (1 + Real.log (N : ℝ)) / Real.log (N : ℝ)) atTop (𝓝 1) := by
    have hlog_atTop : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / Real.log (N : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop hlog_atTop).add tendsto_const_nhds
    rw [zero_add] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog0 : Real.log (N : ℝ) ≠ 0 := (log_pos_of_two_le hN).ne'
    rw [add_div, div_self hlog0]
  refine le_of_tendsto_of_tendsto h hub ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact div_le_div_of_nonneg_right (harmonicPrefixSum_le_one_add_log A (by omega))
    (log_pos_of_two_le hN).le

/-- Pointwise difference bound `|harmonicPrefixSum A N - harmonicPrefixSum B N| ≤
harmonicPrefixSum (symmDiff A B) N`. -/
theorem abs_harmonicPrefixSum_sub_le_symmDiff (A B : Set ℕ) (N : ℕ) :
    |harmonicPrefixSum A N - harmonicPrefixSum B N| ≤ harmonicPrefixSum (symmDiff A B) N := by
  classical
  rw [harmonicPrefixSum_def, harmonicPrefixSum_def, harmonicPrefixSum_def, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  by_cases hnA : n ∈ A <;> by_cases hnB : n ∈ B
  · simp [hnA, hnB, Set.mem_symmDiff]
  · have hsd : n ∈ symmDiff A B := Or.inl ⟨hnA, hnB⟩
    simp [hnA, hnB, hsd]
  · have hsd : n ∈ symmDiff A B := Or.inr ⟨hnB, hnA⟩
    simp [hnA, hnB, hsd]
  · simp [hnA, hnB, Set.mem_symmDiff]

/-- Symmetric-difference invariance of `HasHarmonicLogDensity` when `symmDiff A B` has harmonic sum
`o(log N)`. -/
theorem hasHarmonicLogDensity_congr_symmDiff {A B : Set ℕ}
    (hdiff : Tendsto (fun N : ℕ ↦ harmonicPrefixSum (symmDiff A B) N / Real.log (N : ℝ))
      atTop (𝓝 0)) (d : ℝ) :
    HasHarmonicLogDensity A d ↔ HasHarmonicLogDensity B d := by
  have hzero : Tendsto
      (fun N : ℕ ↦ (harmonicPrefixSum A N - harmonicPrefixSum B N) / Real.log (N : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hdiff
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog0 : 0 < Real.log (N : ℝ) := log_pos_of_two_le hN
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hlog0]
    exact div_le_div_of_nonneg_right (abs_harmonicPrefixSum_sub_le_symmDiff A B N) hlog0.le
  constructor
  · intro hA
    have hsub := hA.sub hzero
    rw [sub_zero] at hsub
    exact hsub.congr fun N ↦ by ring
  · intro hB
    have hadd := hB.add hzero
    rw [add_zero] at hadd
    exact hadd.congr fun N ↦ by ring

/-- Any `O(1)` harmonic approximation `harmonicPrefixSum A N - d * log N = O(1)` implies
`HasHarmonicLogDensity A d`. -/
theorem hasHarmonicLogDensity_of_isBigO_one {A : Set ℕ} {d : ℝ}
    (hO : (fun N : ℕ ↦ harmonicPrefixSum A N - d * Real.log (N : ℝ)) =O[atTop] (1 : ℕ → ℝ)) :
    HasHarmonicLogDensity A d := by
  rw [hasHarmonicLogDensity_iff]
  obtain ⟨C, hC⟩ := hO.bound
  have hlog_atTop : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have herr : Tendsto
      (fun N : ℕ ↦ (harmonicPrefixSum A N - d * Real.log (N : ℝ)) / Real.log (N : ℝ))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds (x := |C|).div_atTop hlog_atTop)
    filter_upwards [hC, eventually_ge_atTop 2] with N hCN hN2
    have hlog0 : 0 < Real.log (N : ℝ) := log_pos_of_two_le hN2
    simp only [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs] at hCN ⊢
    rw [abs_div, abs_of_pos hlog0]
    exact div_le_div_of_nonneg_right (hCN.trans (le_abs_self C)) hlog0.le
  have hlim := herr.add (tendsto_const_nhds (x := d))
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN2
  have hlog0 : Real.log (N : ℝ) ≠ 0 := (log_pos_of_two_le hN2).ne'
  field_simp
  ring

/-- Linear-phase logarithmic equidistribution condition: `A` has harmonic logarithmic density `d`
and for every `θ > 0` and every open interval `(a, b) ⊆ [0, 1)` (`0 ≤ a < b ≤ 1`),
`{n ∈ A | {θ log n} ∈ (a, b)}` has harmonic logarithmic density `d * (b - a)`. -/
def IsLogEquidistributed (A : Set ℕ) (d : ℝ) : Prop :=
  HasHarmonicLogDensity A d ∧
    ∀ θ : ℝ, 0 < θ → ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      HasHarmonicLogDensity {n ∈ A | Int.fract (θ * Real.log (n : ℝ)) ∈ Set.Ioo a b}
        (d * (b - a))

theorem isLogEquidistributed_def (A : Set ℕ) (d : ℝ) :
    IsLogEquidistributed A d =
      (HasHarmonicLogDensity A d ∧
        ∀ θ : ℝ, 0 < θ → ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
          HasHarmonicLogDensity {n ∈ A | Int.fract (θ * Real.log (n : ℝ)) ∈ Set.Ioo a b}
            (d * (b - a))) := by
  rfl

@[simp, grind =]
lemma isLogEquidistributed_iff {A : Set ℕ} {d : ℝ} :
    IsLogEquidistributed A d ↔
      HasHarmonicLogDensity A d ∧
        ∀ θ : ℝ, 0 < θ → ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
          HasHarmonicLogDensity {n ∈ A | Int.fract (θ * Real.log (n : ℝ)) ∈ Set.Ioo a b}
            (d * (b - a)) := by
  rfl

/-- Equivalence between `0 ≤ a ∧ b ≤ 1` and `Set.Ioo a b ⊆ Set.Ico 0 1` for nonempty open intervals
`a < b`, confirming exact agreement with `(a, b) ⊆ [0, 1)`. -/
theorem isLogEquidistributed_iff_Ioo_subset_Ico {A : Set ℕ} {d : ℝ} :
    IsLogEquidistributed A d ↔
      HasHarmonicLogDensity A d ∧
        ∀ θ : ℝ, 0 < θ → ∀ a b : ℝ, a < b → Set.Ioo a b ⊆ Set.Ico 0 1 →
          HasHarmonicLogDensity {n ∈ A | Int.fract (θ * Real.log (n : ℝ)) ∈ Set.Ioo a b}
            (d * (b - a)) := by
  have hbox : ∀ a b : ℝ, a < b → (0 ≤ a ∧ b ≤ 1 ↔ Set.Ioo a b ⊆ Set.Ico 0 1) := by
    intro a b hab
    constructor
    · rintro ⟨ha, hb⟩ x ⟨hxa, hxb⟩
      exact ⟨ha.trans_lt hxa |>.le, hxb.trans_le hb⟩
    · intro hsub
      refine ⟨?_, ?_⟩
      · by_contra hna
        push Not at hna
        let y := (a + min 0 b) / 2
        have hy_mem : y ∈ Set.Ioo a b := by
          dsimp [y]
          rcases le_or_gt 0 b with hb0 | hb0
          · rw [min_eq_left hb0]; constructor <;> linarith
          · rw [min_eq_right hb0.le]; constructor <;> linarith
        have hy0 := (hsub hy_mem).1
        dsimp [y] at hy0
        rcases le_or_gt 0 b with hb0 | hb0
        · rw [min_eq_left hb0] at hy0; linarith
        · rw [min_eq_right hb0.le] at hy0; linarith
      · by_contra hnb
        push Not at hnb
        let y := (max 1 a + b) / 2
        have hy_mem : y ∈ Set.Ioo a b := by
          dsimp [y]
          rcases le_or_gt 1 a with ha1 | ha1
          · rw [max_eq_right ha1]; constructor <;> linarith
          · rw [max_eq_left ha1.le]; constructor <;> linarith
        have hy1 := (hsub hy_mem).2
        dsimp [y] at hy1
        rcases le_or_gt 1 a with ha1 | ha1
        · rw [max_eq_right ha1] at hy1; linarith
        · rw [max_eq_left ha1.le] at hy1; linarith
  rw [isLogEquidistributed_iff]
  constructor
  · rintro ⟨hd, heq⟩
    exact ⟨hd, fun θ hθ a b hab hsub ↦
      heq θ hθ a b ((hbox a b hab).mpr hsub).1 hab ((hbox a b hab).mpr hsub).2⟩
  · rintro ⟨hd, heq⟩
    exact ⟨hd, fun θ hθ a b ha hab hb ↦
      heq θ hθ a b hab ((hbox a b hab).mp ⟨ha, hb⟩)⟩

/-- Symmetric-difference invariance of `IsLogEquidistributed`: if `symmDiff A B` has harmonic sum
`o(log N)`, then `IsLogEquidistributed A d ↔ IsLogEquidistributed B d`. -/
theorem isLogEquidistributed_congr_symmDiff {A B : Set ℕ}
    (hdiff : Tendsto (fun N : ℕ ↦ harmonicPrefixSum (symmDiff A B) N / Real.log (N : ℝ))
      atTop (𝓝 0)) (d : ℝ) :
    IsLogEquidistributed A d ↔ IsLogEquidistributed B d := by
  have hsub_diff : ∀ P : ℕ → Prop,
      Tendsto (fun N : ℕ ↦
        harmonicPrefixSum (symmDiff {n ∈ A | P n} {n ∈ B | P n}) N / Real.log (N : ℝ))
        atTop (𝓝 0) := by
    intro P
    refine squeeze_zero_norm' ?_ hdiff
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hlog0 : 0 < Real.log (N : ℝ) := log_pos_of_two_le hN
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (harmonicPrefixSum_nonneg _ N), abs_of_pos hlog0]
    refine div_le_div_of_nonneg_right ?_ hlog0.le
    classical
    rw [harmonicPrefixSum_def, harmonicPrefixSum_def]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hinc : symmDiff {m ∈ A | P m} {m ∈ B | P m} ⊆ symmDiff A B := by
      intro m hm
      rcases hm with ⟨⟨hmA, _⟩, hmB⟩ | ⟨⟨hmB, _⟩, hmA⟩
      · exact Or.inl ⟨hmA, fun h ↦ hmB ⟨h, ‹P m›⟩⟩
      · exact Or.inr ⟨hmB, fun h ↦ hmA ⟨h, ‹P m›⟩⟩
    exact Set.indicator_le_indicator_of_subset hinc (fun k ↦ by positivity) n
  rw [isLogEquidistributed_iff, isLogEquidistributed_iff]
  refine and_congr (hasHarmonicLogDensity_congr_symmDiff hdiff d) ?_
  refine forall_congr' fun θ ↦ imp_congr_right fun _ ↦
    forall_congr' fun a ↦ forall_congr' fun b ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  exact hasHarmonicLogDensity_congr_symmDiff (hsub_diff _) (d * (b - a))

/-- Formal statement of Question 3.24 of Kra, Moreira, Richter, and Robertson: whether every
`A ⊆ ℕ_{≥ 1}` of positive logarithmic density `d > 0` satisfying `IsLogEquidistributed A d`
contains `B + B + t` for some `t : ℕ` and some infinite `B ⊆ ℕ_{≥ 1}`. -/
def Question324 : Prop :=
  ∀ A : Set ℕ, A ⊆ posNatSet → ∀ d : ℝ, 0 < d → IsLogEquidistributed A d →
    ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧ ∃ t : ℕ,
      ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ + b₂ + t ∈ A

theorem question324_def :
    Question324 =
      (∀ A : Set ℕ, A ⊆ posNatSet → ∀ d : ℝ, 0 < d → IsLogEquidistributed A d →
        ∃ B : Set ℕ, B ⊆ posNatSet ∧ B.Infinite ∧ ∃ t : ℕ,
          ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ + b₂ + t ∈ A) := by
  rfl

/-! ### 2. Single-Component Harmonic and Periodic Harmonic Estimates -/

private lemma ordConnected_inter_Icc_sInf_eq {J : Set ℝ} {L : ℝ}
    (hJ0 : J ⊆ Set.Ici 0) (hJne : J.Nonempty) (_hle : sInf J ≤ L)
    (hne : (J ∩ Set.Icc 0 L).Nonempty) :
    sInf (J ∩ Set.Icc 0 L) = sInf J := by
  obtain ⟨y, hyJ, _, hyL⟩ := hne
  have hbddJ : BddBelow J := ⟨0, fun z hz ↦ hJ0 hz⟩
  have hbddK : BddBelow (J ∩ Set.Icc 0 L) := ⟨0, fun z hz ↦ hz.2.1⟩
  refine le_antisymm ?_ (csInf_le_csInf hbddJ ⟨y, hyJ, hJ0 hyJ, hyL⟩ Set.inter_subset_left)
  refine le_csInf hJne fun z hz ↦ ?_
  rcases le_or_gt z y with hzy | hzy
  · exact csInf_le hbddK ⟨hz, hJ0 hz, hzy.trans hyL⟩
  · exact (csInf_le hbddK ⟨hyJ, hJ0 hyJ, hyL⟩).trans hzy.le

private lemma ordConnected_subset_Icc_measurable_and_volume {K : Set ℝ} {L : ℝ}
    (hsub : K ⊆ Set.Icc 0 L) (hne : K.Nonempty) (hord : K.OrdConnected) :
    MeasurableSet K ∧ volume.real K = sSup K - sInf K := by
  set α := sInf K
  set β := sSup K
  have hbdd0 : BddBelow K := ⟨0, fun z hz ↦ (hsub hz).1⟩
  have hbdd1 : BddAbove K := ⟨L, fun z hz ↦ (hsub hz).2⟩
  have hαβ : α ≤ β := csInf_le_csSup hne hbdd0 hbdd1
  have hK_le : K ⊆ Set.Icc α β := fun z hz ↦ ⟨csInf_le hbdd0 hz, le_csSup hbdd1 hz⟩
  have hIoo_le : Set.Ioo α β ⊆ K := by
    intro z ⟨hαz, hzβ⟩
    obtain ⟨u, huK, huz⟩ := exists_lt_of_csInf_lt hne hαz
    obtain ⟨v, hvK, hzv⟩ := exists_lt_of_lt_csSup hne hzβ
    exact hord.out huK hvK ⟨huz.le, hzv.le⟩
  have hdecomp : K = (K ∩ ({α, β} : Set ℝ)) ∪ Set.Ioo α β := by
    ext z
    constructor
    · intro hz
      obtain ⟨h1, h2⟩ := hK_le hz
      rcases eq_or_lt_of_le h1 with rfl | h1'
      · exact Or.inl ⟨hz, Or.inl rfl⟩
      · rcases eq_or_lt_of_le h2 with rfl | h2'
        · exact Or.inl ⟨hz, Or.inr rfl⟩
        · exact Or.inr ⟨h1', h2'⟩
    · rintro (⟨hz, _⟩ | hz)
      · exact hz
      · exact hIoo_le hz
  have hfin : (K ∩ ({α, β} : Set ℝ)).Finite :=
    ((Set.finite_singleton β).insert α).subset Set.inter_subset_right
  have hmeas : MeasurableSet K := by
    rw [hdecomp]
    exact hfin.measurableSet.union measurableSet_Ioo
  refine ⟨hmeas, ?_⟩
  have hnull : volume (K ∩ ({α, β} : Set ℝ)) = 0 := hfin.measure_zero volume
  have hvol : volume K = ENNReal.ofReal (β - α) := by
    have hle1 : volume K ≤ volume (Set.Ioo α β) := by
      calc volume K = volume ((K ∩ ({α, β} : Set ℝ)) ∪ Set.Ioo α β) := by rw [← hdecomp]
        _ ≤ volume (K ∩ ({α, β} : Set ℝ)) + volume (Set.Ioo α β) := measure_union_le _ _
        _ = volume (Set.Ioo α β) := by rw [hnull, zero_add]
    have hle2 : volume (Set.Ioo α β) ≤ volume K := measure_mono hIoo_le
    rw [le_antisymm hle1 hle2, Real.volume_Ioo]
  rw [Measure.real, hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hαβ)]

private lemma logb_two_mem_iff_rpow {n : ℕ} (hn : 1 ≤ n) {α β : ℝ} (h0α : 0 ≤ α) :
    (α < Real.logb 2 (n : ℝ) ↔ (2 : ℝ) ^ α < (n : ℝ)) ∧
      (Real.logb 2 (n : ℝ) < β ↔ (n : ℝ) < (2 : ℝ) ^ β) ∧
      (α ≤ Real.logb 2 (n : ℝ) ↔ (2 : ℝ) ^ α ≤ (n : ℝ)) ∧
      (Real.logb 2 (n : ℝ) ≤ β ↔ (n : ℝ) ≤ (2 : ℝ) ^ β) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2 : (1 : ℝ) < 2 := one_lt_two
  have _ := h0α
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.lt_logb_iff_rpow_lt h2 hn0]
  · rw [Real.logb_lt_iff_lt_rpow h2 hn0]
  · rw [Real.le_logb_iff_rpow_le h2 hn0]
  · rw [Real.logb_le_iff_le_rpow h2 hn0]

/-- Single-component harmonic comparison: for any nonempty interval `J ⊆ [0, ∞)` and `N ≥ 1`,
`|harmonicPrefixSum {n | log₂ n ∈ J} N - log 2 · |J ∩ [0, log₂ N]|| ≤ 3 · 2^{-sInf J}`. -/
private theorem single_interval_harmonic_approx {J : Set ℝ} (hJ0 : J ⊆ Set.Ici 0)
    (hJne : J.Nonempty) (hJord : J.OrdConnected) {N : ℕ} (hN : 1 ≤ N)
    (hαL : sInf J ≤ Real.logb 2 (N : ℝ)) :
    |harmonicPrefixSum {n : ℕ | Real.logb 2 (n : ℝ) ∈ J} N -
        Real.log 2 * volume.real (J ∩ Set.Icc 0 (Real.logb 2 (N : ℝ)))| ≤
      3 * (2 : ℝ) ^ (-sInf J) := by
  classical
  set L := Real.logb 2 (N : ℝ)
  set K := J ∩ Set.Icc 0 L
  set α := sInf J
  have hα0 : 0 ≤ α := le_csInf hJne fun z hz ↦ hJ0 hz
  have h2α_pos : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos two_pos _
  set S := (Finset.Icc 1 N).filter (fun n : ℕ ↦ Real.logb 2 (n : ℝ) ∈ J)
  have hharm_eq : harmonicPrefixSum {n : ℕ | Real.logb 2 (n : ℝ) ∈ J} N =
      ∑ n ∈ S, (1 : ℝ) / (n : ℝ) := by
    rw [harmonicPrefixSum_def]
    simp only [Set.indicator_apply, Set.mem_ofPred, Finset.sum_ite, S]
    simp
  rw [hharm_eq]
  rcases K.eq_empty_or_nonempty with hKemp | hKne
  · have hSemp : S = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n hn hmJ
      rw [Finset.mem_Icc] at hn
      have h0l : 0 ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_nonneg one_lt_two (by exact_mod_cast hn.1)
      have hlL : Real.logb 2 (n : ℝ) ≤ L :=
        Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hn.1) (by exact_mod_cast hn.2)
      have hmem : Real.logb 2 (n : ℝ) ∈ K := ⟨hmJ, h0l, hlL⟩
      rw [hKemp] at hmem
      exact hmem
    rw [hSemp, Finset.sum_empty, hKemp]
    simp only [Measure.real, measure_empty, ENNReal.toReal_zero, mul_zero, sub_zero, abs_zero]
    positivity
  · have hKsub : K ⊆ Set.Icc 0 L := Set.inter_subset_right
    have hKord : K.OrdConnected := hJord.inter Set.ordConnected_Icc
    have hsInfK : sInf K = α := ordConnected_inter_Icc_sInf_eq hJ0 hJne hαL hKne
    have hvol := (ordConnected_subset_Icc_measurable_and_volume hKsub hKne hKord).2
    rw [hsInfK] at hvol
    set β := sSup K
    have hbdd1 : BddAbove K := ⟨L, fun z hz ↦ hz.2.2⟩
    have hbdd0 : BddBelow K := ⟨0, fun z hz ↦ hz.2.1⟩
    have hαβ : α ≤ β := hsInfK ▸ csInf_le_csSup hKne hbdd0 hbdd1
    have hβL : β ≤ L := csSup_le hKne fun z hz ↦ hz.2.2
    set x := (2 : ℝ) ^ α
    set y := (2 : ℝ) ^ β
    have hx1 : 1 ≤ x := Real.one_le_rpow one_le_two hα0
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hxy : x ≤ y := Real.rpow_le_rpow_of_exponent_le one_le_two hαβ
    have hy_pos : 0 < y := hx_pos.trans_le hxy
    have hyN : y ≤ (N : ℝ) := by
      have h2L : (2 : ℝ) ^ L = (N : ℝ) :=
        Real.rpow_logb two_pos (by norm_num) (Nat.cast_pos.mpr hN)
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two hβL).trans_eq h2L
    have hlog_yx : Real.log (y / x) = Real.log 2 * (β - α) := by
      rw [Real.log_div hy_pos.ne' hx_pos.ne', Real.log_rpow two_pos, Real.log_rpow two_pos]
      ring
    have hx_inv : 1 / x = (2 : ℝ) ^ (-α) := by
      rw [one_div, ← Real.rpow_neg two_pos.le]
    rw [hvol, ← hlog_yx]
    set a₀ := ⌈x⌉₊
    set b₀ := ⌊y⌋₊
    have ha₀1 : 1 ≤ a₀ := Nat.le_ceil x |>.trans' hx1 |> Nat.one_le_cast.mp
    have hxa₀ : x ≤ (a₀ : ℝ) := Nat.le_ceil x
    have ha₀x1 : (a₀ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
    have hb₀y : (b₀ : ℝ) ≤ y := Nat.floor_le hy_pos.le
    have hyb₀1 : y < (b₀ : ℝ) + 1 := Nat.lt_floor_add_one y
    have hS_sub : S ⊆ Finset.Icc a₀ b₀ := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      have h0l : 0 ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_nonneg one_lt_two (by exact_mod_cast hn.1.1)
      have hlL : Real.logb 2 (n : ℝ) ≤ L :=
        Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hn.1.1) (by exact_mod_cast hn.1.2)
      have hnK : Real.logb 2 (n : ℝ) ∈ K := ⟨hn.2, h0l, hlL⟩
      have hαn : α ≤ Real.logb 2 (n : ℝ) := hsInfK ▸ csInf_le hbdd0 hnK
      have hnβ : Real.logb 2 (n : ℝ) ≤ β := le_csSup hbdd1 hnK
      have hxn : x ≤ (n : ℝ) := (logb_two_mem_iff_rpow hn.1.1 (β := β) hα0).2.2.1.mp hαn
      have hny : (n : ℝ) ≤ y := (logb_two_mem_iff_rpow hn.1.1 (β := β) hα0).2.2.2.mp hnβ
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hxn, Nat.le_floor hny⟩
    have hIoo_sub_K : Set.Ioo α β ⊆ K := by
      intro z ⟨h1, h2⟩
      obtain ⟨u, huK, huz⟩ := exists_lt_of_csInf_lt hKne (hsInfK.symm ▸ h1)
      obtain ⟨v, hvK, hzv⟩ := exists_lt_of_lt_csSup hKne h2
      exact hKord.out huK hvK ⟨huz.le, hzv.le⟩
    have hIcc_sdiff : Finset.Icc a₀ b₀ \ S ⊆ ({a₀, b₀} : Finset ℕ) := by
      intro n hn
      rw [Finset.mem_sdiff, Finset.mem_Icc] at hn
      by_contra hnot
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have ha₀lt : a₀ < n := lt_of_le_of_ne hn.1.1 (Ne.symm hnot.1)
      have hnb₀lt : n < b₀ := lt_of_le_of_ne hn.1.2 hnot.2
      have h1n : 1 ≤ n := by omega
      have hnN : n ≤ N := by
        have hny : (n : ℝ) ≤ (N : ℝ) :=
          (Nat.cast_le.mpr hn.1.2).trans (hb₀y.trans hyN)
        exact Nat.cast_le.mp hny
      have hlt1 : x < (n : ℝ) := hxa₀.trans_lt (Nat.cast_lt.mpr ha₀lt)
      have hlt2 : (n : ℝ) < y := (Nat.cast_lt.mpr hnb₀lt).trans_le hb₀y
      have hmemK : Real.logb 2 (n : ℝ) ∈ K := hIoo_sub_K
        ⟨(logb_two_mem_iff_rpow h1n (β := β) hα0).1.mpr hlt1,
          (logb_two_mem_iff_rpow h1n (β := β) hα0).2.1.mpr hlt2⟩
      exact hn.2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1n, hnN⟩, hmemK.1⟩)
    rcases lt_or_ge b₀ a₀ with hba | hab₀
    · have hIcc_emp : Finset.Icc a₀ b₀ = ∅ := Finset.Icc_eq_empty_of_lt hba
      have hS_emp : S = ∅ := Finset.subset_empty.mp (hIcc_emp ▸ hS_sub)
      rw [hS_emp, Finset.sum_empty, zero_sub, abs_neg]
      have hy_lt : y < x + 1 := by
        have hb1 : (b₀ : ℝ) + 1 ≤ (a₀ : ℝ) := by exact_mod_cast hba
        linarith
      have hlog_pos : 0 ≤ Real.log (y / x) := Real.log_nonneg (one_le_div hx_pos |>.mpr hxy)
      rw [abs_of_nonneg hlog_pos]
      have hlog_ub : Real.log (y / x) ≤ 1 / x := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
        have h2 : y / x - 1 ≤ 1 / x := by
          rw [sub_le_iff_le_add, div_le_iff₀ hx_pos]
          have : (1 / x + 1) * x = 1 + x := by field_simp
          linarith
        linarith
      rw [← hx_inv]
      linarith [show 0 < 1 / x by positivity]
    · have hb₀1 : 1 ≤ b₀ := le_trans ha₀1 hab₀
      have h2x_eq : 2 / x = 1 / x + 1 / x := by ring
      have hdiff_sum :
          |(∑ n ∈ S, (1 : ℝ) / (n : ℝ)) - ∑ n ∈ Finset.Icc a₀ b₀, (1 : ℝ) / (n : ℝ)| ≤
            2 / x := by
        have hsplit := Finset.sum_sdiff hS_sub (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ))
        have hnonneg : 0 ≤ ∑ n ∈ Finset.Icc a₀ b₀ \ S, (1 : ℝ) / (n : ℝ) :=
          Finset.sum_nonneg fun n _ ↦ by positivity
        have hle_pair : ∑ n ∈ Finset.Icc a₀ b₀ \ S, (1 : ℝ) / (n : ℝ) ≤
            ∑ n ∈ ({a₀, b₀} : Finset ℕ), (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hIcc_sdiff fun n _ _ ↦ by positivity
        have hpair_ub : ∑ n ∈ ({a₀, b₀} : Finset ℕ), (1 : ℝ) / (n : ℝ) ≤ 2 / x := by
          have h1 : 1 / (a₀ : ℝ) ≤ 1 / x := one_div_le_one_div_of_le hx_pos hxa₀
          have h2 : 1 / (b₀ : ℝ) ≤ 1 / x :=
            one_div_le_one_div_of_le hx_pos (hxa₀.trans (Nat.cast_le.mpr hab₀))
          by_cases heq : a₀ = b₀
          · have hset_eq : ({a₀, b₀} : Finset ℕ) = {b₀} := by ext z; simp [heq]
            rw [hset_eq, Finset.sum_singleton]
            linarith [show 0 < 1 / x by positivity]
          · rw [Finset.sum_pair heq]
            linarith
        rw [← hsplit]
        have heq_sub : (∑ n ∈ S, (1 : ℝ) / (n : ℝ)) -
            ((∑ n ∈ Finset.Icc a₀ b₀ \ S, (1 : ℝ) / (n : ℝ)) +
              ∑ n ∈ S, (1 : ℝ) / (n : ℝ)) =
            -(∑ n ∈ Finset.Icc a₀ b₀ \ S, (1 : ℝ) / (n : ℝ)) := by ring
        rw [heq_sub, abs_neg, abs_of_nonneg hnonneg]
        exact hle_pair.trans hpair_ub
      have hIcc_bounds := harmonic_sum_Icc_bounds ha₀1 hab₀
      have hIcc_approx :
          |(∑ n ∈ Finset.Icc a₀ b₀, (1 : ℝ) / (n : ℝ)) - Real.log (y / x)| ≤ 1 / x := by
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · have h1 : Real.log (y / (x + 1)) ≤ Real.log (((b₀ : ℝ) + 1) / (a₀ : ℝ)) := by
            refine Real.log_le_log (by positivity) ?_
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          have h2 : Real.log (y / x) - Real.log (y / (x + 1)) ≤ 1 / x := by
            have heq : Real.log (y / x) - Real.log (y / (x + 1)) =
                Real.log ((x + 1) / x) := by
              rw [← Real.log_div (by positivity) (by positivity)]
              congr 1
              field_simp
            rw [heq]
            have h3 := Real.log_le_sub_one_of_pos (show 0 < (x + 1) / x by positivity)
            have h4 : (x + 1) / x - 1 = 1 / x := by field_simp; ring
            linarith
          linarith [hIcc_bounds.1]
        · have h1 : Real.log ((b₀ : ℝ) / (a₀ : ℝ)) ≤ Real.log (y / x) := by
            refine Real.log_le_log (by positivity) ?_
            rw [div_le_div_iff₀ (by positivity) hx_pos]
            nlinarith
          have h2 : 1 / (a₀ : ℝ) ≤ 1 / x := one_div_le_one_div_of_le hx_pos hxa₀
          linarith [hIcc_bounds.2]
      have htri := abs_add_le
        ((∑ n ∈ S, (1 : ℝ) / (n : ℝ)) - ∑ n ∈ Finset.Icc a₀ b₀, (1 : ℝ) / (n : ℝ))
        ((∑ n ∈ Finset.Icc a₀ b₀, (1 : ℝ) / (n : ℝ)) - Real.log (y / x))
      rw [sub_add_sub_cancel] at htri
      have h3x_eq : 3 * (1 / x) = 2 / x + 1 / x := by ring
      rw [← hx_inv, h3x_eq]
      linarith

/-- In any window `[m, m + L)` of length `L ≤ k`, at most one integer is congruent to `j` modulo
`k`, and when `L = k` (`1 ≤ k`) there is a unique such integer. -/
private lemma card_filter_modEq_Ico_le_one (m : ℕ) {L k : ℕ} (hLk : L ≤ k) (j : ℤ) :
    ((Finset.Ico m (m + L)).filter (fun n : ℕ ↦ (n : ℤ) ≡ j [ZMOD (k : ℤ)])).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Ico] at ha hb
  have hdvd : (k : ℤ) ∣ ((a : ℤ) - (b : ℤ)) :=
    Int.ModEq.dvd (hb.2.trans ha.2.symm)
  by_contra hab
  have hlt : ((a : ℤ) - (b : ℤ)).natAbs < k := by omega
  have hpos : 0 < ((a : ℤ) - (b : ℤ)).natAbs := by omega
  have hdvd_nat : k ∣ ((a : ℤ) - (b : ℤ)).natAbs := Int.natCast_dvd.mp hdvd
  exact Nat.not_lt.mpr (Nat.le_of_dvd hpos hdvd_nat) hlt

private lemma card_filter_modEq_Ico_eq_one (m : ℕ) {k : ℕ} (hk : 1 ≤ k) (j : ℤ) :
    ((Finset.Ico m (m + k)).filter (fun n : ℕ ↦ (n : ℤ) ≡ j [ZMOD (k : ℤ)])).card = 1 := by
  have hk0 : (k : ℤ) ≠ 0 := by positivity
  set r := ((j - (m : ℤ)) % (k : ℤ)).toNat
  have hr_nonneg : 0 ≤ (j - (m : ℤ)) % (k : ℤ) := Int.emod_nonneg _ hk0
  have hr_lt : (j - (m : ℤ)) % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos _ (by positivity)
  have hr_cast : (r : ℤ) = (j - (m : ℤ)) % (k : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hrk : r < k := by omega
  have hmem : m + r ∈ (Finset.Ico m (m + k)).filter
      (fun n : ℕ ↦ (n : ℤ) ≡ j [ZMOD (k : ℤ)]) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Int.modEq_iff_dvd, Nat.cast_add, hr_cast, Int.emod_def]
    exact ⟨(j - (m : ℤ)) / (k : ℤ), by ring⟩
  exact le_antisymm (card_filter_modEq_Ico_le_one m le_rfl j)
    (Finset.card_pos.mpr ⟨m + r, hmem⟩)

/-- Single integer-interval arithmetic-progression harmonic bound: for `1 ≤ a`, `1 ≤ k`, and
`j : ℤ`, `|(∑_{n ∈ [a, b], n ≡ j (mod k)} 1/n) - (1/k) ∑_{n ∈ [a, b]} 1/n| ≤ 2 / a`. -/
private theorem single_Icc_modEq_harmonic_approx {a b k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) (j : ℤ) :
    |(∑ n ∈ (Finset.Icc a b).filter (fun n : ℕ ↦ (n : ℤ) ≡ j [ZMOD (k : ℤ)]),
          (1 : ℝ) / (n : ℝ)) -
        (1 / (k : ℝ)) * ∑ n ∈ Finset.Icc a b, (1 : ℝ) / (n : ℝ)| ≤
      2 / (a : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rcases lt_or_ge b a with hba | hab
  · rw [Finset.Icc_eq_empty_of_lt hba]
    simp only [Finset.filter_empty, Finset.sum_empty, mul_zero, sub_zero, abs_zero]
    positivity
  · have hIcc_eq : Finset.Icc a b = Finset.Ico a (b + 1) := rfl
    rw [hIcc_eq]
    set L := b + 1 - a
    have hb1 : b + 1 = a + L := by omega
    rw [hb1]
    set q := L / k
    set r := L % k
    have hL_eq : L = q * k + r := by
      have h := (Nat.div_add_mod L k).symm
      dsimp [q, r]
      linarith [mul_comm k (L / k)]
    have hrk : r < k := Nat.mod_lt L hk
    let f : ℕ → ℝ := fun n ↦
      (if (n : ℤ) ≡ j [ZMOD (k : ℤ)] then (1 : ℝ) / (n : ℝ) else 0) -
        (1 / (k : ℝ)) * ((1 : ℝ) / (n : ℝ))
    have hsum_eq :
        (∑ n ∈ (Finset.Ico a (a + L)).filter (fun n : ℕ ↦ (n : ℤ) ≡ j [ZMOD (k : ℤ)]),
            (1 : ℝ) / (n : ℝ)) -
          (1 / (k : ℝ)) * ∑ n ∈ Finset.Ico a (a + L), (1 : ℝ) / (n : ℝ) =
        ∑ n ∈ Finset.Ico a (a + L), f n := by
      dsimp [f]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_filter]
    rw [hsum_eq, hL_eq, ← add_assoc]
    have hsplit : Finset.Ico a (a + q * k + r) =
        Finset.Ico a (a + q * k) ∪ Finset.Ico (a + q * k) (a + q * k + r) :=
      (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hdisj : Disjoint (Finset.Ico a (a + q * k))
        (Finset.Ico (a + q * k) (a + q * k + r)) :=
      Finset.Ico_disjoint_Ico_consecutive a (a + q * k) (a + q * k + r)
    rw [hsplit, Finset.sum_union hdisj]
    have hper : ∀ m : ℕ,
        |∑ n ∈ Finset.Ico (a + m * k) (a + (m + 1) * k), f n| ≤
          1 / ((a + m * k : ℕ) : ℝ) - 1 / ((a + (m + 1) * k : ℕ) : ℝ) := by
      intro m
      set P := Finset.Ico (a + m * k) (a + (m + 1) * k)
      have hP_len : a + (m + 1) * k = (a + m * k) + k := by ring
      have hcardP : P.card = k := by
        dsimp [P]; rw [hP_len, Nat.card_Ico]; omega
      have hcard1 : (P.filter (fun n : ℕ ↦ (n : ℤ) ≡ j [ZMOD (k : ℤ)])).card = 1 := by
        dsimp [P]; rw [hP_len]; exact card_filter_modEq_Ico_eq_one (a + m * k) hk j
      obtain ⟨n₀, hn₀⟩ := Finset.card_eq_one.mp hcard1
      have hn₀_mem : n₀ ∈ P := by
        have h := Finset.singleton_subset_iff.mp hn₀.symm.subset
        exact (Finset.mem_filter.mp h).1
      rw [Finset.mem_Ico] at hn₀_mem
      have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hamk_pos : (0 : ℝ) < ((a + m * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmod_sum : ∑ n ∈ P, (if (n : ℤ) ≡ j [ZMOD (k : ℤ)] then (1 : ℝ) / (n : ℝ) else 0) =
          1 / (n₀ : ℝ) := by
        rw [← Finset.sum_filter, hn₀, Finset.sum_singleton]
      have hsumP : ∑ n ∈ P, f n = 1 / (n₀ : ℝ) - (1 / (k : ℝ)) * ∑ n ∈ P, (1 : ℝ) / (n : ℝ) := by
        dsimp [f]
        rw [Finset.sum_sub_distrib, hmod_sum, ← Finset.mul_sum]
      rw [hsumP]
      set lo := 1 / ((a + (m + 1) * k : ℕ) : ℝ)
      set hi := 1 / ((a + m * k : ℕ) : ℝ)
      have hlo_n₀ : lo ≤ 1 / (n₀ : ℝ) :=
        one_div_le_one_div_of_le hn₀_pos (Nat.cast_le.mpr hn₀_mem.2.le)
      have hn₀_hi : 1 / (n₀ : ℝ) ≤ hi :=
        one_div_le_one_div_of_le hamk_pos (Nat.cast_le.mpr hn₀_mem.1)
      have hlo_avg : lo ≤ (1 / (k : ℝ)) * ∑ n ∈ P, (1 : ℝ) / (n : ℝ) := by
        have hsum_ge : ∑ _n ∈ P, lo ≤ ∑ n ∈ P, (1 : ℝ) / (n : ℝ) :=
          Finset.sum_le_sum fun n hn ↦ by
            have hn_pos : (0 : ℝ) < (n : ℝ) :=
              Nat.cast_pos.mpr (by have := (Finset.mem_Ico.mp hn).1; omega)
            exact one_div_le_one_div_of_le hn_pos
              (Nat.cast_le.mpr (Finset.mem_Ico.mp hn).2.le)
        rw [Finset.sum_const, hcardP, nsmul_eq_mul] at hsum_ge
        calc lo = (1 / (k : ℝ)) * ((k : ℝ) * lo) := by field_simp
          _ ≤ (1 / (k : ℝ)) * ∑ n ∈ P, (1 : ℝ) / (n : ℝ) :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
      have havg_hi : (1 / (k : ℝ)) * ∑ n ∈ P, (1 : ℝ) / (n : ℝ) ≤ hi := by
        have hsum_le : ∑ n ∈ P, (1 : ℝ) / (n : ℝ) ≤ ∑ _n ∈ P, hi :=
          Finset.sum_le_sum fun n hn ↦
            one_div_le_one_div_of_le hamk_pos (Nat.cast_le.mpr (Finset.mem_Ico.mp hn).1)
        rw [Finset.sum_const, hcardP, nsmul_eq_mul] at hsum_le
        calc (1 / (k : ℝ)) * ∑ n ∈ P, (1 : ℝ) / (n : ℝ)
            ≤ (1 / (k : ℝ)) * ((k : ℝ) * hi) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = hi := by field_simp
      rw [abs_le]
      constructor <;> linarith
    have hmain_ub : |∑ n ∈ Finset.Ico a (a + q * k), f n| ≤ 1 / (a : ℝ) := by
      have htele : ∀ Q : ℕ,
          |∑ n ∈ Finset.Ico a (a + Q * k), f n| ≤
            1 / (a : ℝ) - 1 / ((a + Q * k : ℕ) : ℝ) := by
        intro Q
        induction Q with
        | zero =>
          simp
        | succ Q ih =>
          have hunion : Finset.Ico a (a + (Q + 1) * k) =
              Finset.Ico a (a + Q * k) ∪ Finset.Ico (a + Q * k) (a + (Q + 1) * k) :=
            (Finset.Ico_union_Ico_eq_Ico (by omega)
              (by nlinarith : a + Q * k ≤ a + (Q + 1) * k)).symm
          have hdisjQ : Disjoint (Finset.Ico a (a + Q * k))
              (Finset.Ico (a + Q * k) (a + (Q + 1) * k)) :=
            Finset.Ico_disjoint_Ico_consecutive a (a + Q * k) (a + (Q + 1) * k)
          rw [hunion, Finset.sum_union hdisjQ]
          exact (abs_add_le _ _).trans (by linarith [hper Q])
      have hq := htele q
      have hpos : (0 : ℝ) ≤ 1 / ((a + q * k : ℕ) : ℝ) := by positivity
      linarith
    have hrem_ub : |∑ n ∈ Finset.Ico (a + q * k) (a + q * k + r), f n| ≤ 1 / (a : ℝ) := by
      set R := Finset.Ico (a + q * k) (a + q * k + r)
      have hmod_le : ∑ n ∈ R, (if (n : ℤ) ≡ j [ZMOD (k : ℤ)] then (1 : ℝ) / (n : ℝ) else 0) ≤
          1 / (a : ℝ) := by
        rw [← Finset.sum_filter]
        have hcardR := card_filter_modEq_Ico_le_one (a + q * k) hrk.le j
        have hle_sum : ∑ n ∈ R.filter (fun n : ℕ ↦ (n : ℤ) ≡ j [ZMOD (k : ℤ)]),
            (1 : ℝ) / (n : ℝ) ≤
            ∑ _n ∈ R.filter (fun n : ℕ ↦ (n : ℤ) ≡ j [ZMOD (k : ℤ)]), 1 / (a : ℝ) :=
          Finset.sum_le_sum fun n hn ↦ by
            have hnR := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
            exact one_div_le_one_div_of_le ha_pos (Nat.cast_le.mpr (by omega : a ≤ n))
        refine hle_sum.trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc1 : ((R.filter (fun n : ℕ ↦ (n : ℤ) ≡ j [ZMOD (k : ℤ)])).card : ℝ) ≤ 1 := by
          exact_mod_cast hcardR
        nlinarith [show (0 : ℝ) < 1 / (a : ℝ) by positivity]
      have hmod_ge : 0 ≤ ∑ n ∈ R,
          (if (n : ℤ) ≡ j [ZMOD (k : ℤ)] then (1 : ℝ) / (n : ℝ) else 0) :=
        Finset.sum_nonneg fun n _ ↦ by split_ifs <;> positivity
      have havg_le : (1 / (k : ℝ)) * ∑ n ∈ R, (1 : ℝ) / (n : ℝ) ≤ 1 / (a : ℝ) := by
        have hsum_le : ∑ n ∈ R, (1 : ℝ) / (n : ℝ) ≤ ∑ _n ∈ R, 1 / (a : ℝ) :=
          Finset.sum_le_sum fun n hn ↦
            one_div_le_one_div_of_le ha_pos
              (Nat.cast_le.mpr (by have := (Finset.mem_Ico.mp hn).1; omega))
        rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
        have hcardR : (R.card : ℝ) ≤ (k : ℝ) := by
          dsimp [R]; rw [Nat.card_Ico]
          exact_mod_cast (show a + q * k + r - (a + q * k) ≤ k by omega)
        calc (1 / (k : ℝ)) * ∑ n ∈ R, (1 : ℝ) / (n : ℝ)
            ≤ (1 / (k : ℝ)) * ((R.card : ℝ) * (1 / (a : ℝ))) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ ≤ (1 / (k : ℝ)) * ((k : ℝ) * (1 / (a : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hcardR (by positivity)) (by positivity)
          _ = 1 / (a : ℝ) := by field_simp
      have havg_ge : 0 ≤ (1 / (k : ℝ)) * ∑ n ∈ R, (1 : ℝ) / (n : ℝ) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ by positivity)
      have hsumR : ∑ n ∈ R, f n =
          (∑ n ∈ R, (if (n : ℤ) ≡ j [ZMOD (k : ℤ)] then (1 : ℝ) / (n : ℝ) else 0)) -
            (1 / (k : ℝ)) * ∑ n ∈ R, (1 : ℝ) / (n : ℝ) := by
        dsimp [f]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsumR, abs_le]
      constructor <;> linarith
    have h2a_eq : 2 / (a : ℝ) = 1 / (a : ℝ) + 1 / (a : ℝ) := by ring
    rw [h2a_eq]
    exact (abs_add_le _ _).trans (add_le_add hmain_ub hrem_ub)

/-- Single-component arithmetic-progression harmonic bound on `{1 ≤ n ≤ N | log₂ n ∈ J}`. -/
private theorem single_interval_modEq_harmonic_approx {J : Set ℝ} (hJ0 : J ⊆ Set.Ici 0)
    (hJne : J.Nonempty) (hJord : J.OrdConnected) {N k : ℕ} (hk : 1 ≤ k) (j : ℤ) :
    |harmonicPrefixSum
          {n : ℕ | (n : ℤ) ≡ j [ZMOD (k : ℤ)] ∧ Real.logb 2 (n : ℝ) ∈ J} N -
        (1 / (k : ℝ)) * harmonicPrefixSum {n : ℕ | Real.logb 2 (n : ℝ) ∈ J} N| ≤
      2 * (2 : ℝ) ^ (-sInf J) := by
  classical
  set S := (Finset.Icc 1 N).filter (fun n : ℕ ↦ Real.logb 2 (n : ℝ) ∈ J)
  have h1_eq : harmonicPrefixSum {n : ℕ | Real.logb 2 (n : ℝ) ∈ J} N =
      ∑ n ∈ S, (1 : ℝ) / (n : ℝ) := by
    rw [harmonicPrefixSum_def]
    simp only [Set.indicator_apply, Set.mem_ofPred, Finset.sum_ite, S]
    simp
  have h2_eq : harmonicPrefixSum
      {n : ℕ | (n : ℤ) ≡ j [ZMOD (k : ℤ)] ∧ Real.logb 2 (n : ℝ) ∈ J} N =
      ∑ n ∈ S.filter (fun n : ℕ ↦ (n : ℤ) ≡ j [ZMOD (k : ℤ)]), (1 : ℝ) / (n : ℝ) := by
    rw [harmonicPrefixSum_def]
    simp only [Set.indicator_apply, Set.mem_ofPred, Finset.sum_ite]
    simp only [Finset.sum_const_zero, add_zero]
    congr 1
    ext n
    simp only [S, Finset.mem_filter]
    tauto
  rw [h1_eq, h2_eq]
  rcases S.eq_empty_or_nonempty with hSemp | hSne
  · rw [hSemp, Finset.filter_empty, Finset.sum_empty, mul_zero, sub_zero, abs_zero]
    positivity
  · set a := S.min' hSne
    set b := S.max' hSne
    have ha_mem : a ∈ S := S.min'_mem hSne
    have hb_mem : b ∈ S := S.max'_mem hSne
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha_mem).1).1
    have hbN : b ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb_mem).1).2
    have hS_eq : S = Finset.Icc a b := by
      ext n
      constructor
      · intro hn
        exact Finset.mem_Icc.mpr ⟨S.min'_le n hn, S.le_max' n hn⟩
      · intro hn
        rw [Finset.mem_Icc] at hn
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1.trans hn.1, hn.2.trans hbN⟩, ?_⟩
        have hl1 : Real.logb 2 (a : ℝ) ≤ Real.logb 2 (n : ℝ) :=
          Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr ha1) (Nat.cast_le.mpr hn.1)
        have hl2 : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (b : ℝ) :=
          Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr (ha1.trans hn.1))
            (Nat.cast_le.mpr hn.2)
        exact hJord.out (Finset.mem_filter.mp ha_mem).2 (Finset.mem_filter.mp hb_mem).2 ⟨hl1, hl2⟩
    rw [hS_eq]
    have hα0 : 0 ≤ sInf J := le_csInf hJne fun z hz ↦ hJ0 hz
    have hαa : sInf J ≤ Real.logb 2 (a : ℝ) :=
      csInf_le ⟨0, fun z hz ↦ hJ0 hz⟩ (Finset.mem_filter.mp ha_mem).2
    have h2αa : (2 : ℝ) ^ sInf J ≤ (a : ℝ) :=
      (logb_two_mem_iff_rpow ha1 (β := 0) hα0).2.2.1.mp hαa
    have hinv_le : 1 / (a : ℝ) ≤ (2 : ℝ) ^ (-sInf J) := by
      rw [Real.rpow_neg two_pos.le, ← one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos two_pos _) h2αa
    refine (single_Icc_modEq_harmonic_approx ha1 hk j).trans ?_
    have h2a_eq : 2 / (a : ℝ) = 2 * (1 / (a : ℝ)) := by ring
    linarith

/-! ### 3. Dyadic Endpoint Tail Bound and `lem_logsum` -/

private lemma sum_linear_half_pow_le_six (M : ℕ) :
    ∑ m ∈ Finset.range M, ((m : ℝ) + 2) * ((1 : ℝ) / 2) ^ m ≤ 6 := by
  have hexact : ∀ K : ℕ,
      ∑ m ∈ Finset.range K, ((m : ℝ) + 2) * ((1 : ℝ) / 2) ^ m =
        6 - 2 * ((K : ℝ) + 3) * ((1 : ℝ) / 2) ^ K := by
    intro K
    induction K with
    | zero => simp; ring
    | succ K ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
  rw [hexact M]
  have hnonneg : 0 ≤ 2 * ((M : ℝ) + 3) * ((1 : ℝ) / 2) ^ M := by positivity
  linarith

/-- Uniform upper bound `6 * max C 0` on `∑_{i ∈ T} 2^{-α_i}` for any finite subset `T` when
`#{i | α_i ≤ L} ≤ C * (L + 1)` for all `L ≥ 0`. -/
private theorem sum_two_rpow_neg_le {ι : Type*} {α : ι → ℝ} {C : ℝ}
    (hα0 : ∀ i, 0 ≤ α i)
    (hcount : ∀ L : ℝ, 0 ≤ L →
      {i : ι | α i ≤ L}.Finite ∧ ({i : ι | α i ≤ L}.ncard : ℝ) ≤ C * (L + 1))
    (T : Finset ι) :
    ∑ i ∈ T, (2 : ℝ) ^ (-α i) ≤ 6 * max C 0 := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hTne
  · simp
  · set M := T.sup (fun i ↦ ⌊α i⌋₊)
    set C' := max C 0
    have hC'0 : 0 ≤ C' := le_max_right C 0
    have hpart : ∑ i ∈ T, (2 : ℝ) ^ (-α i) ≤
        ∑ m ∈ Finset.range (M + 1),
          ∑ i ∈ T.filter (fun i ↦ ⌊α i⌋₊ = m), (2 : ℝ) ^ (-(m : ℝ)) := by
      have hbiUnion : T = (Finset.range (M + 1)).biUnion
          (fun m ↦ T.filter (fun i ↦ ⌊α i⌋₊ = m)) := by
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        constructor
        · intro hi
          exact ⟨⌊α i⌋₊, Nat.lt_succ_of_le (Finset.le_sup (f := fun j ↦ ⌊α j⌋₊) hi), hi, rfl⟩
        · rintro ⟨_, _, hi, _⟩
          exact hi
      have hdisj : ( ↑(Finset.range (M + 1)) : Set ℕ).PairwiseDisjoint
          (fun m ↦ T.filter (fun i ↦ ⌊α i⌋₊ = m)) := by
        intro m₁ _ m₂ _ hne
        exact Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ hne (h1.symm.trans h2)
      conv_lhs => rw [hbiUnion]
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun i hi ↦ ?_
      have hm_le : (m : ℝ) ≤ α i := by
        rw [← (Finset.mem_filter.mp hi).2]
        exact Nat.floor_le (hα0 i)
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hm_le)
    refine hpart.trans ?_
    calc ∑ m ∈ Finset.range (M + 1),
          ∑ _i ∈ T.filter (fun i ↦ ⌊α i⌋₊ = m), (2 : ℝ) ^ (-(m : ℝ))
        ≤ ∑ m ∈ Finset.range (M + 1), C' * ((m : ℝ) + 2) * ((1 : ℝ) / 2) ^ m := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hsub : ( ↑(T.filter (fun i ↦ ⌊α i⌋₊ = m)) : Set ι) ⊆
              {i : ι | α i ≤ (m : ℝ) + 1} := by
            intro i hi
            rw [Finset.mem_coe, Finset.mem_filter] at hi
            change α i ≤ (m : ℝ) + 1
            rw [← hi.2]
            exact (Nat.lt_floor_add_one (α i)).le
          obtain ⟨hfin, hncard⟩ := hcount ((m : ℝ) + 1) (by positivity)
          have hcard_le : ((T.filter (fun i ↦ ⌊α i⌋₊ = m)).card : ℝ) ≤ C' * ((m : ℝ) + 2) := by
            have h1 : (T.filter (fun i ↦ ⌊α i⌋₊ = m)).card ≤
                {i : ι | α i ≤ (m : ℝ) + 1}.ncard := by
              rw [← Set.ncard_coe_finset]
              exact Set.ncard_le_ncard hsub hfin
            have h2 : ((T.filter (fun i ↦ ⌊α i⌋₊ = m)).card : ℝ) ≤
                C * (((m : ℝ) + 1) + 1) := (Nat.cast_le.mpr h1).trans hncard
            have h3 : C * (((m : ℝ) + 1) + 1) ≤ C' * ((m : ℝ) + 2) := by
              rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
              exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
            exact h2.trans h3
          have hrpow_eq : (2 : ℝ) ^ (-(m : ℝ)) = ((1 : ℝ) / 2) ^ m := by
            rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, one_div, inv_pow]
          rw [hrpow_eq]
          exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = C' * ∑ m ∈ Finset.range (M + 1), ((m : ℝ) + 2) * ((1 : ℝ) / 2) ^ m := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ 6 * C' := by
          nlinarith [sum_linear_half_pow_le_six (M + 1)]

private lemma harmonicPrefixSum_biUnion_pieces {ι : Type*} {F : Set ℝ} {J : ι → Set ℝ}
    (hF : F = ⋃ i, J i) (hJ_nonneg : ∀ i, J i ⊆ Set.Ici 0) (hJ_disj : Pairwise (Disjoint on J))
    (N : ℕ) (T : Finset ι) (hmemT : ∀ i : ι, i ∈ T ↔ sInf (J i) ≤ Real.logb 2 (N : ℝ))
    (P : ℕ → Prop) :
    harmonicPrefixSum {n ∈ posNatSet | P n ∧ Real.logb 2 (n : ℝ) ∈ F} N =
      ∑ i ∈ T, harmonicPrefixSum {n : ℕ | P n ∧ Real.logb 2 (n : ℝ) ∈ J i} N := by
  classical
  rw [harmonicPrefixSum_def]
  simp_rw [harmonicPrefixSum_def]
  simp only [Set.indicator_apply, Set.mem_ofPred, mem_posNatSet_iff, Finset.sum_ite,
    Finset.sum_const_zero, add_zero]
  have hfilt_eq : (Finset.Icc 1 N).filter
      (fun n : ℕ ↦ 1 ≤ n ∧ P n ∧ Real.logb 2 (n : ℝ) ∈ F) =
      T.biUnion (fun i ↦ (Finset.Icc 1 N).filter
        (fun n : ℕ ↦ P n ∧ Real.logb 2 (n : ℝ) ∈ J i)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, hF, Set.mem_iUnion, hmemT]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, _, hP, i, hni⟩
      have hlL : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (N : ℝ) :=
        Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hn1) (Nat.cast_le.mpr hnN)
      have hαl : sInf (J i) ≤ Real.logb 2 (n : ℝ) :=
        csInf_le ⟨0, fun z hz ↦ hJ_nonneg i hz⟩ hni
      exact ⟨i, hαl.trans hlL, ⟨hn1, hnN⟩, hP, hni⟩
    · rintro ⟨i, _, ⟨hn1, hnN⟩, hP, hni⟩
      exact ⟨⟨hn1, hnN⟩, hn1, hP, i, hni⟩
  have hdisj_filt : (↑T : Set ι).PairwiseDisjoint
      (fun i ↦ (Finset.Icc 1 N).filter (fun n : ℕ ↦ P n ∧ Real.logb 2 (n : ℝ) ∈ J i)) := by
    intro i₁ _ i₂ _ hne
    exact Finset.disjoint_filter.mpr fun n _ h1 h2 ↦
      Set.disjoint_left.mp (hJ_disj hne) h1.2 h2.2
  rw [hfilt_eq, Finset.sum_biUnion hdisj_filt]

/-- **Disjoint-interval harmonic and modular harmonic sum asymptotics**: for any union
`F = ⋃ i, J i ⊆ [0, ∞)` of pairwise disjoint nonempty intervals (`Set.OrdConnected`) whose left
endpoints `sInf (J i)` satisfy `#{i | sInf (J i) ≤ L} ≤ C * (L + 1)` for all `L ≥ 0`, and any
`k ≥ 1` and `j : ℤ`, both the full harmonic sum over `{n ∈ posNatSet | log₂ n ∈ F}` and the
residue-class harmonic sum over `{n ∈ posNatSet | n ≡ j (mod k) ∧ log₂ n ∈ F}` agree with
`log 2 · |F ∩ [0, log₂ N]|` and `(1 / k) · ∑_{n ≤ N, log₂ n ∈ F} 1/n` up to `O(1)` as `N → ∞`. -/
theorem lem_logsum {ι : Type*} {F : Set ℝ} {J : ι → Set ℝ} {C : ℝ}
    (hF : F = ⋃ i, J i)
    (hJ_nonneg : ∀ i, J i ⊆ Set.Ici 0)
    (hJ_nonempty : ∀ i, (J i).Nonempty)
    (hJ_ord : ∀ i, (J i).OrdConnected)
    (hJ_disj : Pairwise (Disjoint on J))
    (hcount : ∀ L : ℝ, 0 ≤ L →
      {i : ι | sInf (J i) ≤ L}.Finite ∧ ({i : ι | sInf (J i) ≤ L}.ncard : ℝ) ≤ C * (L + 1))
    {k : ℕ} (hk : 1 ≤ k) (j : ℤ) :
    ((fun N : ℕ ↦
        harmonicPrefixSum {n ∈ posNatSet | Real.logb 2 (n : ℝ) ∈ F} N -
          Real.log 2 * volume.real (F ∩ Set.Icc 0 (Real.logb 2 (N : ℝ))))
      =O[atTop] (1 : ℕ → ℝ)) ∧
    ((fun N : ℕ ↦
        harmonicPrefixSum
          {n ∈ posNatSet | (n : ℤ) ≡ j [ZMOD (k : ℤ)] ∧ Real.logb 2 (n : ℝ) ∈ F} N -
          (1 / (k : ℝ)) *
            harmonicPrefixSum {n ∈ posNatSet | Real.logb 2 (n : ℝ) ∈ F} N)
      =O[atTop] (1 : ℕ → ℝ)) := by
  classical
  have hα0 : ∀ i, 0 ≤ sInf (J i) := fun i ↦ le_csInf (hJ_nonempty i) fun z hz ↦ hJ_nonneg i hz
  have hset_true : ∀ S : Set ℝ,
      {n ∈ posNatSet | True ∧ Real.logb 2 (n : ℝ) ∈ S} =
        {n ∈ posNatSet | Real.logb 2 (n : ℝ) ∈ S} := fun S ↦ by ext n; simp
  have hset_true' : ∀ S : Set ℝ,
      {n : ℕ | True ∧ Real.logb 2 (n : ℝ) ∈ S} =
        {n : ℕ | Real.logb 2 (n : ℝ) ∈ S} := fun S ↦ by ext n; simp
  refine ⟨isBigO_iff.mpr ⟨18 * max C 0 + 1, ?_⟩, isBigO_iff.mpr ⟨12 * max C 0 + 1, ?_⟩⟩
  · filter_upwards [eventually_ge_atTop 1] with N hN
    set L := Real.logb 2 (N : ℝ)
    have hL0 : 0 ≤ L := Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hN)
    obtain ⟨hfin, _⟩ := hcount L hL0
    set T := hfin.toFinset
    have hmemT : ∀ i : ι, i ∈ T ↔ sInf (J i) ≤ L := fun i ↦ hfin.mem_toFinset
    have hF_inter : F ∩ Set.Icc 0 L = ⋃ i ∈ T, (J i ∩ Set.Icc 0 L) := by
      ext x
      simp only [hF, Set.mem_inter_iff, Set.mem_iUnion, hmemT]
      constructor
      · rintro ⟨⟨i, hxi⟩, hxI⟩
        have hαx : sInf (J i) ≤ x := csInf_le ⟨0, fun z hz ↦ hJ_nonneg i hz⟩ hxi
        exact ⟨i, hαx.trans hxI.2, hxi, hxI⟩
      · rintro ⟨i, _, hxi, hxI⟩
        exact ⟨⟨i, hxi⟩, hxI⟩
    have hmeas_piece : ∀ i ∈ T, MeasurableSet (J i ∩ Set.Icc 0 L) := by
      intro i _
      rcases (J i ∩ Set.Icc 0 L).eq_empty_or_nonempty with hemp | hne
      · rw [hemp]; exact MeasurableSet.empty
      · exact (ordConnected_subset_Icc_measurable_and_volume Set.inter_subset_right hne
          ((hJ_ord i).inter Set.ordConnected_Icc)).1
    have hdisj_piece : (↑T : Set ι).PairwiseDisjoint (fun i ↦ J i ∩ Set.Icc 0 L) := by
      intro i₁ _ i₂ _ hne
      exact (hJ_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    have hfin_piece : ∀ i ∈ T, volume (J i ∩ Set.Icc 0 L) ≠ ⊤ := fun i _ ↦
      ((measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top).ne
    have hvol_sum : volume.real (F ∩ Set.Icc 0 L) =
        ∑ i ∈ T, volume.real (J i ∩ Set.Icc 0 L) := by
      rw [hF_inter, Measure.real, measure_biUnion_finset hdisj_piece hmeas_piece,
        ENNReal.toReal_sum fun i hi ↦ hfin_piece i hi]
      rfl
    have hharm_sum : harmonicPrefixSum {n ∈ posNatSet | Real.logb 2 (n : ℝ) ∈ F} N =
        ∑ i ∈ T, harmonicPrefixSum {n : ℕ | Real.logb 2 (n : ℝ) ∈ J i} N := by
      simpa only [hset_true, hset_true'] using
        harmonicPrefixSum_biUnion_pieces hF hJ_nonneg hJ_disj N T hmemT (fun _ ↦ True)
    rw [hharm_sum, hvol_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs]
    have hbd : |∑ i ∈ T,
        (harmonicPrefixSum {n : ℕ | Real.logb 2 (n : ℝ) ∈ J i} N -
          Real.log 2 * volume.real (J i ∩ Set.Icc 0 L))| ≤
        3 * ∑ i ∈ T, (2 : ℝ) ^ (-sInf (J i)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦
        single_interval_harmonic_approx (hJ_nonneg i) (hJ_nonempty i) (hJ_ord i) hN
          ((hmemT i).mp hi)
    linarith [sum_two_rpow_neg_le hα0 hcount T]
  · filter_upwards [eventually_ge_atTop 1] with N hN
    set L := Real.logb 2 (N : ℝ)
    have hL0 : 0 ≤ L := Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr hN)
    obtain ⟨hfin, _⟩ := hcount L hL0
    set T := hfin.toFinset
    have hmemT : ∀ i : ι, i ∈ T ↔ sInf (J i) ≤ L := fun i ↦ hfin.mem_toFinset
    have hharm_full : harmonicPrefixSum {n ∈ posNatSet | Real.logb 2 (n : ℝ) ∈ F} N =
        ∑ i ∈ T, harmonicPrefixSum {n : ℕ | Real.logb 2 (n : ℝ) ∈ J i} N := by
      simpa only [hset_true, hset_true'] using
        harmonicPrefixSum_biUnion_pieces hF hJ_nonneg hJ_disj N T hmemT (fun _ ↦ True)
    have hharm_mod : harmonicPrefixSum
        {n ∈ posNatSet | (n : ℤ) ≡ j [ZMOD (k : ℤ)] ∧ Real.logb 2 (n : ℝ) ∈ F} N =
        ∑ i ∈ T, harmonicPrefixSum
          {n : ℕ | (n : ℤ) ≡ j [ZMOD (k : ℤ)] ∧ Real.logb 2 (n : ℝ) ∈ J i} N :=
      harmonicPrefixSum_biUnion_pieces hF hJ_nonneg hJ_disj N T hmemT
        (fun n ↦ (n : ℤ) ≡ j [ZMOD (k : ℤ)])
    rw [hharm_mod, hharm_full, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [Pi.one_apply, norm_one, mul_one, Real.norm_eq_abs]
    have hbd : |∑ i ∈ T,
        (harmonicPrefixSum
            {n : ℕ | (n : ℤ) ≡ j [ZMOD (k : ℤ)] ∧ Real.logb 2 (n : ℝ) ∈ J i} N -
          (1 / (k : ℝ)) * harmonicPrefixSum {n : ℕ | Real.logb 2 (n : ℝ) ∈ J i} N)| ≤
        2 * ∑ i ∈ T, (2 : ℝ) ^ (-sInf (J i)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        single_interval_modEq_harmonic_approx (hJ_nonneg i) (hJ_nonempty i) (hJ_ord i) hk j
    linarith [sum_two_rpow_neg_le hα0 hcount T]

/-! ### 4. Possibly-Empty Interval Families and Pairwise Intersection Closure -/

/-- Convenience wrapper for `lem_logsum` allowing an indexed family `I : κ → Set ℝ` of pairwise
disjoint `OrdConnected` subsets of `[0, ∞)` in which some fibers `I p` may be empty, automatically
restricting to `{p : κ // (I p).Nonempty}`. -/
theorem lem_logsum_of_family {κ : Type*} {F : Set ℝ} {I : κ → Set ℝ} {C : ℝ}
    (hF : F = ⋃ p, I p)
    (hI_nonneg : ∀ p, I p ⊆ Set.Ici 0)
    (hI_ord : ∀ p, (I p).OrdConnected)
    (hI_disj : Pairwise (Disjoint on I))
    (hcount : ∀ L : ℝ, 0 ≤ L →
      {p : κ | (I p).Nonempty ∧ sInf (I p) ≤ L}.Finite ∧
        ({p : κ | (I p).Nonempty ∧ sInf (I p) ≤ L}.ncard : ℝ) ≤ C * (L + 1))
    {k : ℕ} (hk : 1 ≤ k) (j : ℤ) :
    ((fun N : ℕ ↦
        harmonicPrefixSum {n ∈ posNatSet | Real.logb 2 (n : ℝ) ∈ F} N -
          Real.log 2 * volume.real (F ∩ Set.Icc 0 (Real.logb 2 (N : ℝ))))
      =O[atTop] (1 : ℕ → ℝ)) ∧
    ((fun N : ℕ ↦
        harmonicPrefixSum
          {n ∈ posNatSet | (n : ℤ) ≡ j [ZMOD (k : ℤ)] ∧ Real.logb 2 (n : ℝ) ∈ F} N -
          (1 / (k : ℝ)) *
            harmonicPrefixSum {n ∈ posNatSet | Real.logb 2 (n : ℝ) ∈ F} N)
      =O[atTop] (1 : ℕ → ℝ)) := by
  let ι := {p : κ // (I p).Nonempty}
  let J : ι → Set ℝ := fun i ↦ I i.1
  have hF' : F = ⋃ i : ι, J i := by
    ext x
    simp only [hF, Set.mem_iUnion, J, ι, Subtype.exists]
    exact ⟨fun ⟨p, hxp⟩ ↦ ⟨p, ⟨x, hxp⟩, hxp⟩, fun ⟨p, _, hxp⟩ ↦ ⟨p, hxp⟩⟩
  refine lem_logsum (C := C) hF' (fun i ↦ hI_nonneg i.1) (fun i ↦ i.2) (fun i ↦ hI_ord i.1)
    (fun i₁ i₂ hne ↦ hI_disj (Subtype.coe_ne_coe.mpr hne)) (fun L hL ↦ ?_) hk j
  obtain ⟨hfin, hncard⟩ := hcount L hL
  have himg : Subtype.val '' {i : ι | sInf (J i) ≤ L} =
      {p : κ | (I p).Nonempty ∧ sInf (I p) ≤ L} := by
    ext p
    simp only [Set.mem_image, Set.mem_ofPred, Subtype.exists, J]
    exact ⟨fun ⟨q, hq, hqL, hpq⟩ ↦ hpq ▸ ⟨hq, hqL⟩, fun ⟨hp, hpL⟩ ↦ ⟨p, hp, hpL, rfl⟩⟩
  have hfin' : {i : ι | sInf (J i) ≤ L}.Finite :=
    (himg ▸ hfin).of_finite_image Subtype.val_injective.injOn
  refine ⟨hfin', ?_⟩
  have hcard_eq : {i : ι | sInf (J i) ≤ L}.ncard =
      {p : κ | (I p).Nonempty ∧ sInf (I p) ≤ L}.ncard := by
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  exact hcard_eq ▸ hncard

private lemma ncard_at_most_two_of_sInf_le {κ : Type*} {A : Set ℝ} {B : κ → Set ℝ}
    (hA0 : A ⊆ Set.Ici 0) (hBord : ∀ r, (B r).OrdConnected) (hBdisj : Pairwise (Disjoint on B)) :
    {r : κ | (A ∩ B r).Nonempty ∧ sInf (B r) ≤ sInf A}.Finite ∧
      {r : κ | (A ∩ B r).Nonempty ∧ sInf (B r) ≤ sInf A}.ncard ≤ 2 := by
  classical
  set S := {r : κ | (A ∩ B r).Nonempty ∧ sInf (B r) ≤ sInf A}
  set S₁ := {r ∈ S | sInf A ∈ B r}
  set S₂ := {r ∈ S | sInf A ∉ B r}
  have hS_union : S = S₁ ∪ S₂ := by
    ext r; simp only [S₁, S₂, Set.mem_union, Set.mem_sep_iff]; tauto
  have hS₁_sub : S₁.Subsingleton := by
    rintro r₁ ⟨_, hr₁⟩ r₂ ⟨_, hr₂⟩
    by_contra hne
    exact Set.disjoint_left.mp (hBdisj hne) hr₁ hr₂
  have hS₂_sub : S₂.Subsingleton := by
    rintro r₁ ⟨⟨⟨x₁, hx₁A, hx₁B⟩, hle₁⟩, hnot₁⟩ r₂ ⟨⟨⟨x₂, hx₂A, hx₂B⟩, hle₂⟩, hnot₂⟩
    by_contra hne
    have hbA : BddBelow A := ⟨0, fun z hz ↦ hA0 hz⟩
    have hlt₁ : sInf A < x₁ := lt_of_le_of_ne (csInf_le hbA hx₁A) fun h ↦ hnot₁ (h ▸ hx₁B)
    have hlt₂ : sInf A < x₂ := lt_of_le_of_ne (csInf_le hbA hx₂A) fun h ↦ hnot₂ (h ▸ hx₂B)
    have heq₁ : sInf (B r₁) = sInf A := by
      refine le_antisymm hle₁ (le_of_not_gt fun hlt ↦ ?_)
      obtain ⟨y, hyB, hyA⟩ := exists_lt_of_csInf_lt ⟨x₁, hx₁B⟩ hlt
      exact hnot₁ ((hBord r₁).out hyB hx₁B ⟨hyA.le, hlt₁.le⟩)
    have heq₂ : sInf (B r₂) = sInf A := by
      refine le_antisymm hle₂ (le_of_not_gt fun hlt ↦ ?_)
      obtain ⟨y, hyB, hyA⟩ := exists_lt_of_csInf_lt ⟨x₂, hx₂B⟩ hlt
      exact hnot₂ ((hBord r₂).out hyB hx₂B ⟨hyA.le, hlt₂.le⟩)
    set z := min x₁ x₂
    have hz_gt : sInf A < z := lt_min hlt₁ hlt₂
    obtain ⟨y₁, hy₁B, hy₁z⟩ := exists_lt_of_csInf_lt ⟨x₁, hx₁B⟩ (heq₁.symm ▸ hz_gt)
    obtain ⟨y₂, hy₂B, hy₂z⟩ := exists_lt_of_csInf_lt ⟨x₂, hx₂B⟩ (heq₂.symm ▸ hz_gt)
    have hz₁ : z ∈ B r₁ := (hBord r₁).out hy₁B hx₁B ⟨hy₁z.le, min_le_left x₁ x₂⟩
    have hz₂ : z ∈ B r₂ := (hBord r₂).out hy₂B hx₂B ⟨hy₂z.le, min_le_right x₁ x₂⟩
    exact Set.disjoint_left.mp (hBdisj hne) hz₁ hz₂
  have hfin : S.Finite := hS_union ▸ hS₁_sub.finite.union hS₂_sub.finite
  refine ⟨hfin, ?_⟩
  have hle1 : S₁.ncard ≤ 1 := by
    rcases S₁.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h, Set.ncard_empty]; omega
    · rw [hS₁_sub.eq_singleton_of_mem hx, Set.ncard_singleton]
  have hle2 : S₂.ncard ≤ 1 := by
    rcases S₂.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h, Set.ncard_empty]; omega
    · rw [hS₂_sub.eq_singleton_of_mem hx, Set.ncard_singleton]
  rw [hS_union]
  exact (Set.ncard_union_le S₁ S₂).trans (Nat.add_le_add hle1 hle2)

/-- **Endpoint-counting closure under pairwise intersection**: if `A : ι₁ → Set ℝ` and
`B : ι₂ → Set ℝ` are pairwise disjoint families of `OrdConnected` subsets of `[0, ∞)` with
nonempty-left-endpoint bounds `C₁ * (L + 1)` and `C₂ * (L + 1)`, then the product family
`p ↦ A p.1 ∩ B p.2` has nonempty-left-endpoint bound `(2 * C₁ + 2 * C₂) * (L + 1)`. -/
theorem inter_interval_endpoint_count_le {ι₁ ι₂ : Type*} {A : ι₁ → Set ℝ} {B : ι₂ → Set ℝ}
    {C₁ C₂ : ℝ}
    (hA0 : ∀ i, A i ⊆ Set.Ici 0) (hAord : ∀ i, (A i).OrdConnected)
    (hAdisj : Pairwise (Disjoint on A))
    (hAcount : ∀ L : ℝ, 0 ≤ L →
      {i : ι₁ | (A i).Nonempty ∧ sInf (A i) ≤ L}.Finite ∧
        ({i : ι₁ | (A i).Nonempty ∧ sInf (A i) ≤ L}.ncard : ℝ) ≤ C₁ * (L + 1))
    (hB0 : ∀ j, B j ⊆ Set.Ici 0) (hBord : ∀ j, (B j).OrdConnected)
    (hBdisj : Pairwise (Disjoint on B))
    (hBcount : ∀ L : ℝ, 0 ≤ L →
      {j : ι₂ | (B j).Nonempty ∧ sInf (B j) ≤ L}.Finite ∧
        ({j : ι₂ | (B j).Nonempty ∧ sInf (B j) ≤ L}.ncard : ℝ) ≤ C₂ * (L + 1))
    {L : ℝ} (hL : 0 ≤ L) :
    {p : ι₁ × ι₂ | (A p.1 ∩ B p.2).Nonempty ∧ sInf (A p.1 ∩ B p.2) ≤ L}.Finite ∧
      ({p : ι₁ × ι₂ | (A p.1 ∩ B p.2).Nonempty ∧ sInf (A p.1 ∩ B p.2) ≤ L}.ncard : ℝ) ≤
        (2 * C₁ + 2 * C₂) * (L + 1) := by
  classical
  obtain ⟨hAfin, hAncard⟩ := hAcount L hL
  obtain ⟨hBfin, hBncard⟩ := hBcount L hL
  set SA := hAfin.toFinset
  set SB := hBfin.toFinset
  let fA : ι₁ → Finset (ι₁ × ι₂) := fun i ↦
    (ncard_at_most_two_of_sInf_le (hA0 i) hBord hBdisj).1.toFinset.map
      ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  let fB : ι₂ → Finset (ι₁ × ι₂) := fun j ↦
    (ncard_at_most_two_of_sInf_le (hB0 j) hAord hAdisj).1.toFinset.map
      ⟨fun i ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  set U := SA.biUnion fA ∪ SB.biUnion fB
  have hsub : {p : ι₁ × ι₂ | (A p.1 ∩ B p.2).Nonempty ∧ sInf (A p.1 ∩ B p.2) ≤ L} ⊆ ↑U := by
    rintro ⟨i, j⟩ ⟨hne, hle⟩
    have hsA : sInf (A i) ≤ sInf (A i ∩ B j) :=
      csInf_le_csInf ⟨0, fun z hz ↦ hA0 i hz⟩ hne Set.inter_subset_left
    have hsB : sInf (B j) ≤ sInf (A i ∩ B j) :=
      csInf_le_csInf ⟨0, fun z hz ↦ hB0 j hz⟩ hne Set.inter_subset_right
    rw [Finset.coe_union, Set.mem_union]
    rcases le_total (sInf (B j)) (sInf (A i)) with hBA | hAB
    · left
      rw [Finset.coe_biUnion, Set.mem_iUnion₂]
      refine ⟨i, hAfin.mem_toFinset.mpr ⟨hne.mono Set.inter_subset_left, hsA.trans hle⟩, ?_⟩
      simp only [fA, Finset.coe_map, Set.mem_image, Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨j, ⟨hne, hBA⟩, rfl⟩
    · right
      rw [Finset.coe_biUnion, Set.mem_iUnion₂]
      refine ⟨j, hBfin.mem_toFinset.mpr ⟨hne.mono Set.inter_subset_right, hsB.trans hle⟩, ?_⟩
      simp only [fB, Finset.coe_map, Set.mem_image, Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨i, ⟨Set.inter_comm (A i) (B j) ▸ hne, hAB⟩, rfl⟩
  have hfin : {p : ι₁ × ι₂ | (A p.1 ∩ B p.2).Nonempty ∧ sInf (A p.1 ∩ B p.2) ≤ L}.Finite :=
    U.finite_toSet.subset hsub
  refine ⟨hfin, ?_⟩
  have hcardU : U.card ≤ 2 * SA.card + 2 * SB.card := by
    have h1 : (SA.biUnion fA).card ≤ 2 * SA.card := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ i ∈ SA, (fA i).card ≤ ∑ _i ∈ SA, 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            simp only [fA, Finset.card_map]
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
            exact (ncard_at_most_two_of_sInf_le (hA0 i) hBord hBdisj).2
        _ = 2 * SA.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : (SB.biUnion fB).card ≤ 2 * SB.card := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ j ∈ SB, (fB j).card ≤ ∑ _j ∈ SB, 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            simp only [fB, Finset.card_map]
            rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
            exact (ncard_at_most_two_of_sInf_le (hB0 j) hAord hAdisj).2
        _ = 2 * SB.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add h1 h2)
  have hncard_le : {p : ι₁ × ι₂ | (A p.1 ∩ B p.2).Nonempty ∧ sInf (A p.1 ∩ B p.2) ≤ L}.ncard ≤
      U.card := by
    have h := Set.ncard_le_ncard hsub U.finite_toSet
    rwa [Set.ncard_coe_finset] at h
  have hSA_card : (SA.card : ℝ) ≤ C₁ * (L + 1) := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact hAncard
  have hSB_card : (SB.card : ℝ) ≤ C₂ * (L + 1) := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact hBncard
  have hcast : ({p : ι₁ × ι₂ | (A p.1 ∩ B p.2).Nonempty ∧ sInf (A p.1 ∩ B p.2) ≤ L}.ncard : ℝ) ≤
      2 * (SA.card : ℝ) + 2 * (SB.card : ℝ) := by
    exact_mod_cast hncard_le.trans hcardU
  linarith

end Papers.arxiv_2610_39637
