module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Diaz, Pascal Normanyo, "Dirichlet
   Series and Asymptotics for Generalized Legendre Factorials", arXiv:2603.13720 (v2),
   https://arxiv.org/abs/2603.13720v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Dirichlet Hyperbola Method (Proposition 7.1)

This module formalizes Section 7 Proposition 7.1 (`prop:hyperbola`, the Dirichlet hyperbola
method) of Diaz–Normanyo, *Dirichlet Series and Stirling-Type Asymptotics for Generalized
Legendre Factorials* (`arXiv:2603.13720v2`), using standard Lean axioms.

## Main definitions

* `summatoryH`: the summatory function `∑_{1 ≤ n ≤ ⌊x⌋} h(n)`.
* `recipSumH`: the reciprocal sum `∑_{1 ≤ n ≤ ⌊y⌋} h(n) / n`.
* `hyperbolaSum`: the divisor summatory function `∑_{1 ≤ n ≤ ⌊x⌋} ∑_{d ∣ n} h(d)`.

## Main results

* `hyperbolaSum_eq_sum_pairs`: rewrites `hyperbolaSum h x` as the sum over pairs `(d, m)` with
  `d * m ≤ ⌊x⌋₊`.
* `dirichlet_hyperbola_identity`: exact Dirichlet hyperbola decomposition at cutoff `Y ∈ [1, x]`.
* `abs_harmonic_sub_log_sub_eulerMascheroni_le`: explicit `1 / n` bound on `H_n - log n - γ`.
* `prop_hyperbola`: Proposition 7.1 (`prop:hyperbola`), deducing the asymptotic expansion of
  `∑_{dm ≤ x} h(d)` from those of `summatoryH h` and `recipSumH h`.
-/

public section

namespace Papers.arxiv_2603_13720

open Filter Asymptotics
open scoped Topology

/-! ### 1. Definitions and basic properties -/

/-- The summatory function `∑_{1 ≤ n ≤ ⌊x⌋} h(n)`. -/
@[expose] noncomputable def summatoryH (h : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n

/-- Definitional unfolding of `summatoryH`. -/
theorem summatoryH_def (h : ℕ → ℝ) (x : ℝ) :
    summatoryH h x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n :=
  rfl

/-- The reciprocal sum `∑_{1 ≤ n ≤ ⌊y⌋} h(n) / n`. -/
@[expose] noncomputable def recipSumH (h : ℕ → ℝ) (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, h n / n

/-- Definitional unfolding of `recipSumH`. -/
theorem recipSumH_def (h : ℕ → ℝ) (y : ℝ) :
    recipSumH h y = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, h n / n :=
  rfl

/-- The hyperbola sum `∑_{1 ≤ n ≤ ⌊x⌋} ∑_{d ∣ n} h(d)`. -/
@[expose] noncomputable def hyperbolaSum (h : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisors, h d

/-- Definitional unfolding of `hyperbolaSum`. -/
theorem hyperbolaSum_def (h : ℕ → ℝ) (x : ℝ) :
    hyperbolaSum h x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisors, h d :=
  rfl

/-- If `h` is nonnegative, then `summatoryH h x ≥ 0` for all `x`. -/
theorem summatoryH_nonneg (h : ℕ → ℝ) (hh : ∀ n : ℕ, 0 ≤ h n) (x : ℝ) :
    0 ≤ summatoryH h x :=
  Finset.sum_nonneg fun n _ ↦ hh n

/-- If `h` is nonnegative, then `summatoryH h` is monotone on `ℝ`. -/
theorem summatoryH_mono (h : ℕ → ℝ) (hh : ∀ n : ℕ, 0 ≤ h n) :
    Monotone (summatoryH h) := by
  intro x y hxy
  rw [summatoryH_def, summatoryH_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy))
    fun n _ _ ↦ hh n

/-- If `h` is nonnegative, then `recipSumH h y ≥ 0` for all `y`. -/
theorem recipSumH_nonneg (h : ℕ → ℝ) (hh : ∀ n : ℕ, 0 ≤ h n) (y : ℝ) :
    0 ≤ recipSumH h y :=
  Finset.sum_nonneg fun n _ ↦ div_nonneg (hh n) (Nat.cast_nonneg n)

/-- Rewrites `hyperbolaSum h x` as a sum over ordered pairs `(d, m)` with `d * m ≤ ⌊x⌋₊`. -/
theorem hyperbolaSum_eq_sum_pairs (h : ℕ → ℝ) (x : ℝ) :
    hyperbolaSum h x =
      ∑ dm ∈ (Finset.Icc 1 ⌊x⌋₊ ×ˢ Finset.Icc 1 ⌊x⌋₊).filter
        (fun dm ↦ dm.1 * dm.2 ≤ ⌊x⌋₊), h dm.1 := by
  rw [hyperbolaSum_def]
  have hsig :
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ n.divisors, h d =
        ∑ nd ∈ (Finset.Icc 1 ⌊x⌋₊).sigma Nat.divisors, h nd.2 :=
    Finset.sum_sigma' (Finset.Icc 1 ⌊x⌋₊) Nat.divisors fun _ d ↦ h d
  rw [hsig]
  refine Finset.sum_nbij' (fun nd ↦ (nd.2, nd.1 / nd.2)) (fun dm ↦ ⟨dm.1 * dm.2, dm.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro nd hnd
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hnd
    rcases hnd with ⟨⟨hn1, hnN⟩, hdvd, _⟩
    have hd_pos : 0 < nd.2 := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, zero_dvd_iff] at hdvd
      omega
    have hd_le : nd.2 ≤ nd.1 := Nat.le_of_dvd (by omega) hdvd
    have hmul : nd.2 * (nd.1 / nd.2) = nd.1 := Nat.mul_div_cancel' hdvd
    have hm_pos : 0 < nd.1 / nd.2 := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hmul
      omega
    have hm_le : nd.1 / nd.2 ≤ nd.1 := Nat.div_le_self _ _
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨⟨hd_pos, hd_le.trans hnN⟩, ⟨hm_pos, hm_le.trans hnN⟩⟩, by rw [hmul]; exact hnN⟩
  · intro dm hdm
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hdm
    rcases hdm with ⟨⟨⟨hd1, _⟩, ⟨hm1, _⟩⟩, hmul⟩
    have h1_prod : 1 ≤ dm.1 * dm.2 := Nat.mul_pos hd1 hm1
    rw [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
    exact ⟨⟨h1_prod, hmul⟩, dvd_mul_right dm.1 dm.2, Nat.one_le_iff_ne_zero.mp h1_prod⟩
  · intro nd hnd
    rw [Finset.mem_sigma, Nat.mem_divisors] at hnd
    ext <;> dsimp only
    · exact Nat.mul_div_cancel' hnd.2.1
    · rfl
  · intro dm hdm
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdm
    have hd0 : 0 < dm.1 := hdm.1.1.1
    ext
    · rfl
    · exact Nat.mul_div_cancel_left dm.2 hd0
  · intro _ _
    rfl

/-! ### 2. Dirichlet hyperbola identity -/

/-- Exact Dirichlet hyperbola decomposition for `1 ≤ Y ≤ x`. -/
theorem dirichlet_hyperbola_identity (h : ℕ → ℝ) {x Y : ℝ}
    (hx : 1 ≤ x) (hY1 : 1 ≤ Y) (hYx : Y ≤ x) :
    hyperbolaSum h x =
      (∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, h d * (⌊x / d⌋₊ : ℝ)) +
        (∑ m ∈ Finset.Icc 1 ⌊x / Y⌋₊, summatoryH h (x / m)) -
          (⌊x / Y⌋₊ : ℝ) * summatoryH h Y := by
  rw [hyperbolaSum_eq_sum_pairs]
  set N := ⌊x⌋₊
  set K := ⌊Y⌋₊
  set M := ⌊x / Y⌋₊
  set P := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun dm ↦ dm.1 * dm.2 ≤ N)
  set A := P.filter (fun dm ↦ dm.1 ≤ K)
  set B := P.filter (fun dm ↦ dm.2 ≤ M)
  have hx0 : 0 ≤ x := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hY_pos : 0 < Y := by linarith
  have hxy0 : 0 ≤ x / Y := div_nonneg hx0 hY0
  have hK_le_N : K ≤ N := Nat.floor_mono hYx
  have hP_eq : P = A ∪ B := by
    ext ⟨d, m⟩
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hdm
      rcases le_or_gt d K with hdK | hKd
      · exact Or.inl ⟨hdm, hdK⟩
      · refine Or.inr ⟨hdm, ?_⟩
        have hYd : Y < (d : ℝ) := by
          have h1 : (K : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hKd
          linarith [Nat.lt_floor_add_one Y]
        have hdm_real : (d : ℝ) * (m : ℝ) ≤ x := by
          have hmem : d * m ≤ N := (Finset.mem_filter.mp hdm).2
          have hcast : ((d * m : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmem
          push_cast at hcast
          exact hcast.trans (Nat.floor_le hx0)
        have hYm : Y * (m : ℝ) ≤ x := by
          have hle : Y * (m : ℝ) ≤ (d : ℝ) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hYd.le (Nat.cast_nonneg m)
          exact hle.trans hdm_real
        rw [Nat.le_floor_iff hxy0, le_div_iff₀ hY_pos]
        simpa [mul_comm] using hYm
    · intro h
      rcases h with ⟨hdm, _⟩ | ⟨hdm, _⟩ <;> exact hdm
  have hAB_eq : A ∩ B = Finset.Icc 1 K ×ˢ Finset.Icc 1 M := by
    ext ⟨d, m⟩
    simp only [A, B, P, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hdK⟩, ⟨⟨⟨hd1, _⟩, ⟨hm1, _⟩⟩, _⟩, hmM⟩
      exact ⟨⟨hd1, hdK⟩, ⟨hm1, hmM⟩⟩
    · rintro ⟨⟨hd1, hdK⟩, ⟨hm1, hmM⟩⟩
      have hd_le_Y : (d : ℝ) ≤ Y := (Nat.le_floor_iff hY0).mp hdK
      have hm_le_xy : (m : ℝ) ≤ x / Y := (Nat.le_floor_iff hxy0).mp hmM
      have hdm_real : ((d * m : ℕ) : ℝ) ≤ x := by
        push_cast
        calc (d : ℝ) * (m : ℝ) ≤ Y * (x / Y) := by gcongr
          _ = x := mul_div_cancel₀ x hY_pos.ne'
      have hdm_le_N : d * m ≤ N := Nat.le_floor hdm_real
      have hd_le_N : d ≤ N := hdK.trans hK_le_N
      have hm_le_N : m ≤ N := (Nat.le_mul_of_pos_left m hd1).trans hdm_le_N
      exact ⟨⟨⟨⟨⟨hd1, hd_le_N⟩, ⟨hm1, hm_le_N⟩⟩, hdm_le_N⟩, hdK⟩,
        ⟨⟨⟨⟨hd1, hd_le_N⟩, ⟨hm1, hm_le_N⟩⟩, hdm_le_N⟩, hmM⟩⟩
  have hUI := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun dm : ℕ × ℕ ↦ h dm.1)
  rw [← hP_eq, hAB_eq] at hUI
  have hsumA : ∑ dm ∈ A, h dm.1 = ∑ d ∈ Finset.Icc 1 K, h d * (⌊x / d⌋₊ : ℝ) := by
    have hA_eq : ∑ dm ∈ A, h dm.1 =
        ∑ d ∈ Finset.Icc 1 K, ∑ _m ∈ Finset.Icc 1 ⌊x / d⌋₊, h d := by
      have hsig :
          ∑ d ∈ Finset.Icc 1 K, ∑ _m ∈ Finset.Icc 1 ⌊x / d⌋₊, h d =
            ∑ dm ∈ (Finset.Icc 1 K).sigma (fun d ↦ Finset.Icc 1 ⌊x / d⌋₊), h dm.1 :=
        Finset.sum_sigma' (Finset.Icc 1 K) (fun d ↦ Finset.Icc 1 ⌊x / d⌋₊) fun d _ ↦ h d
      rw [hsig]
      refine Finset.sum_nbij' (fun dm ↦ ⟨dm.1, dm.2⟩) (fun dm ↦ (dm.1, dm.2))
        ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      · intro dm hdm
        simp only [A, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdm
        rcases hdm with ⟨⟨⟨⟨hd1, _⟩, ⟨hm1, _⟩⟩, hdmN⟩, hdK⟩
        have hd_pos : (0 : ℝ) < (dm.1 : ℝ) := by exact_mod_cast hd1
        have hdm_real : (dm.1 : ℝ) * (dm.2 : ℝ) ≤ x := by
          have hcast : ((dm.1 * dm.2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdmN
          push_cast at hcast
          exact hcast.trans (Nat.floor_le hx0)
        have hm_le : dm.2 ≤ ⌊x / dm.1⌋₊ := by
          rw [Nat.le_floor_iff (div_nonneg hx0 hd_pos.le), le_div_iff₀ hd_pos]
          linarith
        rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨hd1, hdK⟩, ⟨hm1, hm_le⟩⟩
      · intro dm hdm
        rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hdm
        rcases hdm with ⟨⟨hd1, hdK⟩, ⟨hm1, hm_le⟩⟩
        have hd_pos : (0 : ℝ) < (dm.fst : ℝ) := by exact_mod_cast hd1
        have hdm_real : ((dm.fst * dm.snd : ℕ) : ℝ) ≤ x := by
          push_cast
          have hle := (Nat.le_floor_iff (div_nonneg hx0 hd_pos.le)).mp hm_le
          rwa [le_div_iff₀ hd_pos, mul_comm] at hle
        have hdmN : dm.fst * dm.snd ≤ N := Nat.le_floor hdm_real
        simp only [A, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨hd1, hdK.trans hK_le_N⟩,
          ⟨hm1, (Nat.le_mul_of_pos_left _ hd1).trans hdmN⟩⟩, hdmN⟩, hdK⟩
    rw [hA_eq]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  have hsumB : ∑ dm ∈ B, h dm.1 = ∑ m ∈ Finset.Icc 1 M, summatoryH h (x / m) := by
    have hB_eq : ∑ dm ∈ B, h dm.1 =
        ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 ⌊x / m⌋₊, h d := by
      have hsig :
          ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ Finset.Icc 1 ⌊x / m⌋₊, h d =
            ∑ md ∈ (Finset.Icc 1 M).sigma (fun m ↦ Finset.Icc 1 ⌊x / m⌋₊), h md.2 :=
        Finset.sum_sigma' (Finset.Icc 1 M) (fun m ↦ Finset.Icc 1 ⌊x / m⌋₊) fun _ d ↦ h d
      rw [hsig]
      refine Finset.sum_nbij' (fun dm ↦ ⟨dm.2, dm.1⟩) (fun md ↦ (md.2, md.1))
        ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      · intro dm hdm
        simp only [B, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hdm
        rcases hdm with ⟨⟨⟨⟨hd1, _⟩, ⟨hm1, _⟩⟩, hdmN⟩, hmM⟩
        have hm_pos : (0 : ℝ) < (dm.2 : ℝ) := by exact_mod_cast hm1
        have hdm_real : (dm.1 : ℝ) * (dm.2 : ℝ) ≤ x := by
          have hcast : ((dm.1 * dm.2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdmN
          push_cast at hcast
          exact hcast.trans (Nat.floor_le hx0)
        have hd_le : dm.1 ≤ ⌊x / dm.2⌋₊ := by
          rw [Nat.le_floor_iff (div_nonneg hx0 hm_pos.le), le_div_iff₀ hm_pos]
          exact hdm_real
        rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨hm1, hmM⟩, ⟨hd1, hd_le⟩⟩
      · intro md hmd
        rw [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Icc] at hmd
        rcases hmd with ⟨⟨hm1, hmM⟩, ⟨hd1, hd_le⟩⟩
        have hm_pos : (0 : ℝ) < (md.fst : ℝ) := by exact_mod_cast hm1
        have hdm_real : ((md.snd * md.fst : ℕ) : ℝ) ≤ x := by
          push_cast
          have hle := (Nat.le_floor_iff (div_nonneg hx0 hm_pos.le)).mp hd_le
          rwa [le_div_iff₀ hm_pos] at hle
        have hdmN : md.snd * md.fst ≤ N := Nat.le_floor hdm_real
        simp only [B, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨⟨hd1, (Nat.le_mul_of_pos_right _ hm1).trans hdmN⟩,
          ⟨hm1, (Nat.le_mul_of_pos_left _ hd1).trans hdmN⟩⟩, hdmN⟩, hmM⟩
    rw [hB_eq]
    rfl
  have hsumAB : ∑ dm ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 M, h dm.1 =
      (M : ℝ) * summatoryH h Y := by
    rw [Finset.sum_product, summatoryH_def]
    simp_rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [← Finset.mul_sum]
  linarith

/-! ### 3. Harmonic asymptotic helper -/

/-- For every `n ≥ 1`, `|H_n - log n - γ| ≤ 1 / n`. -/
theorem abs_harmonic_sub_log_sub_eulerMascheroni_le {n : ℕ} (hn : 1 ≤ n) :
    |(harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant| ≤ 1 / (n : ℝ) := by
  have hn_ne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlow : Real.eulerMascheroniSeq n < Real.eulerMascheroniConstant :=
    Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n
  have hhigh : Real.eulerMascheroniConstant < Real.eulerMascheroniSeq' n :=
    Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  have hseq : Real.eulerMascheroniSeq n = (harmonic n : ℝ) - Real.log ((n : ℝ) + 1) := rfl
  have hseq' : Real.eulerMascheroniSeq' n = (harmonic n : ℝ) - Real.log n := by
    simp [Real.eulerMascheroniSeq', hn_ne]
  rw [hseq] at hlow
  rw [hseq'] at hhigh
  have hnonneg : 0 ≤ (harmonic n : ℝ) - Real.log n - Real.eulerMascheroniConstant := by
    linarith
  rw [abs_of_nonneg hnonneg]
  have hdiff_le : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / (n : ℝ) := by
    rw [← Real.log_div (by positivity) hn_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) hn_pos)
    calc Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ ((n : ℝ) + 1) / (n : ℝ) - 1 := hlog
      _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']; ring
  linarith

/-! ### 4. Proposition 7.1 (`prop:hyperbola`) -/

private lemma exists_sq_mul_exp_neg_le_one {α : ℝ} (hα : 0 < α) :
    ∃ U : ℝ, ∀ u : ℝ, U ≤ u → u ^ 2 * Real.exp (-α * u) ≤ 1 := by
  have htend_base := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have htend_comp := htend_base.comp (tendsto_id.const_mul_atTop hα)
  have htend : Tendsto (fun u : ℝ ↦ u ^ 2 * Real.exp (-α * u)) atTop (𝓝 0) := by
    have hmul := htend_comp.mul_const ((α ^ 2)⁻¹)
    rw [zero_mul] at hmul
    refine hmul.congr fun u ↦ ?_
    simp only [Function.comp_apply, id_eq, mul_pow, neg_mul]
    have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα.ne'
    field_simp [hα2]
  obtain ⟨U, hU⟩ := eventually_atTop.mp (htend.eventually (Iic_mem_nhds one_pos))
  exact ⟨U, fun u hu ↦ Set.mem_Iic.mp (hU u hu)⟩

private lemma sqrt_le_mul_exp_neg_sqrt_log {x b'' : ℝ} (hx4 : 4 ≤ x) (hb'' : b'' ≤ 1 / 4) :
    Real.sqrt x ≤ x * Real.exp (-b'' * Real.sqrt (Real.log x)) := by
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x :=
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 4)).trans hx4
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hlogx_nn : 0 ≤ Real.log x := by linarith
  let u : ℝ := Real.sqrt (Real.log x)
  have hu_ge : 1 ≤ u := by
    simpa [u, Real.sqrt_one] using Real.sqrt_le_sqrt hlogx_ge
  have hu_sq : u ^ 2 = Real.log x := Real.sq_sqrt hlogx_nn
  have hsqrt_eq : Real.sqrt x = x * Real.exp (-(1 / 2) * Real.log x) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos]
    conv_rhs => lhs; rw [← Real.exp_log hx_pos]
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsqrt_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hx_pos.le
  change -(1 / 2) * Real.log x ≤ -b'' * u
  rw [← hu_sq]
  nlinarith only [hu_ge, hb'']

private lemma exp_neg_mul_sqrt_log_sqrt_le {x c b'' : ℝ} (hx1 : 1 ≤ x)
    (hc : 0 < c) (hb'' : b'' ≤ c / 2) :
    Real.exp (-c * Real.sqrt (Real.log (Real.sqrt x))) ≤
      Real.exp (-b'' * Real.sqrt (Real.log x)) := by
  have hx_pos : 0 < x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlogY : Real.log (Real.sqrt x) = Real.log x / 2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos]
    ring
  have hsqrtY : Real.sqrt (Real.log (Real.sqrt x)) =
      Real.sqrt (Real.log x) / Real.sqrt 2 := by
    rw [hlogY, div_eq_mul_inv, Real.sqrt_mul hlogx_nn, Real.sqrt_inv, ← div_eq_mul_inv]
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hdiv_le : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt (Real.log (Real.sqrt x)) := by
    rw [hsqrtY]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by norm_num)) hsqrt2_le
  refine Real.exp_le_exp.mpr ?_
  have h1 : b'' * Real.sqrt (Real.log x) ≤ (c / 2) * Real.sqrt (Real.log x) :=
    mul_le_mul_of_nonneg_right hb'' (Real.sqrt_nonneg _)
  have h2 : (c / 2) * Real.sqrt (Real.log x) ≤ c * Real.sqrt (Real.log (Real.sqrt x)) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hdiv_le hc.le
  linarith

private lemma log_mul_exp_neg_sqrt_log_sqrt_le {x b b'' U : ℝ} (hx1 : 1 ≤ x)
    (hb : 0 < b) (hb'' : b'' ≤ b / 4) (hU : U ≤ Real.sqrt (Real.log x))
    (hbd : ∀ u : ℝ, U ≤ u → u ^ 2 * Real.exp (-(b / 4) * u) ≤ 1) :
    Real.log x * Real.exp (-b * Real.sqrt (Real.log (Real.sqrt x))) ≤
      Real.exp (-b'' * Real.sqrt (Real.log x)) := by
  have hx_pos : 0 < x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  let u : ℝ := Real.sqrt (Real.log x)
  have hu_sq : u ^ 2 = Real.log x := Real.sq_sqrt hlogx_nn
  have hlogY : Real.log (Real.sqrt x) = Real.log x / 2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow hx_pos]
    ring
  have hsqrtY : Real.sqrt (Real.log (Real.sqrt x)) = u / Real.sqrt 2 := by
    rw [hlogY, div_eq_mul_inv, Real.sqrt_mul hlogx_nn, Real.sqrt_inv, ← div_eq_mul_inv]
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hdiv_le : u / 2 ≤ Real.sqrt (Real.log (Real.sqrt x)) := by
    rw [hsqrtY]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by norm_num)) hsqrt2_le
  have hexp_half : Real.exp (-b * Real.sqrt (Real.log (Real.sqrt x))) ≤
      Real.exp (-(b / 2) * u) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul : (b / 2) * u ≤ b * Real.sqrt (Real.log (Real.sqrt x)) := by
      rw [div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hdiv_le hb.le
    linarith
  have hexp_split : Real.exp (-(b / 2) * u) =
      Real.exp (-b'' * u) * Real.exp (-((b / 2) - b'') * u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_tail : Real.exp (-((b / 2) - b'') * u) ≤ Real.exp (-(b / 4) * u) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiff : b / 4 ≤ b / 2 - b'' := by linarith
    have := mul_le_mul_of_nonneg_right hdiff (Real.sqrt_nonneg (Real.log x))
    change (b / 4) * u ≤ (b / 2 - b'') * u at this
    linarith
  have hu_bd : u ^ 2 * Real.exp (-(b / 4) * u) ≤ 1 := hU |> hbd u
  calc Real.log x * Real.exp (-b * Real.sqrt (Real.log (Real.sqrt x)))
      ≤ u ^ 2 * Real.exp (-(b / 2) * u) := by
        rw [← hu_sq]
        exact mul_le_mul_of_nonneg_left hexp_half (sq_nonneg u)
    _ = Real.exp (-b'' * u) * (u ^ 2 * Real.exp (-((b / 2) - b'') * u)) := by
        rw [hexp_split]
        ring
    _ ≤ Real.exp (-b'' * u) * (u ^ 2 * Real.exp (-(b / 4) * u)) := by gcongr
    _ ≤ Real.exp (-b'' * u) * 1 := by gcongr
    _ = Real.exp (-b'' * u) := mul_one _

/-- Dirichlet hyperbola asymptotic (`prop:hyperbola`) for a nonnegative arithmetic function `h`. -/
theorem prop_hyperbola (h : ℕ → ℝ) (hh_nonneg : ∀ n : ℕ, 0 ≤ h n)
    {a β b b' : ℝ} (hb : 0 < b) (hb' : 0 < b')
    (hPsi : (fun x : ℝ ↦ summatoryH h x - a * x) =O[atTop]
      (fun x : ℝ ↦ x * Real.exp (-b * Real.sqrt (Real.log x))))
    (hMert : (fun y : ℝ ↦ recipSumH h y - (a * Real.log y + β)) =O[atTop]
      (fun y : ℝ ↦ Real.exp (-b' * Real.sqrt (Real.log y)))) :
    ∃ b'' : ℝ, 0 < b'' ∧
      (fun x : ℝ ↦
          hyperbolaSum h x -
            (a * x * Real.log x + (β + a * Real.eulerMascheroniConstant - a) * x))
        =O[atTop] (fun x : ℝ ↦ x * Real.exp (-b'' * Real.sqrt (Real.log x))) := by
  let b'' : ℝ := min (b / 4) (min (b' / 4) (1 / 4))
  have hb''_pos : 0 < b'' := by positivity
  have hb''_b : b'' ≤ b / 4 := min_le_left _ _
  have hb''_b' : b'' ≤ b' / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hb''_14 : b'' ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C₁_raw, hC₁_bound⟩ := hPsi.bound
  obtain ⟨C₂_raw, hC₂_bound⟩ := hMert.bound
  let C₁ : ℝ := max C₁_raw 0
  let C₂ : ℝ := max C₂_raw 0
  have hC₁_nn : 0 ≤ C₁ := le_max_right _ _
  have hC₂_nn : 0 ≤ C₂ := le_max_right _ _
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp hC₁_bound
  obtain ⟨Y₂, hY₂⟩ := eventually_atTop.mp hC₂_bound
  obtain ⟨U₀, hU₀⟩ := exists_sq_mul_exp_neg_le_one (div_pos hb (by norm_num : (0 : ℝ) < 4))
  let Y_thr : ℝ := max (max X₁ 0) (max (max Y₂ 0) 4)
  let U_thr : ℝ := max U₀ 1
  let X₀ : ℝ := max 16 (max (Y_thr ^ 2) (Real.exp (U_thr ^ 2)))
  let C_fin : ℝ := 6 * |a| + 4 * C₁ + C₂
  refine ⟨b'', hb''_pos, Asymptotics.IsBigO.of_bound C_fin ?_⟩
  filter_upwards [Filter.eventually_ge_atTop X₀] with x hx
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx_ge_Ysq : Y_thr ^ 2 ≤ x :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx_ge_expU : Real.exp (U_thr ^ 2) ≤ x :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  let Y : ℝ := Real.sqrt x
  have hY_thr_nn : 0 ≤ Y_thr := by positivity
  have hY_ge_thr : Y_thr ≤ Y := by
    rw [← Real.sqrt_sq hY_thr_nn]
    exact Real.sqrt_le_sqrt hx_ge_Ysq
  have hY_ge_X₁ : X₁ ≤ Y :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hY_ge_thr
  have hY_ge_Y₂ : Y₂ ≤ Y :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hY_ge_thr
  have hY4 : 4 ≤ Y := ((le_max_right _ _).trans (le_max_right _ _)).trans hY_ge_thr
  have hY1 : 1 ≤ Y := by linarith
  have hY_pos : 0 < Y := by linarith
  have hYx : Y ≤ x := by
    have hsq : Y * Y = x := Real.mul_self_sqrt hx_pos.le
    nlinarith only [hY1, hsq]
  have hu_ge_Uthr : U_thr ≤ Real.sqrt (Real.log x) := by
    have hlog_ge : U_thr ^ 2 ≤ Real.log x := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx_ge_expU
    have hUthr_nn : 0 ≤ U_thr := by positivity
    rw [← Real.sqrt_sq hUthr_nn]
    exact Real.sqrt_le_sqrt hlog_ge
  have hu_ge_U₀ : U₀ ≤ Real.sqrt (Real.log x) := (le_max_left _ _).trans hu_ge_Uthr
  let u : ℝ := Real.sqrt (Real.log x)
  let E : ℝ := x * Real.exp (-b'' * u)
  have hE_pos : 0 < E := by positivity
  have hY_le_E : Y ≤ E := sqrt_le_mul_exp_neg_sqrt_log (by linarith) hb''_14
  have hdiv_Y_eq : x / Y = Y := by
    have hsq : Y * Y = x := Real.mul_self_sqrt hx_pos.le
    field_simp [hY_pos.ne']
    calc x = Y * Y := hsq.symm
      _ = Y ^ 2 := (sq Y).symm
  let M : ℕ := ⌊x / Y⌋₊
  have hM_eq_floorY : M = ⌊Y⌋₊ := by
    dsimp only [M]
    rw [hdiv_Y_eq]
  have hM_le_Y : (M : ℝ) ≤ Y := by
    rw [hM_eq_floorY]
    exact Nat.floor_le hY_pos.le
  have hM_gt_Y_sub : Y - 1 < (M : ℝ) := by
    rw [hM_eq_floorY]
    linarith [Nat.lt_floor_add_one Y]
  have hM_ge_halfY : Y / 2 ≤ (M : ℝ) := by linarith
  have hM_ge2 : 2 ≤ M := by
    have : (2 : ℝ) ≤ (M : ℝ) := by linarith
    exact_mod_cast this
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hid := dirichlet_hyperbola_identity h hx1 hY1 hYx
  change hyperbolaSum h x =
    (∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, h d * (⌊x / d⌋₊ : ℝ)) +
      (∑ m ∈ Finset.Icc 1 M, summatoryH h (x / m)) -
        (M : ℝ) * summatoryH h Y at hid
  let T₁ : ℝ := ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, h d * (⌊x / d⌋₊ : ℝ)
  let T₂ : ℝ := ∑ m ∈ Finset.Icc 1 M, summatoryH h (x / m)
  let T₃ : ℝ := (M : ℝ) * summatoryH h Y
  have hPsi_at : ∀ z : ℝ, X₁ ≤ z → 1 ≤ z →
      |summatoryH h z - a * z| ≤ C₁ * (z * Real.exp (-b * Real.sqrt (Real.log z))) := by
    intro z hz_ge hz1
    have h0 := hX₁ z hz_ge
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : 0 ≤ z * Real.exp _)] at h0
    exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hPsi_Y_le : summatoryH h Y ≤ (|a| + C₁) * Y := by
    have h1 := hPsi_at Y hY_ge_X₁ hY1
    have hexp_le1 : Real.exp (-b * Real.sqrt (Real.log Y)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hsub : summatoryH h Y ≤ a * Y + C₁ * (Y * 1) := by
      have habs := (abs_le.mp h1).2
      have hmul : C₁ * (Y * Real.exp (-b * Real.sqrt (Real.log Y))) ≤ C₁ * (Y * 1) := by
        gcongr
      linarith
    have haY : a * Y ≤ |a| * Y := mul_le_mul_of_nonneg_right (le_abs_self a) hY_pos.le
    linarith
  have hT₁_part1 : |T₁ - x * recipSumH h Y| ≤ (|a| + C₁) * E := by
    have hsum_eq : x * recipSumH h Y = ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, h d * (x / d) := by
      rw [recipSumH_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      ring
    rw [hsum_eq, show T₁ = ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, h d * (⌊x / d⌋₊ : ℝ) from rfl,
      ← Finset.sum_sub_distrib]
    have htri := Finset.abs_sum_le_sum_abs
      (fun d : ℕ ↦ h d * (⌊x / d⌋₊ : ℝ) - h d * (x / d)) (Finset.Icc 1 ⌊Y⌋₊)
    have hterm : ∀ d ∈ Finset.Icc 1 ⌊Y⌋₊,
        |h d * (⌊x / d⌋₊ : ℝ) - h d * (x / d)| ≤ h d := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hxd_nn : 0 ≤ x / d := div_nonneg hx_pos.le hd_pos.le
      have hfl_le : (⌊x / d⌋₊ : ℝ) ≤ x / d := Nat.floor_le hxd_nn
      have hfl_gt : x / d - 1 < (⌊x / d⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (x / d)]
      rw [← mul_sub, abs_mul, abs_of_nonneg (hh_nonneg d)]
      refine mul_le_of_le_one_right (hh_nonneg d) ?_
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    calc |∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, (h d * (⌊x / d⌋₊ : ℝ) - h d * (x / d))|
        ≤ ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, |h d * (⌊x / d⌋₊ : ℝ) - h d * (x / d)| := htri
      _ ≤ ∑ d ∈ Finset.Icc 1 ⌊Y⌋₊, h d := Finset.sum_le_sum hterm
      _ = summatoryH h Y := (summatoryH_def h Y).symm
      _ ≤ (|a| + C₁) * Y := hPsi_Y_le
      _ ≤ (|a| + C₁) * E := mul_le_mul_of_nonneg_left hY_le_E (by positivity)
  have hT₁_part2 : |x * recipSumH h Y - (a * x * Real.log Y + β * x)| ≤ C₂ * E := by
    have hm := hY₂ Y hY_ge_Y₂
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le] at hm
    have hm' : |recipSumH h Y - (a * Real.log Y + β)| ≤
        C₂ * Real.exp (-b' * Real.sqrt (Real.log Y)) :=
      hm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    have hexp_le : Real.exp (-b' * Real.sqrt (Real.log Y)) ≤ Real.exp (-b'' * u) :=
      exp_neg_mul_sqrt_log_sqrt_le hx1 hb' (by linarith [hb''_b'])
    calc |x * recipSumH h Y - (a * x * Real.log Y + β * x)|
        = x * |recipSumH h Y - (a * Real.log Y + β)| := by
          rw [show x * recipSumH h Y - (a * x * Real.log Y + β * x) =
            x * (recipSumH h Y - (a * Real.log Y + β)) by ring, abs_mul, abs_of_pos hx_pos]
      _ ≤ x * (C₂ * Real.exp (-b' * Real.sqrt (Real.log Y))) :=
          mul_le_mul_of_nonneg_left hm' hx_pos.le
      _ ≤ x * (C₂ * Real.exp (-b'' * u)) := by gcongr
      _ = C₂ * E := by dsimp [E]; ring
  have hT₁_err : |T₁ - (a * x * Real.log Y + β * x)| ≤ (|a| + C₁ + C₂) * E := by
    calc |T₁ - (a * x * Real.log Y + β * x)|
        ≤ |T₁ - x * recipSumH h Y| + |x * recipSumH h Y - (a * x * Real.log Y + β * x)| :=
          abs_sub_le _ _ _
      _ ≤ (|a| + C₁) * E + C₂ * E := add_le_add hT₁_part1 hT₁_part2
      _ = (|a| + C₁ + C₂) * E := by ring
  have hT₂_part1 : |T₂ - a * x * (harmonic M : ℝ)| ≤ 2 * C₁ * E := by
    have hmain_eq : a * x * (harmonic M : ℝ) = ∑ m ∈ Finset.Icc 1 M, a * (x / m) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp_rw [Rat.cast_inv, Rat.cast_natCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    rw [hmain_eq, show T₂ = ∑ m ∈ Finset.Icc 1 M, summatoryH h (x / m) from rfl,
      ← Finset.sum_sub_distrib]
    have htri := Finset.abs_sum_le_sum_abs
      (fun m : ℕ ↦ summatoryH h (x / m) - a * (x / m)) (Finset.Icc 1 M)
    have hterm : ∀ m ∈ Finset.Icc 1 M,
        |summatoryH h (x / m) - a * (x / m)| ≤
          C₁ * ((x / m) * Real.exp (-b * Real.sqrt (Real.log Y))) := by
      intro m hm
      rw [Finset.mem_Icc] at hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm.1
      have hm_le_Y : (m : ℝ) ≤ Y := (Nat.cast_le.mpr hm.2).trans hM_le_Y
      have hxm_ge_Y : Y ≤ x / (m : ℝ) := by
        have h1 : Y * (m : ℝ) ≤ Y * Y := mul_le_mul_of_nonneg_left hm_le_Y hY_pos.le
        have hsq : Y * Y = x := Real.mul_self_sqrt hx_pos.le
        rw [le_div_iff₀ hm_pos]
        linarith
      have hxm_ge_X₁ : X₁ ≤ x / (m : ℝ) := hY_ge_X₁.trans hxm_ge_Y
      have hxm_ge_1 : 1 ≤ x / (m : ℝ) := hY1.trans hxm_ge_Y
      have hpsi_m := hPsi_at (x / (m : ℝ)) hxm_ge_X₁ hxm_ge_1
      have hexp_m : Real.exp (-b * Real.sqrt (Real.log (x / (m : ℝ)))) ≤
          Real.exp (-b * Real.sqrt (Real.log Y)) := by
        refine Real.exp_le_exp.mpr ?_
        have hlog_le : Real.log Y ≤ Real.log (x / (m : ℝ)) := Real.log_le_log hY_pos hxm_ge_Y
        have hsqrt_le : Real.sqrt (Real.log Y) ≤ Real.sqrt (Real.log (x / (m : ℝ))) :=
          Real.sqrt_le_sqrt hlog_le
        exact mul_le_mul_of_nonpos_left hsqrt_le (by linarith)
      refine hpsi_m.trans ?_
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hexp_m (div_nonneg hx_pos.le hm_pos.le)) hC₁_nn
    have hharm_bd : (harmonic M : ℝ) ≤ 2 * Real.log x := by
      have h1 := harmonic_le_one_add_log M
      have hlogM : Real.log (M : ℝ) ≤ Real.log x :=
        Real.log_le_log hM_pos (hM_le_Y.trans hYx)
      have hlogx_ge : 1 ≤ Real.log x := by
        have he : Real.exp 1 ≤ x :=
          (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 16)).trans hx16
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
      linarith
    have hlog_exp_le : Real.log x * Real.exp (-b * Real.sqrt (Real.log Y)) ≤ Real.exp (-b'' * u) :=
      log_mul_exp_neg_sqrt_log_sqrt_le hx1 hb hb''_b hu_ge_U₀ hU₀
    calc |∑ m ∈ Finset.Icc 1 M, (summatoryH h (x / m) - a * (x / m))|
        ≤ ∑ m ∈ Finset.Icc 1 M, |summatoryH h (x / m) - a * (x / m)| := htri
      _ ≤ ∑ m ∈ Finset.Icc 1 M, C₁ * ((x / m) * Real.exp (-b * Real.sqrt (Real.log Y))) :=
          Finset.sum_le_sum hterm
      _ = C₁ * x * Real.exp (-b * Real.sqrt (Real.log Y)) * (harmonic M : ℝ) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]
          simp_rw [Rat.cast_inv, Rat.cast_natCast, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          ring
      _ ≤ C₁ * x * Real.exp (-b * Real.sqrt (Real.log Y)) * (2 * Real.log x) := by gcongr
      _ = 2 * C₁ * x * (Real.log x * Real.exp (-b * Real.sqrt (Real.log Y))) := by ring
      _ ≤ 2 * C₁ * x * Real.exp (-b'' * u) := by gcongr
      _ = 2 * C₁ * E := by dsimp [E]; ring
  have hx_div_M_le : x / (M : ℝ) ≤ 2 * Y := by
    rw [div_le_iff₀ hM_pos]
    have hsq : Y * Y = x := Real.mul_self_sqrt hx_pos.le
    calc x = 2 * Y * (Y / 2) := by rw [← hsq]; ring
      _ ≤ 2 * Y * (M : ℝ) := by gcongr
  have hT₂_part2 :
      |a * x * (harmonic M : ℝ) - a * x * (Real.log M + Real.eulerMascheroniConstant)| ≤
        2 * |a| * E := by
    have hharm := abs_harmonic_sub_log_sub_eulerMascheroni_le hM1
    calc |a * x * (harmonic M : ℝ) - a * x * (Real.log M + Real.eulerMascheroniConstant)|
        = |a| * x * |(harmonic M : ℝ) - Real.log M - Real.eulerMascheroniConstant| := by
          rw [show a * x * (harmonic M : ℝ) - a * x * (Real.log M + Real.eulerMascheroniConstant) =
            a * x * ((harmonic M : ℝ) - Real.log M - Real.eulerMascheroniConstant) by ring,
            abs_mul, abs_mul, abs_of_pos hx_pos]
      _ ≤ |a| * x * (1 / (M : ℝ)) := by gcongr
      _ = |a| * (x / (M : ℝ)) := by ring
      _ ≤ |a| * (2 * Y) := by gcongr
      _ = 2 * |a| * Y := by ring
      _ ≤ 2 * |a| * E := by gcongr
  have hT₂_err :
      |T₂ - (a * x * Real.log M + a * Real.eulerMascheroniConstant * x)| ≤
        (2 * |a| + 2 * C₁) * E := by
    have h1 := abs_sub_le T₂ (a * x * (harmonic M : ℝ))
      (a * x * (Real.log M + Real.eulerMascheroniConstant))
    rw [show a * x * Real.log M + a * Real.eulerMascheroniConstant * x =
      a * x * (Real.log M + Real.eulerMascheroniConstant) by ring]
    linarith only [h1, hT₂_part1, hT₂_part2]
  have hT₃_part1 : |T₃ - a * M * Y| ≤ C₁ * E := by
    have hpsiY := hPsi_at Y hY_ge_X₁ hY1
    have hexp_le : Real.exp (-b * Real.sqrt (Real.log Y)) ≤ Real.exp (-b'' * u) :=
      exp_neg_mul_sqrt_log_sqrt_le hx1 hb (by linarith [hb''_b])
    have hMY_le_x : (M : ℝ) * Y ≤ x := by
      have hsq : Y * Y = x := Real.mul_self_sqrt hx_pos.le
      calc (M : ℝ) * Y ≤ Y * Y := mul_le_mul_of_nonneg_right hM_le_Y hY_pos.le
        _ = x := hsq
    calc |T₃ - a * M * Y| = (M : ℝ) * |summatoryH h Y - a * Y| := by
          rw [show T₃ - a * M * Y = (M : ℝ) * (summatoryH h Y - a * Y) from by dsimp [T₃]; ring,
            abs_mul, abs_of_pos hM_pos]
      _ ≤ (M : ℝ) * (C₁ * (Y * Real.exp (-b * Real.sqrt (Real.log Y)))) := by gcongr
      _ = C₁ * ((M : ℝ) * Y) * Real.exp (-b * Real.sqrt (Real.log Y)) := by ring
      _ ≤ C₁ * x * Real.exp (-b'' * u) := by gcongr
      _ = C₁ * E := by dsimp [E]; ring
  have hT₃_part2 : |a * M * Y - a * x| ≤ |a| * E := by
    have hsq : Y * Y = x := Real.mul_self_sqrt hx_pos.le
    have hMY_abs : |(M : ℝ) - Y| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    calc |a * M * Y - a * x| = |a| * Y * |(M : ℝ) - Y| := by
          rw [show a * M * Y - a * x = a * Y * ((M : ℝ) - Y) by rw [← hsq]; ring,
            abs_mul, abs_mul, abs_of_pos hY_pos]
      _ ≤ |a| * Y * 1 := by gcongr
      _ = |a| * Y := mul_one _
      _ ≤ |a| * E := by gcongr
  have hT₃_err : |T₃ - a * x| ≤ (|a| + C₁) * E := by
    linarith only [abs_sub_le T₃ (a * M * Y) (a * x), hT₃_part1, hT₃_part2]
  have hlog_err : |a * x * (Real.log Y + Real.log M - Real.log x)| ≤ 2 * |a| * E := by
    have hlogx_eq : Real.log x = Real.log Y + Real.log Y := by
      have hsq : Y * Y = x := Real.mul_self_sqrt hx_pos.le
      rw [← hsq, Real.log_mul hY_pos.ne' hY_pos.ne']
    have hlog_YM : |Real.log Y + Real.log M - Real.log x| ≤ 2 / Y := by
      rw [hlogx_eq, show Real.log Y + Real.log M - (Real.log Y + Real.log Y) =
        -(Real.log Y - Real.log M) by ring, abs_neg, ← Real.log_div hY_pos.ne' hM_pos.ne']
      have hYM_ge1 : 1 ≤ Y / (M : ℝ) := (one_le_div hM_pos).mpr hM_le_Y
      have hlog_nn : 0 ≤ Real.log (Y / (M : ℝ)) := Real.log_nonneg hYM_ge1
      rw [abs_of_nonneg hlog_nn]
      have hlog_ub := Real.log_le_sub_one_of_pos (div_pos hY_pos hM_pos)
      have hsub1 : Y / (M : ℝ) - 1 = (Y - (M : ℝ)) / (M : ℝ) := by
        field_simp [hM_pos.ne']
      have hYM_le1 : Y - (M : ℝ) ≤ 1 := by linarith
      calc Real.log (Y / (M : ℝ)) ≤ Y / (M : ℝ) - 1 := hlog_ub
        _ = (Y - (M : ℝ)) / (M : ℝ) := hsub1
        _ ≤ 1 / (Y / 2) := div_le_div₀ zero_le_one hYM_le1 (by positivity) hM_ge_halfY
        _ = 2 / Y := by ring
    calc |a * x * (Real.log Y + Real.log M - Real.log x)|
        = |a| * x * |Real.log Y + Real.log M - Real.log x| := by
          rw [abs_mul, abs_mul, abs_of_pos hx_pos]
      _ ≤ |a| * x * (2 / Y) := by gcongr
      _ = 2 * |a| * (x / Y) := by ring
      _ = 2 * |a| * Y := by rw [hdiv_Y_eq]
      _ ≤ 2 * |a| * E := by gcongr
  have hmain_id :
      hyperbolaSum h x -
          (a * x * Real.log x + (β + a * Real.eulerMascheroniConstant - a) * x) =
        (T₁ - (a * x * Real.log Y + β * x)) +
          (T₂ - (a * x * Real.log M + a * Real.eulerMascheroniConstant * x)) -
          (T₃ - a * x) +
          a * x * (Real.log Y + Real.log M - Real.log x) := by
    rw [hid]
    change T₁ + T₂ - T₃ - _ = _
    ring
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hE_pos.le, hmain_id]
  have htri1 := abs_add_le
    ((T₁ - (a * x * Real.log Y + β * x)) +
      (T₂ - (a * x * Real.log M + a * Real.eulerMascheroniConstant * x)) - (T₃ - a * x))
    (a * x * (Real.log Y + Real.log M - Real.log x))
  have htri2 := abs_sub_le
    ((T₁ - (a * x * Real.log Y + β * x)) +
      (T₂ - (a * x * Real.log M + a * Real.eulerMascheroniConstant * x)))
    0 (T₃ - a * x)
  simp only [sub_zero, zero_sub, abs_neg] at htri2
  have htri3 := abs_add_le
    (T₁ - (a * x * Real.log Y + β * x))
    (T₂ - (a * x * Real.log M + a * Real.eulerMascheroniConstant * x))
  dsimp [C_fin]
  linarith only [htri1, htri2, htri3, hT₁_err, hT₂_err, hT₃_err, hlog_err]

end Papers.arxiv_2603_13720
