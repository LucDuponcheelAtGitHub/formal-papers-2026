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

public import Papers.arxiv_2603_19212.Defs
public import Papers.arxiv_2603_19212.StrongBarriers

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2603_19212.SmirnovStats

/-!
# Exceptional-Set Volume Bounds and Lower-Barrier Region Volume (Lemma 3.7)

Formalizes Ford's Lemma 4.9 exceptional-set volume bound (eq. (7.22) / `\label{ihatethis2}`),
Lemma 3.7 for the lower-bound barrier region `lowerBarrierRegion`, and the
Erratum #3 counterexample showing that passing from `\tilde{v} = v - 2M` to `v` requires an
`M`-dependent implied constant, for Jeremy Schlitt, *Multiplication tables for integers with
restricted prime factors* (`arXiv:2603.19212v2`).

## Main declarations

- `exceptionalLower`, `mem_exceptionalLower_iff`, `measurableSet_exceptionalLower`
- `exceptionalUpper`, `mem_exceptionalUpper_iff`, `measurableSet_exceptionalUpper`
- `measurableSet_lowerBarrierRegion`
- `exists_exceptional_volume_sum_le_pow`, `exists_exceptional_volume_sum_le` (Ford Lemma 4.9)
- `exists_volume_lowerBarrierRegion_ge_vTilde_forall_C`,
  `exists_volume_lowerBarrierRegion_ge_vTilde`,
  `exists_volume_lowerBarrierRegion_ge_of_M`,
  `exists_volume_lowerBarrierRegion_ge_thresholdIdx` (Lemma 3.7)
- `not_volume_lowerBarrierRegion_ge_uniform_in_M`,
  `not_volume_lowerBarrierRegion_ge_uniform_in_M_thresholdIdx` (Erratum #3 counterexample)

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`):
- Section 7, eq. (7.22) (`\label{ihatethis2}`, Ford 2008 Lemma 4.9):
  `exists_exceptional_volume_sum_le`, `exists_exceptional_volume_sum_le_pow`
- Section 3, Lemma 3.7:
  `exists_volume_lowerBarrierRegion_ge_vTilde_forall_C`,
  `exists_volume_lowerBarrierRegion_ge_vTilde`,
  `exists_volume_lowerBarrierRegion_ge_of_M`,
  `exists_volume_lowerBarrierRegion_ge_thresholdIdx`

## Formalization Notes

Lemma 3.7 in `arXiv:2603.19212v2` states `\Vol(\mathcal{Y}_k(\tilde{v}, C)) \gg (v - k + 1)/(v k!)`
without indicating dependence on `M = M(c, \kappa)` when passing from `\tilde{v} = v - 2M` to `v`.
The bound with `\tilde{v}` holds with an absolute constant, whereas the bound with `v` requires an
`M`-dependent implied constant (proved false uniformly in `M` at `k = \tilde{v}` in
`not_volume_lowerBarrierRegion_ge_uniform_in_M` and
`not_volume_lowerBarrierRegion_ge_uniform_in_M_thresholdIdx`).
-/

public section

namespace Papers.arxiv_2603_19212

open MeasureTheory Set
open scoped ENNReal

/-! ### Exceptional Sets and Measurability -/

/-- Lower exceptional set `V_1(a, b) = {ξ ∈ \mathscr{B}(C) : ξ_a ≤ b / ṽ}` of Section 7. -/
noncomputable def exceptionalLower (k : ℕ) (vTilde C : ℝ) (a b : ℕ) : Set (Fin k → ℝ) :=
  {ξ ∈ strongBarrierRegion k vTilde C ((1 : ℝ) / 42) |
    ∀ h : a - 1 < k, ξ ⟨a - 1, h⟩ ≤ (b : ℝ) / vTilde}

/-- Membership characterization of `exceptionalLower`. -/
@[simp, grind =]
lemma mem_exceptionalLower_iff {k : ℕ} {vTilde C : ℝ} {a b : ℕ} {ξ : Fin k → ℝ} :
    ξ ∈ exceptionalLower k vTilde C a b ↔
      ξ ∈ strongBarrierRegion k vTilde C ((1 : ℝ) / 42) ∧
        ∀ h : a - 1 < k, ξ ⟨a - 1, h⟩ ≤ (b : ℝ) / vTilde := Iff.rfl

/-- Upper exceptional set `V_2(a, b) = {ξ ∈ \mathscr{B}(C) : ξ_{k+1-a} ≥ 1 - b / ṽ}` of
Section 7. -/
noncomputable def exceptionalUpper (k : ℕ) (vTilde C : ℝ) (a b : ℕ) : Set (Fin k → ℝ) :=
  {ξ ∈ strongBarrierRegion k vTilde C ((1 : ℝ) / 42) |
    ∀ h : k - a < k, 1 - (b : ℝ) / vTilde ≤ ξ ⟨k - a, h⟩}

/-- Membership characterization of `exceptionalUpper`. -/
@[simp, grind =]
lemma mem_exceptionalUpper_iff {k : ℕ} {vTilde C : ℝ} {a b : ℕ} {ξ : Fin k → ℝ} :
    ξ ∈ exceptionalUpper k vTilde C a b ↔
      ξ ∈ strongBarrierRegion k vTilde C ((1 : ℝ) / 42) ∧
        ∀ h : k - a < k, 1 - (b : ℝ) / vTilde ≤ ξ ⟨k - a, h⟩ := Iff.rfl

/-- `exceptionalLower k vTilde C a b` is Lebesgue measurable. -/
lemma measurableSet_exceptionalLower (k : ℕ) (vTilde C : ℝ) (a b : ℕ) :
    MeasurableSet (exceptionalLower k vTilde C a b) := by
  have h : exceptionalLower k vTilde C a b =
      strongBarrierRegion k vTilde C ((1 : ℝ) / 42) ∩
      ⋂ h : a - 1 < k, {ξ : Fin k → ℝ | ξ ⟨a - 1, h⟩ ≤ (b : ℝ) / vTilde} := by
    ext ξ; simp [mem_exceptionalLower_iff]
  rw [h]
  exact (measurableSet_strongBarrierRegion k vTilde C _).inter
    (MeasurableSet.iInter fun h ↦
      measurableSet_le (measurable_pi_apply (⟨a - 1, h⟩ : Fin k)) measurable_const)

/-- `exceptionalUpper k vTilde C a b` is Lebesgue measurable. -/
lemma measurableSet_exceptionalUpper (k : ℕ) (vTilde C : ℝ) (a b : ℕ) :
    MeasurableSet (exceptionalUpper k vTilde C a b) := by
  have h : exceptionalUpper k vTilde C a b =
      strongBarrierRegion k vTilde C ((1 : ℝ) / 42) ∩
      ⋂ h : k - a < k, {ξ : Fin k → ℝ | 1 - (b : ℝ) / vTilde ≤ ξ ⟨k - a, h⟩} := by
    ext ξ; simp [mem_exceptionalUpper_iff]
  rw [h]
  exact (measurableSet_strongBarrierRegion k vTilde C _).inter
    (MeasurableSet.iInter fun h ↦
      measurableSet_le measurable_const (measurable_pi_apply (⟨k - a, h⟩ : Fin k)))

/-- `lowerBarrierRegion k M vTilde C` is Lebesgue measurable. -/
lemma measurableSet_lowerBarrierRegion (k M : ℕ) (vTilde C : ℝ) :
    MeasurableSet (lowerBarrierRegion k M vTilde C) := by
  have h : lowerBarrierRegion k M vTilde C =
      (⋂ i : Fin k, {ξ : Fin k → ℝ | 0 ≤ ξ i}) ∩
      (⋂ i : Fin k, {ξ : Fin k → ℝ | ξ i ≤ 1}) ∩
      (⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i ≤ j), {ξ : Fin k → ℝ | ξ i ≤ ξ j}) ∩
      (⋂ i : ℕ, ⋂ (_ : 1 ≤ i), ⋂ (_ : M + i ^ 2 ≤ k),
        (⋂ h1 : M + i ^ 2 - 1 < k, {ξ : Fin k → ℝ | (i : ℝ) / vTilde < ξ ⟨M + i ^ 2 - 1, h1⟩}) ∩
        (⋂ h2 : k - (M + i ^ 2) < k,
          {ξ : Fin k → ℝ | ξ ⟨k - (M + i ^ 2), h2⟩ < 1 - (i : ℝ) / vTilde})) ∩
      (⋂ i : Fin k, {ξ : Fin k → ℝ |
        max (i.1 : ℝ)
          ((i.1 + 1 : ℝ) + ((min (i.1 + 1) (k - (i.1 + 1)) : ℕ) : ℝ) ^ ((1 : ℝ) / 7) - C)
          ≤ vTilde * ξ i}) := by
    ext ξ
    simp only [mem_lowerBarrierRegion_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq, Monotone]
    exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩,
      fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩
  rw [h]
  refine ((((MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i))
    |>.inter (MeasurableSet.iInter fun i ↦
      measurableSet_le (measurable_pi_apply i) measurable_const))
    |>.inter (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      MeasurableSet.iInter fun _ ↦
        measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)))
    |>.inter (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦
        (MeasurableSet.iInter fun h1 ↦
          measurableSet_lt measurable_const (measurable_pi_apply (⟨M + i ^ 2 - 1, h1⟩ : Fin k)))
        |>.inter (MeasurableSet.iInter fun h2 ↦
          measurableSet_lt (measurable_pi_apply (⟨k - (M + i ^ 2), h2⟩ : Fin k)) measurable_const)))
    |>.inter (MeasurableSet.iInter fun i ↦
      measurableSet_le measurable_const (measurable_const.mul (measurable_pi_apply i)))

/-! ### Ford Lemma 4.9 Exceptional-Set Volume Bound -/

private lemma volume_exceptionalLower_eq_zero {k M i : ℕ} {vTilde C : ℝ}
    (hM : 1 ≤ M) (hi : 1 ≤ i) (hle : M + i ^ 2 ≤ k) (hv : 0 < vTilde) :
    volume (exceptionalLower k vTilde C (M + i ^ 2) i) = 0 := by
  have hlt : M + i ^ 2 - 1 < k := by omega
  have hge : i ≤ M + i ^ 2 - 1 := by
    have : i + 1 ≤ M + i ^ 2 := by nlinarith
    omega
  by_cases heq : i = M + i ^ 2 - 1
  · refine measure_mono_null
      (t := {ξ : Fin k → ℝ | LinearMap.proj (R := ℝ) (⟨M + i ^ 2 - 1, hlt⟩ : Fin k) ξ =
        (i : ℝ) / vTilde}) ?_ ?_
    · intro ξ hξ
      rw [mem_exceptionalLower_iff] at hξ
      have hhi : ξ ⟨M + i ^ 2 - 1, hlt⟩ ≤ (i : ℝ) / vTilde := hξ.2 hlt
      have hlo : (((M + i ^ 2 - 1 : ℕ) : ℝ)) / vTilde ≤ ξ ⟨M + i ^ 2 - 1, hlt⟩ := by
        have := (mem_smirnovRegion_iff.mp (mem_strongBarrierRegion_iff.mp hξ.1).1).2.2.2
          ⟨M + i ^ 2 - 1, hlt⟩
        simpa [add_sub_cancel_right] using this
      have hlo' : (i : ℝ) / vTilde ≤ ξ ⟨M + i ^ 2 - 1, hlt⟩ := by
        have hcast : (i : ℝ) = ((M + i ^ 2 - 1 : ℕ) : ℝ) := by exact_mod_cast heq
        rwa [hcast]
      exact le_antisymm hhi hlo'
    · exact volume_ker_translate_eq_zero (LinearMap.proj ⟨M + i ^ 2 - 1, hlt⟩)
        (Pi.single ⟨M + i ^ 2 - 1, hlt⟩ 1) (by simp) ((i : ℝ) / vTilde)
  · have hstrict : i < M + i ^ 2 - 1 := lt_of_le_of_ne hge heq
    have hempty : exceptionalLower k vTilde C (M + i ^ 2) i = ∅ := by
      ext ξ
      simp only [mem_exceptionalLower_iff, mem_empty_iff_false, iff_false, not_and]
      intro hξ hle_xi
      have hhi : ξ ⟨M + i ^ 2 - 1, hlt⟩ ≤ (i : ℝ) / vTilde := hle_xi hlt
      have hlo : (((M + i ^ 2 - 1 : ℕ) : ℝ)) / vTilde ≤ ξ ⟨M + i ^ 2 - 1, hlt⟩ := by
        have := (mem_smirnovRegion_iff.mp (mem_strongBarrierRegion_iff.mp hξ).1).2.2.2
          ⟨M + i ^ 2 - 1, hlt⟩
        simpa [add_sub_cancel_right] using this
      have hcast : (i : ℝ) < ((M + i ^ 2 - 1 : ℕ) : ℝ) := by exact_mod_cast hstrict
      have hdiv : (i : ℝ) / vTilde < ((M + i ^ 2 - 1 : ℕ) : ℝ) / vTilde :=
        div_lt_div_of_pos_right hcast hv
      linarith
    rw [hempty, measure_empty]

private lemma factorial_add_le_mul_pow (r a : ℕ) :
    (r + a).factorial ≤ r.factorial * (r + a) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : (r + (a + 1)).factorial = (r + a + 1) * (r + a).factorial := by
      rw [show r + (a + 1) = (r + a) + 1 by omega, Nat.factorial_succ]
    rw [h1]
    calc (r + a + 1) * (r + a).factorial
        ≤ (r + a + 1) * (r.factorial * (r + a) ^ a) := Nat.mul_le_mul_left _ ih
      _ ≤ (r + a + 1) * (r.factorial * (r + (a + 1)) ^ a) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) a))
      _ = r.factorial * (r + (a + 1)) ^ (a + 1) := by
          rw [pow_succ, show r + (a + 1) = r + a + 1 by omega]; ring

private lemma pow_div_factorial_le_exp_pow {b : ℝ} (hb : 0 ≤ b) {a : ℕ} (ha : 1 ≤ a) :
    b ^ a / (a.factorial : ℝ) ≤ (Real.exp 1 * b / (a : ℝ)) ^ a := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hst : (a : ℝ) ^ a / (a.factorial : ℝ) ≤ (Real.exp 1) ^ a := by
    have h := Real.pow_div_factorial_le_exp (a : ℝ) (Nat.cast_nonneg a) a
    rwa [show Real.exp (a : ℝ) = (Real.exp 1) ^ a by
      rw [← Real.exp_nat_mul, mul_one]] at h
  have hfac_lb : (a : ℝ) ^ a ≤ (Real.exp 1) ^ a * (a.factorial : ℝ) :=
    (div_le_iff₀ (by positivity)).mp hst
  have hinv : (1 : ℝ) / (a.factorial : ℝ) ≤ (Real.exp 1 / (a : ℝ)) ^ a := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    linarith
  calc b ^ a / (a.factorial : ℝ)
      = b ^ a * (1 / (a.factorial : ℝ)) := by ring
    _ ≤ b ^ a * (Real.exp 1 / (a : ℝ)) ^ a :=
        mul_le_mul_of_nonneg_left hinv (pow_nonneg hb a)
    _ = (Real.exp 1 * b / (a : ℝ)) ^ a := by
        rw [← mul_pow]; congr 1; ring

private lemma integral_one_sub_pow_eq (c : ℝ) (a : ℕ) (ha : 1 ≤ a) :
    ∫ s in c..1, (1 - s) ^ (a - 1) = (1 - c) ^ a / (a : ℝ) := by
  have hsub := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (a - 1)) (1 : ℝ)
    (a := c) (b := 1)
  rw [sub_self, integral_pow] at hsub
  have ha1 : a - 1 + 1 = a := by omega
  have ha1_cast : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by exact_mod_cast ha1
  rw [ha1, ha1_cast, zero_pow (by omega), sub_zero] at hsub
  exact hsub

private lemma volume_smirnovRegion_le_inv_factorial (k : ℕ) (u v : ℝ) :
    volume (smirnovRegion k u v) ≤ ENNReal.ofReal (1 / (k.factorial : ℝ)) := by
  have hfin : volume (smirnovRegion k u v) ≠ ⊤ := volume_smirnovRegion_ne_top k u v
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  have h1 : smirnovProb k u v ≤ 1 := smirnovProb_le_one k u v
  rw [smirnovProb_eq_factorial_mul_volume] at h1
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k.factorial : ℝ))]
  linarith

private lemma volume_exceptionalUpper_le {k a b : ℕ} {vTilde C : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hak : a ≤ k) (hkv : (k : ℝ) ≤ vTilde) :
    (volume (exceptionalUpper k vTilde C a b)).toReal ≤
      Real.exp 1 * ((a : ℝ) + 1) * (Real.exp 1 * (b : ℝ) / (a : ℝ)) ^ a *
        (volume (smirnovRegion k 1 vTilde)).toReal := by
  have hk1 : 1 ≤ k := le_trans ha hak
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hv_pos : 0 < vTilde := lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos m)) hkv
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  let idx : Fin (m + 1) := ⟨m + 1 - a, by omega⟩
  have hidx_val : idx.1 = m + 1 - a := rfl
  have hm_sub_idx : m - idx.1 = a - 1 := by omega
  have hsub : exceptionalUpper (m + 1) vTilde C a b ⊆
      smirnovRegion (m + 1) 1 vTilde ∩
        {ξ : Fin (m + 1) → ℝ | ξ idx ∈ Ici (1 - (b : ℝ) / vTilde)} := by
    intro ξ hξ
    rw [mem_exceptionalUpper_iff] at hξ
    exact ⟨(mem_strongBarrierRegion_iff.mp hξ.1).1, hξ.2 idx.2⟩
  have hslice := volume_smirnovRegion_inter_coord idx hv_pos
    (I := Ici (1 - (b : ℝ) / vTilde)) measurableSet_Ici
  have hw_ge1 : 1 ≤ vTilde - ((m + 1 : ℕ) : ℝ) + 1 := by linarith
  have hvol_lb : (vTilde - ((m + 1 : ℕ) : ℝ) + 1) / (vTilde * ((m + 1).factorial : ℝ)) ≤
      (volume (smirnovRegion (m + 1) 1 vTilde)).toReal := by
    have h1 := (smirnovProb_one_asymp (Nat.succ_pos m) hkv).1
    rw [smirnovProb_eq_factorial_mul_volume] at h1
    rw [div_mul_eq_div_div, div_le_iff₀ (by positivity : (0 : ℝ) < ((m + 1).factorial : ℝ))]
    simpa [mul_comm] using h1
  set r : ℕ := idx.1
  have hra : r + a = m + 1 := by dsimp only [r, idx]; omega
  have hfac_m1 : ((m + 1).factorial : ℝ) ≤ (r.factorial : ℝ) * vTilde ^ a := by
    have hnat : (m + 1).factorial ≤ r.factorial * (m + 1) ^ a := by
      rw [← hra]; exact factorial_add_le_mul_pow r a
    calc ((m + 1).factorial : ℝ)
        ≤ (r.factorial : ℝ) * (((m + 1 : ℕ) : ℝ)) ^ a := by exact_mod_cast hnat
      _ ≤ (r.factorial : ℝ) * vTilde ^ a :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hkv a) (by positivity)
  have hα_bound : ∀ s ∈ Ici (1 - (b : ℝ) / vTilde) ∩ Ioo ((r : ℝ) / vTilde) 1,
      ENNReal.ofReal (s ^ r * (1 - s) ^ (m - r)) *
        volume (smirnovRegion r 1 (vTilde * s)) *
        volume (smirnovRegion (m - r) (vTilde * s - (r : ℝ)) (vTilde * (1 - s))) ≤
      ENNReal.ofReal
        ((Real.exp 1 * ((a : ℝ) + 1) * ((vTilde - ((m + 1 : ℕ) : ℝ) + 1) / vTilde) /
          ((r.factorial : ℝ) * ((a - 1).factorial : ℝ))) * (1 - s) ^ (a - 1)) := by
    intro s ⟨_, hs_lo, hs_hi⟩
    have hs_pos : 0 < s := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg r) hv_pos.le) hs_lo
    have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_hi
    have hβ : volume (smirnovRegion (m - r) (vTilde * s - (r : ℝ)) (vTilde * (1 - s))) ≤
        ENNReal.ofReal (1 / ((a - 1).factorial : ℝ)) := by
      rw [← hm_sub_idx]
      exact volume_smirnovRegion_le_inv_factorial (m - r) (vTilde * s - (r : ℝ))
        (vTilde * (1 - s))
    have hα_real : s ^ r * (volume (smirnovRegion r 1 (vTilde * s))).toReal ≤
        Real.exp 1 * ((a : ℝ) + 1) * ((vTilde - ((m + 1 : ℕ) : ℝ) + 1) / vTilde) /
          (r.factorial : ℝ) := by
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · have hvol0 : (volume (smirnovRegion r 1 (vTilde * s))).toReal = 1 := by
          have := smirnovProb_eq_factorial_mul_volume r 1 (vTilde * s)
          rw [hr0, smirnovProb_zero, Nat.factorial_zero, Nat.cast_one, one_mul] at this
          rw [hr0]; exact this.symm
        rw [hvol0, hr0, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
        have h1_le_e : (1 : ℝ) ≤ Real.exp 1 := by
          linarith [Real.add_one_le_exp (1 : ℝ)]
        have h1_le_rat : (1 : ℝ) ≤ ((a : ℝ) + 1) * ((vTilde - ((m + 1 : ℕ) : ℝ) + 1) / vTilde) := by
          have hm1_eq : ((m + 1 : ℕ) : ℝ) = (a : ℝ) := by
            have : a = m + 1 := by omega
            exact_mod_cast this.symm
          rw [hm1_eq, mul_div_assoc', one_le_div hv_pos]
          nlinarith
        nlinarith
      · have hvs_ge : (r : ℝ) ≤ vTilde * s := by
          have := (div_lt_iff₀ hv_pos).mp hs_lo; linarith
        have hvs_pos : 0 < vTilde * s := mul_pos hv_pos hs_pos
        have hdan := smirnovProb_one_eq hr_pos hvs_ge
        rw [smirnovProb_eq_factorial_mul_volume] at hdan
        have hvol_r : (volume (smirnovRegion r 1 (vTilde * s))).toReal =
            ((vTilde * s - (r : ℝ) + 1) / (vTilde * s)) *
              (1 + 1 / (vTilde * s)) ^ (r - 1) / (r.factorial : ℝ) := by
          have hrf : (r.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hrf] at hdan ⊢
          linarith
        rw [hvol_r]
        have hpow_alg : s ^ r * (((vTilde * s - (r : ℝ) + 1) / (vTilde * s)) *
            (1 + 1 / (vTilde * s)) ^ (r - 1)) =
            ((vTilde * s - (r : ℝ) + 1) / vTilde) * (s + 1 / vTilde) ^ (r - 1) := by
          have hsr : s ^ r = s * s ^ (r - 1) := by
            conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
          rw [hsr]
          have h1 : s ^ (r - 1) * (1 + 1 / (vTilde * s)) ^ (r - 1) =
              (s + 1 / vTilde) ^ (r - 1) := by
            rw [← mul_pow]; congr 1; field_simp [hv_pos.ne', hs_pos.ne']
          calc s * s ^ (r - 1) * (((vTilde * s - (r : ℝ) + 1) / (vTilde * s)) *
                  (1 + 1 / (vTilde * s)) ^ (r - 1))
              = (s * ((vTilde * s - (r : ℝ) + 1) / (vTilde * s))) *
                  (s ^ (r - 1) * (1 + 1 / (vTilde * s)) ^ (r - 1)) := by ring
            _ = ((vTilde * s - (r : ℝ) + 1) / vTilde) * (s + 1 / vTilde) ^ (r - 1) := by
                  rw [h1]; congr 1; field_simp [hv_pos.ne', hs_pos.ne']
        have hnum_le : vTilde * s - (r : ℝ) + 1 ≤
            ((a : ℝ) + 1) * (vTilde - ((m + 1 : ℕ) : ℝ) + 1) := by
          have hcast : (r : ℝ) + (a : ℝ) = ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hra
          have hvs_lt : vTilde * s ≤ vTilde := by nlinarith
          nlinarith
        have hpow_le_e : (s + 1 / vTilde) ^ (r - 1) ≤ Real.exp 1 := by
          have hbase : s + 1 / vTilde ≤ Real.exp (1 / vTilde) := by
            calc s + 1 / vTilde ≤ 1 + 1 / vTilde := by linarith
              _ = 1 / vTilde + 1 := by ring
              _ ≤ Real.exp (1 / vTilde) := Real.add_one_le_exp _
          calc (s + 1 / vTilde) ^ (r - 1)
              ≤ (Real.exp (1 / vTilde)) ^ (r - 1) :=
                pow_le_pow_left₀ (by positivity) hbase (r - 1)
            _ = Real.exp (((r - 1 : ℕ) : ℝ) * (1 / vTilde)) := (Real.exp_nat_mul _ _).symm
            _ ≤ Real.exp 1 := by
                apply Real.exp_le_exp.mpr
                rw [mul_one_div, div_le_one hv_pos]
                have hr1 : ((r - 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
                  exact_mod_cast (show r - 1 ≤ m + 1 by omega)
                linarith
        have hprod : ((vTilde * s - (r : ℝ) + 1) / vTilde) * (s + 1 / vTilde) ^ (r - 1) ≤
            Real.exp 1 * ((a : ℝ) + 1) * ((vTilde - ((m + 1 : ℕ) : ℝ) + 1) / vTilde) := by
          have h1 : (vTilde * s - (r : ℝ) + 1) / vTilde ≤
              ((a : ℝ) + 1) * ((vTilde - ((m + 1 : ℕ) : ℝ) + 1) / vTilde) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hnum_le hv_pos.le
          have h2 : 0 ≤ (vTilde * s - (r : ℝ) + 1) / vTilde := by
            apply div_nonneg _ hv_pos.le; linarith
          calc ((vTilde * s - (r : ℝ) + 1) / vTilde) * (s + 1 / vTilde) ^ (r - 1)
              ≤ (((a : ℝ) + 1) * ((vTilde - ((m + 1 : ℕ) : ℝ) + 1) / vTilde)) * Real.exp 1 :=
                mul_le_mul h1 hpow_le_e (by positivity) (by positivity)
            _ = _ := by ring
        calc s ^ r * (((vTilde * s - (r : ℝ) + 1) / (vTilde * s)) *
                (1 + 1 / (vTilde * s)) ^ (r - 1) / (r.factorial : ℝ))
            = (s ^ r * (((vTilde * s - (r : ℝ) + 1) / (vTilde * s)) *
                (1 + 1 / (vTilde * s)) ^ (r - 1))) / (r.factorial : ℝ) := by ring
          _ = (((vTilde * s - (r : ℝ) + 1) / vTilde) * (s + 1 / vTilde) ^ (r - 1)) /
                (r.factorial : ℝ) := by rw [hpow_alg]
          _ ≤ Real.exp 1 * ((a : ℝ) + 1) * ((vTilde - ((m + 1 : ℕ) : ℝ) + 1) / vTilde) /
                (r.factorial : ℝ) := div_le_div_of_nonneg_right hprod (by positivity)
    have hα_enn : volume (smirnovRegion r 1 (vTilde * s)) =
        ENNReal.ofReal (volume (smirnovRegion r 1 (vTilde * s))).toReal :=
      (ENNReal.ofReal_toReal (volume_smirnovRegion_ne_top _ _ _)).symm
    calc ENNReal.ofReal (s ^ r * (1 - s) ^ (m - r)) *
            volume (smirnovRegion r 1 (vTilde * s)) *
            volume (smirnovRegion (m - r) (vTilde * s - (r : ℝ)) (vTilde * (1 - s)))
        ≤ ENNReal.ofReal (s ^ r * (1 - s) ^ (m - r)) *
            ENNReal.ofReal (volume (smirnovRegion r 1 (vTilde * s))).toReal *
            ENNReal.ofReal (1 / ((a - 1).factorial : ℝ)) := by
          rw [← hα_enn]; exact mul_le_mul_right hβ _
      _ = ENNReal.ofReal (s ^ r * (volume (smirnovRegion r 1 (vTilde * s))).toReal *
            (1 / ((a - 1).factorial : ℝ)) * (1 - s) ^ (a - 1)) := by
          rw [hm_sub_idx, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal
            ((Real.exp 1 * ((a : ℝ) + 1) * ((vTilde - ((m + 1 : ℕ) : ℝ) + 1) / vTilde) /
              ((r.factorial : ℝ) * ((a - 1).factorial : ℝ))) * (1 - s) ^ (a - 1)) := by
          apply ENNReal.ofReal_le_ofReal
          have hstep := mul_le_mul_of_nonneg_right hα_real
            (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((a - 1).factorial : ℝ))
              (pow_nonneg h1s_pos.le (a - 1)))
          calc s ^ r * (volume (smirnovRegion r 1 (vTilde * s))).toReal *
                  (1 / ((a - 1).factorial : ℝ)) * (1 - s) ^ (a - 1)
              = s ^ r * (volume (smirnovRegion r 1 (vTilde * s))).toReal *
                  ((1 / ((a - 1).factorial : ℝ)) * (1 - s) ^ (a - 1)) := by ring
            _ ≤ (Real.exp 1 * ((a : ℝ) + 1) * ((vTilde - ((m + 1 : ℕ) : ℝ) + 1) / vTilde) /
                  (r.factorial : ℝ)) *
                  ((1 / ((a - 1).factorial : ℝ)) * (1 - s) ^ (a - 1)) := hstep
            _ = _ := by ring
  let C_const : ℝ :=
    Real.exp 1 * ((a : ℝ) + 1) * ((vTilde - ((m + 1 : ℕ) : ℝ) + 1) / vTilde) /
      ((r.factorial : ℝ) * ((a - 1).factorial : ℝ))
  have hC_nonneg : 0 ≤ C_const := by dsimp only [C_const]; positivity
  have hdom_sub : Ici (1 - (b : ℝ) / vTilde) ∩ Ioo ((r : ℝ) / vTilde) 1 ⊆
      Ioc (1 - (b : ℝ) / vTilde) 1 ∪ {1 - (b : ℝ) / vTilde} := by
    intro s ⟨hs1, _, hs2⟩
    rcases eq_or_lt_of_le hs1 with rfl | hlt
    · exact Or.inr rfl
    · exact Or.inl ⟨hlt, hs2.le⟩
  have hvol_le : volume (exceptionalUpper (m + 1) vTilde C a b) ≤
      ENNReal.ofReal (C_const * ((b : ℝ) / vTilde) ^ a / (a : ℝ)) := by
    have h1 : volume (exceptionalUpper (m + 1) vTilde C a b) ≤
        ∫⁻ s in Ici (1 - (b : ℝ) / vTilde) ∩ Ioo ((r : ℝ) / vTilde) 1,
          ENNReal.ofReal (C_const * (1 - s) ^ (a - 1)) := by
      calc volume (exceptionalUpper (m + 1) vTilde C a b)
          ≤ volume (smirnovRegion (m + 1) 1 vTilde ∩
              {ξ : Fin (m + 1) → ℝ | ξ idx ∈ Ici (1 - (b : ℝ) / vTilde)}) := measure_mono hsub
        _ = ∫⁻ s in Ici (1 - (b : ℝ) / vTilde) ∩ Ioo ((r : ℝ) / vTilde) 1,
              ENNReal.ofReal (s ^ r * (1 - s) ^ (m - r)) *
                volume (smirnovRegion r 1 (vTilde * s)) *
                volume (smirnovRegion (m - r) (vTilde * s - (r : ℝ)) (vTilde * (1 - s))) := hslice
        _ ≤ ∫⁻ s in Ici (1 - (b : ℝ) / vTilde) ∩ Ioo ((r : ℝ) / vTilde) 1,
              ENNReal.ofReal (C_const * (1 - s) ^ (a - 1)) :=
              setLIntegral_mono_ae' (measurableSet_Ici.inter measurableSet_Ioo)
                (ae_of_all _ fun s hs ↦ hα_bound s hs)
    have h2 : ∫⁻ s in Ici (1 - (b : ℝ) / vTilde) ∩ Ioo ((r : ℝ) / vTilde) 1,
          ENNReal.ofReal (C_const * (1 - s) ^ (a - 1)) ≤
        ∫⁻ s in Ioc (1 - (b : ℝ) / vTilde) 1,
          ENNReal.ofReal (C_const * (1 - s) ^ (a - 1)) := by
      calc ∫⁻ s in Ici (1 - (b : ℝ) / vTilde) ∩ Ioo ((r : ℝ) / vTilde) 1,
              ENNReal.ofReal (C_const * (1 - s) ^ (a - 1))
          ≤ ∫⁻ s in Ioc (1 - (b : ℝ) / vTilde) 1 ∪ {1 - (b : ℝ) / vTilde},
              ENNReal.ofReal (C_const * (1 - s) ^ (a - 1)) :=
            lintegral_mono_set hdom_sub
        _ ≤ (∫⁻ s in Ioc (1 - (b : ℝ) / vTilde) 1,
              ENNReal.ofReal (C_const * (1 - s) ^ (a - 1))) +
            (∫⁻ s in ({1 - (b : ℝ) / vTilde} : Set ℝ),
              ENNReal.ofReal (C_const * (1 - s) ^ (a - 1))) :=
            lintegral_union_le _ _ _
        _ = ∫⁻ s in Ioc (1 - (b : ℝ) / vTilde) 1,
              ENNReal.ofReal (C_const * (1 - s) ^ (a - 1)) := by
            simp
    have hcont : ContinuousOn (fun s : ℝ ↦ C_const * (1 - s) ^ (a - 1))
        (Icc (1 - (b : ℝ) / vTilde) 1) := by fun_prop
    have hint_eq : ∫⁻ s in Ioc (1 - (b : ℝ) / vTilde) 1,
          ENNReal.ofReal (C_const * (1 - s) ^ (a - 1)) =
        ENNReal.ofReal (∫ s in (1 - (b : ℝ) / vTilde)..1, C_const * (1 - s) ^ (a - 1)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦
          mul_nonneg hC_nonneg (pow_nonneg (sub_nonneg.mpr hs.2) _))),
        intervalIntegral.integral_of_le (by linarith [div_nonneg hb_pos.le hv_pos.le])]
    have heval : ∫ s in (1 - (b : ℝ) / vTilde)..1, C_const * (1 - s) ^ (a - 1) =
        C_const * ((b : ℝ) / vTilde) ^ a / (a : ℝ) := by
      rw [intervalIntegral.integral_const_mul,
        integral_one_sub_pow_eq (1 - (b : ℝ) / vTilde) a ha]
      ring
    exact (h1.trans h2).trans_eq (by rw [hint_eq, heval])
  have htoReal : (volume (exceptionalUpper (m + 1) vTilde C a b)).toReal ≤
      C_const * ((b : ℝ) / vTilde) ^ a / (a : ℝ) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  have hfac_a : ((a - 1).factorial : ℝ) * (a : ℝ) = (a.factorial : ℝ) := by
    have hnat : a.factorial = a * (a - 1).factorial := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, Nat.factorial_succ]
      rw [Nat.sub_add_cancel ha]
    have : (a.factorial : ℝ) = (a : ℝ) * ((a - 1).factorial : ℝ) := by exact_mod_cast hnat
    linarith
  have hinv_fac : (1 : ℝ) / ((r.factorial : ℝ) * vTilde ^ a) ≤
      1 / ((m + 1).factorial : ℝ) :=
    one_div_le_one_div_of_le (by positivity) hfac_m1
  calc (volume (exceptionalUpper (m + 1) vTilde C a b)).toReal
      ≤ C_const * ((b : ℝ) / vTilde) ^ a / (a : ℝ) := htoReal
    _ = Real.exp 1 * ((a : ℝ) + 1) * ((vTilde - ((m + 1 : ℕ) : ℝ) + 1) / vTilde) *
          ((b : ℝ) ^ a / (a.factorial : ℝ)) * (1 / ((r.factorial : ℝ) * vTilde ^ a)) := by
        dsimp only [C_const]
        rw [div_pow, ← hfac_a]
        field_simp [hv_pos.ne', ha_pos.ne', (Nat.factorial_pos r).ne',
          (Nat.factorial_pos (a - 1)).ne']
    _ ≤ Real.exp 1 * ((a : ℝ) + 1) * ((vTilde - ((m + 1 : ℕ) : ℝ) + 1) / vTilde) *
          ((Real.exp 1 * (b : ℝ) / (a : ℝ)) ^ a) * (1 / ((m + 1).factorial : ℝ)) := by
        have h1 : (b : ℝ) ^ a / (a.factorial : ℝ) ≤ (Real.exp 1 * (b : ℝ) / (a : ℝ)) ^ a :=
          pow_div_factorial_le_exp_pow hb_pos.le ha
        have h2 := mul_le_mul h1 hinv_fac (by positivity) (by positivity)
        have h3 := mul_le_mul_of_nonneg_left h2
          (show 0 ≤ Real.exp 1 * ((a : ℝ) + 1) * ((vTilde - ((m + 1 : ℕ) : ℝ) + 1) / vTilde) by
            positivity)
        linarith
    _ = Real.exp 1 * ((a : ℝ) + 1) * (Real.exp 1 * (b : ℝ) / (a : ℝ)) ^ a *
          ((vTilde - ((m + 1 : ℕ) : ℝ) + 1) / (vTilde * ((m + 1).factorial : ℝ))) := by ring
    _ ≤ Real.exp 1 * ((a : ℝ) + 1) * (Real.exp 1 * (b : ℝ) / (a : ℝ)) ^ a *
          (volume (smirnovRegion (m + 1) 1 vTilde)).toReal :=
        mul_le_mul_of_nonneg_left hvol_lb (by positivity)

private lemma nat_add_one_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    linarith

private lemma sum_Icc_half_pow_le_one (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ i ≤ 1 := by
  have heq : ∑ i ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ i = 1 - (1 / 2 : ℝ) ^ N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) from by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih, pow_succ]
      ring
  rw [heq]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]

/-- **Ford's Lemma 4.9 exceptional-set bound** (sharper `C`-independent form): there exists an
absolute constant `K₁ > 0` such that for all `C : ℝ`, `M ≥ 1`, `M + 1 ≤ k`, and `k ≤ ṽ`,
`∑_{1 ≤ i ≤ √(k - M)} (Vol(V₁(M + i², i)) + Vol(V₂(M + i², i))) ≤ (K₁ / 2^M) Vol(S_k(1, ṽ))`. -/
theorem exists_exceptional_volume_sum_le_pow :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ {M k : ℕ} {vTilde C : ℝ}, 1 ≤ M → M + 1 ≤ k → (k : ℝ) ≤ vTilde →
      ∑ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)),
        ((volume (exceptionalLower k vTilde C (M + i ^ 2) i)).toReal +
         (volume (exceptionalUpper k vTilde C (M + i ^ 2) i)).toReal) ≤
        (K₁ / (2 : ℝ) ^ M) * (volume (smirnovRegion k 1 vTilde)).toReal := by
  refine ⟨Real.exp 1 + 15 * (2 : ℝ) ^ 64, by positivity, fun {M k} {vTilde C} hM hMk hkv ↦ ?_⟩
  have hv_pos : 0 < vTilde := lt_of_lt_of_le (by exact_mod_cast (show 0 < k by omega)) hkv
  set V : ℝ := (volume (smirnovRegion k 1 vTilde)).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  have hterm : ∀ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)),
      (volume (exceptionalLower k vTilde C (M + i ^ 2) i)).toReal +
        (volume (exceptionalUpper k vTilde C (M + i ^ 2) i)).toReal ≤
        ((if i ≤ 15 then (2 : ℝ) ^ 64 / (2 : ℝ) ^ M else 0) +
          (Real.exp 1 / (2 : ℝ) ^ M) * (1 / 2 : ℝ) ^ i) * V := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hisq : i ^ 2 ≤ k - M := by
      have h := Nat.le_sqrt.mp (Finset.mem_Icc.mp hi).2
      simpa [sq] using h
    have hMik : M + i ^ 2 ≤ k := by omega
    rw [volume_exceptionalLower_eq_zero hM hi1 hMik hv_pos, ENNReal.toReal_zero, zero_add]
    by_cases hsmall : M < 64 ∧ i ≤ 15
    · have hsub : exceptionalUpper k vTilde C (M + i ^ 2) i ⊆ smirnovRegion k 1 vTilde :=
        fun _ hξ ↦ (mem_strongBarrierRegion_iff.mp (mem_exceptionalUpper_iff.mp hξ).1).1
      have hleV : (volume (exceptionalUpper k vTilde C (M + i ^ 2) i)).toReal ≤ V :=
        ENNReal.toReal_mono (volume_smirnovRegion_ne_top _ _ _) (measure_mono hsub)
      have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ 64 / (2 : ℝ) ^ M := by
        rw [one_le_div (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hcoeff : (1 : ℝ) ≤ (if i ≤ 15 then (2 : ℝ) ^ 64 / (2 : ℝ) ^ M else 0) +
          (Real.exp 1 / (2 : ℝ) ^ M) * (1 / 2 : ℝ) ^ i := by
        simp only [hsmall.2, ↓reduceIte]
        linarith [show (0 : ℝ) ≤ (Real.exp 1 / (2 : ℝ) ^ M) * (1 / 2 : ℝ) ^ i by positivity]
      calc (volume (exceptionalUpper k vTilde C (M + i ^ 2) i)).toReal
          ≤ 1 * V := by simpa using hleV
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hV_nonneg
    · have h16 : 16 * i ≤ M + i ^ 2 := by
        by_cases hM64 : 64 ≤ M
        · zify; nlinarith [sq_nonneg ((i : ℤ) - 8)]
        · have hi16 : 16 ≤ i := by omega
          nlinarith
      set a : ℕ := M + i ^ 2
      have ha1 : 1 ≤ a := by omega
      have hup := volume_exceptionalUpper_le (C := C) ha1 hi1 hMik hkv
      have hbase : Real.exp 1 * (i : ℝ) / (a : ℝ) ≤ 1 / 4 := by
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have ha16 : 16 * (i : ℝ) ≤ (a : ℝ) := by exact_mod_cast h16
        rw [div_le_div_iff₀ (by exact_mod_cast ha1) (by norm_num)]
        nlinarith [show (0 : ℝ) ≤ (i : ℝ) by positivity]
      have hpow4 : ((a : ℝ) + 1) * (Real.exp 1 * (i : ℝ) / (a : ℝ)) ^ a ≤
          (1 / 2 : ℝ) ^ M * (1 / 2 : ℝ) ^ i := by
        calc ((a : ℝ) + 1) * (Real.exp 1 * (i : ℝ) / (a : ℝ)) ^ a
            ≤ (2 : ℝ) ^ a * (1 / 4 : ℝ) ^ a :=
              mul_le_mul (nat_add_one_le_two_pow a)
                (pow_le_pow_left₀ (by positivity) hbase a) (by positivity) (by positivity)
          _ = (1 / 2 : ℝ) ^ a := by rw [← mul_pow]; norm_num
          _ = (1 / 2 : ℝ) ^ M * (1 / 2 : ℝ) ^ (i ^ 2) := by rw [← pow_add]
          _ ≤ (1 / 2 : ℝ) ^ M * (1 / 2 : ℝ) ^ i :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith))
                (by positivity)
      have hmain : Real.exp 1 * ((a : ℝ) + 1) * (Real.exp 1 * (i : ℝ) / (a : ℝ)) ^ a ≤
          (Real.exp 1 / (2 : ℝ) ^ M) * (1 / 2 : ℝ) ^ i := by
        calc Real.exp 1 * ((a : ℝ) + 1) * (Real.exp 1 * (i : ℝ) / (a : ℝ)) ^ a
            = Real.exp 1 * (((a : ℝ) + 1) * (Real.exp 1 * (i : ℝ) / (a : ℝ)) ^ a) := by ring
          _ ≤ Real.exp 1 * ((1 / 2 : ℝ) ^ M * (1 / 2 : ℝ) ^ i) :=
              mul_le_mul_of_nonneg_left hpow4 (Real.exp_pos 1).le
          _ = (Real.exp 1 / (2 : ℝ) ^ M) * (1 / 2 : ℝ) ^ i := by
              rw [one_div, inv_pow]; ring
      have hif_nonneg : 0 ≤ (if i ≤ 15 then (2 : ℝ) ^ 64 / (2 : ℝ) ^ M else 0) := by
        split_ifs <;> positivity
      calc (volume (exceptionalUpper k vTilde C a i)).toReal
          ≤ Real.exp 1 * ((a : ℝ) + 1) * (Real.exp 1 * (i : ℝ) / (a : ℝ)) ^ a * V := hup
        _ ≤ ((Real.exp 1 / (2 : ℝ) ^ M) * (1 / 2 : ℝ) ^ i) * V :=
            mul_le_mul_of_nonneg_right hmain hV_nonneg
        _ ≤ ((if i ≤ 15 then (2 : ℝ) ^ 64 / (2 : ℝ) ^ M else 0) +
              (Real.exp 1 / (2 : ℝ) ^ M) * (1 / 2 : ℝ) ^ i) * V :=
            mul_le_mul_of_nonneg_right (by linarith) hV_nonneg
  have hsum1 : ∑ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)),
      (if i ≤ 15 then (2 : ℝ) ^ 64 / (2 : ℝ) ^ M else 0) ≤
      15 * (2 : ℝ) ^ 64 / (2 : ℝ) ^ M := by
    calc ∑ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)),
            (if i ≤ 15 then (2 : ℝ) ^ 64 / (2 : ℝ) ^ M else 0)
        = ∑ _i ∈ (Finset.Icc 1 (Nat.sqrt (k - M))).filter (· ≤ 15),
            ((2 : ℝ) ^ 64 / (2 : ℝ) ^ M) := by rw [Finset.sum_filter]
      _ ≤ ∑ _i ∈ Finset.Icc 1 15, ((2 : ℝ) ^ 64 / (2 : ℝ) ^ M) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
          intro i hi
          rw [Finset.mem_filter, Finset.mem_Icc] at hi
          exact Finset.mem_Icc.mpr ⟨hi.1.1, hi.2⟩
      _ = 15 * (2 : ℝ) ^ 64 / (2 : ℝ) ^ M := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; norm_num; ring
  have hsum2 : ∑ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)),
      (Real.exp 1 / (2 : ℝ) ^ M) * (1 / 2 : ℝ) ^ i ≤ Real.exp 1 / (2 : ℝ) ^ M := by
    rw [← Finset.mul_sum]
    calc (Real.exp 1 / (2 : ℝ) ^ M) * ∑ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)), (1 / 2 : ℝ) ^ i
        ≤ (Real.exp 1 / (2 : ℝ) ^ M) * 1 :=
          mul_le_mul_of_nonneg_left (sum_Icc_half_pow_le_one _) (by positivity)
      _ = Real.exp 1 / (2 : ℝ) ^ M := mul_one _
  calc ∑ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)),
          ((volume (exceptionalLower k vTilde C (M + i ^ 2) i)).toReal +
           (volume (exceptionalUpper k vTilde C (M + i ^ 2) i)).toReal)
      ≤ ∑ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)),
          (((if i ≤ 15 then (2 : ℝ) ^ 64 / (2 : ℝ) ^ M else 0) +
            (Real.exp 1 / (2 : ℝ) ^ M) * (1 / 2 : ℝ) ^ i) * V) :=
        Finset.sum_le_sum hterm
    _ = ((∑ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)),
            (if i ≤ 15 then (2 : ℝ) ^ 64 / (2 : ℝ) ^ M else 0)) +
          ∑ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)),
            (Real.exp 1 / (2 : ℝ) ^ M) * (1 / 2 : ℝ) ^ i) * V := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
    _ ≤ (15 * (2 : ℝ) ^ 64 / (2 : ℝ) ^ M + Real.exp 1 / (2 : ℝ) ^ M) * V :=
        mul_le_mul_of_nonneg_right (add_le_add hsum1 hsum2) hV_nonneg
    _ = ((Real.exp 1 + 15 * (2 : ℝ) ^ 64) / (2 : ℝ) ^ M) * V := by ring

/-- **Ford's Lemma 4.9 exceptional-set bound** (eq. (7.22) / `\label{ihatethis2}`): there exists an
absolute constant `K₁ > 0` such that for all `C > 1`, `M ≥ 1`, `M + 1 ≤ k`, and `k ≤ ṽ`,
`∑_{1 ≤ i ≤ √(k - M)} (Vol(V₁(M + i², i)) + Vol(V₂(M + i², i))) ≤ (K₁ C / 2^M) Vol(S_k(1, ṽ))`. -/
theorem exists_exceptional_volume_sum_le :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ {M k : ℕ} {vTilde C : ℝ},
      1 < C → 1 ≤ M → M + 1 ≤ k → (k : ℝ) ≤ vTilde →
      ∑ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)),
        ((volume (exceptionalLower k vTilde C (M + i ^ 2) i)).toReal +
         (volume (exceptionalUpper k vTilde C (M + i ^ 2) i)).toReal) ≤
        (K₁ * C / (2 : ℝ) ^ M) * (volume (smirnovRegion k 1 vTilde)).toReal := by
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := exists_exceptional_volume_sum_le_pow
  refine ⟨K₁, hK₁_pos, fun {M k} {vTilde C} hC hM hMk hkv ↦ ?_⟩
  have h1 := hK₁ (C := C) hM hMk hkv
  have h2 : K₁ / (2 : ℝ) ^ M ≤ K₁ * C / (2 : ℝ) ^ M := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  exact h1.trans (mul_le_mul_of_nonneg_right h2 ENNReal.toReal_nonneg)

/-! ### Lemma 3.7: Lower Bound on the Volume of `lowerBarrierRegion` -/

private lemma strongBarrier_sdiff_lowerBarrier_subset {k M : ℕ} {vTilde C : ℝ} (hv : 0 < vTilde) :
    strongBarrierRegion k vTilde C ((1 : ℝ) / 42) \ lowerBarrierRegion k M vTilde C ⊆
      ⋃ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)),
        (exceptionalLower k vTilde C (M + i ^ 2) i ∪
          exceptionalUpper k vTilde C (M + i ^ 2) i) := by
  intro ξ ⟨hB, hnotY⟩
  have hS : ξ ∈ smirnovRegion k 1 vTilde := (mem_strongBarrierRegion_iff.mp hB).1
  have hB_lb := (mem_strongBarrierRegion_iff.mp hB).2
  have hS_m := mem_smirnovRegion_iff.mp hS
  have hcond5 : ∀ i : Fin k,
      max (i.1 : ℝ)
        ((i.1 + 1 : ℝ) + ((min (i.1 + 1) (k - (i.1 + 1)) : ℕ) : ℝ) ^ ((1 : ℝ) / 7) - C) ≤
      vTilde * ξ i := by
    intro i
    apply max_le
    · have h1 := hS_m.2.2.2 i
      rw [add_sub_cancel_right, div_le_iff₀ hv] at h1
      linarith
    · have h1 := hB_lb i
      have hexp : (1 : ℝ) / 6 - (1 : ℝ) / 42 = (1 : ℝ) / 7 := by norm_num
      rw [hexp, div_le_iff₀ hv] at h1
      linarith
  have hnot4 : ¬ (∀ i : ℕ, 1 ≤ i → M + i ^ 2 ≤ k →
      (∀ h1 : M + i ^ 2 - 1 < k, (i : ℝ) / vTilde < ξ ⟨M + i ^ 2 - 1, h1⟩) ∧
      (∀ h2 : k - (M + i ^ 2) < k, ξ ⟨k - (M + i ^ 2), h2⟩ < 1 - (i : ℝ) / vTilde)) := by
    intro h4
    exact hnotY (mem_lowerBarrierRegion_iff.mpr ⟨hS_m.1, hS_m.2.1, hS_m.2.2.1, h4, hcond5⟩)
  push Not at hnot4
  obtain ⟨i, hi1, hMik, hfail⟩ := hnot4
  have hi_mem : i ∈ Finset.Icc 1 (Nat.sqrt (k - M)) :=
    Finset.mem_Icc.mpr ⟨hi1, Nat.le_sqrt.mpr (by rw [← sq]; omega)⟩
  refine mem_biUnion hi_mem ?_
  by_cases h1 : ∃ h1 : M + i ^ 2 - 1 < k, ξ ⟨M + i ^ 2 - 1, h1⟩ ≤ (i : ℝ) / vTilde
  · obtain ⟨h1p, h1le⟩ := h1
    exact Or.inl ⟨hB, fun _ ↦ h1le⟩
  · push Not at h1
    obtain ⟨h2p, h2le⟩ := hfail h1
    exact Or.inr ⟨hB, fun _ ↦ h2le⟩

/-- **Lemma 3.7** (`\label{lem LB Yk}`, `ṽ`-form for all `C ≥ C₀`): there exist absolute constants
`C₀ > 10`, `M₀ ≥ 2`, and `c₀ > 0` such that for all `C ≥ C₀`, `M ≥ M₀`, `1 ≤ k`, and
`k ≤ ṽ`, `Vol(lowerBarrierRegion k M ṽ C) ≥ c₀ (ṽ - k + 1) / (ṽ k!)`. -/
theorem exists_volume_lowerBarrierRegion_ge_vTilde_forall_C :
    ∃ C₀ : ℝ, 10 < C₀ ∧ ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {C : ℝ} {M k : ℕ} {vTilde : ℝ},
        C₀ ≤ C → M₀ ≤ M → 1 ≤ k → (k : ℝ) ≤ vTilde →
        c₀ * ((vTilde - (k : ℝ) + 1) / (vTilde * (k.factorial : ℝ))) ≤
          (volume (lowerBarrierRegion k M vTilde C)).toReal := by
  obtain ⟨K, hK_pos, hK⟩ := exists_strongBarrierRegion_volume_asymp
    (ε := (1 : ℝ) / 42) (by norm_num) (by norm_num)
  obtain ⟨K₁, hK₁_pos, hK₁⟩ := exists_exceptional_volume_sum_le_pow
  let C₀ : ℝ := max 11 ((4 * K) ^ (42 : ℝ))
  have hC₀_gt10 : 10 < C₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let M₀ : ℕ := max 2 ⌈4 * K₁⌉₊
  have hM₀_ge2 : 2 ≤ M₀ := le_max_left _ _
  refine ⟨C₀, hC₀_gt10, M₀, hM₀_ge2, 1 / 2, by norm_num,
    fun {C} {M k} {vTilde} hC hM hk1 hkv ↦ ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hv_pos : 0 < vTilde := lt_of_lt_of_le (by exact_mod_cast hk1) hkv
  have hC_gt10 : 10 < C := lt_of_lt_of_le hC₀_gt10 hC
  have hKC_le : K * C ^ (-(1 / 42 : ℝ)) ≤ 1 / 4 := by
    have h1 : (4 * K) ^ (42 : ℝ) ≤ C := (le_max_right _ _).trans hC
    have hpow : C ^ (-(1 / 42 : ℝ)) ≤ ((4 * K) ^ (42 : ℝ)) ^ (-(1 / 42 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos (by positivity) _) h1 (by norm_num)
    have hsimp : ((4 * K) ^ (42 : ℝ)) ^ (-(1 / 42 : ℝ)) = (4 * K)⁻¹ := by
      rw [← Real.rpow_mul (by positivity), show (42 : ℝ) * -(1 / 42 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
    rw [hsimp] at hpow
    calc K * C ^ (-(1 / 42 : ℝ)) ≤ K * (4 * K)⁻¹ :=
          mul_le_mul_of_nonneg_left hpow hK_pos.le
      _ = 1 / 4 := by field_simp [hK_pos.ne']
  have hK₁M_le : K₁ / (2 : ℝ) ^ M ≤ 1 / 4 := by
    have h1 : 4 * K₁ ≤ (M : ℝ) :=
      (Nat.le_ceil (4 * K₁)).trans (by exact_mod_cast (le_max_right 2 ⌈4 * K₁⌉₊).trans hM)
    have h2 : (M : ℝ) ≤ (2 : ℝ) ^ M := by linarith [nat_add_one_le_two_pow M]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hB_lb : (3 / 4 : ℝ) * (volume (smirnovRegion k 1 vTilde)).toReal ≤
      (volume (strongBarrierRegion k vTilde C ((1 : ℝ) / 42))).toReal := by
    have h62 := hK hk1 hkv hC_gt10
    have hsub := (abs_le.mp h62).1
    have hV_nonneg : 0 ≤ (volume (smirnovRegion k 1 vTilde)).toReal := ENNReal.toReal_nonneg
    nlinarith
  have hsub_sdiff := strongBarrier_sdiff_lowerBarrier_subset (k := k) (M := M) (C := C) hv_pos
  have hfin_B : volume (strongBarrierRegion k vTilde C ((1 : ℝ) / 42)) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_smirnovRegion_ne_top k 1 vTilde)
      (measure_mono fun _ h ↦ (mem_strongBarrierRegion_iff.mp h).1)
  have hfin_V1 : ∀ i, volume (exceptionalLower k vTilde C (M + i ^ 2) i) ≠ ⊤ := fun i ↦
    ne_top_of_le_ne_top hfin_B (measure_mono fun _ h ↦ (mem_exceptionalLower_iff.mp h).1)
  have hfin_V2 : ∀ i, volume (exceptionalUpper k vTilde C (M + i ^ 2) i) ≠ ⊤ := fun i ↦
    ne_top_of_le_ne_top hfin_B (measure_mono fun _ h ↦ (mem_exceptionalUpper_iff.mp h).1)
  have hfin_Y : volume (lowerBarrierRegion k M vTilde C) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (volume_smirnovRegion_ne_top k 1 vTilde) (measure_mono fun ξ hξ ↦ ?_)
    have hm := mem_lowerBarrierRegion_iff.mp hξ
    refine mem_smirnovRegion_iff.mpr ⟨hm.1, hm.2.1, hm.2.2.1, fun i ↦ ?_⟩
    rw [add_sub_cancel_right, div_le_iff₀ hv_pos]
    linarith [(max_le_iff.mp (hm.2.2.2.2 i)).1]
  have hsdiff_vol : (volume (strongBarrierRegion k vTilde C ((1 : ℝ) / 42) \
        lowerBarrierRegion k M vTilde C)).toReal ≤
      ∑ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)),
        ((volume (exceptionalLower k vTilde C (M + i ^ 2) i)).toReal +
         (volume (exceptionalUpper k vTilde C (M + i ^ 2) i)).toReal) := by
    have h1 : volume (strongBarrierRegion k vTilde C ((1 : ℝ) / 42) \
          lowerBarrierRegion k M vTilde C) ≤
        ∑ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)),
          (volume (exceptionalLower k vTilde C (M + i ^ 2) i) +
           volume (exceptionalUpper k vTilde C (M + i ^ 2) i)) := by
      calc volume (strongBarrierRegion k vTilde C ((1 : ℝ) / 42) \
              lowerBarrierRegion k M vTilde C)
          ≤ volume (⋃ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)),
              (exceptionalLower k vTilde C (M + i ^ 2) i ∪
               exceptionalUpper k vTilde C (M + i ^ 2) i)) := measure_mono hsub_sdiff
        _ ≤ ∑ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)),
              volume (exceptionalLower k vTilde C (M + i ^ 2) i ∪
                exceptionalUpper k vTilde C (M + i ^ 2) i) := measure_biUnion_finset_le _ _
        _ ≤ ∑ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)),
              (volume (exceptionalLower k vTilde C (M + i ^ 2) i) +
               volume (exceptionalUpper k vTilde C (M + i ^ 2) i)) :=
            Finset.sum_le_sum fun i _ ↦ measure_union_le _ _
    have hfin_sum : ∀ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)),
        volume (exceptionalLower k vTilde C (M + i ^ 2) i) +
          volume (exceptionalUpper k vTilde C (M + i ^ 2) i) ≠ ⊤ := fun i _ ↦
      ENNReal.add_ne_top.mpr ⟨hfin_V1 i, hfin_V2 i⟩
    calc (volume (strongBarrierRegion k vTilde C ((1 : ℝ) / 42) \
            lowerBarrierRegion k M vTilde C)).toReal
        ≤ (∑ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)),
            (volume (exceptionalLower k vTilde C (M + i ^ 2) i) +
             volume (exceptionalUpper k vTilde C (M + i ^ 2) i))).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin_sum) h1
      _ = ∑ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)),
            (volume (exceptionalLower k vTilde C (M + i ^ 2) i) +
             volume (exceptionalUpper k vTilde C (M + i ^ 2) i)).toReal :=
          ENNReal.toReal_sum hfin_sum
      _ = ∑ i ∈ Finset.Icc 1 (Nat.sqrt (k - M)),
            ((volume (exceptionalLower k vTilde C (M + i ^ 2) i)).toReal +
             (volume (exceptionalUpper k vTilde C (M + i ^ 2) i)).toReal) :=
          Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_add (hfin_V1 i) (hfin_V2 i)
  have hB_le_Y_add : (volume (strongBarrierRegion k vTilde C ((1 : ℝ) / 42))).toReal ≤
      (volume (lowerBarrierRegion k M vTilde C)).toReal +
        (volume (strongBarrierRegion k vTilde C ((1 : ℝ) / 42) \
          lowerBarrierRegion k M vTilde C)).toReal := by
    have h1 : volume (strongBarrierRegion k vTilde C ((1 : ℝ) / 42)) ≤
        volume (lowerBarrierRegion k M vTilde C) +
          volume (strongBarrierRegion k vTilde C ((1 : ℝ) / 42) \
            lowerBarrierRegion k M vTilde C) :=
      (measure_mono fun ξ hξ ↦ (Classical.em (ξ ∈ lowerBarrierRegion k M vTilde C)).imp id
        fun h ↦ ⟨hξ, h⟩).trans (measure_union_le _ _)
    have hfin_sd : volume (strongBarrierRegion k vTilde C ((1 : ℝ) / 42) \
        lowerBarrierRegion k M vTilde C) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_B (measure_mono sdiff_subset)
    calc (volume (strongBarrierRegion k vTilde C ((1 : ℝ) / 42))).toReal
        ≤ (volume (lowerBarrierRegion k M vTilde C) +
            volume (strongBarrierRegion k vTilde C ((1 : ℝ) / 42) \
              lowerBarrierRegion k M vTilde C)).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_Y, hfin_sd⟩) h1
      _ = _ := ENNReal.toReal_add hfin_Y hfin_sd
  have hvol_lb : (vTilde - (k : ℝ) + 1) / (vTilde * (k.factorial : ℝ)) ≤
      (volume (smirnovRegion k 1 vTilde)).toReal := by
    have h1 := (smirnovProb_one_asymp hk1 hkv).1
    rw [smirnovProb_eq_factorial_mul_volume] at h1
    rw [div_mul_eq_div_div, div_le_iff₀ (by positivity : (0 : ℝ) < (k.factorial : ℝ))]
    simpa [mul_comm] using h1
  have hV_nonneg : 0 ≤ (volume (smirnovRegion k 1 vTilde)).toReal := ENNReal.toReal_nonneg
  have hex_le : (volume (strongBarrierRegion k vTilde C ((1 : ℝ) / 42) \
        lowerBarrierRegion k M vTilde C)).toReal ≤
      (1 / 4 : ℝ) * (volume (smirnovRegion k 1 vTilde)).toReal := by
    by_cases hMk : M + 1 ≤ k
    · exact hsdiff_vol.trans
        ((hK₁ (C := C) hM1 hMk hkv).trans (mul_le_mul_of_nonneg_right hK₁M_le hV_nonneg))
    · have hsqrt0 : Nat.sqrt (k - M) = 0 := by
        rw [Nat.sub_eq_zero_of_le (by omega)]; exact Nat.sqrt_zero
      rw [hsqrt0] at hsdiff_vol
      simp only [Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0)), Finset.sum_empty] at hsdiff_vol
      linarith
  linarith

/-- **Lemma 3.7** (`\label{lem LB Yk}`, `ṽ`-form at a fixed `C₀ > 10`): there exist absolute
constants `C₀ > 10`, `M₀ ≥ 2`, and `c₀ > 0` such that for all `M ≥ M₀`, `1 ≤ k`, and `k ≤ ṽ`,
`Vol(lowerBarrierRegion k M ṽ C₀) ≥ c₀ (ṽ - k + 1) / (ṽ k!)`. -/
theorem exists_volume_lowerBarrierRegion_ge_vTilde :
    ∃ C₀ : ℝ, 10 < C₀ ∧ ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {M k : ℕ} {vTilde : ℝ}, M₀ ≤ M → 1 ≤ k → (k : ℝ) ≤ vTilde →
        c₀ * ((vTilde - (k : ℝ) + 1) / (vTilde * (k.factorial : ℝ))) ≤
          (volume (lowerBarrierRegion k M vTilde C₀)).toReal := by
  obtain ⟨C₀, hC₀, M₀, hM₀, c₀, hc₀, hbound⟩ := exists_volume_lowerBarrierRegion_ge_vTilde_forall_C
  exact ⟨C₀, hC₀, M₀, hM₀, c₀, hc₀, fun hM hk1 hkv ↦ hbound le_rfl hM hk1 hkv⟩

/-- **Lemma 3.7** (`\label{lem LB Yk}`, repaired `v`-form with `M`-dependent constant):
for absolute `C₀ > 10` and `M₀ ≥ 2`, for every `C ≥ C₀` and `M ≥ M₀` there exists `c₁ = c₁(M) > 0`
such that for all `v > 2M` and `1 ≤ k ≤ v - 2M`,
`Vol(lowerBarrierRegion k M (v - 2M) C) ≥ c₁ (v - k + 1) / (v k!)`. -/
theorem exists_volume_lowerBarrierRegion_ge_of_M :
    ∃ C₀ : ℝ, 10 < C₀ ∧ ∃ M₀ : ℕ, 2 ≤ M₀ ∧
      ∀ {C : ℝ} {M : ℕ}, C₀ ≤ C → M₀ ≤ M → ∃ c₁ : ℝ, 0 < c₁ ∧
        ∀ {v k : ℕ}, 2 * M < v → 1 ≤ k → k ≤ v - 2 * M →
          c₁ * (((v : ℝ) - (k : ℝ) + 1) / ((v : ℝ) * (k.factorial : ℝ))) ≤
            (volume (lowerBarrierRegion k M ((v - 2 * M : ℕ) : ℝ) C)).toReal := by
  obtain ⟨C₀, hC₀, M₀, hM₀, c₀, hc₀, hbound⟩ := exists_volume_lowerBarrierRegion_ge_vTilde_forall_C
  refine ⟨C₀, hC₀, M₀, hM₀, fun {C} {M} hC hM ↦
    ⟨c₀ / (2 * (M : ℝ) + 1), by positivity, fun {v k} h2Mv hk1 hkv ↦ ?_⟩⟩
  set vTilde : ℝ := ((v - 2 * M : ℕ) : ℝ)
  have hvT_eq : vTilde = (v : ℝ) - 2 * (M : ℝ) := by
    dsimp only [vTilde]
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  have hkv_real : (k : ℝ) ≤ vTilde := by dsimp only [vTilde]; exact_mod_cast hkv
  have hvT_pos : 0 < vTilde := by
    dsimp only [vTilde]; exact_mod_cast (show 0 < v - 2 * M by omega)
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hratio : ((v : ℝ) - (k : ℝ) + 1) / (v : ℝ) ≤
      (2 * (M : ℝ) + 1) * ((vTilde - (k : ℝ) + 1) / vTilde) := by
    have hnum : (v : ℝ) - (k : ℝ) + 1 ≤ (2 * (M : ℝ) + 1) * (vTilde - (k : ℝ) + 1) := by
      rw [hvT_eq]; nlinarith [show (1 : ℝ) ≤ (v : ℝ) - 2 * (M : ℝ) - (k : ℝ) + 1 by linarith]
    have hden : vTilde ≤ (v : ℝ) := by linarith
    calc ((v : ℝ) - (k : ℝ) + 1) / (v : ℝ)
        ≤ ((2 * (M : ℝ) + 1) * (vTilde - (k : ℝ) + 1)) / (v : ℝ) :=
          div_le_div_of_nonneg_right hnum hv_pos.le
      _ ≤ ((2 * (M : ℝ) + 1) * (vTilde - (k : ℝ) + 1)) / vTilde :=
          div_le_div_of_nonneg_left (by positivity) hvT_pos hden
      _ = (2 * (M : ℝ) + 1) * ((vTilde - (k : ℝ) + 1) / vTilde) := by ring
  have hstep :
      (c₀ / (2 * (M : ℝ) + 1)) * (((v : ℝ) - (k : ℝ) + 1) / ((v : ℝ) * (k.factorial : ℝ))) ≤
        c₀ * ((vTilde - (k : ℝ) + 1) / (vTilde * (k.factorial : ℝ))) := by
    have h1 := mul_le_mul_of_nonneg_right hratio
      (show 0 ≤ c₀ / ((2 * (M : ℝ) + 1) * (k.factorial : ℝ)) by positivity)
    have h2M : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
    have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
    calc (c₀ / (2 * (M : ℝ) + 1)) * (((v : ℝ) - (k : ℝ) + 1) / ((v : ℝ) * (k.factorial : ℝ)))
        = (((v : ℝ) - (k : ℝ) + 1) / (v : ℝ)) * (c₀ / ((2 * (M : ℝ) + 1) * (k.factorial : ℝ))) := by
          field_simp [h2M, hfac, hv_pos.ne']
      _ ≤ (2 * (M : ℝ) + 1) * ((vTilde - (k : ℝ) + 1) / vTilde) *
            (c₀ / ((2 * (M : ℝ) + 1) * (k.factorial : ℝ))) := h1
      _ = c₀ * ((vTilde - (k : ℝ) + 1) / (vTilde * (k.factorial : ℝ))) := by
          field_simp [h2M, hfac, hvT_pos.ne']
  exact hstep.trans (hbound hC hM hk1 hkv_real)

private lemma thresholdIdx_ge_of_exp_exp {N : ℕ} {y : ℝ}
    (hy : Real.exp (Real.exp ((N : ℝ) * Real.log 2)) < y) : N ≤ thresholdIdx y := by
  rw [thresholdIdx_def]
  apply Nat.le_floor
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hy_pos : 0 < y := lt_trans (Real.exp_pos _) hy
  have hlog1 : Real.exp ((N : ℝ) * Real.log 2) < Real.log y := by
    rw [← Real.log_exp (Real.exp ((N : ℝ) * Real.log 2))]
    exact Real.log_lt_log (Real.exp_pos _) hy
  have hlog2_lt : (N : ℝ) * Real.log 2 < Real.log (Real.log y) := by
    rw [← Real.log_exp ((N : ℝ) * Real.log 2)]
    exact Real.log_lt_log (Real.exp_pos _) hlog1
  exact ((le_div_iff₀ hlog2).mpr hlog2_lt.le)

/-- **Lemma 3.7** (`\label{lem LB Yk}`, `thresholdIdx y` form with `M`-dependent constant):
for absolute `C₀ > 10` and `M₀ ≥ 2`, for every `C ≥ C₀` and `M ≥ M₀` there exist `y₀` and
`c₁ = c₁(M) > 0` such that for all `y > y₀`, setting `v = thresholdIdx y`, we have `2M < v` and
`Vol(lowerBarrierRegion k M (v - 2M) C) ≥ c₁ (v - k + 1) / (v k!)` for all `1 ≤ k ≤ v - 2M`. -/
theorem exists_volume_lowerBarrierRegion_ge_thresholdIdx :
    ∃ C₀ : ℝ, 10 < C₀ ∧ ∃ M₀ : ℕ, 2 ≤ M₀ ∧
      ∀ {C : ℝ} {M : ℕ}, C₀ ≤ C → M₀ ≤ M → ∃ y₀ c₁ : ℝ, 0 < c₁ ∧
        ∀ {y : ℝ}, y₀ < y →
          let v := thresholdIdx y
          2 * M < v ∧ ∀ {k : ℕ}, 1 ≤ k → k ≤ v - 2 * M →
            c₁ * (((v : ℝ) - (k : ℝ) + 1) / ((v : ℝ) * (k.factorial : ℝ))) ≤
              (volume (lowerBarrierRegion k M ((v - 2 * M : ℕ) : ℝ) C)).toReal := by
  obtain ⟨C₀, hC₀, M₀, hM₀, hMbound⟩ := exists_volume_lowerBarrierRegion_ge_of_M
  refine ⟨C₀, hC₀, M₀, hM₀, fun {C} {M} hC hM ↦ ?_⟩
  obtain ⟨c₁, hc₁, hbound⟩ := hMbound hC hM
  refine ⟨Real.exp (Real.exp (((3 * M + 2 : ℕ) : ℝ) * Real.log 2)), c₁, hc₁, fun {y} hy ↦ ?_⟩
  have hv_ge : 3 * M + 2 ≤ thresholdIdx y := thresholdIdx_ge_of_exp_exp hy
  have h2Mv : 2 * M < thresholdIdx y := by omega
  exact ⟨h2Mv, fun hk1 hkv ↦ hbound h2Mv hk1 hkv⟩

/-! ### Erratum #3 Counterexample: Non-Uniformity in `M` when Passing from `ṽ` to `v` -/

private lemma volume_lowerBarrierRegion_self_le {k M : ℕ} {C : ℝ} (hk : 1 ≤ k) :
    (volume (lowerBarrierRegion k M (k : ℝ) C)).toReal ≤
      Real.exp 1 / ((k : ℝ) * (k.factorial : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsub : lowerBarrierRegion k M (k : ℝ) C ⊆ smirnovRegion k 1 (k : ℝ) := by
    intro ξ hξ
    have hm := mem_lowerBarrierRegion_iff.mp hξ
    refine mem_smirnovRegion_iff.mpr ⟨hm.1, hm.2.1, hm.2.2.1, fun i ↦ ?_⟩
    rw [add_sub_cancel_right, div_le_iff₀ hk_pos]
    linarith [(max_le_iff.mp (hm.2.2.2.2 i)).1]
  have h1 : (volume (lowerBarrierRegion k M (k : ℝ) C)).toReal ≤
      (volume (smirnovRegion k 1 (k : ℝ))).toReal :=
    ENNReal.toReal_mono (volume_smirnovRegion_ne_top k 1 (k : ℝ)) (measure_mono hsub)
  have h2 := (smirnovProb_one_asymp hk (le_rfl : (k : ℝ) ≤ (k : ℝ))).2
  rw [smirnovProb_eq_factorial_mul_volume, sub_self, zero_add, mul_one_div] at h2
  have h3 : (volume (smirnovRegion k 1 (k : ℝ))).toReal ≤
      Real.exp 1 / ((k : ℝ) * (k.factorial : ℝ)) := by
    rw [div_mul_eq_div_div, le_div_iff₀ (by positivity : (0 : ℝ) < (k.factorial : ℝ))]
    linarith
  exact h1.trans h3

/-- **Erratum #3 counterexample** (arithmetic form): for any `C : ℝ`, there is NO absolute constant
`c₀ > 0` (independent of `M`) such that `Vol(lowerBarrierRegion k M (v - 2M) C) ≥
c₀ (v - k + 1) / (v k!)` holds for all sufficiently large `M`, `v > 2M`, and `M + 1 ≤ k ≤ v - 2M`.
At `v = 4M` and `k = v - 2M = 2M`, the ratio decays as `O(1 / M)`. -/
theorem not_volume_lowerBarrierRegion_ge_uniform_in_M (C : ℝ) :
    ¬ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ M₀ : ℕ, 2 ≤ M₀ ∧
      ∀ {M v k : ℕ}, M₀ ≤ M → 2 * M < v → M + 1 ≤ k → k ≤ v - 2 * M →
        c₀ * (((v : ℝ) - (k : ℝ) + 1) / ((v : ℝ) * (k.factorial : ℝ))) ≤
          (volume (lowerBarrierRegion k M ((v - 2 * M : ℕ) : ℝ) C)).toReal := by
  rintro ⟨c₀, hc₀, M₀, hM₀, hbound⟩
  let M : ℕ := max M₀ (⌈Real.exp 1 / c₀⌉₊ + 1)
  have hM_ge : M₀ ≤ M := le_max_left _ _
  have hM2 : 2 ≤ M := le_trans hM₀ hM_ge
  let v : ℕ := 4 * M
  let k : ℕ := 2 * M
  have hv_sub : v - 2 * M = k := by dsimp only [v, k]; omega
  have hlb := hbound hM_ge (show 2 * M < v by dsimp only [v]; omega)
    (show M + 1 ≤ k by dsimp only [k]; omega) (by rw [hv_sub])
  rw [hv_sub] at hlb
  have hub := volume_lowerBarrierRegion_self_le (M := M) (C := C)
    (show 1 ≤ k by dsimp only [k]; omega)
  have hcomb : c₀ * (((v : ℝ) - (k : ℝ) + 1) / ((v : ℝ) * (k.factorial : ℝ))) ≤
      Real.exp 1 / ((k : ℝ) * (k.factorial : ℝ)) := hlb.trans hub
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by dsimp only [k]; omega)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hv_eq : (v : ℝ) = 2 * (k : ℝ) := by dsimp only [v, k]; push_cast; ring
  have hk_eq : (k : ℝ) = 2 * (M : ℝ) := by dsimp only [k]; push_cast; ring
  have hmul : c₀ * (2 * (M : ℝ) + 1) ≤ 2 * Real.exp 1 := by
    have h1 := mul_le_mul_of_nonneg_right hcomb
      (mul_nonneg (show 0 ≤ (v : ℝ) by positivity) hfac_pos.le)
    rw [hv_eq] at h1
    have hL : c₀ * ((2 * (k : ℝ) - (k : ℝ) + 1) / (2 * (k : ℝ) * (k.factorial : ℝ))) *
        (2 * (k : ℝ) * (k.factorial : ℝ)) = c₀ * ((k : ℝ) + 1) := by
      field_simp [hk_pos.ne', hfac_pos.ne']; ring
    have hR : Real.exp 1 / ((k : ℝ) * (k.factorial : ℝ)) * (2 * (k : ℝ) * (k.factorial : ℝ)) =
        2 * Real.exp 1 := by
      field_simp [hk_pos.ne', hfac_pos.ne']
    rw [hL, hR, hk_eq] at h1
    exact h1
  have hM_gt : Real.exp 1 / c₀ < (M : ℝ) := by
    have h1 : Real.exp 1 / c₀ ≤ (⌈Real.exp 1 / c₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp 1 / c₀⌉₊ : ℝ) + 1 ≤ (M : ℝ) := by
      exact_mod_cast (le_max_right M₀ (⌈Real.exp 1 / c₀⌉₊ + 1))
    linarith
  have hcontra : Real.exp 1 < c₀ * (M : ℝ) := by linarith [(div_lt_iff₀ hc₀).mp hM_gt]
  nlinarith

/-- **Erratum #3 counterexample** (`thresholdIdx y` form): even when the threshold `y₀` is allowed
to depend arbitrarily on `M`, there is NO `M`-independent constant `c₀ > 0` such that
`Vol(lowerBarrierRegion k M (v - 2M) C) ≥ c₀ (v - k + 1) / (v k!)` holds for all `M ≥ M₀`,
`y > y₀(M)`, `v = thresholdIdx y`, and `M + 1 ≤ k ≤ v - 2M`. -/
theorem not_volume_lowerBarrierRegion_ge_uniform_in_M_thresholdIdx (C : ℝ) :
    ¬ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ M₀ : ℕ, 2 ≤ M₀ ∧
      ∀ M : ℕ, M₀ ≤ M → ∃ y₀ : ℝ, ∀ {y : ℝ}, y₀ < y →
        let v := thresholdIdx y
        2 * M < v ∧ ∀ {k : ℕ}, M + 1 ≤ k → k ≤ v - 2 * M →
          c₀ * (((v : ℝ) - (k : ℝ) + 1) / ((v : ℝ) * (k.factorial : ℝ))) ≤
            (volume (lowerBarrierRegion k M ((v - 2 * M : ℕ) : ℝ) C)).toReal := by
  rintro ⟨c₀, hc₀, M₀, hM₀, hbound⟩
  let M : ℕ := max M₀ (⌈Real.exp 1 / c₀⌉₊ + 1)
  have hM_ge : M₀ ≤ M := le_max_left _ _
  have hM2 : 2 ≤ M := le_trans hM₀ hM_ge
  obtain ⟨y₀, hy₀⟩ := hbound M hM_ge
  let y : ℝ := max (y₀ + 1) (Real.exp (Real.exp (((4 * M : ℕ) : ℝ) * Real.log 2)) + 1)
  have hy_gt : y₀ < y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hv_ge : 4 * M ≤ thresholdIdx y :=
    thresholdIdx_ge_of_exp_exp (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  set v : ℕ := thresholdIdx y
  set k : ℕ := v - 2 * M
  have hk_ge : 2 * M ≤ k := by omega
  have hlb := (hy₀ hy_gt).2 (show M + 1 ≤ k by omega) le_rfl
  have hub := volume_lowerBarrierRegion_self_le (M := M) (C := C) (show 1 ≤ k by omega)
  have hcomb : c₀ * (((v : ℝ) - (k : ℝ) + 1) / ((v : ℝ) * (k.factorial : ℝ))) ≤
      Real.exp 1 / ((k : ℝ) * (k.factorial : ℝ)) := hlb.trans hub
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (show 0 < v by omega)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hvk : (v : ℝ) - (k : ℝ) = 2 * (M : ℝ) := by
    have : k + 2 * M = v := by omega
    have hcast : (k : ℝ) + 2 * (M : ℝ) = (v : ℝ) := by exact_mod_cast this
    linarith
  have hv_le_2k : (v : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show v ≤ 2 * k by omega)
  have hmul : c₀ * (2 * (M : ℝ) + 1) ≤ 2 * Real.exp 1 := by
    have h1 := mul_le_mul_of_nonneg_right hcomb (mul_nonneg hv_pos.le hfac_pos.le)
    have hL : c₀ * (((v : ℝ) - (k : ℝ) + 1) / ((v : ℝ) * (k.factorial : ℝ))) *
        ((v : ℝ) * (k.factorial : ℝ)) = c₀ * (2 * (M : ℝ) + 1) := by
      rw [hvk]; field_simp [hv_pos.ne', hfac_pos.ne']
    have hR : Real.exp 1 / ((k : ℝ) * (k.factorial : ℝ)) * ((v : ℝ) * (k.factorial : ℝ)) =
        Real.exp 1 * ((v : ℝ) / (k : ℝ)) := by
      field_simp [hk_pos.ne', hfac_pos.ne']
    rw [hL, hR] at h1
    have hrat : (v : ℝ) / (k : ℝ) ≤ 2 := (div_le_iff₀ hk_pos).mpr (by linarith)
    calc c₀ * (2 * (M : ℝ) + 1) ≤ Real.exp 1 * ((v : ℝ) / (k : ℝ)) := h1
      _ ≤ Real.exp 1 * 2 := mul_le_mul_of_nonneg_left hrat (Real.exp_pos 1).le
      _ = 2 * Real.exp 1 := by ring
  have hM_gt : Real.exp 1 / c₀ < (M : ℝ) := by
    have h1 : Real.exp 1 / c₀ ≤ (⌈Real.exp 1 / c₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈Real.exp 1 / c₀⌉₊ : ℝ) + 1 ≤ (M : ℝ) := by
      exact_mod_cast (le_max_right M₀ (⌈Real.exp 1 / c₀⌉₊ + 1))
    linarith
  have hcontra : Real.exp 1 < c₀ * (M : ℝ) := by linarith [(div_lt_iff₀ hc₀).mp hM_gt]
  nlinarith

end Papers.arxiv_2603_19212
