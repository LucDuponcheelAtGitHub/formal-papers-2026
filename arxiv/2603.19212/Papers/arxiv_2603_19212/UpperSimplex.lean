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
public import Papers.arxiv_2603_19212.UpperSimplexBound

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2603_19212.SmirnovStats

/-!
# Upper-Bound Simplex Integral (Lemma 4.5, Koukoulopoulos Lemma 3.3.3, Ford Lemma 3.6)

Formalizes Lemma 4.5 and its two cited prerequisites — Koukoulopoulos (2010)
Lemma 3.3.3 (`Vol(T(k, v, γ))`) and Ford (2006) Lemma 3.6 (`U_k(v)` for `v ≤ k ≤ 10 v`) — from
Jeremy Schlitt, *Multiplication tables for integers with restricted prime factors*
(`arXiv:2603.19212v2`), proved directly under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2603_19212.exists_volume_upperBarrierRegion_le`
- `Papers.arxiv_2603_19212.exists_upperSimplexIntegral_le_of_le`
- `Papers.arxiv_2603_19212.exists_upperSimplexIntegral_le_of_ge`
- `Papers.arxiv_2603_19212.exists_upperSimplexIntegral_le`

(Also re-exports `measurableSet_upperSimplexRegion`, `measurableSet_upperBarrierRegion`,
`upperIntegrand_nonneg`, `upperIntegrand_le_one`, `integrableOn_upperIntegrand`, and
`upperSimplexIntegral_le_tsum_volume_upperBarrierRegion` from `UpperSimplexBound`.)

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`):
- Proof of Lemma 4.5 (Koukoulopoulos 2010 Lemma 3.3.3, eq. `\label{Dimitris T bound}`):
  `exists_volume_upperBarrierRegion_le`
- Eq. `\label{U bound Dimitris}` (`1 ≤ k ≤ v`): `exists_upperSimplexIntegral_le_of_le`
- Eq. `\label{U bound Ford}` (Ford 2006 Lemma 3.6, `v ≤ k ≤ 10 v`):
  `exists_upperSimplexIntegral_le_of_ge`
- Lemma 4.5: `exists_upperSimplexIntegral_le`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_19212

open MeasureTheory Set Finset
open scoped ENNReal NNReal Pointwise

/-! ### Measure-Zero Hyperplanes and Five-Block Coordinate Splitting -/

private lemma volume_coord_eq_zero {k : ℕ} (i : Fin k) (c : ℝ) :
    volume {ξ : Fin k → ℝ | ξ i = c} = 0 := by
  let f : (Fin k → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  let v0 : Fin k → ℝ := Pi.single i 1
  have hfv : f v0 = 1 := by simp [f, v0]
  have hne : LinearMap.ker f ≠ ⊤ := fun htop ↦ by
    have : f v0 = 0 := LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top)
    linarith
  have hpre : {ξ : Fin k → ℝ | ξ i = c} =
      (fun ξ ↦ ξ + (-c) • v0) ⁻¹' (LinearMap.ker f : Set (Fin k → ℝ)) := by
    ext ξ
    simp only [mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
      map_add, map_smul, smul_eq_mul, hfv, mul_one, f, LinearMap.proj_apply]
    constructor <;> intro h <;> linarith
  rw [hpre, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume (LinearMap.ker f) hne

private lemma volume_coord_eq_coord {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    volume {ξ : Fin k → ℝ | ξ i = ξ j} = 0 := by
  let f : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i : (Fin k → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj j : (Fin k → ℝ) →ₗ[ℝ] ℝ)
  let v0 : Fin k → ℝ := Pi.single i 1
  have hfv : f v0 = 1 := by simp [f, v0, hij.symm]
  have hne : LinearMap.ker f ≠ ⊤ := fun htop ↦ by
    have : f v0 = 0 := LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top)
    linarith
  have hker : {ξ : Fin k → ℝ | ξ i = ξ j} = (LinearMap.ker f : Set (Fin k → ℝ)) := by
    ext ξ
    simp only [mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.proj_apply, sub_eq_zero, f]
  rw [hker]
  exact Measure.addHaar_submodule volume (LinearMap.ker f) hne

private def simplexBoundary (k : ℕ) : Set (Fin k → ℝ) :=
  (⋃ i : Fin k, {ξ | ξ i = 0}) ∪ (⋃ i : Fin k, {ξ | ξ i = 1}) ∪
    (⋃ i : Fin k, ⋃ j : Fin k, ⋃ (_ : i ≠ j), {ξ | ξ i = ξ j})

private lemma volume_simplexBoundary (k : ℕ) : volume (simplexBoundary k) = 0 := by
  unfold simplexBoundary
  refine measure_union_null (measure_union_null ?_ ?_) ?_
  · exact measure_iUnion_null fun i ↦ volume_coord_eq_zero i 0
  · exact measure_iUnion_null fun i ↦ volume_coord_eq_zero i 1
  · exact measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
      measure_iUnion_null fun hij ↦ volume_coord_eq_coord hij


private lemma geom_quarter_sum_le (R : ℕ) :
    ∑ r ∈ Finset.range R, (1 / 4 : ℝ) ^ r ≤ 2 := by
  have h := geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1) R
  rw [h, div_le_iff_of_neg (by norm_num : (1 / 4 : ℝ) - 1 < 0)]
  have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ R := by positivity
  linarith

private lemma quad_sixteenth_sum_le (S : ℕ) :
    ∑ s ∈ Finset.range S, ((s : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ s ≤ 4 := by
  have hpt : ∀ s : ℕ, ((s : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ s ≤ 2 * (1 / 4 : ℝ) ^ s := by
    intro s
    have h4 : ((s : ℝ) + 1) ^ 2 ≤ 2 * (4 : ℝ) ^ s := by
      induction s with
      | zero => norm_num
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm; norm_num
        · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
          rw [pow_succ (4 : ℝ)]; push_cast; nlinarith
    have hpow : (1 / 16 : ℝ) ^ s * (4 : ℝ) ^ s = (1 / 4 : ℝ) ^ s := by
      rw [← mul_pow]; norm_num
    calc ((s : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ s
        ≤ (2 * (4 : ℝ) ^ s) * (1 / 16 : ℝ) ^ s :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 2 * ((1 / 16 : ℝ) ^ s * (4 : ℝ) ^ s) := by ring
      _ = 2 * (1 / 4 : ℝ) ^ s := by rw [hpow]
  calc ∑ s ∈ Finset.range S, ((s : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ s
      ≤ ∑ s ∈ Finset.range S, 2 * (1 / 4 : ℝ) ^ s := Finset.sum_le_sum fun s _ ↦ hpt s
    _ = 2 * ∑ s ∈ Finset.range S, (1 / 4 : ℝ) ^ s := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (geom_quarter_sum_le S) (by norm_num)
    _ = 4 := by norm_num

private lemma factorial_add_le_mul_pow (b d : ℕ) :
    (b + d).factorial ≤ b.factorial * (b + d) ^ d := by
  induction d with
  | zero => simp
  | succ m ih =>
    rw [show b + (m + 1) = (b + m) + 1 by omega, Nat.factorial_succ, pow_succ]
    calc (b + m + 1) * (b + m).factorial
        ≤ (b + m + 1) * (b.factorial * (b + m) ^ m) := Nat.mul_le_mul_left _ ih
      _ ≤ (b + m + 1) * (b.factorial * (b + m + 1) ^ m) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) m))
      _ = b.factorial * ((b + m + 1) ^ m * (b + m + 1)) := by ring

/-- Stirling + middle-tail upper bound for a single `(n, r, j)` block cell after multiplying by
`(k + 1)!`. -/
private lemma volume_single_block_le {C_S : ℝ} (hCS : 1 ≤ C_S)
    (hsmir : ∀ {m : ℕ}, 1 ≤ m → ∀ {u v : ℝ}, 0 < u → 0 < v → 0 < u + v - (m : ℝ) →
      smirnovProb m u v ≤ C_S * (u + 1) * (u + v - (m : ℝ) + 1) / (m : ℝ))
    {k v : ℕ} (hk : 1 ≤ k) (hv : 1 ≤ v) (hkv : k ≤ 10 * v)
    {γ : ℝ} (hγ : 0 ≤ γ) {n r : ℕ} (hn : 14 ≤ n)
    (hny : (k : ℝ) - (v : ℝ) < γ + (n : ℝ) + 1)
    {j : Fin k} (hL0j : ⌊(2 : ℝ) ^ n * (3 / 2 : ℝ) ^ r / 5⌋₊ ≤ j.1 + 1) :
    let L0 := ⌊(2 : ℝ) ^ n * (3 / 2 : ℝ) ^ r / 5⌋₊
    let L := L0 / 2
    let m : Fin k := ⟨j.1 - (L - 1), by omega⟩
    let E : Set (Fin k → ℝ) :=
      {ξ | ξ ∈ upperSimplexRegion k ∧
        0 < (v : ℝ) * ξ m ∧ (v : ℝ) * ξ m < (v : ℝ) * ξ j ∧ (v : ℝ) * ξ j < (v : ℝ) ∧
        (j.1 + 1 : ℝ) - (γ + (n : ℝ) + 1) ≤ (v : ℝ) * ξ j ∧
        (v : ℝ) * ξ j ≤ (j.1 + 1 : ℝ) - (γ + (n : ℝ)) ∧
        (v : ℝ) * ξ j - ((r : ℝ) + 1) ≤ (v : ℝ) * ξ m ∧
        ∀ i : Fin k, (i.1 + 1 : ℝ) - (γ + (n : ℝ) + 1) ≤ (v : ℝ) * ξ i}
    ((k + 1).factorial : ℝ) * (volume E).toReal ≤
      (if j.1 = k - 1 then 3 * C_S
       else 18 * C_S ^ 2 * (((k : ℝ) * Real.sqrt (k : ℝ)) /
         (((j.1 + 1 : ℝ) * Real.sqrt (j.1 + 1 : ℝ)) *
           (((k - (j.1 + 1) : ℕ) : ℝ) * Real.sqrt ((k - (j.1 + 1) : ℕ) : ℝ))))) *
        (γ + (n : ℝ) + 2) * ((v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4) *
        (1 / 16 : ℝ) ^ n * (1 / 4 : ℝ) ^ r := by
  intro L0 L m E
  have hraw := volume_single_block_raw hCS hsmir hv hγ hn hny hL0j
  dsimp only [] at hraw
  obtain ⟨hL1600, htailL⟩ := middle_factorial_tail_le (r := r) hn
  have h2L : 2 * L ≤ L0 := Nat.mul_div_le L0 2
  set p := m.1
  set q := j.1 - m.1 - 1
  set d := k - 1 - j.1
  have hm_val : p = j.1 + 1 - L := by dsimp only [p, m]; omega
  have hq_val : q = L - 2 := by dsimp only [q]; omega
  have hpd_val : p + d = k - L := by dsimp only [d]; omega
  have hpd_add : p + d + L = k := by omega
  have hp_geL : L ≤ p := by omega
  have hp_ge1 : 1 ≤ p := by omega
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_ge1
  have hkv_r : (k : ℝ) / (v : ℝ) ≤ 10 := by
    rw [div_le_iff₀ hv_pos]; exact_mod_cast hkv
  have hkv_pow : (k : ℝ) ^ L / (v : ℝ) ^ L ≤ (10 : ℝ) ^ L := by
    rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hkv_r L
  have hfac_pd : (k.factorial : ℝ) / ((p + d).factorial : ℝ) ≤ (k : ℝ) ^ L := by
    rw [div_le_iff₀ (by positivity)]
    have hnat : k.factorial ≤ (p + d).factorial * k ^ L := by
      have h1 := factorial_add_le_mul_pow (p + d) L
      rwa [hpd_add] at h1
    have hr : (k.factorial : ℝ) ≤ ((p + d).factorial : ℝ) * (k : ℝ) ^ L := by exact_mod_cast hnat
    linarith
  have hq_pow : ((r : ℝ) + 1) ^ q * ((r : ℝ) + 1) / (q.factorial : ℝ) =
      ((r : ℝ) + 1) ^ (L - 1) / ((L - 2).factorial : ℝ) := by
    rw [hq_val, ← pow_succ, show L - 2 + 1 = L - 1 by omega]
  have hvk_ge1 : 1 ≤ (v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4 := by linarith
  have hmul_raw := mul_le_mul_of_nonneg_left hraw
    (by positivity : (0 : ℝ) ≤ ((k + 1).factorial : ℝ))
  by_cases hjk : j.1 = k - 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjk h)] at hmul_raw ⊢
    have hd0 : d = 0 := by dsimp only [d]; omega
    have hp_eq : p + L = k := by omega
    have hk_le_3p : ((k : ℝ) + 1) / (p : ℝ) ≤ 3 := by
      rw [div_le_iff₀ hp_pos]
      have : k + 1 ≤ 3 * p := by omega
      exact_mod_cast this
    have hfac_p : ((k + 1).factorial : ℝ) / (p.factorial : ℝ) ≤ ((k : ℝ) + 1) * (k : ℝ) ^ L := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa [hd0] using hfac_pd
    have hvp_vk : (v : ℝ) ^ p / (v : ℝ) ^ k = 1 / (v : ℝ) ^ L := by
      rw [← hp_eq, pow_add]
      have hvp : (v : ℝ) ^ p ≠ 0 := by positivity
      have hvL : (v : ℝ) ^ L ≠ 0 := by positivity
      field_simp [hvp, hvL]
    have hrew : ((k + 1).factorial : ℝ) *
          ((v : ℝ) ^ p / (p.factorial : ℝ) *
            (C_S * (γ + (n : ℝ) + 1 + 1) * ((L : ℝ) + 2) / (p : ℝ)) *
            (((r : ℝ) + 1) ^ q / (q.factorial : ℝ)) * ((r : ℝ) + 1) / (v : ℝ) ^ k) =
        C_S * (γ + (n : ℝ) + 2) *
          (((k + 1).factorial : ℝ) / (p.factorial : ℝ) / (p : ℝ) * ((v : ℝ) ^ p / (v : ℝ) ^ k)) *
          (((L : ℝ) + 2) * (((r : ℝ) + 1) ^ q * ((r : ℝ) + 1) / (q.factorial : ℝ))) := by
      ring
    have hmain : (((k + 1).factorial : ℝ) / (p.factorial : ℝ) / (p : ℝ) *
          ((v : ℝ) ^ p / (v : ℝ) ^ k)) ≤ 3 * (10 : ℝ) ^ L := by
      rw [hvp_vk]
      calc ((k + 1).factorial : ℝ) / (p.factorial : ℝ) / (p : ℝ) * (1 / (v : ℝ) ^ L)
          ≤ (((k : ℝ) + 1) * (k : ℝ) ^ L) / (p : ℝ) * (1 / (v : ℝ) ^ L) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfac_p hp_pos.le) (by positivity)
        _ = (((k : ℝ) + 1) / (p : ℝ)) * ((k : ℝ) ^ L / (v : ℝ) ^ L) := by ring
        _ ≤ 3 * (10 : ℝ) ^ L := mul_le_mul hk_le_3p hkv_pow (by positivity) (by norm_num)
    refine hmul_raw.trans ?_
    rw [hrew, hq_pow]
    calc C_S * (γ + (n : ℝ) + 2) *
            (((k + 1).factorial : ℝ) / (p.factorial : ℝ) / (p : ℝ) * ((v : ℝ) ^ p / (v : ℝ) ^ k)) *
            (((L : ℝ) + 2) * (((r : ℝ) + 1) ^ (L - 1) / ((L - 2).factorial : ℝ)))
        ≤ C_S * (γ + (n : ℝ) + 2) * (3 * (10 : ℝ) ^ L) *
            (((L : ℝ) + 2) * (((r : ℝ) + 1) ^ (L - 1) / ((L - 2).factorial : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmain (by positivity)) (by positivity)
      _ = 3 * C_S * (γ + (n : ℝ) + 2) *
            (((L : ℝ) + 2) * (10 : ℝ) ^ L * ((r : ℝ) + 1) ^ (L - 1) /
              ((L - 2).factorial : ℝ)) := by ring
      _ ≤ 3 * C_S * (γ + (n : ℝ) + 2) * ((1 / 16 : ℝ) ^ n * (1 / 4 : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left htailL (by positivity)
      _ = 3 * C_S * (γ + (n : ℝ) + 2) * 1 * (1 / 16 : ℝ) ^ n * (1 / 4 : ℝ) ^ r := by ring
      _ ≤ 3 * C_S * (γ + (n : ℝ) + 2) * ((v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4) *
            (1 / 16 : ℝ) ^ n * (1 / 4 : ℝ) ^ r := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (by positivity)
          exact mul_le_mul_of_nonneg_left hvk_ge1 (by positivity)
  · simp only [hjk, ↓reduceIte] at hmul_raw ⊢
    have hd1 : 1 ≤ d := by dsimp only [d]; omega
    have hd_eq : d = k - (j.1 + 1) := by dsimp only [d]; omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hstir := stirling_binom_ratio_le hp_ge1 hd1
    have hsqrt_pd : Real.sqrt ((p + d : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (show p + d ≤ k by omega))
    have hj_le_2p : (j.1 + 1 : ℝ) ≤ 2 * (p : ℝ) := by
      have : j.1 + 1 ≤ 2 * p := by omega
      exact_mod_cast this
    have hp_cube : (j.1 + 1 : ℝ) * Real.sqrt (j.1 + 1 : ℝ) ≤ 3 * ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      have hsq : ((j.1 + 1 : ℝ) * Real.sqrt (j.1 + 1 : ℝ)) ^ 2 ≤
          (3 * ((p : ℝ) * Real.sqrt (p : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hj_nn : 0 ≤ (j.1 + 1 : ℝ) := by positivity
        nlinarith [sq_nonneg ((j.1 + 1 : ℝ) - 2 * (p : ℝ)),
          pow_le_pow_left₀ hj_nn hj_le_2p 3]
      by_contra hlt
      push Not at hlt
      nlinarith [show (0 : ℝ) ≤ (j.1 + 1 : ℝ) * Real.sqrt (j.1 + 1 : ℝ) by positivity,
        show (0 : ℝ) ≤ 3 * ((p : ℝ) * Real.sqrt (p : ℝ)) by positivity]
    have hinv_p : 1 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
        3 / ((j.1 + 1 : ℝ) * Real.sqrt (j.1 + 1 : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hvpd_vk : (v : ℝ) ^ (p + d) / (v : ℝ) ^ k = 1 / (v : ℝ) ^ L := by
      rw [← hpd_add, pow_add (v : ℝ) (p + d) L]
      have h1 : (v : ℝ) ^ (p + d) ≠ 0 := by positivity
      have h2 : (v : ℝ) ^ L ≠ 0 := by positivity
      field_simp [h1, h2]
    have hfac_split : ((k + 1).factorial : ℝ) / ((p.factorial : ℝ) * (d.factorial : ℝ)) =
        ((k : ℝ) + 1) * ((k.factorial : ℝ) / ((p + d).factorial : ℝ)) *
          (((p + d).factorial : ℝ) / ((p.factorial : ℝ) * (d.factorial : ℝ))) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hpd_ne : ((p + d).factorial : ℝ) ≠ 0 := by positivity
      have hp_ne : (p.factorial : ℝ) ≠ 0 := by positivity
      have hd_ne : (d.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hpd_ne, hp_ne, hd_ne]
    have hcomb : ((k + 1).factorial : ℝ) *
          (((v : ℝ) ^ (p + d) * ((p : ℝ) ^ p * (d : ℝ) ^ d / ((p + d : ℕ) : ℝ) ^ (p + d))) /
            ((p.factorial : ℝ) * (d.factorial : ℝ))) / ((p : ℝ) * (d : ℝ)) / (v : ℝ) ^ k ≤
        6 * (((k : ℝ) * Real.sqrt (k : ℝ)) /
          (((j.1 + 1 : ℝ) * Real.sqrt (j.1 + 1 : ℝ)) * ((d : ℝ) * Real.sqrt (d : ℝ)))) *
          (10 : ℝ) ^ L := by
      have h1 : ((k + 1).factorial : ℝ) *
            (((v : ℝ) ^ (p + d) * ((p : ℝ) ^ p * (d : ℝ) ^ d / ((p + d : ℕ) : ℝ) ^ (p + d))) /
              ((p.factorial : ℝ) * (d.factorial : ℝ))) / ((p : ℝ) * (d : ℝ)) / (v : ℝ) ^ k =
          ((k : ℝ) + 1) * (((k.factorial : ℝ) / ((p + d).factorial : ℝ)) *
            ((v : ℝ) ^ (p + d) / (v : ℝ) ^ k)) *
          ((((p + d).factorial : ℝ) / ((p.factorial : ℝ) * (d.factorial : ℝ))) *
            ((p : ℝ) ^ p * (d : ℝ) ^ d / ((p + d : ℕ) : ℝ) ^ (p + d))) /
          ((p : ℝ) * (d : ℝ)) := by
        rw [show ((k + 1).factorial : ℝ) *
              (((v : ℝ) ^ (p + d) * ((p : ℝ) ^ p * (d : ℝ) ^ d / ((p + d : ℕ) : ℝ) ^ (p + d))) /
                ((p.factorial : ℝ) * (d.factorial : ℝ))) =
            (((k + 1).factorial : ℝ) / ((p.factorial : ℝ) * (d.factorial : ℝ))) *
              ((v : ℝ) ^ (p + d) * ((p : ℝ) ^ p * (d : ℝ) ^ d / ((p + d : ℕ) : ℝ) ^ (p + d))) by
            ring, hfac_split]
        ring
      rw [h1, hvpd_vk]
      have hkvL : ((k.factorial : ℝ) / ((p + d).factorial : ℝ)) * (1 / (v : ℝ) ^ L) ≤
          (10 : ℝ) ^ L := by
        calc ((k.factorial : ℝ) / ((p + d).factorial : ℝ)) * (1 / (v : ℝ) ^ L)
            ≤ (k : ℝ) ^ L * (1 / (v : ℝ) ^ L) :=
              mul_le_mul_of_nonneg_right hfac_pd (by positivity)
          _ = (k : ℝ) ^ L / (v : ℝ) ^ L := by ring
          _ ≤ (10 : ℝ) ^ L := hkv_pow
      calc ((k : ℝ) + 1) * (((k.factorial : ℝ) / ((p + d).factorial : ℝ)) * (1 / (v : ℝ) ^ L)) *
              ((((p + d).factorial : ℝ) / ((p.factorial : ℝ) * (d.factorial : ℝ))) *
                ((p : ℝ) ^ p * (d : ℝ) ^ d / ((p + d : ℕ) : ℝ) ^ (p + d))) /
              ((p : ℝ) * (d : ℝ))
          ≤ (2 * (k : ℝ)) * (10 : ℝ) ^ L *
              (Real.sqrt ((p + d : ℕ) : ℝ) / (Real.sqrt (p : ℝ) * Real.sqrt (d : ℝ))) /
              ((p : ℝ) * (d : ℝ)) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul (mul_le_mul hk1_le hkvL (by positivity) (by positivity))
              hstir (by positivity) (by positivity)
        _ ≤ (2 * (k : ℝ)) * (10 : ℝ) ^ L *
              (Real.sqrt (k : ℝ) / (Real.sqrt (p : ℝ) * Real.sqrt (d : ℝ))) /
              ((p : ℝ) * (d : ℝ)) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hsqrt_pd (by positivity)) (by positivity)) (by positivity)
        _ = 2 * ((k : ℝ) * Real.sqrt (k : ℝ)) * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) *
              (1 / ((d : ℝ) * Real.sqrt (d : ℝ))) * (10 : ℝ) ^ L := by ring
        _ ≤ 2 * ((k : ℝ) * Real.sqrt (k : ℝ)) * (3 / ((j.1 + 1 : ℝ) * Real.sqrt (j.1 + 1 : ℝ))) *
              (1 / ((d : ℝ) * Real.sqrt (d : ℝ))) * (10 : ℝ) ^ L := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
              (by positivity)
            exact mul_le_mul_of_nonneg_left hinv_p (by positivity)
        _ = 6 * (((k : ℝ) * Real.sqrt (k : ℝ)) /
              (((j.1 + 1 : ℝ) * Real.sqrt (j.1 + 1 : ℝ)) * ((d : ℝ) * Real.sqrt (d : ℝ)))) *
              (10 : ℝ) ^ L := by
            have hne1 : (j.1 + 1 : ℝ) * Real.sqrt (j.1 + 1 : ℝ) ≠ 0 := by positivity
            have hne2 : (d : ℝ) * Real.sqrt (d : ℝ) ≠ 0 := by positivity
            field_simp [hne1, hne2]
            ring
    have hrew : ((k + 1).factorial : ℝ) *
          (((v : ℝ) ^ (p + d) * ((p : ℝ) ^ p * (d : ℝ) ^ d / ((p + d : ℕ) : ℝ) ^ (p + d))) /
            ((p.factorial : ℝ) * (d.factorial : ℝ)) *
            (C_S * (γ + (n : ℝ) + 1 + 1) * ((L : ℝ) + 2) / (p : ℝ)) *
            (3 * C_S * ((v : ℝ) - (k : ℝ) + (γ + (n : ℝ) + 1) + 3) / (d : ℝ)) *
            (((r : ℝ) + 1) ^ q / (q.factorial : ℝ)) * ((r : ℝ) + 1) / (v : ℝ) ^ k) =
        3 * C_S ^ 2 * (γ + (n : ℝ) + 2) * ((v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4) *
          (((k + 1).factorial : ℝ) *
            (((v : ℝ) ^ (p + d) * ((p : ℝ) ^ p * (d : ℝ) ^ d / ((p + d : ℕ) : ℝ) ^ (p + d))) /
              ((p.factorial : ℝ) * (d.factorial : ℝ))) / ((p : ℝ) * (d : ℝ)) / (v : ℝ) ^ k) *
          (((L : ℝ) + 2) * (((r : ℝ) + 1) ^ q * ((r : ℝ) + 1) / (q.factorial : ℝ))) := by
      ring
    refine hmul_raw.trans ?_
    rw [hrew, hq_pow, ← hd_eq]
    have hvk_nn : 0 ≤ (v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4 := by linarith
    calc 3 * C_S ^ 2 * (γ + (n : ℝ) + 2) * ((v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4) *
            (((k + 1).factorial : ℝ) *
              (((v : ℝ) ^ (p + d) * ((p : ℝ) ^ p * (d : ℝ) ^ d / ((p + d : ℕ) : ℝ) ^ (p + d))) /
                ((p.factorial : ℝ) * (d.factorial : ℝ))) / ((p : ℝ) * (d : ℝ)) / (v : ℝ) ^ k) *
            (((L : ℝ) + 2) * (((r : ℝ) + 1) ^ (L - 1) / ((L - 2).factorial : ℝ)))
        ≤ 3 * C_S ^ 2 * (γ + (n : ℝ) + 2) * ((v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4) *
            (6 * (((k : ℝ) * Real.sqrt (k : ℝ)) /
              (((j.1 + 1 : ℝ) * Real.sqrt (j.1 + 1 : ℝ)) * ((d : ℝ) * Real.sqrt (d : ℝ)))) *
              (10 : ℝ) ^ L) *
            (((L : ℝ) + 2) * (((r : ℝ) + 1) ^ (L - 1) / ((L - 2).factorial : ℝ))) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcomb (by positivity)) (by positivity)
      _ = 18 * C_S ^ 2 * (((k : ℝ) * Real.sqrt (k : ℝ)) /
            (((j.1 + 1 : ℝ) * Real.sqrt (j.1 + 1 : ℝ)) * ((d : ℝ) * Real.sqrt (d : ℝ)))) *
            (γ + (n : ℝ) + 2) * ((v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4) *
            (((L : ℝ) + 2) * (10 : ℝ) ^ L * ((r : ℝ) + 1) ^ (L - 1) /
              ((L - 2).factorial : ℝ)) := by ring
      _ ≤ 18 * C_S ^ 2 * (((k : ℝ) * Real.sqrt (k : ℝ)) /
            (((j.1 + 1 : ℝ) * Real.sqrt (j.1 + 1 : ℝ)) * ((d : ℝ) * Real.sqrt (d : ℝ)))) *
            (γ + (n : ℝ) + 2) * ((v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4) *
            ((1 / 16 : ℝ) ^ n * (1 / 4 : ℝ) ^ r) :=
          mul_le_mul_of_nonneg_left htailL (by positivity)
      _ = _ := by ring

/-- **Pigeonhole Tail Lemma**: uniform bound on `Vol(T(k, v, γ) \ S_k(γ + m₀, v))` for `m₀ ≥ 14`
and `1 ≤ k ≤ 10 v`. -/
private lemma exists_volume_upperBarrierRegion_sdiff_le :
    ∃ K : ℝ, 0 < K ∧ ∀ {k v : ℕ}, 1 ≤ k → 1 ≤ v → k ≤ 10 * v →
      ∀ {γ : ℝ}, 0 ≤ γ → ∀ {m0 : ℕ}, 14 ≤ m0 →
        let n_min := max m0 ⌊(k : ℝ) - (v : ℝ) - γ⌋₊
        (volume (upperBarrierRegion k (v : ℝ) γ \
            smirnovRegion k (γ + (m0 : ℝ)) (v : ℝ))).toReal ≤
          K * (1 / 16 : ℝ) ^ n_min * (γ + (n_min : ℝ) + 2) *
            ((v : ℝ) - (k : ℝ) + γ + (n_min : ℝ) + 4) / ((k + 1).factorial : ℝ) := by
  obtain ⟨C0, hC0_pos, hsmir0⟩ := exists_smirnovProb_le
  set C_S := max 1 C0
  have hCS1 : 1 ≤ C_S := le_max_left _ _
  have hsmir : ∀ {m : ℕ}, 1 ≤ m → ∀ {u v : ℝ}, 0 < u → 0 < v → 0 < u + v - (m : ℝ) →
      smirnovProb m u v ≤ C_S * (u + 1) * (u + v - (m : ℝ) + 1) / (m : ℝ) :=
    fun {_m} hm {_u _v} hu hv hw ↦
      (hsmir0 hm hu hv hw).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
          (by linarith)) (by positivity))
  refine ⟨8 * (3 * C_S + 324 * C_S ^ 2), by positivity, fun {k v} hk hv hkv {γ} hγ {m0} hm0 ↦ ?_⟩
  intro n_min
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set N_hi := 5 * (k + 1)
  set R_hi := 10 * (k + 1)
  -- Index set of valid `(n, r, j)` triples
  let idxSet : Finset (ℕ × ℕ × Fin k) :=
    ((Finset.Icc n_min N_hi ×ˢ Finset.range R_hi) ×ˢ Finset.univ).map
      ⟨fun x ↦ (x.1.1, x.1.2, x.2), fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        rfl⟩
  let blockOf : ℕ × ℕ × Fin k → Set (Fin k → ℝ) := fun ⟨n, r, j⟩ ↦
    let L0 := ⌊(2 : ℝ) ^ n * (3 / 2 : ℝ) ^ r / 5⌋₊
    let L := L0 / 2
    if _ : L0 ≤ j.1 + 1 then
      let m : Fin k := ⟨j.1 - (L - 1), by omega⟩
      {ξ | ξ ∈ upperSimplexRegion k ∧
        0 < (v : ℝ) * ξ m ∧ (v : ℝ) * ξ m < (v : ℝ) * ξ j ∧ (v : ℝ) * ξ j < (v : ℝ) ∧
        (j.1 + 1 : ℝ) - (γ + (n : ℝ) + 1) ≤ (v : ℝ) * ξ j ∧
        (v : ℝ) * ξ j ≤ (j.1 + 1 : ℝ) - (γ + (n : ℝ)) ∧
        (v : ℝ) * ξ j - ((r : ℝ) + 1) ≤ (v : ℝ) * ξ m ∧
        ∀ i : Fin k, (i.1 + 1 : ℝ) - (γ + (n : ℝ) + 1) ≤ (v : ℝ) * ξ i}
    else ∅
  -- Step 1: Pigeonhole covering of `(T \ S) \ simplexBoundary k` by `⋃ x ∈ idxSet, blockOf x`.
  have hcov : (upperBarrierRegion k (v : ℝ) γ \ smirnovRegion k (γ + (m0 : ℝ)) (v : ℝ)) \
      simplexBoundary k ⊆ ⋃ x ∈ idxSet, blockOf x := by
    intro ξ ⟨⟨hξT, hξnotS⟩, hξnb⟩
    rcases mem_upperBarrierRegion_iff.mp hξT with ⟨hξS, hbar2⟩
    rcases mem_upperSimplexRegion_iff.mp hξS with ⟨h0, h1, hmono⟩
    have h0_lt : ∀ i : Fin k, 0 < ξ i := fun i ↦
      lt_of_le_of_ne (h0 i) (fun h ↦ hξnb (Or.inl (Or.inl (mem_iUnion.mpr ⟨i, h.symm⟩))))
    have h1_lt : ∀ i : Fin k, ξ i < 1 := fun i ↦
      lt_of_le_of_ne (h1 i) (fun h ↦ hξnb (Or.inl (Or.inr (mem_iUnion.mpr ⟨i, h⟩))))
    have hstrict : StrictMono ξ := fun i1 i2 hi ↦
      lt_of_le_of_ne (hmono hi.le) fun h ↦
        hξnb (Or.inr (mem_iUnion.mpr ⟨i1, mem_iUnion.mpr ⟨i2, mem_iUnion.mpr ⟨hi.ne, h⟩⟩⟩))
    -- Pick `j : Fin k` maximizing `(i.1 + 1 : ℝ) - (v : ℝ) * ξ i`.
    obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin k ↦ (i.1 + 1 : ℝ) - (v : ℝ) * ξ i) Finset.univ_nonempty
    set M := (j.1 + 1 : ℝ) - (v : ℝ) * ξ j
    have hM_gt : γ + (m0 : ℝ) < M := by
      by_contra hle
      push Not at hle
      refine hξnotS (mem_smirnovRegion_iff.mpr ⟨h0, h1, hmono, fun i ↦ ?_⟩)
      rw [div_le_iff₀ hv_pos]
      have hi := hj_max i (Finset.mem_univ i)
      linarith
    have hM_ge_kv : (k : ℝ) - (v : ℝ) ≤ M := by
      let last : Fin k := ⟨k - 1, by omega⟩
      have hlast := hj_max last (Finset.mem_univ last)
      have hlast_idx : (last.1 : ℝ) + 1 = (k : ℝ) := by
        dsimp only [last]; rw [Nat.cast_sub hk]; push_cast; ring
      have hlast_v : (v : ℝ) * ξ last ≤ (v : ℝ) := by nlinarith [h1 last]
      linarith
    set n : ℕ := ⌊M - γ⌋₊
    have hn_ge_m0 : m0 ≤ n := Nat.le_floor (by linarith)
    have hn_ge_kv : ⌊(k : ℝ) - (v : ℝ) - γ⌋₊ ≤ n := Nat.floor_mono (by linarith)
    have hn_ge_min : n_min ≤ n := max_le hn_ge_m0 hn_ge_kv
    have hn_ge14 : 14 ≤ n := le_trans hm0 hn_ge_m0
    have hM_lo : γ + (n : ℝ) ≤ M := by
      have := Nat.floor_le (show 0 ≤ M - γ by linarith)
      linarith
    have hM_hi : M < γ + (n : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (M - γ)
      linarith
    -- Pigeonhole on `r : ℕ` for the sum `∑_{i ≤ j} 2^{-(t - x_i)} ≥ 2^n`.
    set t : ℝ := (v : ℝ) * ξ j
    have hsum_ge : (2 : ℝ) ^ n ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j.1), (2 : ℝ) ^ (-(t - (v : ℝ) * ξ i)) := by
      have hbj := hbar2 j
      have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
      have hmul : (2 : ℝ) ^ (-t) * (2 : ℝ) ^ ((j.1 + 1 : ℝ) - γ) ≤
          (2 : ℝ) ^ (-t) * ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j.1),
            (2 : ℝ) ^ ((v : ℝ) * ξ i) :=
        mul_le_mul_of_nonneg_left hbj (by positivity)
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Finset.mul_sum] at hmul
      have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j.1),
          (2 : ℝ) ^ (-t) * (2 : ℝ) ^ ((v : ℝ) * ξ i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j.1),
            (2 : ℝ) ^ (-(t - (v : ℝ) * ξ i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [hsum_eq] at hmul
      have h2n_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (-t + ((j.1 + 1 : ℝ) - γ)) := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        dsimp only [M, t] at hM_lo ⊢; linarith
      exact h2n_le.trans hmul
    -- Bucket each `i ≤ j` by `r = ⌊t - v * ξ i⌋₊ ≤ ⌊t⌋₊`.
    let R_buck : ℕ := ⌊t⌋₊ + 1
    let bucket : ℕ → Finset (Fin k) := fun r ↦
      Finset.univ.filter fun i : Fin k ↦ i.1 ≤ j.1 ∧ ⌊t - (v : ℝ) * ξ i⌋₊ = r
    have hsum_buck : ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j.1),
          (2 : ℝ) ^ (-(t - (v : ℝ) * ξ i)) ≤
        ∑ r ∈ Finset.range R_buck, ((bucket r).card : ℝ) * (1 / 2 : ℝ) ^ r := by
      have hdisj : (Finset.range R_buck : Set ℕ).PairwiseDisjoint bucket := by
        intro r1 _ r2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact hne ((Finset.mem_filter.mp hi1).2.2.symm.trans (Finset.mem_filter.mp hi2).2.2)
      have hbiU : (Finset.range R_buck).biUnion bucket =
          Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j.1) := by
        ext i
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
          true_and, bucket]
        constructor
        · rintro ⟨_, _, hij, _⟩; exact hij
        · intro hij
          refine ⟨⌊t - (v : ℝ) * ξ i⌋₊, ?_, hij, rfl⟩
          have hle_t : t - (v : ℝ) * ξ i ≤ t := by nlinarith [h0 i]
          have hfl : ⌊t - (v : ℝ) * ξ i⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hle_t
          dsimp only [R_buck]; omega
      rw [← hbiU, Finset.sum_biUnion hdisj]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      calc ∑ i ∈ bucket r, (2 : ℝ) ^ (-(t - (v : ℝ) * ξ i))
          ≤ ∑ _ ∈ bucket r, (1 / 2 : ℝ) ^ r := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hbi := (Finset.mem_filter.mp hi).2
            have hnn : 0 ≤ t - (v : ℝ) * ξ i := by
              dsimp only [t]
              have := hmono (show i ≤ j from Fin.mk_le_mk.mpr hbi.1)
              nlinarith
            have hfl : (r : ℝ) ≤ t - (v : ℝ) * ξ i := by
              rw [← hbi.2]; exact Nat.floor_le hnn
            rw [show (1 / 2 : ℝ) ^ r = (2 : ℝ) ^ (-(r : ℝ)) by
              rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_neg (by norm_num)]]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = ((bucket r).card : ℝ) * (1 / 2 : ℝ) ^ r := by simp
    -- Pigeonhole: some `r ∈ range R_buck` has `(bucket r).card ≥ 2^n * (3/2)^r / 5`.
    have hex_r : ∃ r : ℕ, (2 : ℝ) ^ n * (3 / 2 : ℝ) ^ r / 5 ≤ ((bucket r).card : ℝ) := by
      by_contra hall
      push Not at hall
      have hlt : ∑ r ∈ Finset.range R_buck, ((bucket r).card : ℝ) * (1 / 2 : ℝ) ^ r <
          (2 : ℝ) ^ n := by
        have h1 : ∑ r ∈ Finset.range R_buck, ((bucket r).card : ℝ) * (1 / 2 : ℝ) ^ r ≤
            ∑ r ∈ Finset.range R_buck, ((2 : ℝ) ^ n * (3 / 2 : ℝ) ^ r / 5) * (1 / 2 : ℝ) ^ r :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (hall r).le (by positivity)
        have h2 : ∑ r ∈ Finset.range R_buck,
              ((2 : ℝ) ^ n * (3 / 2 : ℝ) ^ r / 5) * (1 / 2 : ℝ) ^ r =
            ((2 : ℝ) ^ n / 5) * ∑ r ∈ Finset.range R_buck, (3 / 4 : ℝ) ^ r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [show (3 / 4 : ℝ) ^ r = (3 / 2 : ℝ) ^ r * (1 / 2 : ℝ) ^ r by
            rw [← mul_pow]; norm_num]
          ring
        have h3 : ∑ r ∈ Finset.range R_buck, (3 / 4 : ℝ) ^ r < 4 := by
          rw [geom_sum_eq (by norm_num : (3 / 4 : ℝ) ≠ 1),
            div_lt_iff_of_neg (by norm_num : (3 / 4 : ℝ) - 1 < 0)]
          have : (0 : ℝ) < (3 / 4 : ℝ) ^ R_buck := by positivity
          linarith
        have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        nlinarith
      linarith
    obtain ⟨r, hr_card⟩ := hex_r
    set L0 := ⌊(2 : ℝ) ^ n * (3 / 2 : ℝ) ^ r / 5⌋₊
    set L := L0 / 2
    have hL0_le_card : L0 ≤ (bucket r).card := by
      have : (L0 : ℝ) ≤ ((bucket r).card : ℝ) :=
        (Nat.floor_le (by positivity)).trans hr_card
      exact_mod_cast this
    have hcard_le_j : (bucket r).card ≤ j.1 + 1 := by
      have hsub_j : bucket r ⊆ Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j.1) :=
        fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2.1⟩
      calc (bucket r).card ≤ (Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j.1)).card :=
            Finset.card_le_card hsub_j
        _ ≤ j.1 + 1 := by
            have hsub_img : (Finset.univ.filter (fun i : Fin k ↦ i.1 ≤ j.1)).image Fin.val ⊆
                Finset.range (j.1 + 1) := by
              intro a ha
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
              exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
            rw [← Finset.card_image_of_injective _ Fin.val_injective]
            exact (Finset.card_le_card hsub_img).trans_eq (Finset.card_range _)
    have hL0j : L0 ≤ j.1 + 1 := hL0_le_card.trans hcard_le_j
    -- Show `n ≤ N_hi` and `r < R_hi`!
    have hL0_lt : (2 : ℝ) ^ n * (3 / 2 : ℝ) ^ r / 5 < (k : ℝ) + 1 := by
      have h1 : (2 : ℝ) ^ n * (3 / 2 : ℝ) ^ r / 5 < (L0 : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (L0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (hL0j.trans j.isLt)
      linarith
    have hn_le_Nhi : n ≤ N_hi := by
      have h1 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      have h32 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
      have h2 : (n : ℝ) < 5 * ((k : ℝ) + 1) := by nlinarith
      exact_mod_cast h2.le
    have hr_lt_Rhi : r < R_hi := by
      have h1 : 1 + (r : ℝ) / 2 ≤ (3 / 2 : ℝ) ^ r := by
        have haux : ∀ s : ℕ, 1 + (s : ℝ) / 2 ≤ (3 / 2 : ℝ) ^ s := by
          intro s
          induction s with
          | zero => simp
          | succ m ih =>
            rw [pow_succ]; push_cast
            have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            nlinarith
        exact haux r
      have h2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have h2 : (r : ℝ) < 10 * ((k : ℝ) + 1) := by nlinarith
      exact_mod_cast h2
    -- Show `t - (r + 1) ≤ (v : ℝ) * ξ m` where `m = ⟨j.1 - (L - 1), _⟩`.
    obtain ⟨hL1600, _⟩ := middle_factorial_tail_le (r := r) hn_ge14
    have h2L : 2 * L ≤ L0 := Nat.mul_div_le L0 2
    let m : Fin k := ⟨j.1 - (L - 1), by omega⟩
    have hm_val : m.1 = j.1 + 1 - L := by dsimp only [m]; omega
    have hxm_ge : t - ((r : ℝ) + 1) ≤ (v : ℝ) * ξ m := by
      -- At most `L` indices `i ≤ j` have `m.1 ≤ i.1`, while `bucket r` has `≥ L0 ≥ 2L > L` items.
      let tailFin : Finset (Fin k) :=
        Finset.univ.filter fun i : Fin k ↦ m.1 ≤ i.1 ∧ i.1 ≤ j.1
      have htail_card : tailFin.card ≤ L := by
        have hsub_t : tailFin.image (fun i : Fin k ↦ i.1 - m.1) ⊆ Finset.range L := by
          intro a ha
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
          have hhi := (Finset.mem_filter.mp hi).2
          exact Finset.mem_range.mpr (by omega)
        have hinj : Set.InjOn (fun i : Fin k ↦ i.1 - m.1) (tailFin : Set (Fin k)) := by
          intro i1 hi1 i2 hi2 h
          dsimp only at h
          have h1' := (Finset.mem_filter.mp hi1).2
          have h2' := (Finset.mem_filter.mp hi2).2
          exact Fin.ext (by omega)
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hsub_t).trans_eq (Finset.card_range L)
      have hne_sdiff : (bucket r \ tailFin).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub_bt : bucket r ⊆ tailFin := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub_bt
        omega
      obtain ⟨i0, hi0⟩ := hne_sdiff
      have hi0_b := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi0).1).2
      have hi0_nt := (Finset.mem_sdiff.mp hi0).2
      have hi0_lt_m : i0.1 < m.1 := by
        by_contra hge
        push Not at hge
        exact hi0_nt (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hge, hi0_b.1⟩)
      have hi0_fl : t - (v : ℝ) * ξ i0 < (r : ℝ) + 1 := by
        rw [← hi0_b.2]; exact Nat.lt_floor_add_one _
      have hmono_i0 : ξ i0 ≤ ξ m := hmono (Fin.mk_le_mk.mpr hi0_lt_m.le)
      nlinarith
    -- Assemble membership in `⋃ x ∈ idxSet, blockOf x`.
    refine mem_iUnion₂.mpr ⟨(n, r, j), ?_, ?_⟩
    · simp only [idxSet, Finset.mem_map, Finset.mem_product, Finset.mem_Icc, Finset.mem_range,
        Finset.mem_univ, and_true]
      exact ⟨((n, r), j), ⟨⟨hn_ge_min, hn_le_Nhi⟩, hr_lt_Rhi⟩, rfl⟩
    · dsimp only [blockOf]
      split_ifs with hcond
      · refine ⟨hξS, mul_pos hv_pos (h0_lt m),
          mul_lt_mul_of_pos_left (hstrict (Fin.mk_lt_mk.mpr (by omega))) hv_pos,
          by nlinarith [h1_lt j],
          by dsimp only [M] at hM_hi; linarith,
          by dsimp only [M] at hM_lo; linarith,
          hxm_ge,
          fun i ↦ by have := hj_max i (Finset.mem_univ i); dsimp only [M] at this hM_hi; linarith⟩
      · exact absurd hL0j hcond
  -- Step 2: Apply finite subadditivity and sum `volume_single_block_le` over `(n, r, j)`.
  have hvol_le_sum :
      (volume (upperBarrierRegion k (v : ℝ) γ \ smirnovRegion k (γ + (m0 : ℝ)) (v : ℝ))).toReal ≤
        ∑ n ∈ Finset.Icc n_min N_hi, ∑ r ∈ Finset.range R_hi, ∑ j : Fin k,
          (volume (blockOf (n, r, j))).toReal := by
    have hdiff_eq : volume (upperBarrierRegion k (v : ℝ) γ \
        smirnovRegion k (γ + (m0 : ℝ)) (v : ℝ)) =
        volume ((upperBarrierRegion k (v : ℝ) γ \ smirnovRegion k (γ + (m0 : ℝ)) (v : ℝ)) \
          simplexBoundary k) :=
      (measure_sdiff_null (volume_simplexBoundary k)).symm
    have hfin_block : ∀ x ∈ idxSet, volume (blockOf x) ≠ ⊤ := fun ⟨n, r, j⟩ _ ↦ by
      dsimp only [blockOf]
      split_ifs
      · refine ((measure_mono (t := upperSimplexRegion k) ?_).trans_lt
          ((volume_upperSimplexRegion_le_one k).trans_lt ENNReal.one_lt_top)).ne
        exact fun _ h ↦ h.1
      · simp
    have henn : volume (upperBarrierRegion k (v : ℝ) γ \
        smirnovRegion k (γ + (m0 : ℝ)) (v : ℝ)) ≤
        ∑ x ∈ idxSet, volume (blockOf x) := by
      rw [hdiff_eq]
      exact (measure_mono hcov).trans (measure_biUnion_finset_le idxSet blockOf)
    have hto := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin_block) henn
    rw [ENNReal.toReal_sum hfin_block] at hto
    refine hto.trans_eq ?_
    simp only [idxSet, Finset.sum_map, Finset.sum_product]
    rfl
  -- Step 3: Multiply by `(k + 1)!` and bound the triple sum.
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
  rw [le_div_iff₀ hfac_pos, mul_comm]
  calc ((k + 1).factorial : ℝ) *
        (volume (upperBarrierRegion k (v : ℝ) γ \ smirnovRegion k (γ + (m0 : ℝ)) (v : ℝ))).toReal
      ≤ ((k + 1).factorial : ℝ) *
          ∑ n ∈ Finset.Icc n_min N_hi, ∑ r ∈ Finset.range R_hi, ∑ j : Fin k,
            (volume (blockOf (n, r, j))).toReal :=
        mul_le_mul_of_nonneg_left hvol_le_sum hfac_pos.le
    _ = ∑ n ∈ Finset.Icc n_min N_hi, ∑ r ∈ Finset.range R_hi, ∑ j : Fin k,
          ((k + 1).factorial : ℝ) * (volume (blockOf (n, r, j))).toReal := by
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ n ∈ Finset.Icc n_min N_hi, ∑ r ∈ Finset.range R_hi,
          (3 * C_S + 324 * C_S ^ 2) * (γ + (n : ℝ) + 2) *
            ((v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4) * (1 / 16 : ℝ) ^ n * (1 / 4 : ℝ) ^ r := by
        refine Finset.sum_le_sum fun n hn ↦ Finset.sum_le_sum fun r _ ↦ ?_
        have hn_min : n_min ≤ n := (Finset.mem_Icc.mp hn).1
        have hn14 : 14 ≤ n := le_trans hm0 (le_trans (le_max_left _ _) hn_min)
        have hny : (k : ℝ) - (v : ℝ) < γ + (n : ℝ) + 1 := by
          have hfl : ⌊(k : ℝ) - (v : ℝ) - γ⌋₊ ≤ n := le_trans (le_max_right _ _) hn_min
          have hlt := Nat.lt_floor_add_one ((k : ℝ) - (v : ℝ) - γ)
          have hfl_r : (⌊(k : ℝ) - (v : ℝ) - γ⌋₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hfl
          linarith
        have hvk_nn : 0 ≤ (v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4 := by linarith
        have hj_pt : ∀ j : Fin k,
            ((k + 1).factorial : ℝ) * (volume (blockOf (n, r, j))).toReal ≤
              (if j.1 = k - 1 then 3 * C_S
               else 18 * C_S ^ 2 * (((k : ℝ) * Real.sqrt (k : ℝ)) /
                 (((j.1 + 1 : ℝ) * Real.sqrt (j.1 + 1 : ℝ)) *
                   (((k - (j.1 + 1) : ℕ) : ℝ) * Real.sqrt ((k - (j.1 + 1) : ℕ) : ℝ))))) *
                (γ + (n : ℝ) + 2) * ((v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4) *
                (1 / 16 : ℝ) ^ n * (1 / 4 : ℝ) ^ r := by
          intro j
          dsimp only [blockOf]
          split_ifs with hL0j hjk
          · have hb := volume_single_block_le hCS1 hsmir hk hv hkv hγ hn14 hny hL0j
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjk h)] at hb
            exact hb
          · have hb := volume_single_block_le hCS1 hsmir hk hv hkv hγ hn14 hny hL0j
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk)] at hb
            exact hb
          · simp only [measure_empty, ENNReal.toReal_zero, mul_zero]; positivity
          · simp only [measure_empty, ENNReal.toReal_zero, mul_zero]; positivity
        calc ∑ j : Fin k, ((k + 1).factorial : ℝ) * (volume (blockOf (n, r, j))).toReal
            ≤ ∑ j : Fin k,
                (if j.1 = k - 1 then 3 * C_S
                 else 18 * C_S ^ 2 * (((k : ℝ) * Real.sqrt (k : ℝ)) /
                   (((j.1 + 1 : ℝ) * Real.sqrt (j.1 + 1 : ℝ)) *
                     (((k - (j.1 + 1) : ℕ) : ℝ) * Real.sqrt ((k - (j.1 + 1) : ℕ) : ℝ))))) *
                  ((γ + (n : ℝ) + 2) * ((v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4) *
                    (1 / 16 : ℝ) ^ n * (1 / 4 : ℝ) ^ r) :=
              Finset.sum_le_sum fun j _ ↦ (hj_pt j).trans_eq (by ring)
          _ = (∑ j : Fin k, if j.1 = k - 1 then 3 * C_S
                else 18 * C_S ^ 2 * (((k : ℝ) * Real.sqrt (k : ℝ)) /
                  (((j.1 + 1 : ℝ) * Real.sqrt (j.1 + 1 : ℝ)) *
                    (((k - (j.1 + 1) : ℕ) : ℝ) * Real.sqrt ((k - (j.1 + 1) : ℕ) : ℝ))))) *
                ((γ + (n : ℝ) + 2) * ((v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4) *
                  (1 / 16 : ℝ) ^ n * (1 / 4 : ℝ) ^ r) := (Finset.sum_mul _ _ _).symm
          _ ≤ (3 * C_S + 324 * C_S ^ 2) *
                ((γ + (n : ℝ) + 2) * ((v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4) *
                  (1 / 16 : ℝ) ^ n * (1 / 4 : ℝ) ^ r) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              let last : Fin k := ⟨k - 1, by omega⟩
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
              have hlast_term : (if last.1 = k - 1 then 3 * C_S
                  else 18 * C_S ^ 2 * (((k : ℝ) * Real.sqrt (k : ℝ)) /
                    (((last.1 + 1 : ℝ) * Real.sqrt (last.1 + 1 : ℝ)) *
                      (((k - (last.1 + 1) : ℕ) : ℝ) * Real.sqrt ((k - (last.1 + 1) : ℕ) : ℝ))))) =
                  3 * C_S := by simp [last]
              rw [hlast_term]
              have herase_eq : ∑ j ∈ Finset.univ.erase last,
                    (if j.1 = k - 1 then 3 * C_S
                     else 18 * C_S ^ 2 * (((k : ℝ) * Real.sqrt (k : ℝ)) /
                       (((j.1 + 1 : ℝ) * Real.sqrt (j.1 + 1 : ℝ)) *
                         (((k - (j.1 + 1) : ℕ) : ℝ) * Real.sqrt ((k - (j.1 + 1) : ℕ) : ℝ))))) =
                  18 * C_S ^ 2 * ∑ a ∈ Finset.Icc 1 (k - 1),
                    ((k : ℝ) * Real.sqrt (k : ℝ)) /
                      (((a : ℝ) * Real.sqrt (a : ℝ)) *
                        (((k - a : ℕ) : ℝ) * Real.sqrt ((k - a : ℕ) : ℝ))) := by
                rw [Finset.mul_sum]
                refine Finset.sum_bij (fun j _ ↦ j.1 + 1)
                  (fun j hj ↦ ?_) (fun j1 _ j2 _ h ↦ Fin.ext (by omega))
                  (fun a ha ↦ ⟨⟨a - 1, by simp only [Finset.mem_Icc] at ha; omega⟩, ?_, ?_⟩)
                  (fun j hj ↦ ?_)
                · have hne : j ≠ last := (Finset.mem_erase.mp hj).1
                  have hne_val : j.1 ≠ k - 1 := fun h ↦ hne (Fin.ext h)
                  simp only [Finset.mem_Icc]; omega
                · simp only [Finset.mem_Icc] at ha
                  refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
                  have := congrArg Fin.val h; dsimp only [last] at this; omega
                · simp only [Finset.mem_Icc] at ha; dsimp only; omega
                · have hne : j ≠ last := (Finset.mem_erase.mp hj).1
                  have hne_val : j.1 ≠ k - 1 := fun h ↦ hne (Fin.ext h)
                  simp only [hne_val, ↓reduceIte]; push_cast; rfl
              rw [herase_eq]
              have hsym := sum_symmetric_three_halves_le k
              nlinarith [mul_le_mul_of_nonneg_left hsym (by positivity : 0 ≤ 18 * C_S ^ 2)]
          _ = _ := by ring
    _ ≤ (8 * (3 * C_S + 324 * C_S ^ 2)) * (1 / 16 : ℝ) ^ n_min * (γ + (n_min : ℝ) + 2) *
          ((v : ℝ) - (k : ℝ) + γ + (n_min : ℝ) + 4) := by
        -- Sum out `r` first (factor ≤ 2), then shift `n = n_min + s` (factor ≤ 4).
        have hr_step : ∀ n ∈ Finset.Icc n_min N_hi,
            ∑ r ∈ Finset.range R_hi,
              (3 * C_S + 324 * C_S ^ 2) * (γ + (n : ℝ) + 2) *
                ((v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4) * (1 / 16 : ℝ) ^ n * (1 / 4 : ℝ) ^ r ≤
            2 * ((3 * C_S + 324 * C_S ^ 2) * (γ + (n : ℝ) + 2) *
              ((v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4) * (1 / 16 : ℝ) ^ n) := by
          intro n hn
          have hn_min : n_min ≤ n := (Finset.mem_Icc.mp hn).1
          have hny : (k : ℝ) - (v : ℝ) < γ + (n : ℝ) + 1 := by
            have hfl : ⌊(k : ℝ) - (v : ℝ) - γ⌋₊ ≤ n := le_trans (le_max_right _ _) hn_min
            have hlt := Nat.lt_floor_add_one ((k : ℝ) - (v : ℝ) - γ)
            have hfl_r : (⌊(k : ℝ) - (v : ℝ) - γ⌋₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hfl
            linarith
          have hvk_nn : 0 ≤ (v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4 := by linarith
          rw [← Finset.mul_sum]
          calc ((3 * C_S + 324 * C_S ^ 2) * (γ + (n : ℝ) + 2) *
                ((v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4) * (1 / 16 : ℝ) ^ n) *
                ∑ r ∈ Finset.range R_hi, (1 / 4 : ℝ) ^ r
              ≤ _ * 2 := mul_le_mul_of_nonneg_left (geom_quarter_sum_le R_hi) (by positivity)
            _ = _ := by ring
        have hny_min : (k : ℝ) - (v : ℝ) < γ + (n_min : ℝ) + 1 := by
          have hfl : ⌊(k : ℝ) - (v : ℝ) - γ⌋₊ ≤ n_min := le_max_right _ _
          have hlt := Nat.lt_floor_add_one ((k : ℝ) - (v : ℝ) - γ)
          have hfl_r : (⌊(k : ℝ) - (v : ℝ) - γ⌋₊ : ℝ) ≤ (n_min : ℝ) := by exact_mod_cast hfl
          linarith
        have hvk_min_ge1 : 1 ≤ (v : ℝ) - (k : ℝ) + γ + (n_min : ℝ) + 4 := by linarith
        have hgam_min_ge1 : 1 ≤ γ + (n_min : ℝ) + 2 := by
          linarith [Nat.cast_nonneg (α := ℝ) n_min]
        calc ∑ n ∈ Finset.Icc n_min N_hi, ∑ r ∈ Finset.range R_hi,
              (3 * C_S + 324 * C_S ^ 2) * (γ + (n : ℝ) + 2) *
                ((v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4) * (1 / 16 : ℝ) ^ n * (1 / 4 : ℝ) ^ r
            ≤ ∑ n ∈ Finset.Icc n_min N_hi,
                2 * ((3 * C_S + 324 * C_S ^ 2) * (γ + (n : ℝ) + 2) *
                  ((v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4) * (1 / 16 : ℝ) ^ n) :=
              Finset.sum_le_sum hr_step
          _ ≤ ∑ s ∈ Finset.range (N_hi + 1),
                2 * ((3 * C_S + 324 * C_S ^ 2) * (γ + (n_min : ℝ) + 2) *
                  ((v : ℝ) - (k : ℝ) + γ + (n_min : ℝ) + 4) * (1 / 16 : ℝ) ^ n_min) *
                  (((s : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ s) := by
              have hshift : ∑ n ∈ Finset.Icc n_min N_hi,
                    2 * ((3 * C_S + 324 * C_S ^ 2) * (γ + (n : ℝ) + 2) *
                      ((v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4) * (1 / 16 : ℝ) ^ n) ≤
                  ∑ s ∈ Finset.range (N_hi + 1 - n_min),
                    2 * ((3 * C_S + 324 * C_S ^ 2) * (γ + (n_min : ℝ) + 2) *
                      ((v : ℝ) - (k : ℝ) + γ + (n_min : ℝ) + 4) * (1 / 16 : ℝ) ^ n_min) *
                      (((s : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ s) := by
                by_cases hleN : n_min ≤ N_hi
                · have hbij : ∑ n ∈ Finset.Icc n_min N_hi,
                        2 * ((3 * C_S + 324 * C_S ^ 2) * (γ + (n : ℝ) + 2) *
                          ((v : ℝ) - (k : ℝ) + γ + (n : ℝ) + 4) * (1 / 16 : ℝ) ^ n) =
                      ∑ s ∈ Finset.range (N_hi + 1 - n_min),
                        2 * ((3 * C_S + 324 * C_S ^ 2) * (γ + ((n_min + s : ℕ) : ℝ) + 2) *
                          ((v : ℝ) - (k : ℝ) + γ + ((n_min + s : ℕ) : ℝ) + 4) *
                          (1 / 16 : ℝ) ^ (n_min + s)) := by
                    refine Finset.sum_bij (fun n _ ↦ n - n_min)
                      (fun n hn ↦ by
                        simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega)
                      (fun n1 hn1 n2 hn2 h ↦ by simp only [Finset.mem_Icc] at hn1 hn2; omega)
                      (fun s hs ↦ ⟨n_min + s,
                        by simp only [Finset.mem_range] at hs; simp only [Finset.mem_Icc]; omega,
                        by omega⟩)
                      (fun n hn ↦ by
                        simp only [Finset.mem_Icc] at hn
                        rw [Nat.add_sub_of_le hn.1])
                  rw [hbij]
                  refine Finset.sum_le_sum fun s _ ↦ ?_
                  rw [Nat.cast_add, pow_add]
                  have h1 : γ + ((n_min : ℝ) + (s : ℝ)) + 2 ≤
                      (γ + (n_min : ℝ) + 2) * ((s : ℝ) + 1) := by nlinarith
                  have h2 : (v : ℝ) - (k : ℝ) + γ + ((n_min : ℝ) + (s : ℝ)) + 4 ≤
                      ((v : ℝ) - (k : ℝ) + γ + (n_min : ℝ) + 4) * ((s : ℝ) + 1) := by nlinarith
                  have hprod := mul_le_mul h1 h2 (by linarith) (by positivity)
                  have hmul := mul_le_mul_of_nonneg_left hprod
                    (by positivity : 0 ≤ 2 * (3 * C_S + 324 * C_S ^ 2))
                  have hmul2 := mul_le_mul_of_nonneg_right hmul
                    (by positivity : 0 ≤ (1 / 16 : ℝ) ^ n_min * (1 / 16 : ℝ) ^ s)
                  linarith
                · have hemp : Finset.Icc n_min N_hi = ∅ := by ext x; simp; omega
                  rw [hemp, Finset.sum_empty]
                  exact Finset.sum_nonneg fun s _ ↦ by positivity
              exact hshift.trans (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (by omega)) fun s _ _ ↦ by positivity)
          _ = 2 * ((3 * C_S + 324 * C_S ^ 2) * (γ + (n_min : ℝ) + 2) *
                ((v : ℝ) - (k : ℝ) + γ + (n_min : ℝ) + 4) * (1 / 16 : ℝ) ^ n_min) *
                ∑ s ∈ Finset.range (N_hi + 1), ((s : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ s :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * ((3 * C_S + 324 * C_S ^ 2) * (γ + (n_min : ℝ) + 2) *
                ((v : ℝ) - (k : ℝ) + γ + (n_min : ℝ) + 4) * (1 / 16 : ℝ) ^ n_min) * 4 :=
              mul_le_mul_of_nonneg_left (quad_sixteenth_sum_le (N_hi + 1)) (by positivity)
          _ = _ := by ring

/-! ### Master Barrier Volume Bounds and Main Theorems -/

/-- Unified master bound on `Vol(T(k, v, γ))` for `1 ≤ k ≤ 10 v` and `γ ≥ 0`:
- When `k - v - γ ≤ 15`: `Vol(T(k, v, γ)) ≤ K * (γ + 2) * (v - k + γ + 20) / (k + 1)!`.
- When `k - v - γ > 15`: `Vol(T(k, v, γ)) ≤ K * 2^(-2 * (k - v - γ)) * (k - v + 2) / (k + 1)!`. -/
private lemma exists_volume_upperBarrierRegion_master :
    ∃ K : ℝ, 0 < K ∧ ∀ {k v : ℕ}, 1 ≤ k → 1 ≤ v → k ≤ 10 * v → ∀ {γ : ℝ}, 0 ≤ γ →
      ((k : ℝ) - (v : ℝ) - γ ≤ 15 →
        (volume (upperBarrierRegion k (v : ℝ) γ)).toReal ≤
          K * (γ + 2) * ((v : ℝ) - (k : ℝ) + γ + 20) / ((k + 1).factorial : ℝ)) ∧
      (15 < (k : ℝ) - (v : ℝ) - γ →
        (volume (upperBarrierRegion k (v : ℝ) γ)).toReal ≤
          K * (2 : ℝ) ^ (-(2 : ℝ) * ((k : ℝ) - (v : ℝ) - γ)) *
            ((k : ℝ) - (v : ℝ) + 2) / ((k + 1).factorial : ℝ)) := by
  obtain ⟨C_S, hCS_pos, hsmir⟩ := exists_smirnovProb_le
  obtain ⟨K_t, hKt_pos, htail⟩ := exists_volume_upperBarrierRegion_sdiff_le
  set K := max (18 * C_S + 9 * K_t) (64 * K_t)
  refine ⟨K, by positivity, fun {k v} hk hv hkv {γ} hγ ↦ ⟨fun hsmall ↦ ?_, fun hbig ↦ ?_⟩⟩
  · have hsub : upperBarrierRegion k (v : ℝ) γ ⊆
        smirnovRegion k (γ + 16) (v : ℝ) ∪
          (upperBarrierRegion k (v : ℝ) γ \ smirnovRegion k (γ + 16) (v : ℝ)) :=
      fun ξ hξ ↦ by
        by_cases h : ξ ∈ smirnovRegion k (γ + 16) (v : ℝ)
        · exact Or.inl h
        · exact Or.inr ⟨hξ, h⟩
    have hfin1 : volume (smirnovRegion k (γ + 16) (v : ℝ)) ≠ ⊤ :=
      ((measure_mono fun ξ h ↦ mem_upperSimplexRegion_iff.mpr
        ⟨(mem_smirnovRegion_iff.mp h).1, (mem_smirnovRegion_iff.mp h).2.1,
          (mem_smirnovRegion_iff.mp h).2.2.1⟩).trans_lt
        ((volume_upperSimplexRegion_le_one k).trans_lt ENNReal.one_lt_top)).ne
    have hfin2 :
        volume (upperBarrierRegion k (v : ℝ) γ \ smirnovRegion k (γ + 16) (v : ℝ)) ≠ ⊤ :=
      ((measure_mono fun ξ (h : ξ ∈ upperBarrierRegion k (v : ℝ) γ \
          smirnovRegion k (γ + 16) (v : ℝ)) ↦ (mem_upperBarrierRegion_iff.mp h.1).1).trans_lt
        ((volume_upperSimplexRegion_le_one k).trans_lt ENNReal.one_lt_top)).ne
    have hvol_split : (volume (upperBarrierRegion k (v : ℝ) γ)).toReal ≤
        (volume (smirnovRegion k (γ + 16) (v : ℝ))).toReal +
          (volume (upperBarrierRegion k (v : ℝ) γ \ smirnovRegion k (γ + 16) (v : ℝ))).toReal := by
      have h1 : volume (upperBarrierRegion k (v : ℝ) γ) ≤
          volume (smirnovRegion k (γ + 16) (v : ℝ)) +
            volume (upperBarrierRegion k (v : ℝ) γ \ smirnovRegion k (γ + 16) (v : ℝ)) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) h1
      rwa [ENNReal.toReal_add hfin1 hfin2] at h2
    -- Bound part 1 using `exists_smirnovProb_le`.
    have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hw_pos : 0 < (γ + 16) + (v : ℝ) - (k : ℝ) := by linarith
    have hpart1 : (volume (smirnovRegion k (γ + 16) (v : ℝ))).toReal ≤
        18 * C_S * (γ + 2) * ((v : ℝ) - (k : ℝ) + γ + 20) / ((k + 1).factorial : ℝ) := by
      have hbr := smirnovProb_eq_factorial_mul_volume k (γ + 16) (v : ℝ)
      have hQ := hsmir hk (by linarith) hv_pos hw_pos
      have hfac_k : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      have hvol_eq : (volume (smirnovRegion k (γ + 16) (v : ℝ))).toReal =
          smirnovProb k (γ + 16) (v : ℝ) / (k.factorial : ℝ) := by
        field_simp [hfac_k.ne'] at hbr ⊢; linarith
      rw [hvol_eq, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hk_ratio : ((k : ℝ) + 1) ≤ 2 * (k : ℝ) := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hgam : γ + 16 + 1 ≤ 9 * (γ + 2) := by linarith
      have hw_le : (γ + 16) + (v : ℝ) - (k : ℝ) + 1 ≤ (v : ℝ) - (k : ℝ) + γ + 20 := by linarith
      calc smirnovProb k (γ + 16) (v : ℝ) / (k.factorial : ℝ)
          ≤ (C_S * (γ + 16 + 1) * ((γ + 16) + (v : ℝ) - (k : ℝ) + 1) / (k : ℝ)) /
              (k.factorial : ℝ) := div_le_div_of_nonneg_right hQ hfac_k.le
        _ = C_S * (γ + 16 + 1) * ((γ + 16) + (v : ℝ) - (k : ℝ) + 1) /
              ((k : ℝ) * (k.factorial : ℝ)) := by rw [div_div]
        _ ≤ 18 * C_S * (γ + 2) * ((v : ℝ) - (k : ℝ) + γ + 20) /
              (((k : ℝ) + 1) * (k.factorial : ℝ)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hprod : (γ + 16 + 1) * ((γ + 16) + (v : ℝ) - (k : ℝ) + 1) ≤
                9 * (γ + 2) * ((v : ℝ) - (k : ℝ) + γ + 20) :=
              mul_le_mul hgam hw_le (by linarith) (by positivity)
            have hvk20_nn : 0 ≤ (v : ℝ) - (k : ℝ) + γ + 20 := by linarith
            have h1 : C_S * (γ + 16 + 1) * ((γ + 16) + (v : ℝ) - (k : ℝ) + 1) * ((k : ℝ) + 1) ≤
                C_S * (9 * (γ + 2) * ((v : ℝ) - (k : ℝ) + γ + 20)) * (2 * (k : ℝ)) :=
              mul_le_mul (by nlinarith) hk_ratio (by positivity) (by positivity)
            nlinarith
    -- Bound part 2 using `exists_volume_upperBarrierRegion_sdiff_le` with `m0 = 16`.
    have hpart2 : (volume (upperBarrierRegion k (v : ℝ) γ \
        smirnovRegion k (γ + 16) (v : ℝ))).toReal ≤
        9 * K_t * (γ + 2) * ((v : ℝ) - (k : ℝ) + γ + 20) / ((k + 1).factorial : ℝ) := by
      have ht := htail hk hv hkv hγ (m0 := 16) (by norm_num)
      have hn_eq : max 16 ⌊(k : ℝ) - (v : ℝ) - γ⌋₊ = 16 := by
        refine max_eq_left ?_
        exact (Nat.floor_le_of_le hsmall).trans (by norm_num)
      dsimp only [] at ht
      rw [hn_eq] at ht
      push_cast at ht
      have h16_le : (1 / 16 : ℝ) ^ (16 : ℕ) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      have hgam : γ + 16 + 2 ≤ 9 * (γ + 2) := by linarith
      refine ht.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      have hvk_nn : 0 ≤ (v : ℝ) - (k : ℝ) + γ + 16 + 4 := by linarith
      calc K_t * (1 / 16 : ℝ) ^ (16 : ℕ) * (γ + 16 + 2) * ((v : ℝ) - (k : ℝ) + γ + 16 + 4)
          ≤ K_t * 1 * (9 * (γ + 2)) * ((v : ℝ) - (k : ℝ) + γ + 20) := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h16_le hKt_pos.le)
              hgam (by linarith) (by positivity)) (by linarith) hvk_nn (by positivity)
        _ = 9 * K_t * (γ + 2) * ((v : ℝ) - (k : ℝ) + γ + 20) := by ring
    have hK_ge : 18 * C_S + 9 * K_t ≤ K := le_max_left _ _
    have hvk_nn : 0 ≤ (v : ℝ) - (k : ℝ) + γ + 20 := by linarith
    calc (volume (upperBarrierRegion k (v : ℝ) γ)).toReal
        ≤ 18 * C_S * (γ + 2) * ((v : ℝ) - (k : ℝ) + γ + 20) / ((k + 1).factorial : ℝ) +
          9 * K_t * (γ + 2) * ((v : ℝ) - (k : ℝ) + γ + 20) / ((k + 1).factorial : ℝ) :=
          hvol_split.trans (add_le_add hpart1 hpart2)
      _ = (18 * C_S + 9 * K_t) * (γ + 2) * ((v : ℝ) - (k : ℝ) + γ + 20) /
            ((k + 1).factorial : ℝ) := by ring
      _ ≤ K * (γ + 2) * ((v : ℝ) - (k : ℝ) + γ + 20) / ((k + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK_ge (by linarith)) hvk_nn) (by positivity)
  · -- Case `15 < k - v - γ`: `T(k, v, γ) ∩ S_k(γ + 15, v) = ∅`!
    have hdisj : upperBarrierRegion k (v : ℝ) γ =
        upperBarrierRegion k (v : ℝ) γ \ smirnovRegion k (γ + 15) (v : ℝ) := by
      ext ξ
      refine ⟨fun hξ ↦ ⟨hξ, fun hS ↦ ?_⟩, fun h ↦ h.1⟩
      have hlast := (mem_smirnovRegion_iff.mp hS).2.2.2 ⟨k - 1, by omega⟩
      have h1 := (mem_smirnovRegion_iff.mp hS).2.1 ⟨k - 1, by omega⟩
      have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast hv
      have hbar := (div_le_iff₀ hv_pos).mp hlast
      have hk_eq : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by rw [Nat.cast_sub hk]; push_cast; ring
      nlinarith
    rw [hdisj]
    have ht := htail hk hv hkv hγ (m0 := 15) (by norm_num)
    dsimp only [] at ht
    have hfl_ge : 15 ≤ ⌊(k : ℝ) - (v : ℝ) - γ⌋₊ := Nat.le_floor hbig.le
    have hn_eq : max 15 ⌊(k : ℝ) - (v : ℝ) - γ⌋₊ = ⌊(k : ℝ) - (v : ℝ) - γ⌋₊ :=
      max_eq_right hfl_ge
    rw [hn_eq] at ht
    set n0 := ⌊(k : ℝ) - (v : ℝ) - γ⌋₊
    have hn0_le : (n0 : ℝ) ≤ (k : ℝ) - (v : ℝ) - γ := Nat.floor_le (by linarith)
    have hn0_gt : (k : ℝ) - (v : ℝ) - γ - 1 < (n0 : ℝ) := by
      linarith [Nat.lt_floor_add_one ((k : ℝ) - (v : ℝ) - γ)]
    have hpow_le : (1 / 16 : ℝ) ^ n0 ≤ 16 * (2 : ℝ) ^ (-(2 : ℝ) * ((k : ℝ) - (v : ℝ) - γ)) := by
      have h1 : (1 / 16 : ℝ) ^ n0 = (2 : ℝ) ^ (-(4 : ℝ) * (n0 : ℝ)) := by
        rw [show (1 / 16 : ℝ) = (2 : ℝ) ^ (-(4 : ℝ)) by
            rw [Real.rpow_neg (by norm_num)]; norm_num,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have h2 : 16 * (2 : ℝ) ^ (-(2 : ℝ) * ((k : ℝ) - (v : ℝ) - γ)) =
          (2 : ℝ) ^ (4 - 2 * ((k : ℝ) - (v : ℝ) - γ)) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [h1, h2]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      linarith
    have hgam_le : γ + (n0 : ℝ) + 2 ≤ (k : ℝ) - (v : ℝ) + 2 := by linarith
    have hvk_le : (v : ℝ) - (k : ℝ) + γ + (n0 : ℝ) + 4 ≤ 4 := by linarith
    have hvk_nn : 0 ≤ (v : ℝ) - (k : ℝ) + γ + (n0 : ℝ) + 4 := by linarith
    have hK_ge : 64 * K_t ≤ K := le_max_right _ _
    refine ht.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    calc K_t * (1 / 16 : ℝ) ^ n0 * (γ + (n0 : ℝ) + 2) * ((v : ℝ) - (k : ℝ) + γ + (n0 : ℝ) + 4)
        ≤ K_t * (16 * (2 : ℝ) ^ (-(2 : ℝ) * ((k : ℝ) - (v : ℝ) - γ))) *
            ((k : ℝ) - (v : ℝ) + 2) * 4 := by
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hKt_pos.le)
            hgam_le (by positivity) (by positivity)) hvk_le hvk_nn
            (mul_nonneg (by positivity) (by linarith))
      _ = 64 * K_t * (2 : ℝ) ^ (-(2 : ℝ) * ((k : ℝ) - (v : ℝ) - γ)) *
            ((k : ℝ) - (v : ℝ) + 2) := by ring
      _ ≤ K * (2 : ℝ) ^ (-(2 : ℝ) * ((k : ℝ) - (v : ℝ) - γ)) * ((k : ℝ) - (v : ℝ) + 2) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_ge (by positivity))
            (by linarith)

/-- **Koukoulopoulos (2010) Lemma 3.3.3** (eq. `\label{Dimitris T bound}`): for every `C ≥ 0`,
there exists `K > 0` such that for all integers `k ≥ 1`, `v ≥ 1` and real `γ ≥ 0` with
`γ + v - k ≥ -C`, `Vol(T(k, v, γ)) ≤ K (γ + 2)(v - k + γ + C + 1) / (k + 1)!`. -/
theorem exists_volume_upperBarrierRegion_le {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {k v : ℕ}, 1 ≤ k → 1 ≤ v → ∀ {γ : ℝ}, 0 ≤ γ →
      -C ≤ γ + (v : ℝ) - (k : ℝ) →
        (volume (upperBarrierRegion k (v : ℝ) γ)).toReal ≤
          K * (γ + 2) * ((v : ℝ) - (k : ℝ) + γ + C + 1) / ((k + 1).factorial : ℝ) := by
  obtain ⟨K0, hK0_pos, hmaster⟩ := exists_volume_upperBarrierRegion_master
  set K := max (max (20 * K0) (K0 * (C + 1))) (10 + 5 * C)
  refine ⟨K, by positivity, fun {k v} hk hv {γ} hγ hC_cond ↦ ?_⟩
  have hvkC_ge1 : 1 ≤ (v : ℝ) - (k : ℝ) + γ + C + 1 := by linarith
  by_cases hkv : k ≤ 10 * v
  · by_cases hsmall : (k : ℝ) - (v : ℝ) - γ ≤ 15
    · have hb := (hmaster hk hv hkv hγ).1 hsmall
      have hw_le : (v : ℝ) - (k : ℝ) + γ + 20 ≤ 20 * ((v : ℝ) - (k : ℝ) + γ + C + 1) := by
        linarith
      have hK_ge : 20 * K0 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
      refine hb.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      calc K0 * (γ + 2) * ((v : ℝ) - (k : ℝ) + γ + 20)
          ≤ K0 * (γ + 2) * (20 * ((v : ℝ) - (k : ℝ) + γ + C + 1)) :=
            mul_le_mul_of_nonneg_left hw_le (by positivity)
        _ = (20 * K0) * (γ + 2) * ((v : ℝ) - (k : ℝ) + γ + C + 1) := by ring
        _ ≤ K * (γ + 2) * ((v : ℝ) - (k : ℝ) + γ + C + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_ge (by linarith))
              (by linarith)
    · push Not at hsmall
      have hb := (hmaster hk hv hkv hγ).2 hsmall
      have h2_le1 : (2 : ℝ) ^ (-(2 : ℝ) * ((k : ℝ) - (v : ℝ) - γ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      have hkv_le : (k : ℝ) - (v : ℝ) + 2 ≤ (C + 1) * (γ + 2) := by nlinarith
      have hK_ge : K0 * (C + 1) ≤ K := (le_max_right _ _).trans (le_max_left _ _)
      refine hb.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      calc K0 * (2 : ℝ) ^ (-(2 : ℝ) * ((k : ℝ) - (v : ℝ) - γ)) * ((k : ℝ) - (v : ℝ) + 2)
          ≤ K0 * 1 * ((C + 1) * (γ + 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2_le1 hK0_pos.le) hkv_le
              (by linarith) (by positivity)
        _ = (K0 * (C + 1)) * (γ + 2) * 1 := by ring
        _ ≤ K * (γ + 2) * ((v : ℝ) - (k : ℝ) + γ + C + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hK_ge (by linarith)) hvkC_ge1
              zero_le_one (by positivity)
  · -- When `k > 10 * v`, `γ ≥ (9/10) k - C`, so `Vol(T) ≤ 1 / k! = (k + 1) / (k + 1)!` suffices!
    push Not at hkv
    have hvol_le : (volume (upperBarrierRegion k (v : ℝ) γ)).toReal ≤ 1 / (k.factorial : ℝ) := by
      have hsub : upperBarrierRegion k (v : ℝ) γ ⊆ upperSimplexRegion k :=
        fun _ h ↦ (mem_upperBarrierRegion_iff.mp h).1
      have hfin : volume (upperSimplexRegion k) ≠ ⊤ :=
        ((volume_upperSimplexRegion_le_one k).trans_lt ENNReal.one_lt_top).ne
      exact (ENNReal.toReal_mono hfin (measure_mono hsub)).trans_eq (volume_upperSimplexRegion k)
    have hkv_r : 10 * (v : ℝ) < (k : ℝ) := by exact_mod_cast hkv
    have hk1_le : ((k : ℝ) + 1) ≤ (10 + 5 * C) * (γ + 2) := by nlinarith
    have hK_ge : 10 + 5 * C ≤ K := le_max_right _ _
    calc (volume (upperBarrierRegion k (v : ℝ) γ)).toReal
        ≤ 1 / (k.factorial : ℝ) := hvol_le
      _ = ((k : ℝ) + 1) / ((k + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
          have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
          field_simp [h1, h2]
      _ ≤ (10 + 5 * C) * (γ + 2) * 1 / ((k + 1).factorial : ℝ) := by
          rw [mul_one]; exact div_le_div_of_nonneg_right hk1_le (by positivity)
      _ ≤ K * (γ + 2) * ((v : ℝ) - (k : ℝ) + γ + C + 1) / ((k + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hK_ge (by linarith))
            hvkC_ge1 zero_le_one (by positivity)) (by positivity)

private lemma tsum_quad_half_pow :
    Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ m) ∧
      ∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ m ≤ 24 := by
  have hpt : ∀ m : ℕ, ((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ m ≤ 6 * (3 / 4 : ℝ) ^ m := by
    intro m
    have h32 : ((m : ℝ) + 1) ^ 2 ≤ 6 * (3 / 2 : ℝ) ^ m := by
      induction m with
      | zero => norm_num
      | succ r ih =>
        by_cases hr : r ≤ 4
        · interval_cases r <;> norm_num
        · have hr5 : (5 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 5 ≤ r)
          have hstep : (((r + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ (3 / 2 : ℝ) * ((r : ℝ) + 1) ^ 2 := by
            push_cast; nlinarith
          calc (((r + 1 : ℕ) : ℝ) + 1) ^ 2
              ≤ (3 / 2 : ℝ) * ((r : ℝ) + 1) ^ 2 := hstep
            _ ≤ (3 / 2 : ℝ) * (6 * (3 / 2 : ℝ) ^ r) := mul_le_mul_of_nonneg_left ih (by norm_num)
            _ = 6 * (3 / 2 : ℝ) ^ (r + 1) := by rw [pow_succ]; ring
    calc ((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ m
        ≤ (6 * (3 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right h32 (by positivity)
      _ = 6 * ((3 / 2 : ℝ) * (1 / 2 : ℝ)) ^ m := by rw [mul_pow]; ring
      _ = 6 * (3 / 4 : ℝ) ^ m := by norm_num
  have hsum34 : Summable (fun m : ℕ ↦ 6 * (3 / 4 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 6
  have hsum : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ m) :=
    Summable.of_nonneg_of_le (fun m ↦ by positivity) hpt hsum34
  refine ⟨hsum, ?_⟩
  calc ∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ m
      ≤ ∑' m : ℕ, 6 * (3 / 4 : ℝ) ^ m := hsum.tsum_le_tsum hpt hsum34
    _ = 6 * ∑' m : ℕ, (3 / 4 : ℝ) ^ m := tsum_mul_left
    _ = 6 * (1 - 3 / 4 : ℝ)⁻¹ := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 24 := by norm_num

/-- Upper bound for `U_k(v)` in the regime `1 ≤ k ≤ v` (eq. `\label{U bound Dimitris}`). -/
theorem exists_upperSimplexIntegral_le_of_le :
    ∃ K : ℝ, 0 < K ∧ ∀ {k v : ℕ}, 1 ≤ k → k ≤ v →
      upperSimplexIntegral k (v : ℝ) ≤
        K * (((v - k + 1 : ℕ) : ℝ) / ((k + 1).factorial : ℝ)) := by
  obtain ⟨K0, hK0_pos, hT⟩ := exists_volume_upperBarrierRegion_le (C := 0) le_rfl
  obtain ⟨hsum_q, htsum_q⟩ := tsum_quad_half_pow
  refine ⟨288 * K0, by positivity, fun {k v} hk hkv ↦ ?_⟩
  have hv : 1 ≤ v := hk.trans hkv
  have hbase := upperSimplexIntegral_le_tsum_volume_upperBarrierRegion k
    (Nat.cast_nonneg v)
  have hvk_eq : ((v - k + 1 : ℕ) : ℝ) = (v : ℝ) - (k : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hkv, Nat.cast_one]
  have hterm_le : ∀ m : ℕ,
      (2 : ℝ) ^ (1 - (m : ℝ)) * (volume (upperBarrierRegion k (v : ℝ) ((m : ℝ) + 1))).toReal ≤
        12 * K0 * (((v - k + 1 : ℕ) : ℝ) / ((k + 1).factorial : ℝ)) *
          (((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ m) := by
    intro m
    have hTm := hT hk hv (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1) (by
      have : (k : ℝ) ≤ (v : ℝ) := by exact_mod_cast hkv
      linarith)
    have hpow : (2 : ℝ) ^ (1 - (m : ℝ)) = 2 * (1 / 2 : ℝ) ^ m := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_natCast,
        div_eq_mul_inv, one_div, inv_pow]
    have hm3 : (m : ℝ) + 1 + 2 ≤ 3 * ((m : ℝ) + 1) := by linarith
    have hvk_m : (v : ℝ) - (k : ℝ) + ((m : ℝ) + 1) + 0 + 1 ≤
        2 * ((v - k + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) := by
      rw [hvk_eq]
      have : (0 : ℝ) ≤ (v : ℝ) - (k : ℝ) := sub_nonneg.mpr (by exact_mod_cast hkv)
      nlinarith
    rw [hpow]
    calc 2 * (1 / 2 : ℝ) ^ m * (volume (upperBarrierRegion k (v : ℝ) ((m : ℝ) + 1))).toReal
        ≤ 2 * (1 / 2 : ℝ) ^ m *
            (K0 * ((m : ℝ) + 1 + 2) * ((v : ℝ) - (k : ℝ) + ((m : ℝ) + 1) + 0 + 1) /
              ((k + 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hTm (by positivity)
      _ ≤ 2 * (1 / 2 : ℝ) ^ m *
            (K0 * (3 * ((m : ℝ) + 1)) * (2 * ((v - k + 1 : ℕ) : ℝ) * ((m : ℝ) + 1)) /
              ((k + 1).factorial : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity))
            (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hm3 hK0_pos.le) hvk_m
            (by have : (0 : ℝ) ≤ (v : ℝ) - (k : ℝ) := sub_nonneg.mpr (by exact_mod_cast hkv)
                linarith) (by positivity)
      _ = 12 * K0 * (((v - k + 1 : ℕ) : ℝ) / ((k + 1).factorial : ℝ)) *
            (((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ m) := by ring
  have hsum_rhs : Summable fun m : ℕ ↦
      12 * K0 * (((v - k + 1 : ℕ) : ℝ) / ((k + 1).factorial : ℝ)) *
        (((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ m) := hsum_q.mul_left _
  have hsum_lhs : Summable fun m : ℕ ↦
      (2 : ℝ) ^ (1 - (m : ℝ)) * (volume (upperBarrierRegion k (v : ℝ) ((m : ℝ) + 1))).toReal :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      hterm_le hsum_rhs
  calc upperSimplexIntegral k (v : ℝ)
      ≤ ∑' m : ℕ, (2 : ℝ) ^ (1 - (m : ℝ)) *
          (volume (upperBarrierRegion k (v : ℝ) ((m : ℝ) + 1))).toReal := hbase
    _ ≤ ∑' m : ℕ, 12 * K0 * (((v - k + 1 : ℕ) : ℝ) / ((k + 1).factorial : ℝ)) *
          (((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ m) := hsum_lhs.tsum_le_tsum hterm_le hsum_rhs
    _ = 12 * K0 * (((v - k + 1 : ℕ) : ℝ) / ((k + 1).factorial : ℝ)) *
          ∑' m : ℕ, ((m : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ m := tsum_mul_left
    _ ≤ 12 * K0 * (((v - k + 1 : ℕ) : ℝ) / ((k + 1).factorial : ℝ)) * 24 :=
        mul_le_mul_of_nonneg_left htsum_q (by positivity)
    _ = 288 * K0 * (((v - k + 1 : ℕ) : ℝ) / ((k + 1).factorial : ℝ)) := by ring

/-- Sharper Ford (2006) Lemma 3.6 bound with linear numerator `|k - v| + 1` in `v ≤ k ≤ 10 v`. -/
private lemma exists_upperSimplexIntegral_le_of_ge_linear :
    ∃ K : ℝ, 0 < K ∧ ∀ {k v : ℕ}, 1 ≤ v → v ≤ k → k ≤ 10 * v →
      upperSimplexIntegral k (v : ℝ) ≤
        K * ((((k - v : ℕ) : ℝ) + 1) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k - v))) := by
  obtain ⟨K0, hK0_pos, hmaster⟩ := exists_volume_upperBarrierRegion_master
  obtain ⟨hsum_q, htsum_q⟩ := tsum_quad_half_pow
  set K := K0 * (16 + 24 * (2 : ℝ) ^ (17 : ℕ) * 63)
  refine ⟨K, by positivity, fun {k v} hv hvk hkv10 ↦ ?_⟩
  have hk : 1 ≤ k := hv.trans hvk
  set N : ℕ := k - v
  have hN_eq : (N : ℝ) = (k : ℝ) - (v : ℝ) := Nat.cast_sub hvk
  have hbase := upperSimplexIntegral_le_tsum_volume_upperBarrierRegion k (Nat.cast_nonneg v)
  -- Split `tsum` at `m_cut := N - 16` (`Finset.range m_cut` plus shifted tail `m = m_cut + r`).
  set m_cut : ℕ := N - 16
  let f : ℕ → ℝ := fun m ↦
    (2 : ℝ) ^ (1 - (m : ℝ)) * (volume (upperBarrierRegion k (v : ℝ) ((m : ℝ) + 1))).toReal
  have hf_sum : Summable f := by
    refine Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      (fun m ↦ ?_) (summable_geometric_two.mul_left 2)
    have hvol : (volume (upperBarrierRegion k (v : ℝ) ((m : ℝ) + 1))).toReal ≤ 1 := by
      have hsub : upperBarrierRegion k (v : ℝ) ((m : ℝ) + 1) ⊆ upperSimplexRegion k :=
        fun _ h ↦ (mem_upperBarrierRegion_iff.mp h).1
      exact (ENNReal.toReal_mono ENNReal.one_ne_top
        ((measure_mono hsub).trans (volume_upperSimplexRegion_le_one k))).trans_eq
        ENNReal.toReal_one
    have hpow : (2 : ℝ) ^ (1 - (m : ℝ)) = 2 * (1 / 2 : ℝ) ^ m := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_natCast,
        div_eq_mul_inv, one_div, inv_pow]
    dsimp only [f]; rw [hpow]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]
  rw [← hf_sum.sum_add_tsum_nat_add m_cut] at hbase
  -- Part A: finite prefix `m < m_cut` (where `k - v - (m + 1) > 15`).
  have hpartA : ∑ m ∈ Finset.range m_cut, f m ≤
      16 * K0 * (((N : ℝ) + 1) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ N)) := by
    have htermA : ∀ m ∈ Finset.range m_cut,
        f m ≤ K0 * (((N : ℝ) + 2) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * N))) *
          (8 * (2 : ℝ) ^ m) := by
      intro m hm
      have hm_lt : m < m_cut := Finset.mem_range.mp hm
      have hbig : 15 < (k : ℝ) - (v : ℝ) - ((m : ℝ) + 1) := by
        have : m + 17 ≤ N := by dsimp only [m_cut] at hm_lt; omega
        have h' : (m : ℝ) + 17 ≤ (N : ℝ) := by exact_mod_cast this
        linarith
      have hb := (hmaster hk hv hkv10 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)).2 hbig
      have hpow_comb : (2 : ℝ) ^ (1 - (m : ℝ)) *
          (2 : ℝ) ^ (-(2 : ℝ) * ((k : ℝ) - (v : ℝ) - ((m : ℝ) + 1))) =
          8 * (2 : ℝ) ^ m / (2 : ℝ) ^ (2 * N) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show (8 : ℝ) * (2 : ℝ) ^ m / (2 : ℝ) ^ (2 * N) =
            (2 : ℝ) ^ ((3 : ℝ) + (m : ℝ) - (2 * (N : ℝ))) by
            rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
              Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast,
              show (2 : ℝ) ^ (2 * (N : ℝ)) = (2 : ℝ) ^ (2 * N) by
                rw [← Real.rpow_natCast]; push_cast; rfl]
            norm_num]
        congr 1; linarith
      dsimp only [f]
      calc (2 : ℝ) ^ (1 - (m : ℝ)) * (volume (upperBarrierRegion k (v : ℝ) ((m : ℝ) + 1))).toReal
          ≤ (2 : ℝ) ^ (1 - (m : ℝ)) *
              (K0 * (2 : ℝ) ^ (-(2 : ℝ) * ((k : ℝ) - (v : ℝ) - ((m : ℝ) + 1))) *
                ((k : ℝ) - (v : ℝ) + 2) / ((k + 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = K0 * ((2 : ℝ) ^ (1 - (m : ℝ)) *
              (2 : ℝ) ^ (-(2 : ℝ) * ((k : ℝ) - (v : ℝ) - ((m : ℝ) + 1)))) *
              ((N : ℝ) + 2) / ((k + 1).factorial : ℝ) := by rw [← hN_eq]; ring
        _ = K0 * (8 * (2 : ℝ) ^ m / (2 : ℝ) ^ (2 * N)) * ((N : ℝ) + 2) /
              ((k + 1).factorial : ℝ) := by rw [hpow_comb]
        _ = _ := by ring
    have hsum2 : ∑ m ∈ Finset.range m_cut, (2 : ℝ) ^ m ≤ (2 : ℝ) ^ N := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
      have hle : (2 : ℝ) ^ m_cut ≤ (2 : ℝ) ^ N :=
        pow_le_pow_right₀ (by norm_num) (by dsimp only [m_cut]; omega)
      linarith
    have hN2 : (N : ℝ) + 2 ≤ 2 * ((N : ℝ) + 1) := by linarith
    calc ∑ m ∈ Finset.range m_cut, f m
        ≤ ∑ m ∈ Finset.range m_cut,
            K0 * (((N : ℝ) + 2) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * N))) *
              (8 * (2 : ℝ) ^ m) := Finset.sum_le_sum htermA
      _ = 8 * K0 * (((N : ℝ) + 2) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * N))) *
            ∑ m ∈ Finset.range m_cut, (2 : ℝ) ^ m := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ 8 * K0 * (((N : ℝ) + 2) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * N))) *
            (2 : ℝ) ^ N := mul_le_mul_of_nonneg_left hsum2 (by positivity)
      _ = 8 * K0 * (((N : ℝ) + 2) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ N)) := by
          rw [two_mul, pow_add]
          have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
          have hfac : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
          field_simp [h2N, hfac]
      _ ≤ 16 * K0 * (((N : ℝ) + 1) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ N)) := by
          have : 8 * K0 * (((N : ℝ) + 2) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ N)) ≤
              8 * K0 * ((2 * ((N : ℝ) + 1)) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ N)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hN2 (by positivity)) (by positivity)
          exact this.trans_eq (by ring)
  -- Part B: shifted tail `r ↦ f (m_cut + r)` (where `k - v - (m + 1) ≤ 15`).
  have hpartB : ∑' r : ℕ, f (m_cut + r) ≤
      24 * (2 : ℝ) ^ (17 : ℕ) * 63 * K0 *
        (((N : ℝ) + 1) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ N)) := by
    have htermB : ∀ r : ℕ, f (m_cut + r) ≤
        ((2 : ℝ) ^ (17 : ℕ) * 63 * K0 *
          (((N : ℝ) + 1) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ N))) *
          (((r : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ r) := by
      intro r
      have hsmall : (k : ℝ) - (v : ℝ) - (((m_cut + r : ℕ) : ℝ) + 1) ≤ 15 := by
        have h1 : N ≤ m_cut + r + 16 := by dsimp only [m_cut]; omega
        have h1_r : (N : ℝ) ≤ ((m_cut + r : ℕ) : ℝ) + 16 := by exact_mod_cast h1
        linarith
      have hb :=
        (hmaster hk hv hkv10 (by positivity : (0 : ℝ) ≤ ((m_cut + r : ℕ) : ℝ) + 1)).1 hsmall
      have hpow : (2 : ℝ) ^ (1 - ((m_cut + r : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (17 : ℕ) / (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ r := by
        have hm_ge : (N : ℝ) - 16 ≤ (m_cut : ℝ) := by
          have : N ≤ m_cut + 16 := by dsimp only [m_cut]; omega
          have h' : (N : ℝ) ≤ (m_cut : ℝ) + 16 := by exact_mod_cast this
          linarith
        rw [show (2 : ℝ) ^ (17 : ℕ) / (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ r =
            (2 : ℝ) ^ ((17 : ℝ) - (N : ℝ) - (r : ℝ)) by
            rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
              Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_natCast,
              show (2 : ℝ) ^ (17 : ℝ) = (2 : ℝ) ^ (17 : ℕ) by norm_num,
              one_div, inv_pow, ← div_eq_mul_inv]]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        push_cast; linarith
      have hm_le_N : (m_cut : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show m_cut ≤ N by dsimp only [m_cut]; omega)
      have hgam : ((m_cut + r : ℕ) : ℝ) + 1 + 2 ≤ 3 * ((N : ℝ) + 1) * ((r : ℝ) + 1) := by
        push_cast; nlinarith
      have hvk_r : (v : ℝ) - (k : ℝ) + (((m_cut + r : ℕ) : ℝ) + 1) + 20 ≤
          21 * ((r : ℝ) + 1) := by
        push_cast; linarith
      have hvk_nn : 0 ≤ (v : ℝ) - (k : ℝ) + (((m_cut + r : ℕ) : ℝ) + 1) + 20 := by linarith
      dsimp only [f]
      calc (2 : ℝ) ^ (1 - ((m_cut + r : ℕ) : ℝ)) *
            (volume (upperBarrierRegion k (v : ℝ) (((m_cut + r : ℕ) : ℝ) + 1))).toReal
          ≤ ((2 : ℝ) ^ (17 : ℕ) / (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ r) *
              (K0 * (((m_cut + r : ℕ) : ℝ) + 1 + 2) *
                ((v : ℝ) - (k : ℝ) + (((m_cut + r : ℕ) : ℝ) + 1) + 20) /
                ((k + 1).factorial : ℝ)) :=
            mul_le_mul hpow hb ENNReal.toReal_nonneg (by positivity)
        _ ≤ ((2 : ℝ) ^ (17 : ℕ) / (2 : ℝ) ^ N * (1 / 2 : ℝ) ^ r) *
              (K0 * (3 * ((N : ℝ) + 1) * ((r : ℝ) + 1)) * (21 * ((r : ℝ) + 1)) /
                ((k + 1).factorial : ℝ)) := by
            refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (by positivity))
              (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hgam hK0_pos.le)
              hvk_r hvk_nn (by positivity)
        _ = _ := by ring
    have hsum_shift : Summable (fun r : ℕ ↦ f (m_cut + r)) := by
      have := (summable_nat_add_iff m_cut).mpr hf_sum
      exact this.congr fun r ↦ by rw [Nat.add_comm]
    have hsum_rhs := hsum_q.mul_left ((2 : ℝ) ^ (17 : ℕ) * 63 * K0 *
      (((N : ℝ) + 1) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ N)))
    calc ∑' r : ℕ, f (m_cut + r)
        ≤ ∑' r : ℕ, ((2 : ℝ) ^ (17 : ℕ) * 63 * K0 *
            (((N : ℝ) + 1) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ N))) *
            (((r : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ r) := hsum_shift.tsum_le_tsum htermB hsum_rhs
      _ = ((2 : ℝ) ^ (17 : ℕ) * 63 * K0 *
            (((N : ℝ) + 1) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ N))) *
            ∑' r : ℕ, ((r : ℝ) + 1) ^ 2 * (1 / 2 : ℝ) ^ r := tsum_mul_left
      _ ≤ ((2 : ℝ) ^ (17 : ℕ) * 63 * K0 *
            (((N : ℝ) + 1) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ N))) * 24 :=
          mul_le_mul_of_nonneg_left htsum_q (by positivity)
      _ = _ := by ring
  have htsum_comm : (∑' r : ℕ, f (r + m_cut)) = ∑' r : ℕ, f (m_cut + r) :=
    tsum_congr fun r ↦ by rw [Nat.add_comm]
  rw [htsum_comm] at hbase
  calc upperSimplexIntegral k (v : ℝ)
      ≤ ∑ m ∈ Finset.range m_cut, f m + ∑' r : ℕ, f (m_cut + r) := hbase
    _ ≤ 16 * K0 * (((N : ℝ) + 1) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ N)) +
        24 * (2 : ℝ) ^ (17 : ℕ) * 63 * K0 *
          (((N : ℝ) + 1) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ N)) :=
        add_le_add hpartA hpartB
    _ = K * (((N : ℝ) + 1) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ N)) := by
        dsimp only [K]; ring

/-- **Ford (2006) Lemma 3.6** (eq. `\label{U bound Ford}`): uniformly for `1 ≤ v ≤ k ≤ 10 v`,
`U_k(v) ≪ ((k - v)^2 + 1) / ((k + 1)! * 2^(k - v))`. -/
theorem exists_upperSimplexIntegral_le_of_ge :
    ∃ K : ℝ, 0 < K ∧ ∀ {k v : ℕ}, 1 ≤ v → v ≤ k → k ≤ 10 * v →
      upperSimplexIntegral k (v : ℝ) ≤
        K * ((((k - v : ℕ) : ℝ) ^ 2 + 1) /
          (((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k - v))) := by
  obtain ⟨K0, hK0_pos, hlin⟩ := exists_upperSimplexIntegral_le_of_ge_linear
  refine ⟨2 * K0, by positivity, fun {k v} hv hvk hkv10 ↦ ?_⟩
  have h1 := hlin hv hvk hkv10
  have hnum : ((k - v : ℕ) : ℝ) + 1 ≤ 2 * (((k - v : ℕ) : ℝ) ^ 2 + 1) := by
    nlinarith [sq_nonneg (((k - v : ℕ) : ℝ) - 1)]
  calc upperSimplexIntegral k (v : ℝ)
      ≤ K0 * ((((k - v : ℕ) : ℝ) + 1) / (((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k - v))) := h1
    _ ≤ K0 * ((2 * (((k - v : ℕ) : ℝ) ^ 2 + 1)) /
          (((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k - v))) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (by positivity)) hK0_pos.le
    _ = 2 * K0 * ((((k - v : ℕ) : ℝ) ^ 2 + 1) /
          (((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k - v))) := by ring

/-- **Lemma 4.5**: uniformly for integers `1 ≤ k ≤ 10 v`,
`U_k(v) ≪ (1 + |v - k|) / ((k + 1)! * (2^((k - v) / 2) + 1))`. -/
theorem exists_upperSimplexIntegral_le :
    ∃ K : ℝ, 0 < K ∧ ∀ {k v : ℕ}, 1 ≤ k → k ≤ 10 * v →
      upperSimplexIntegral k (v : ℝ) ≤
        K * ((1 + |(v : ℝ) - (k : ℝ)|) /
          (((k + 1).factorial : ℝ) * ((2 : ℝ) ^ (((k : ℝ) - (v : ℝ)) / 2) + 1))) := by
  obtain ⟨K1, hK1_pos, hle⟩ := exists_upperSimplexIntegral_le_of_le
  obtain ⟨K2, hK2_pos, hge⟩ := exists_upperSimplexIntegral_le_of_ge_linear
  refine ⟨2 * max K1 K2, by positivity, fun {k v} hk hkv10 ↦ ?_⟩
  have hv : 1 ≤ v := by omega
  rcases le_total k v with hkv | hvk
  · have h1 := hle hk hkv
    have habs : ((v - k + 1 : ℕ) : ℝ) = 1 + |(v : ℝ) - (k : ℝ)| := by
      rw [Nat.cast_add, Nat.cast_sub hkv, Nat.cast_one,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hkv))]
      ring
    have h2_le1 : (2 : ℝ) ^ (((k : ℝ) - (v : ℝ)) / 2) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) ?_
      have : (k : ℝ) ≤ (v : ℝ) := by exact_mod_cast hkv
      linarith
    have hden_le : (2 : ℝ) ^ (((k : ℝ) - (v : ℝ)) / 2) + 1 ≤ 2 := by linarith
    have hK : K1 ≤ max K1 K2 := le_max_left _ _
    rw [habs] at h1
    calc upperSimplexIntegral k (v : ℝ)
        ≤ K1 * ((1 + |(v : ℝ) - (k : ℝ)|) / ((k + 1).factorial : ℝ)) := h1
      _ ≤ (max K1 K2) * ((1 + |(v : ℝ) - (k : ℝ)|) / ((k + 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ 2 * max K1 K2 * ((1 + |(v : ℝ) - (k : ℝ)|) /
            (((k + 1).factorial : ℝ) * ((2 : ℝ) ^ (((k : ℝ) - (v : ℝ)) / 2) + 1))) := by
          rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          have hnn : 0 ≤ max K1 K2 * (1 + |(v : ℝ) - (k : ℝ)|) * ((k + 1).factorial : ℝ) := by
            positivity
          nlinarith
  · have h1 := hge hv hvk hkv10
    have habs : ((k - v : ℕ) : ℝ) + 1 = 1 + |(v : ℝ) - (k : ℝ)| := by
      rw [Nat.cast_sub hvk, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hvk))]
      ring
    have hpow_le : (2 : ℝ) ^ (((k : ℝ) - (v : ℝ)) / 2) + 1 ≤ 2 * (2 : ℝ) ^ (k - v) := by
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - v) := one_le_pow₀ (by norm_num)
      have hhalf : (2 : ℝ) ^ (((k : ℝ) - (v : ℝ)) / 2) ≤ (2 : ℝ) ^ (k - v) := by
        rw [← Real.rpow_natCast, Nat.cast_sub hvk]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : (v : ℝ) ≤ (k : ℝ) := by exact_mod_cast hvk
        linarith
      linarith
    have hK : K2 ≤ max K1 K2 := le_max_right _ _
    rw [habs] at h1
    calc upperSimplexIntegral k (v : ℝ)
        ≤ K2 * ((1 + |(v : ℝ) - (k : ℝ)|) /
            (((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k - v))) := h1
      _ ≤ (max K1 K2) * ((1 + |(v : ℝ) - (k : ℝ)|) /
            (((k + 1).factorial : ℝ) * (2 : ℝ) ^ (k - v))) :=
          mul_le_mul_of_nonneg_right hK (by positivity)
      _ ≤ 2 * max K1 K2 * ((1 + |(v : ℝ) - (k : ℝ)|) /
            (((k + 1).factorial : ℝ) * ((2 : ℝ) ^ (((k : ℝ) - (v : ℝ)) / 2) + 1))) := by
          rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          have hnn : 0 ≤ max K1 K2 * (1 + |(v : ℝ) - (k : ℝ)|) * ((k + 1).factorial : ℝ) := by
            positivity
          nlinarith

end Papers.arxiv_2603_19212
