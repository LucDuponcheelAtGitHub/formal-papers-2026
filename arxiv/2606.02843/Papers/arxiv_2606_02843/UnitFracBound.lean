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

public import Papers.arxiv_2606_02843.RationalPattern

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core 4-Case Collinearity Bound for the Unit-Fraction Periodic Pattern

This module proves the core geometric intersection bound `ncard_unitFracCore_inter_line_le` for
the periodic $1 / m$ modular pattern inside $(m^2, h]^2$ under standard Lean axioms. Every
1-dimensional affine line $\ell \subseteq \mathbb{R}^2$ meets at most $\lfloor h / m \rfloor$
pattern points in $(m^2, h]^2$, proved via four slope regimes: vertical/horizontal lines, nonzero
slopes $|q| \le 1$, steep positive slopes $q > 1$, and steep negative slopes $q < -1$ (split into
$m$-separated steps versus a rational-slope coprimality obstruction).

## Main declarations

- `Papers.arxiv_2606_02843.ncard_unitFracCore_inter_line_le`: every 1-dimensional affine line
  meets at most $\lfloor h / m \rfloor$ points of the periodic $1 / m$ pattern in $(m^2, h]^2$.

## Source correspondence

- `toarxiv.tex` (`arXiv:2606.02843v1`):
  - Claim 2.1 (Case 0 through Case 3, lines 316–344): `ncard_unitFracCore_inter_line_le`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2606_02843

open Finset Set

/-! ### Core 4-Case Slope Bound on $(m^2, h]^2$ -/

private lemma toRealPlane_mem_verticalLine {p : ℤ × ℤ} {x₀ : ℝ}
    (h : toRealPlane p ∈ verticalLine x₀) : (p.1 : ℝ) = x₀ := by
  simpa using mem_verticalLine.mp h

private lemma toRealPlane_mem_slopeInterceptLine {p : ℤ × ℤ} {q b : ℝ}
    (h : toRealPlane p ∈ slopeInterceptLine q b) : (p.2 : ℝ) = q * (p.1 : ℝ) + b := by
  simpa using mem_slopeInterceptLine.mp h

private lemma ediv_mem_stripe {m h : ℕ} (hm : 1 ≤ m) {z : ℤ}
    (hz_gt : (m : ℤ) ^ 2 < z) (hz_le : z ≤ (h : ℤ)) :
    (m : ℤ) ≤ z / (m : ℤ) ∧ z / (m : ℤ) ≤ ((h / m : ℕ) : ℤ) := by
  have hm_pos : (0 : ℤ) < (m : ℤ) := by positivity
  have hdiv : (m : ℤ) * (z / (m : ℤ)) + z % (m : ℤ) = z := Int.mul_ediv_add_emod z (m : ℤ)
  have hnn : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z hm_pos.ne'
  have hlt : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos z hm_pos
  have hq_nat : h < m * (h / m + 1) := by
    have h1 := Nat.div_add_mod h m
    have h2 : h % m < m := Nat.mod_lt h (by omega)
    nlinarith
  have hq_int : (h : ℤ) < (m : ℤ) * (((h / m : ℕ) : ℤ) + 1) := by exact_mod_cast hq_nat
  constructor
  · by_contra hlt_m
    push Not at hlt_m
    have hle_m : z / (m : ℤ) ≤ (m : ℤ) - 1 := by omega
    have hmul : (m : ℤ) * (z / (m : ℤ)) ≤ (m : ℤ) * ((m : ℤ) - 1) :=
      mul_le_mul_of_nonneg_left hle_m hm_pos.le
    nlinarith
  · by_contra hgt_q
    push Not at hgt_q
    have hge_q : ((h / m : ℕ) : ℤ) + 1 ≤ z / (m : ℤ) := by omega
    have hmul : (m : ℤ) * (((h / m : ℕ) : ℤ) + 1) ≤ (m : ℤ) * (z / (m : ℤ)) :=
      mul_le_mul_of_nonneg_left hge_q hm_pos.le
    linarith

private lemma ncard_le_div_of_injOn_stripe {m h : ℕ} (hm : 1 ≤ m) (h_gt : m ^ 2 < h)
    {C : Set (ℤ × ℤ)} (hC_fin : C.Finite) {f : ℤ × ℤ → ℤ}
    (hf_mem : ∀ p ∈ C, (m : ℤ) ≤ f p ∧ f p ≤ ((h / m : ℕ) : ℤ))
    (hf_inj : Set.InjOn f C) :
    C.ncard ≤ h / m := by
  classical
  rw [Set.ncard_eq_toFinset_card C hC_fin]
  have hle : hC_fin.toFinset.card ≤ (Finset.Icc (m : ℤ) ((h / m : ℕ) : ℤ)).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro p hp
      exact Finset.mem_Icc.mpr (hf_mem p (hC_fin.mem_toFinset.mp hp))
    · intro p₁ hp₁ p₂ hp₂
      exact hf_inj (hC_fin.mem_toFinset.mp hp₁) (hC_fin.mem_toFinset.mp hp₂)
  have hm_le_div : m ≤ h / m := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  have hcard_icc : (Finset.Icc (m : ℤ) ((h / m : ℕ) : ℤ)).card ≤ h / m := by
    rw [Int.card_Icc]
    omega
  exact hle.trans hcard_icc

private lemma coprime_self_sub_one {m : ℕ} (hm : 2 ≤ m) : Nat.Coprime m (m - 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  refine Nat.eq_one_of_dvd_one ?_
  have hd1 : Nat.gcd m (m - 1) ∣ m := Nat.gcd_dvd_left m (m - 1)
  have hd2 : Nat.gcd m (m - 1) ∣ m - 1 := Nat.gcd_dvd_right m (m - 1)
  have hsub := Nat.dvd_sub hd1 hd2
  rwa [Nat.sub_sub_self (by omega)] at hsub

private lemma step_y_ge_m_of_slope_gt_one {m : ℕ} (hm : 2 ≤ m) {q b : ℝ} (hq : 1 < q)
    {p₁ p₂ : ℤ × ℤ}
    (hmod₁ : (m : ℤ) ∣ (p₁.1 / (m : ℤ) - p₁.2))
    (hmod₂ : (m : ℤ) ∣ (p₂.1 / (m : ℤ) - p₂.2))
    (hℓ₁ : (p₁.2 : ℝ) = q * (p₁.1 : ℝ) + b)
    (hℓ₂ : (p₂.2 : ℝ) = q * (p₂.1 : ℝ) + b)
    (hx_lt : p₁.1 < p₂.1) :
    (m : ℤ) ≤ p₂.2 - p₁.2 := by
  have hm_pos : (0 : ℤ) < (m : ℤ) := by positivity
  have hdx_ge : (1 : ℝ) ≤ (p₂.1 : ℝ) - (p₁.1 : ℝ) := by
    have : 1 ≤ p₂.1 - p₁.1 := by omega
    exact_mod_cast this
  have hdy_real : (1 : ℝ) < (p₂.2 : ℝ) - (p₁.2 : ℝ) := by
    have hrel : (p₂.2 : ℝ) - (p₁.2 : ℝ) = q * ((p₂.1 : ℝ) - (p₁.1 : ℝ)) := by linarith
    nlinarith
  have hdy_ge2 : 2 ≤ p₂.2 - p₁.2 := by
    have hlt_int : (1 : ℤ) < p₂.2 - p₁.2 := by exact_mod_cast hdy_real
    omega
  have hd_le : p₁.1 / (m : ℤ) ≤ p₂.1 / (m : ℤ) := by
    have hdiv₁ := Int.mul_ediv_add_emod p₁.1 (m : ℤ)
    have hdiv₂ := Int.mul_ediv_add_emod p₂.1 (m : ℤ)
    have hnn₁ := Int.emod_nonneg p₁.1 hm_pos.ne'
    have hlt₂ := Int.emod_lt_of_pos p₂.1 hm_pos
    by_contra hgt
    push Not at hgt
    have hle' : p₂.1 / (m : ℤ) + 1 ≤ p₁.1 / (m : ℤ) := by omega
    have hmul : (m : ℤ) * (p₂.1 / (m : ℤ) + 1) ≤ (m : ℤ) * (p₁.1 / (m : ℤ)) :=
      mul_le_mul_of_nonneg_left hle' hm_pos.le
    linarith
  have hdvd_diff : (m : ℤ) ∣ ((p₂.1 / (m : ℤ) - p₁.1 / (m : ℤ)) - (p₂.2 - p₁.2)) := by
    have hsub := dvd_sub hmod₂ hmod₁
    convert hsub using 1
    ring
  by_cases hd0 : p₂.1 / (m : ℤ) = p₁.1 / (m : ℤ)
  · rw [hd0, sub_self, zero_sub, dvd_neg] at hdvd_diff
    exact Int.le_of_dvd (by omega) hdvd_diff
  · by_cases hd1 : p₂.1 / (m : ℤ) = p₁.1 / (m : ℤ) + 1
    · have hdvd1 : (m : ℤ) ∣ (p₂.2 - p₁.2 - 1) := by
        have hneg := dvd_neg.mpr hdvd_diff
        have hrew : -((p₂.1 / (m : ℤ) - p₁.1 / (m : ℤ)) - (p₂.2 - p₁.2)) =
            p₂.2 - p₁.2 - 1 := by omega
        rwa [hrew] at hneg
      have hpos1 : 0 < p₂.2 - p₁.2 - 1 := by omega
      have hge_m : (m : ℤ) ≤ p₂.2 - p₁.2 - 1 := Int.le_of_dvd hpos1 hdvd1
      omega
    · have hd2 : p₁.1 / (m : ℤ) + 2 ≤ p₂.1 / (m : ℤ) := by omega
      have hdiv₁ := Int.mul_ediv_add_emod p₁.1 (m : ℤ)
      have hdiv₂ := Int.mul_ediv_add_emod p₂.1 (m : ℤ)
      have hlt₁ := Int.emod_lt_of_pos p₁.1 hm_pos
      have hnn₂ := Int.emod_nonneg p₂.1 hm_pos.ne'
      have hmul : (m : ℤ) * (p₁.1 / (m : ℤ) + 2) ≤ (m : ℤ) * (p₂.1 / (m : ℤ)) :=
        mul_le_mul_of_nonneg_left hd2 hm_pos.le
      have hdx_m : (m : ℤ) + 1 ≤ p₂.1 - p₁.1 := by linarith
      have hdx_m_real : ((m : ℝ) + 1) ≤ (p₂.1 : ℝ) - (p₁.1 : ℝ) := by exact_mod_cast hdx_m
      have hdy_m_real : (m : ℝ) + 1 < (p₂.2 : ℝ) - (p₁.2 : ℝ) := by
        have hrel : (p₂.2 : ℝ) - (p₁.2 : ℝ) = q * ((p₂.1 : ℝ) - (p₁.1 : ℝ)) := by linarith
        nlinarith
      have hdy_m_int : (m : ℤ) + 1 < p₂.2 - p₁.2 := by exact_mod_cast hdy_m_real
      omega

/-- Every 1-dimensional affine line $\ell \subseteq \mathbb{R}^2$ meets at most $\lfloor h / m
\rfloor$ points of the periodic $1 / m$ pattern inside $(m^2, h]^2$. -/
theorem ncard_unitFracCore_inter_line_le {m : ℕ} (hm : 1 ≤ m) (h : ℕ)
    {ℓ : AffineSubspace ℝ (ℝ × ℝ)} (hℓ : IsPlaneLine ℓ) :
    {p : ℤ × ℤ | (m : ℤ) ^ 2 < p.1 ∧ p.1 ≤ (h : ℤ) ∧
        (m : ℤ) ^ 2 < p.2 ∧ p.2 ≤ (h : ℤ) ∧
        (p.1 - (m : ℤ) * p.2) % ((m : ℤ) ^ 2) < (m : ℤ) ∧
        toRealPlane p ∈ ℓ}.ncard ≤ h / m := by
  set C : Set (ℤ × ℤ) :=
    {p : ℤ × ℤ | (m : ℤ) ^ 2 < p.1 ∧ p.1 ≤ (h : ℤ) ∧
      (m : ℤ) ^ 2 < p.2 ∧ p.2 ≤ (h : ℤ) ∧
      (p.1 - (m : ℤ) * p.2) % ((m : ℤ) ^ 2) < (m : ℤ) ∧
      toRealPlane p ∈ ℓ}
  have hC_fin : C.Finite := by
    refine (finite_gridSquareSet h).subset ?_
    rintro p ⟨hx1, hx2, hy1, hy2, _⟩
    rw [mem_gridSquareSet]
    have hsq_nn : (0 : ℤ) ≤ (m : ℤ) ^ 2 := sq_nonneg _
    exact ⟨by omega, hx2, by omega, hy2⟩
  by_cases h_gt : m ^ 2 < h
  · rcases eq_or_lt_of_le hm with rfl | hm2
    · -- Case `m = 1`: `h / 1 = h`, and either coordinate injectively parametrizes `C`.
      rcases hℓ.eq_verticalLine_or_slopeInterceptLine with ⟨x₀, rfl⟩ | ⟨q, b, rfl⟩
      · refine ncard_le_div_of_injOn_stripe le_rfl h_gt hC_fin
          (f := fun p ↦ p.2 / (1 : ℤ))
          (fun p hp ↦ ediv_mem_stripe le_rfl hp.2.2.1 hp.2.2.2.1) ?_
        intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        have hx₁ := toRealPlane_mem_verticalLine hp₁.2.2.2.2.2
        have hx₂ := toRealPlane_mem_verticalLine hp₂.2.2.2.2.2
        ext
        · exact Int.cast_injective (hx₁.trans hx₂.symm)
        · simpa using heq
      · refine ncard_le_div_of_injOn_stripe le_rfl h_gt hC_fin
          (f := fun p ↦ p.1 / (1 : ℤ))
          (fun p hp ↦ ediv_mem_stripe le_rfl hp.1 hp.2.1) ?_
        intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        have hx : p₁.1 = p₂.1 := by simpa using heq
        have hy₁ := toRealPlane_mem_slopeInterceptLine hp₁.2.2.2.2.2
        have hy₂ := toRealPlane_mem_slopeInterceptLine hp₂.2.2.2.2.2
        ext
        · exact hx
        · exact Int.cast_injective (by rw [hy₁, hy₂, hx])
    · -- Main regime `2 ≤ m` and `m ^ 2 < h`
      have hm2' : 2 ≤ m := hm2
      have hm_pos : (0 : ℤ) < (m : ℤ) := by positivity
      rcases hℓ.eq_verticalLine_or_slopeInterceptLine with ⟨x₀, rfl⟩ | ⟨q, b, rfl⟩
      · -- Case 0v: vertical line `x = x₀`
        refine ncard_le_div_of_injOn_stripe hm h_gt hC_fin
          (f := fun p ↦ p.2 / (m : ℤ))
          (fun p hp ↦ ediv_mem_stripe hm hp.2.2.1 hp.2.2.2.1) ?_
        intro p₁ hp₁ p₂ hp₂ heq
        dsimp only at heq
        have hx₁ := toRealPlane_mem_verticalLine hp₁.2.2.2.2.2
        have hx₂ := toRealPlane_mem_verticalLine hp₂.2.2.2.2.2
        have hx : p₁.1 = p₂.1 := Int.cast_injective (hx₁.trans hx₂.symm)
        have hmod₁ : (m : ℤ) ∣ (p₁.1 / (m : ℤ) - p₁.2) :=
          (unitFrac_mod_iff_dvd hm).mp hp₁.2.2.2.2.1
        have hmod₂ : (m : ℤ) ∣ (p₂.1 / (m : ℤ) - p₂.2) :=
          (unitFrac_mod_iff_dvd hm).mp hp₂.2.2.2.2.1
        rw [hx] at hmod₁
        obtain ⟨k, hk⟩ := dvd_sub hmod₁ hmod₂
        have hdy_eq : p₂.2 - p₁.2 = (m : ℤ) * k := by linarith
        have hdiv₁ := Int.mul_ediv_add_emod p₁.2 (m : ℤ)
        have hdiv₂ := Int.mul_ediv_add_emod p₂.2 (m : ℤ)
        have hnn₁ := Int.emod_nonneg p₁.2 hm_pos.ne'
        have hlt₁ := Int.emod_lt_of_pos p₁.2 hm_pos
        have hnn₂ := Int.emod_nonneg p₂.2 hm_pos.ne'
        have hlt₂ := Int.emod_lt_of_pos p₂.2 hm_pos
        rw [heq] at hdiv₁
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hdy_eq
        ext
        · exact hx
        · omega
      · -- Non-vertical line `y = q x + b`
        by_cases hq0 : q = 0
        · -- Case 0h: horizontal line `y = b`
          subst hq0
          rcases C.eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
          · simp [hemp]
          · have hy₀ := toRealPlane_mem_slopeInterceptLine hp₀.2.2.2.2.2
            have hh1 : 1 ≤ h := by nlinarith
            let K : ℕ := (h - 1) / (m ^ 2)
            let block (t : ℕ) : Set (ℤ × ℤ) :=
              {z : ℤ × ℤ | z.2 = p₀.2 ∧
                (m : ℤ) ^ 2 + (t : ℤ) * ((m : ℤ) ^ 2) < z.1 ∧
                z.1 ≤ (m : ℤ) ^ 2 + (t : ℤ) * ((m : ℤ) ^ 2) + (m : ℤ) ^ 2 ∧
                z ∈ rationalPattern 1 m}
            have hcov : C ⊆ ⋃ t ∈ Finset.range K, block t := by
              intro p hp
              have hy : p.2 = p₀.2 := by
                have hyp := toRealPlane_mem_slopeInterceptLine hp.2.2.2.2.2
                have heq_r : (p.2 : ℝ) = (p₀.2 : ℝ) := by linarith
                exact Int.cast_injective heq_r
              let t : ℕ := ((p.1 - (m : ℤ) ^ 2 - 1) / ((m : ℤ) ^ 2)).toNat
              have hm2_pos : (0 : ℤ) < (m : ℤ) ^ 2 := by positivity
              have hp1_gt : (m : ℤ) ^ 2 < p.1 := hp.1
              have ht_nn : 0 ≤ (p.1 - (m : ℤ) ^ 2 - 1) / ((m : ℤ) ^ 2) :=
                Int.ediv_nonneg (by omega) hm2_pos.le
              have ht_coe : (t : ℤ) = (p.1 - (m : ℤ) ^ 2 - 1) / ((m : ℤ) ^ 2) :=
                Int.toNat_of_nonneg ht_nn
              have hdiv := Int.mul_ediv_add_emod (p.1 - (m : ℤ) ^ 2 - 1) ((m : ℤ) ^ 2)
              have hnn := Int.emod_nonneg (p.1 - (m : ℤ) ^ 2 - 1) hm2_pos.ne'
              have hlt := Int.emod_lt_of_pos (p.1 - (m : ℤ) ^ 2 - 1) hm2_pos
              rw [← ht_coe] at hdiv
              have ht_lt_K : t < K := by
                have hK_div : m ^ 2 * K + (h - 1) % (m ^ 2) = h - 1 :=
                  Nat.div_add_mod (h - 1) (m ^ 2)
                have hK_lt : (h - 1) % (m ^ 2) < m ^ 2 := Nat.mod_lt _ (by positivity)
                have hh_sub : h - 1 + 1 = h := Nat.sub_add_cancel hh1
                have hp_le_h : p.1 ≤ (h : ℤ) := hp.2.1
                have hK_bound : (h : ℤ) ≤ ((m : ℤ) ^ 2) * ((K : ℤ) + 1) := by
                  have hnat : h ≤ m ^ 2 * (K + 1) := by nlinarith
                  exact_mod_cast hnat
                by_contra hge
                push Not at hge
                have hge_z : (K : ℤ) ≤ (t : ℤ) := by exact_mod_cast hge
                have hmul : ((m : ℤ) ^ 2) * (K : ℤ) ≤ ((m : ℤ) ^ 2) * (t : ℤ) :=
                  mul_le_mul_of_nonneg_left hge_z hm2_pos.le
                linarith
              simp only [Set.mem_iUnion, Finset.mem_range]
              refine ⟨t, ht_lt_K, ?_⟩
              simp only [block, Set.mem_ofPred_eq, mem_rationalPattern, Nat.cast_one, one_mul]
              exact ⟨hy, by linarith, by linarith, hp.2.2.2.2.1⟩
            have hfin_b : ∀ t ∈ Finset.range K, (block t).Finite := by
              intro t _
              let B : Finset (ℤ × ℤ) :=
                Finset.Icc ((m : ℤ) ^ 2 + (t : ℤ) * ((m : ℤ) ^ 2) + 1)
                  ((m : ℤ) ^ 2 + (t : ℤ) * ((m : ℤ) ^ 2) + (m : ℤ) ^ 2) ×ˢ {p₀.2}
              refine B.finite_toSet.subset ?_
              rintro ⟨x, y⟩ ⟨hy_eq, hx1, hx2, _⟩
              simp only [B, Finset.coe_product, Finset.coe_Icc, Finset.coe_singleton,
                Set.mem_prod, Set.mem_Icc, Set.mem_singleton_iff]
              exact ⟨⟨by omega, hx2⟩, hy_eq⟩
            have hdisj : PairwiseDisjoint (Finset.range K : Set ℕ) block := by
              intro t₁ _ t₂ _ hne
              rw [Function.onFun, Set.disjoint_left]
              rintro z ⟨_, hx1₁, hx2₁, _⟩ ⟨_, hx1₂, hx2₂, _⟩
              rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
              · have hle : (t₁ : ℤ) + 1 ≤ (t₂ : ℤ) := by omega
                have hmul : ((t₁ : ℤ) + 1) * ((m : ℤ) ^ 2) ≤ (t₂ : ℤ) * ((m : ℤ) ^ 2) :=
                  mul_le_mul_of_nonneg_right hle (sq_nonneg _)
                linarith
              · exact hne rfl
              · have hle : (t₂ : ℤ) + 1 ≤ (t₁ : ℤ) := by omega
                have hmul : ((t₂ : ℤ) + 1) * ((m : ℤ) ^ 2) ≤ (t₁ : ℤ) * ((m : ℤ) ^ 2) :=
                  mul_le_mul_of_nonneg_right hle (sq_nonneg _)
                linarith
            have hfin_union : (⋃ t ∈ Finset.range K, block t).Finite :=
              (Finset.range K).finite_toSet.biUnion hfin_b
            calc
              C.ncard ≤ (⋃ t ∈ Finset.range K, block t).ncard :=
                Set.ncard_le_ncard hcov hfin_union
              _ = ∑ t ∈ Finset.range K, (block t).ncard :=
                ncard_biUnion_finset_disjoint (Finset.range K) block hdisj hfin_b
              _ = K * m := by
                have hterm : ∀ t ∈ Finset.range K, (block t).ncard = m := fun t _ ↦
                  (ncard_rationalPattern_row_period hm hm
                    ((m : ℤ) ^ 2 + (t : ℤ) * ((m : ℤ) ^ 2)) p₀.2).trans (one_mul m)
                rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
              _ ≤ h / m := by
                rw [Nat.le_div_iff_mul_le (by omega)]
                have hK_le : K * (m ^ 2) ≤ h - 1 := Nat.div_mul_le_self (h - 1) (m ^ 2)
                have hrew : K * m * m = K * (m ^ 2) := by ring
                omega
        · by_cases hq_abs : |q| ≤ 1
          · -- Case 1: `|q| ≤ 1` and `q ≠ 0`
            refine ncard_le_div_of_injOn_stripe hm h_gt hC_fin
              (f := fun p ↦ p.1 / (m : ℤ))
              (fun p hp ↦ ediv_mem_stripe hm hp.1 hp.2.1) ?_
            intro p₁ hp₁ p₂ hp₂ heq
            dsimp only at heq
            by_contra hne
            have hy₁ := toRealPlane_mem_slopeInterceptLine hp₁.2.2.2.2.2
            have hy₂ := toRealPlane_mem_slopeInterceptLine hp₂.2.2.2.2.2
            have hx_ne : p₁.1 ≠ p₂.1 := by
              intro hx
              apply hne
              ext
              · exact hx
              · exact Int.cast_injective (by rw [hy₁, hy₂, hx])
            have hrel : (p₂.2 : ℝ) - (p₁.2 : ℝ) = q * ((p₂.1 : ℝ) - (p₁.1 : ℝ)) := by linarith
            have hy_ne : p₂.2 - p₁.2 ≠ 0 := by
              intro hy0
              have hy0_r : (p₂.2 : ℝ) - (p₁.2 : ℝ) = 0 := by exact_mod_cast hy0
              rw [hrel, mul_eq_zero] at hy0_r
              rcases hy0_r with rfl | hx0_r
              · exact hq0 rfl
              · exact hx_ne (Int.cast_injective (sub_eq_zero.mp hx0_r).symm)
            have hdiv₁ := Int.mul_ediv_add_emod p₁.1 (m : ℤ)
            have hdiv₂ := Int.mul_ediv_add_emod p₂.1 (m : ℤ)
            have hnn₁ := Int.emod_nonneg p₁.1 hm_pos.ne'
            have hlt₁ := Int.emod_lt_of_pos p₁.1 hm_pos
            have hnn₂ := Int.emod_nonneg p₂.1 hm_pos.ne'
            have hlt₂ := Int.emod_lt_of_pos p₂.1 hm_pos
            rw [heq] at hdiv₁
            have hdx_abs : |(p₂.1 : ℝ) - (p₁.1 : ℝ)| ≤ (m : ℝ) - 1 := by
              rw [abs_le]
              have h1 : -((m : ℤ) - 1) ≤ p₂.1 - p₁.1 := by linarith
              have h2 : p₂.1 - p₁.1 ≤ (m : ℤ) - 1 := by linarith
              exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
            have hdy_abs_real : |(p₂.2 : ℝ) - (p₁.2 : ℝ)| ≤ (m : ℝ) - 1 := by
              rw [hrel, abs_mul]
              nlinarith [abs_nonneg ((p₂.1 : ℝ) - (p₁.1 : ℝ))]
            have hmod₁ : (m : ℤ) ∣ (p₁.1 / (m : ℤ) - p₁.2) :=
              (unitFrac_mod_iff_dvd hm).mp hp₁.2.2.2.2.1
            have hmod₂ : (m : ℤ) ∣ (p₂.1 / (m : ℤ) - p₂.2) :=
              (unitFrac_mod_iff_dvd hm).mp hp₂.2.2.2.2.1
            rw [heq] at hmod₁
            obtain ⟨k, hk⟩ := dvd_sub hmod₁ hmod₂
            have hdy_eq : p₂.2 - p₁.2 = (m : ℤ) * k := by linarith
            rw [abs_le] at hdy_abs_real
            have hdy_low : -((m : ℤ) - 1) ≤ p₂.2 - p₁.2 := by exact_mod_cast hdy_abs_real.1
            have hdy_high : p₂.2 - p₁.2 ≤ (m : ℤ) - 1 := by exact_mod_cast hdy_abs_real.2
            have hk0 : k = 0 := by nlinarith
            rw [hk0, mul_zero] at hdy_eq
            exact hy_ne hdy_eq
          · push Not at hq_abs
            rcases lt_abs.mp hq_abs with hq_gt1 | hq_lt_neg1
            · -- Case 2: `1 < q`
              refine ncard_le_div_of_injOn_stripe hm h_gt hC_fin
                (f := fun p ↦ p.2 / (m : ℤ))
                (fun p hp ↦ ediv_mem_stripe hm hp.2.2.1 hp.2.2.2.1) ?_
              intro p₁ hp₁ p₂ hp₂ heq
              dsimp only at heq
              by_contra hne
              have hy₁ := toRealPlane_mem_slopeInterceptLine hp₁.2.2.2.2.2
              have hy₂ := toRealPlane_mem_slopeInterceptLine hp₂.2.2.2.2.2
              have hmod₁ : (m : ℤ) ∣ (p₁.1 / (m : ℤ) - p₁.2) :=
                (unitFrac_mod_iff_dvd hm).mp hp₁.2.2.2.2.1
              have hmod₂ : (m : ℤ) ∣ (p₂.1 / (m : ℤ) - p₂.2) :=
                (unitFrac_mod_iff_dvd hm).mp hp₂.2.2.2.2.1
              have hdiv₁ := Int.mul_ediv_add_emod p₁.2 (m : ℤ)
              have hdiv₂ := Int.mul_ediv_add_emod p₂.2 (m : ℤ)
              have hnn₁ := Int.emod_nonneg p₁.2 hm_pos.ne'
              have hlt₁ := Int.emod_lt_of_pos p₁.2 hm_pos
              have hnn₂ := Int.emod_nonneg p₂.2 hm_pos.ne'
              have hlt₂ := Int.emod_lt_of_pos p₂.2 hm_pos
              rw [heq] at hdiv₁
              rcases lt_trichotomy p₁.1 p₂.1 with hlt_x | hx_eq | hgt_x
              · have hstep := step_y_ge_m_of_slope_gt_one hm2' hq_gt1 hmod₁ hmod₂ hy₁ hy₂ hlt_x
                linarith
              · apply hne
                ext
                · exact hx_eq
                · exact Int.cast_injective (by rw [hy₁, hy₂, hx_eq])
              · have hstep := step_y_ge_m_of_slope_gt_one hm2' hq_gt1 hmod₂ hmod₁ hy₂ hy₁ hgt_x
                linarith
            · -- Case 3: `q < -1`
              have hq_lt : q < -1 := by linarith
              by_cases hall_ge : ∀ p₁ ∈ C, ∀ p₂ ∈ C, p₁.1 < p₂.1 → (m : ℤ) ≤ p₁.2 - p₂.2
              · -- Subcase 3a: all distinct points are separated vertically by at least `m`
                refine ncard_le_div_of_injOn_stripe hm h_gt hC_fin
                  (f := fun p ↦ p.2 / (m : ℤ))
                  (fun p hp ↦ ediv_mem_stripe hm hp.2.2.1 hp.2.2.2.1) ?_
                intro p₁ hp₁ p₂ hp₂ heq
                dsimp only at heq
                by_contra hne
                have hy₁ := toRealPlane_mem_slopeInterceptLine hp₁.2.2.2.2.2
                have hy₂ := toRealPlane_mem_slopeInterceptLine hp₂.2.2.2.2.2
                have hdiv₁ := Int.mul_ediv_add_emod p₁.2 (m : ℤ)
                have hdiv₂ := Int.mul_ediv_add_emod p₂.2 (m : ℤ)
                have hnn₁ := Int.emod_nonneg p₁.2 hm_pos.ne'
                have hlt₁ := Int.emod_lt_of_pos p₁.2 hm_pos
                have hnn₂ := Int.emod_nonneg p₂.2 hm_pos.ne'
                have hlt₂ := Int.emod_lt_of_pos p₂.2 hm_pos
                rw [heq] at hdiv₁
                rcases lt_trichotomy p₁.1 p₂.1 with hlt_x | hx_eq | hgt_x
                · have hstep := hall_ge p₁ hp₁ p₂ hp₂ hlt_x
                  linarith
                · apply hne
                  ext
                  · exact hx_eq
                  · exact Int.cast_injective (by rw [hy₁, hy₂, hx_eq])
                · have hstep := hall_ge p₂ hp₂ p₁ hp₁ hgt_x
                  linarith
              · -- Subcase 3b: some pair has `p₁.1 < p₂.1` and `p₁.2 - p₂.2 < m`
                push Not at hall_ge
                obtain ⟨w₁, hw₁, w₂, hw₂, hw_lt_x, hw_lt_y⟩ := hall_ge
                have hwy₁ := toRealPlane_mem_slopeInterceptLine hw₁.2.2.2.2.2
                have hwy₂ := toRealPlane_mem_slopeInterceptLine hw₂.2.2.2.2.2
                have hwmod₁ : (m : ℤ) ∣ (w₁.1 / (m : ℤ) - w₁.2) :=
                  (unitFrac_mod_iff_dvd hm).mp hw₁.2.2.2.2.1
                have hwmod₂ : (m : ℤ) ∣ (w₂.1 / (m : ℤ) - w₂.2) :=
                  (unitFrac_mod_iff_dvd hm).mp hw₂.2.2.2.2.1
                have hwdx_ge : (1 : ℝ) ≤ (w₂.1 : ℝ) - (w₁.1 : ℝ) := by
                  have : 1 ≤ w₂.1 - w₁.1 := by omega
                  exact_mod_cast this
                have hwdy_real : (1 : ℝ) < (w₁.2 : ℝ) - (w₂.2 : ℝ) := by
                  have hrel : (w₁.2 : ℝ) - (w₂.2 : ℝ) = (-q) * ((w₂.1 : ℝ) - (w₁.1 : ℝ)) := by
                    linarith
                  nlinarith
                have hwdy_ge2 : 2 ≤ w₁.2 - w₂.2 := by
                  have hlt_int : (1 : ℤ) < w₁.2 - w₂.2 := by exact_mod_cast hwdy_real
                  omega
                have hwd_le : w₁.1 / (m : ℤ) ≤ w₂.1 / (m : ℤ) := by
                  have hdiv₁ := Int.mul_ediv_add_emod w₁.1 (m : ℤ)
                  have hdiv₂ := Int.mul_ediv_add_emod w₂.1 (m : ℤ)
                  have hnn₁ := Int.emod_nonneg w₁.1 hm_pos.ne'
                  have hlt₂ := Int.emod_lt_of_pos w₂.1 hm_pos
                  by_contra hgt
                  push Not at hgt
                  have hle' : w₂.1 / (m : ℤ) + 1 ≤ w₁.1 / (m : ℤ) := by omega
                  have hmul : (m : ℤ) * (w₂.1 / (m : ℤ) + 1) ≤ (m : ℤ) * (w₁.1 / (m : ℤ)) :=
                    mul_le_mul_of_nonneg_left hle' hm_pos.le
                  linarith
                have hwd_lt2 : w₂.1 / (m : ℤ) < w₁.1 / (m : ℤ) + 2 := by
                  by_contra hge2
                  push Not at hge2
                  have hdiv₁ := Int.mul_ediv_add_emod w₁.1 (m : ℤ)
                  have hdiv₂ := Int.mul_ediv_add_emod w₂.1 (m : ℤ)
                  have hlt₁ := Int.emod_lt_of_pos w₁.1 hm_pos
                  have hnn₂ := Int.emod_nonneg w₂.1 hm_pos.ne'
                  have hmul : (m : ℤ) * (w₁.1 / (m : ℤ) + 2) ≤ (m : ℤ) * (w₂.1 / (m : ℤ)) :=
                    mul_le_mul_of_nonneg_left hge2 hm_pos.le
                  have hdx_m : (m : ℤ) + 1 ≤ w₂.1 - w₁.1 := by linarith
                  have hdx_m_r : ((m : ℝ) + 1) ≤ (w₂.1 : ℝ) - (w₁.1 : ℝ) := by
                    exact_mod_cast hdx_m
                  have hdy_m_r : (m : ℝ) + 1 < (w₁.2 : ℝ) - (w₂.2 : ℝ) := by
                    have hrel : (w₁.2 : ℝ) - (w₂.2 : ℝ) = (-q) * ((w₂.1 : ℝ) - (w₁.1 : ℝ)) := by
                      linarith
                    nlinarith
                  have hdy_m_int : (m : ℤ) + 1 < w₁.2 - w₂.2 := by exact_mod_cast hdy_m_r
                  omega
                have hwd_ne0 : w₂.1 / (m : ℤ) ≠ w₁.1 / (m : ℤ) := by
                  intro hd0
                  have hdvd_y : (m : ℤ) ∣ (w₁.2 - w₂.2) := by
                    have hsub := dvd_sub hwmod₂ hwmod₁
                    rw [hd0] at hsub
                    have hrew : (w₁.1 / (m : ℤ) - w₂.2) - (w₁.1 / (m : ℤ) - w₁.2) =
                        w₁.2 - w₂.2 := by ring
                    rwa [hrew] at hsub
                  have hge_m : (m : ℤ) ≤ w₁.2 - w₂.2 := Int.le_of_dvd (by omega) hdvd_y
                  omega
                have hwd_eq1 : w₂.1 / (m : ℤ) = w₁.1 / (m : ℤ) + 1 := by omega
                have hwdy_eq : w₁.2 - w₂.2 = (m : ℤ) - 1 := by
                  have hsub := dvd_sub hwmod₂ hwmod₁
                  have hrew : (w₂.1 / (m : ℤ) - w₂.2) - (w₁.1 / (m : ℤ) - w₁.2) =
                      (w₁.2 - w₂.2) + 1 := by omega
                  rw [hrew] at hsub
                  obtain ⟨k, hk⟩ := hsub
                  have hk1 : k = 1 := by nlinarith
                  rw [hk1, mul_one] at hk
                  omega
                -- Now show `p ↦ p.1 / m` is injective on `C`
                refine ncard_le_div_of_injOn_stripe hm h_gt hC_fin
                  (f := fun p ↦ p.1 / (m : ℤ))
                  (fun p hp ↦ ediv_mem_stripe hm hp.1 hp.2.1) ?_
                intro p₁ hp₁ p₂ hp₂ heq
                dsimp only at heq
                by_contra hne
                have hy₁ := toRealPlane_mem_slopeInterceptLine hp₁.2.2.2.2.2
                have hy₂ := toRealPlane_mem_slopeInterceptLine hp₂.2.2.2.2.2
                have hx_ne : p₁.1 ≠ p₂.1 := by
                  intro hx
                  apply hne
                  ext
                  · exact hx
                  · exact Int.cast_injective (by rw [hy₁, hy₂, hx])
                wlog hlt_p : p₁.1 < p₂.1 generalizing p₁ p₂
                · exact this hp₂ hp₁ heq.symm (Ne.symm hne) hy₂ hy₁ (Ne.symm hx_ne) (by omega)
                have hdiv₁ := Int.mul_ediv_add_emod p₁.1 (m : ℤ)
                have hdiv₂ := Int.mul_ediv_add_emod p₂.1 (m : ℤ)
                have hnn₁ := Int.emod_nonneg p₁.1 hm_pos.ne'
                have hlt₂ := Int.emod_lt_of_pos p₂.1 hm_pos
                rw [heq] at hdiv₁
                have hbx_lt : p₂.1 - p₁.1 < (m : ℤ) := by linarith
                have hmod₁ : (m : ℤ) ∣ (p₁.1 / (m : ℤ) - p₁.2) :=
                  (unitFrac_mod_iff_dvd hm).mp hp₁.2.2.2.2.1
                have hmod₂ : (m : ℤ) ∣ (p₂.1 / (m : ℤ) - p₂.2) :=
                  (unitFrac_mod_iff_dvd hm).mp hp₂.2.2.2.2.1
                rw [heq] at hmod₁
                obtain ⟨t, ht⟩ := dvd_sub hmod₂ hmod₁
                have hdy_tm : p₁.2 - p₂.2 = (m : ℤ) * t := by linarith
                have hdy_pos : 0 < p₁.2 - p₂.2 := by
                  have hdx_r : (0 : ℝ) < (p₂.1 : ℝ) - (p₁.1 : ℝ) := by
                    exact_mod_cast (show 0 < p₂.1 - p₁.1 by omega)
                  have hrel : (p₁.2 : ℝ) - (p₂.2 : ℝ) = (-q) * ((p₂.1 : ℝ) - (p₁.1 : ℝ)) := by
                    linarith
                  have hpos_r : (0 : ℝ) < (p₁.2 : ℝ) - (p₂.2 : ℝ) := by nlinarith
                  exact_mod_cast hpos_r
                have ht_pos : 0 < t := by nlinarith
                let bx : ℕ := (p₂.1 - p₁.1).toNat
                let r : ℕ := (w₂.1 - w₁.1).toNat
                let tn : ℕ := t.toNat
                have hbx_coe : (bx : ℤ) = p₂.1 - p₁.1 := Int.toNat_of_nonneg (by omega)
                have hr_coe : (r : ℤ) = w₂.1 - w₁.1 := Int.toNat_of_nonneg (by omega)
                have htn_coe : (tn : ℤ) = t := Int.toNat_of_nonneg ht_pos.le
                have hslope_eq_r :
                    ((p₁.2 : ℝ) - (p₂.2 : ℝ)) * ((w₂.1 : ℝ) - (w₁.1 : ℝ)) =
                      ((w₁.2 : ℝ) - (w₂.2 : ℝ)) * ((p₂.1 : ℝ) - (p₁.1 : ℝ)) := by
                  have h1 : (p₁.2 : ℝ) - (p₂.2 : ℝ) = (-q) * ((p₂.1 : ℝ) - (p₁.1 : ℝ)) := by
                    linarith
                  have h2 : (w₁.2 : ℝ) - (w₂.2 : ℝ) = (-q) * ((w₂.1 : ℝ) - (w₁.1 : ℝ)) := by
                    linarith
                  rw [h1, h2]
                  ring
                have hslope_int :
                    (p₁.2 - p₂.2) * (w₂.1 - w₁.1) = (w₁.2 - w₂.2) * (p₂.1 - p₁.1) := by
                  rw [← Int.cast_inj (α := ℝ)]
                  push_cast
                  exact hslope_eq_r
                rw [hdy_tm, hwdy_eq, ← hbx_coe, ← hr_coe, ← htn_coe] at hslope_int
                have hm1_coe : (((m - 1 : ℕ) : ℤ)) = (m : ℤ) - 1 := by omega
                rw [← hm1_coe] at hslope_int
                have hnat_eq : bx * (m - 1) = (tn * r) * m := by
                  have hz : ((bx * (m - 1) : ℕ) : ℤ) = (((tn * r) * m : ℕ) : ℤ) := by
                    push_cast
                    linarith
                  exact Int.ofNat.inj hz
                have hdvd_mul : m ∣ bx * (m - 1) := ⟨tn * r, by linarith⟩
                have hdvd_bx : m ∣ bx :=
                  (coprime_self_sub_one hm2').dvd_of_dvd_mul_right hdvd_mul
                have hbx_pos : 0 < bx := by omega
                have hm_le_bx : m ≤ bx := Nat.le_of_dvd hbx_pos hdvd_bx
                omega
  · -- Edge case `h ≤ m ^ 2`: `C` is empty
    have hemp : C = ∅ := by
      ext p
      simp only [C, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hp
      have hle_z : (h : ℤ) ≤ (m : ℤ) ^ 2 := by exact_mod_cast (not_lt.mp h_gt)
      linarith
    simp [hemp]

end Papers.arxiv_2606_02843
