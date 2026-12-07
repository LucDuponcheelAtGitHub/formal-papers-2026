module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Andrea Pinamonti, Dung The
   Tran, Boqing Xue, "Sharp refined-direction Kakeya estimates in finite Heisenberg groups",
   arXiv:2608.14059v1, https://arxiv.org/abs/2608.14059v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_2608_14059.LorentzSums
import Papers.arxiv_2608_14059.PhaseGeometry
import TauCeti.Data.ENNReal.InterpolatedExponent

/-!
# Finite-Domain Real and Marcinkiewicz Interpolation

This module proves finite-domain real / Marcinkiewicz interpolation for complex linear maps
$T : \mathbb{C}^\alpha \to \mathbb{C}^\beta$ between counting-measure $\ell^p$ spaces from a
weak-type $(p_0, q_0)$ distributional endpoint ($q_0 < \infty$) and a strong-type $(p_1, q_1)$
endpoint ($q_0 \neq q_1$) whenever $p_\theta \le q_\theta$, under standard Lean axioms.

## Main declarations

- `piLp_real_marcinkiewicz_le`: finite-domain real / Marcinkiewicz interpolation from a weak-type
  $(p_0, q_0)$ bound and a strong-type $(p_1, q_1)$ bound with $q_0 < \infty$, $q_0 \neq q_1$,
  and $p_\theta \le q_\theta$.

## Source correspondence

- Section 2 (`eq:distributional-interpolation-endpoint`, `eq:strong-interpolation-endpoint`,
  `eq:marcinkiewicz-interpolation`): `piLp_real_marcinkiewicz_le`.
-/

public section

namespace Papers.arxiv_2608_14059

open Set
open scoped ENNReal

section Marcinkiewicz
universe u v

private lemma rpow_le_of_le_four_mul_add {r a A B : ℝ} (hr : 0 < r) (ha : 0 ≤ a)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h : a ≤ 4 * (A + B)) :
    a ^ r ≤ (8 : ℝ) ^ r * (A ^ r + B ^ r) := by
  have hmax : a ≤ 8 * max A B := by
    rcases le_total A B with hAB | hBA
    · rw [max_eq_right hAB]; linarith
    · rw [max_eq_left hBA]; linarith
  have hpow := Real.rpow_le_rpow ha hmax hr.le
  rw [Real.mul_rpow (by positivity) (hA.trans (le_max_left A B))] at hpow
  refine hpow.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases le_total A B with hAB | hBA
  · rw [max_eq_right hAB]; linarith [Real.rpow_nonneg hA r]
  · rw [max_eq_left hBA]; linarith [Real.rpow_nonneg hB r]

private lemma rpow_balance_one {M₀ M₁ θ r Δ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hΔ : Δ ≠ 0) :
    M₁ ^ r * ((M₀ / M₁) ^ (1 / Δ)) ^ (r * (1 - θ) * Δ) = (M₀ ^ (1 - θ) * M₁ ^ θ) ^ r := by
  rw [← Real.rpow_mul (by positivity)]
  have hexp : (1 / Δ) * (r * (1 - θ) * Δ) = r * (1 - θ) := by field_simp [hΔ]
  rw [hexp, Real.div_rpow hM₀.le hM₁.le, div_eq_mul_inv, ← Real.rpow_neg hM₁.le]
  calc
    M₁ ^ r * (M₀ ^ (r * (1 - θ)) * M₁ ^ (-(r * (1 - θ))))
      = M₀ ^ ((1 - θ) * r) * (M₁ ^ r * M₁ ^ (-(r * (1 - θ)))) := by
          rw [mul_comm r (1 - θ)]; ring
    _ = M₀ ^ ((1 - θ) * r) * M₁ ^ (θ * r) := by
          congr 1; rw [← Real.rpow_add hM₁]; congr 1; ring
    _ = (M₀ ^ (1 - θ) * M₁ ^ θ) ^ r := by
          rw [Real.rpow_mul hM₀.le, Real.rpow_mul hM₁.le,
            ← Real.mul_rpow (Real.rpow_nonneg hM₀.le _) (Real.rpow_nonneg hM₁.le _)]

private lemma rpow_balance_zero {M₀ M₁ θ r Δ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hΔ : Δ ≠ 0) :
    M₀ ^ r * ((M₀ / M₁) ^ (1 / Δ)) ^ (-(r * θ * Δ)) = (M₀ ^ (1 - θ) * M₁ ^ θ) ^ r := by
  rw [← Real.rpow_mul (by positivity)]
  have hexp : (1 / Δ) * (-(r * θ * Δ)) = -(r * θ) := by field_simp [hΔ]
  rw [hexp, Real.div_rpow hM₀.le hM₁.le, div_eq_mul_inv, ← Real.rpow_neg hM₁.le, neg_neg]
  calc
    M₀ ^ r * (M₀ ^ (-(r * θ)) * M₁ ^ (r * θ))
      = (M₀ ^ r * M₀ ^ (-(r * θ))) * M₁ ^ (θ * r) := by rw [mul_comm r θ]; ring
    _ = M₀ ^ ((1 - θ) * r) * M₁ ^ (θ * r) := by
          congr 1; rw [← Real.rpow_add hM₀]; congr 1; ring
    _ = (M₀ ^ (1 - θ) * M₁ ^ θ) ^ r := by
          rw [Real.rpow_mul hM₀.le, Real.rpow_mul hM₁.le,
            ← Real.mul_rpow (Real.rpow_nonneg hM₀.le _) (Real.rpow_nonneg hM₁.le _)]

private lemma marcinkiewicz_core_eq_lt {r β₀ β₁ β_θ θ : ℝ} (hr : 0 < r) (hβ : β₁ < β₀)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hβ_θ : β_θ = (1 - θ) * β₀ + θ * β₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) {M₀ M₁ X_norm : ℝ}, 0 < M₀ → 0 < M₁ → 0 ≤ X_norm →
      ∀ a : Fin N → ℝ, (∀ k, 0 ≤ a k) →
        (∀ k : Fin N, a k ≤ 4 * (((k : ℕ) + 1 : ℝ) ^ (-β₀) * M₀ * X_norm)) →
        (∀ k : Fin N, a k ≤ 4 * (((k : ℕ) + 1 : ℝ) ^ (-β₁) * M₁ * X_norm)) →
        (∑ k : Fin N, ((k : ℕ) + 1 : ℝ) ^ (r * β_θ - 1) * a k ^ r) ^ (1 / r) ≤
          C * M₀ ^ (1 - θ) * M₁ ^ θ * X_norm := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hθ0 : 0 < θ := hθ.1
  have hΔ : 0 < β₀ - β₁ := sub_pos.mpr hβ
  have hs₁ : 0 < r * (1 - θ) * (β₀ - β₁) := by positivity
  have hs₀ : 0 < r * θ * (β₀ - β₁) := by positivity
  obtain ⟨C₁, hC₁, hsum₁⟩ := exists_sum_rpow_pos_le hs₁
  obtain ⟨C₀, hC₀, hsum₀⟩ := exists_sum_rpow_neg_ge hs₀
  refine ⟨4 * (C₁ + C₀) ^ (1 / r), by positivity,
    fun N M₀ M₁ X_norm hM₀ hM₁ hX a ha hb₀ hb₁ ↦ ?_⟩
  set R : ℝ := (M₀ / M₁) ^ (1 / (β₀ - β₁))
  have hR : 0 < R := by positivity
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun k : Fin N ↦ ((k : ℕ) + 1 : ℝ) ≤ R)
    (fun k : Fin N ↦ ((k : ℕ) + 1 : ℝ) ^ (r * β_θ - 1) * a k ^ r)).symm
  have hpart₁ : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ((k : ℕ) + 1 : ℝ) ≤ R),
      ((k : ℕ) + 1 : ℝ) ^ (r * β_θ - 1) * a k ^ r ≤
      (4 : ℝ) ^ r * C₁ * (M₀ ^ (1 - θ) * M₁ ^ θ * X_norm) ^ r := by
    calc
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ((k : ℕ) + 1 : ℝ) ≤ R),
          ((k : ℕ) + 1 : ℝ) ^ (r * β_θ - 1) * a k ^ r
        ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ((k : ℕ) + 1 : ℝ) ≤ R),
            ((4 : ℝ) ^ r * M₁ ^ r * X_norm ^ r) *
              ((k : ℕ) + 1 : ℝ) ^ (r * (1 - θ) * (β₀ - β₁) - 1) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            set K : ℝ := ((k : ℕ) + 1 : ℝ)
            have hK : 0 < K := by positivity
            have hpow := Real.rpow_le_rpow (ha k) (hb₁ k) hr.le
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) hX,
              Real.mul_rpow (Real.rpow_nonneg hK.le _) hM₁.le,
              ← Real.rpow_mul hK.le] at hpow
            have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hK.le (r * β_θ - 1))
            refine hmul.trans_eq ?_
            have hexp : K ^ (r * β_θ - 1) * K ^ (-β₁ * r) =
                K ^ (r * (1 - θ) * (β₀ - β₁) - 1) := by
              rw [← Real.rpow_add hK]; congr 1; rw [hβ_θ]; ring
            calc
              K ^ (r * β_θ - 1) * ((4 : ℝ) ^ r * ((K ^ (-β₁ * r) * M₁ ^ r) * X_norm ^ r))
                = ((4 : ℝ) ^ r * M₁ ^ r * X_norm ^ r) * (K ^ (r * β_θ - 1) * K ^ (-β₁ * r)) := by
                    ring
              _ = ((4 : ℝ) ^ r * M₁ ^ r * X_norm ^ r) *
                    K ^ (r * (1 - θ) * (β₀ - β₁) - 1) := by rw [hexp]
      _ = ((4 : ℝ) ^ r * M₁ ^ r * X_norm ^ r) *
            ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ((k : ℕ) + 1 : ℝ) ≤ R),
              ((k : ℕ) + 1 : ℝ) ^ (r * (1 - θ) * (β₀ - β₁) - 1) := by rw [← Finset.mul_sum]
      _ ≤ ((4 : ℝ) ^ r * M₁ ^ r * X_norm ^ r) * (C₁ * R ^ (r * (1 - θ) * (β₀ - β₁))) :=
            mul_le_mul_of_nonneg_left (hsum₁ N hR) (by positivity)
      _ = (4 : ℝ) ^ r * C₁ * ((M₁ ^ r * R ^ (r * (1 - θ) * (β₀ - β₁))) * X_norm ^ r) := by ring
      _ = (4 : ℝ) ^ r * C₁ * (M₀ ^ (1 - θ) * M₁ ^ θ * X_norm) ^ r := by
            rw [rpow_balance_one hM₀ hM₁ hΔ.ne',
              ← Real.mul_rpow (by positivity) hX]
  have hpart₀ : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ ((k : ℕ) + 1 : ℝ) ≤ R),
      ((k : ℕ) + 1 : ℝ) ^ (r * β_θ - 1) * a k ^ r ≤
      (4 : ℝ) ^ r * C₀ * (M₀ ^ (1 - θ) * M₁ ^ θ * X_norm) ^ r := by
    have hsub : Finset.univ.filter (fun k : Fin N ↦ ¬ ((k : ℕ) + 1 : ℝ) ≤ R) ⊆
        Finset.univ.filter (fun k : Fin N ↦ R ≤ ((k : ℕ) + 1 : ℝ)) := fun k hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_of_not_ge (Finset.mem_filter.mp hk).2⟩
    calc
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬ ((k : ℕ) + 1 : ℝ) ≤ R),
          ((k : ℕ) + 1 : ℝ) ^ (r * β_θ - 1) * a k ^ r
        ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ R ≤ ((k : ℕ) + 1 : ℝ)),
            ((k : ℕ) + 1 : ℝ) ^ (r * β_θ - 1) * a k ^ r :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
              mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (ha k) _)
      _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ R ≤ ((k : ℕ) + 1 : ℝ)),
            ((4 : ℝ) ^ r * M₀ ^ r * X_norm ^ r) *
              ((k : ℕ) + 1 : ℝ) ^ (-(r * θ * (β₀ - β₁)) - 1) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            set K : ℝ := ((k : ℕ) + 1 : ℝ)
            have hK : 0 < K := by positivity
            have hpow := Real.rpow_le_rpow (ha k) (hb₀ k) hr.le
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) hX,
              Real.mul_rpow (Real.rpow_nonneg hK.le _) hM₀.le,
              ← Real.rpow_mul hK.le] at hpow
            have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hK.le (r * β_θ - 1))
            refine hmul.trans_eq ?_
            have hexp : K ^ (r * β_θ - 1) * K ^ (-β₀ * r) =
                K ^ (-(r * θ * (β₀ - β₁)) - 1) := by
              rw [← Real.rpow_add hK]; congr 1; rw [hβ_θ]; ring
            calc
              K ^ (r * β_θ - 1) * ((4 : ℝ) ^ r * ((K ^ (-β₀ * r) * M₀ ^ r) * X_norm ^ r))
                = ((4 : ℝ) ^ r * M₀ ^ r * X_norm ^ r) * (K ^ (r * β_θ - 1) * K ^ (-β₀ * r)) := by
                    ring
              _ = ((4 : ℝ) ^ r * M₀ ^ r * X_norm ^ r) *
                    K ^ (-(r * θ * (β₀ - β₁)) - 1) := by rw [hexp]
      _ = ((4 : ℝ) ^ r * M₀ ^ r * X_norm ^ r) *
            ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ R ≤ ((k : ℕ) + 1 : ℝ)),
              ((k : ℕ) + 1 : ℝ) ^ (-(r * θ * (β₀ - β₁)) - 1) := by rw [← Finset.mul_sum]
      _ ≤ ((4 : ℝ) ^ r * M₀ ^ r * X_norm ^ r) * (C₀ * R ^ (-(r * θ * (β₀ - β₁)))) :=
            mul_le_mul_of_nonneg_left (hsum₀ N hR) (by positivity)
      _ = (4 : ℝ) ^ r * C₀ * ((M₀ ^ r * R ^ (-(r * θ * (β₀ - β₁)))) * X_norm ^ r) := by ring
      _ = (4 : ℝ) ^ r * C₀ * (M₀ ^ (1 - θ) * M₁ ^ θ * X_norm) ^ r := by
            rw [rpow_balance_zero hM₀ hM₁ hΔ.ne',
              ← Real.mul_rpow (by positivity) hX]
  have htot : ∑ k : Fin N, ((k : ℕ) + 1 : ℝ) ^ (r * β_θ - 1) * a k ^ r ≤
      (4 * (C₁ + C₀) ^ (1 / r) * M₀ ^ (1 - θ) * M₁ ^ θ * X_norm) ^ r := by
    have h4C : (4 : ℝ) ^ r * (C₁ + C₀) = (4 * (C₁ + C₀) ^ (1 / r)) ^ r := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one]
    calc
      ∑ k : Fin N, ((k : ℕ) + 1 : ℝ) ^ (r * β_θ - 1) * a k ^ r
        ≤ (4 : ℝ) ^ r * (C₁ + C₀) * (M₀ ^ (1 - θ) * M₁ ^ θ * X_norm) ^ r := by
            rw [hsplit]; linarith
      _ = ((4 * (C₁ + C₀) ^ (1 / r)) ^ r) * (M₀ ^ (1 - θ) * M₁ ^ θ * X_norm) ^ r := by
            rw [h4C]
      _ = (4 * (C₁ + C₀) ^ (1 / r) * M₀ ^ (1 - θ) * M₁ ^ θ * X_norm) ^ r := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            congr 1; ring
  calc
    (∑ k : Fin N, ((k : ℕ) + 1 : ℝ) ^ (r * β_θ - 1) * a k ^ r) ^ (1 / r)
      ≤ ((4 * (C₁ + C₀) ^ (1 / r) * M₀ ^ (1 - θ) * M₁ ^ θ * X_norm) ^ r) ^ (1 / r) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (Real.rpow_nonneg (ha k) _))
            htot (by positivity)
    _ = 4 * (C₁ + C₀) ^ (1 / r) * M₀ ^ (1 - θ) * M₁ ^ θ * X_norm := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hr.ne', Real.rpow_one]


private lemma marcinkiewicz_core_lt {p₀ p₁ p : ℝ≥0∞} {β₀ β₁ β_θ θ : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hβ : β₀ ≠ β₁) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hα_lt : (p₀⁻¹).toReal < (p₁⁻¹).toReal)
    (hα_θ : (p⁻¹).toReal = (1 - θ) * (p₀⁻¹).toReal + θ * (p₁⁻¹).toReal)
    (hβ_θ : β_θ = (1 - θ) * β₀ + θ * β₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type u} [Fintype α] (N : ℕ) {M₀ M₁ : ℝ}, 0 < M₀ → 0 < M₁ →
      ∀ (f : α → ℂ) (a : Fin N → ℝ), (∀ k, 0 ≤ a k) →
        (∀ (k : Fin N) (g h : α → ℂ), g + h = f →
          a k ≤ 4 * (((k : ℕ) + 1 : ℝ) ^ (-β₀) * M₀ * ‖WithLp.toLp p₀ g‖ +
            ((k : ℕ) + 1 : ℝ) ^ (-β₁) * M₁ * ‖WithLp.toLp p₁ h‖)) →
        (∑ k : Fin N, ((k : ℕ) + 1 : ℝ) ^ (p.toReal * β_θ - 1) * a k ^ p.toReal) ^
            (1 / p.toReal) ≤
          C * M₀ ^ (1 - θ) * M₁ ^ θ * ‖WithLp.toLp p f‖ := by
  have : Fact (1 ≤ p₀) := ⟨hp₀⟩
  have : Fact (1 ≤ p₁) := ⟨hp₁⟩
  have : Fact (1 ≤ p) := ⟨hp⟩
  set r : ℝ := p.toReal
  have hr : 0 < r := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  set α₀ : ℝ := (p₀⁻¹).toReal
  set α₁ : ℝ := (p₁⁻¹).toReal
  set α_θ : ℝ := (p⁻¹).toReal
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hα_Δ : 0 < α₁ - α₀ := sub_pos.mpr hα_lt
  have hα₀_lt_θ : α₀ < α_θ := by
    have : α_θ - α₀ = θ * (α₁ - α₀) := by rw [hα_θ]; ring
    linarith [mul_pos hθ.1 hα_Δ]
  have hα_θ_lt_₁ : α_θ < α₁ := by
    have : α₁ - α_θ = (1 - θ) * (α₁ - α₀) := by rw [hα_θ]; ring
    linarith [mul_pos h1θ hα_Δ]
  have hr_α_θ : r * α_θ = 1 := by
    dsimp [r, α_θ]; rw [ENNReal.toReal_inv, mul_inv_cancel₀ hr.ne']
  set Δ₁ : ℝ := r * (α₁ - α_θ)
  set δ₁ : ℝ := Δ₁ / 2
  set Δ₀ : ℝ := r * (α_θ - α₀)
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁, Δ₁]; linarith [mul_pos hr (sub_pos.mpr hα_θ_lt_₁)]
  have hΔ₀_pos : 0 < Δ₀ := mul_pos hr (sub_pos.mpr hα₀_lt_θ)
  set γ : ℝ := (β₁ - β₀) / (α₁ - α₀)
  have hγ_ne : γ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hβ.symm) hα_Δ.ne'
  have hK_exp₁ : r * (β_θ - β₁) + γ * δ₁ = -(γ * δ₁) := by
    have h1 : β_θ - β₁ = -(1 - θ) * (β₁ - β₀) := by rw [hβ_θ]; ring
    have h2 : α₁ - α_θ = (1 - θ) * (α₁ - α₀) := by rw [hα_θ]; ring
    dsimp [δ₁, Δ₁, γ]; rw [h1, h2]; field_simp [hα_Δ.ne']; ring
  have hK_exp₀ : r * (β_θ - β₀) = γ * Δ₀ := by
    have h1 : β_θ - β₀ = θ * (β₁ - β₀) := by rw [hβ_θ]; ring
    have h2 : α_θ - α₀ = θ * (α₁ - α₀) := by rw [hα_θ]; ring
    dsimp [Δ₀, γ]; rw [h1, h2]; field_simp [hα_Δ.ne']
  obtain ⟨C_head, hC_head, hhead⟩ := head_norm_rpow_le hp₁ hp hp_top hα_θ_lt_₁
  obtain ⟨C_tail, hC_tail, htail⟩ := tail_norm_rpow_le hp₀ hp hp_top hα₀_lt_θ
  obtain ⟨C_k1, hC_k1, hk1⟩ := exists_sum_rpow_neg_ge (s := |γ| * δ₁)
    (mul_pos (abs_pos.mpr hγ_ne) hδ₁_pos)
  obtain ⟨C_k2, hC_k2, hk2⟩ := exists_sum_rpow_pos_le (s := |γ| * δ₁)
    (mul_pos (abs_pos.mpr hγ_ne) hδ₁_pos)
  obtain ⟨C_k3, hC_k3, hk3⟩ := exists_sum_rpow_pos_le (s := |γ| * Δ₀)
    (mul_pos (abs_pos.mpr hγ_ne) hΔ₀_pos)
  obtain ⟨C_k4, hC_k4, hk4⟩ := exists_sum_rpow_neg_ge (s := |γ| * Δ₀)
    (mul_pos (abs_pos.mpr hγ_ne) hΔ₀_pos)
  set C_K_head : ℝ := C_k1 + C_k2
  set C_K_tail : ℝ := (2 : ℝ) ^ Δ₀ * (C_k3 + C_k4)
  set C_tot : ℝ := (8 : ℝ) ^ r * (C_head * C_K_head + C_tail * C_K_tail)
  have hC_tot_pos : 0 < C_tot := by positivity
  refine ⟨C_tot ^ (1 / r), by positivity, fun {α} _ N M₀ M₁ hM₀ hM₁ f a ha hsplit_a ↦ ?_⟩
  set M : ℕ := Fintype.card α
  set eX := nonincreasingEnum (fun x : α ↦ ‖f x‖)
  set b : Fin M → ℝ := fun i ↦ ‖f (eX i)‖
  set X : ℝ := (M₀ / M₁) ^ (1 / (α₁ - α₀))
  have hX_pos : 0 < X := by positivity
  set R_fn : Fin N → ℝ := fun k ↦ X * ((k : ℕ) + 1 : ℝ) ^ γ
  have hR_pos : ∀ k : Fin N, 0 < R_fn k := fun k ↦ by dsimp [R_fn]; positivity
  have hpt : ∀ k : Fin N,
      ((k : ℕ) + 1 : ℝ) ^ (r * β_θ - 1) * a k ^ r ≤
        (8 : ℝ) ^ r * M₀ ^ r * (((k : ℕ) + 1 : ℝ) ^ (r * (β_θ - β₀) - 1) *
          (C_tail * ∑ i ∈ Finset.univ.filter
              (fun i : Fin M ↦ R_fn k / 2 < ((i : ℕ) + 1 : ℝ)),
              ((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r)) +
        (8 : ℝ) ^ r * M₁ ^ r * X ^ δ₁ *
          (((k : ℕ) + 1 : ℝ) ^ (-(γ * δ₁) - 1) *
            (C_head * ∑ i ∈ Finset.univ.filter
                (fun i : Fin M ↦ ((i : ℕ) + 1 : ℝ) ≤ R_fn k),
                ((i : ℕ) + 1 : ℝ) ^ δ₁ * b i ^ r)) := by
    intro k
    set K : ℝ := ((k : ℕ) + 1 : ℝ)
    have hK_pos : 0 < K := by positivity
    set g_k : α → ℂ := fun x ↦ if R_fn k < ((eX.symm x : ℕ) + 1 : ℝ) then f x else 0
    set h_k : α → ℂ := fun x ↦ if ((eX.symm x : ℕ) + 1 : ℝ) ≤ R_fn k then f x else 0
    have hgh : g_k + h_k = f := by
      ext x; simp only [Pi.add_apply, g_k, h_k]
      split_ifs with h1 h2
      · exfalso; linarith
      · exact add_zero _
      · exact zero_add _
      · exfalso; linarith
    have hak := rpow_le_of_le_four_mul_add hr (ha k) (by positivity) (by positivity)
      (hsplit_a k g_k h_k hgh)
    have hmul := mul_le_mul_of_nonneg_left hak (Real.rpow_nonneg hK_pos.le (r * β_θ - 1))
    refine hmul.trans ?_
    rw [← mul_assoc, mul_comm (K ^ (r * β_θ - 1)) ((8 : ℝ) ^ r), mul_assoc, mul_add, mul_add]
    refine add_le_add ?_ ?_
    · rw [Real.mul_rpow (by positivity) (norm_nonneg _),
        Real.mul_rpow (Real.rpow_nonneg hK_pos.le _) hM₀.le, ← Real.rpow_mul hK_pos.le]
      have hexp : K ^ (r * β_θ - 1) * K ^ (-β₀ * r) = K ^ (r * (β_θ - β₀) - 1) := by
        rw [← Real.rpow_add hK_pos]; congr 1; ring
      have hrew : (8 : ℝ) ^ r * (K ^ (r * β_θ - 1) * ((K ^ (-β₀ * r) * M₀ ^ r) *
          ‖WithLp.toLp p₀ g_k‖ ^ r)) =
          (8 : ℝ) ^ r * M₀ ^ r * (K ^ (r * (β_θ - β₀) - 1) * ‖WithLp.toLp p₀ g_k‖ ^ r) := by
        calc
          (8 : ℝ) ^ r * (K ^ (r * β_θ - 1) * ((K ^ (-β₀ * r) * M₀ ^ r) *
              ‖WithLp.toLp p₀ g_k‖ ^ r))
            = (8 : ℝ) ^ r * M₀ ^ r *
                ((K ^ (r * β_θ - 1) * K ^ (-β₀ * r)) * ‖WithLp.toLp p₀ g_k‖ ^ r) := by ring
          _ = (8 : ℝ) ^ r * M₀ ^ r * (K ^ (r * (β_θ - β₀) - 1) * ‖WithLp.toLp p₀ g_k‖ ^ r) := by
                rw [hexp]
      rw [hrew]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (htail f (hR_pos k)) (by positivity)) (by positivity)
    · rw [Real.mul_rpow (by positivity) (norm_nonneg _),
        Real.mul_rpow (Real.rpow_nonneg hK_pos.le _) hM₁.le, ← Real.rpow_mul hK_pos.le]
      have hh_bound := hhead f (hR_pos k)
      have hR_δ : (R_fn k) ^ δ₁ = X ^ δ₁ * K ^ (γ * δ₁) := by
        dsimp [R_fn]; rw [Real.mul_rpow hX_pos.le (Real.rpow_nonneg hK_pos.le _),
          ← Real.rpow_mul hK_pos.le]
      have hexp : K ^ (r * β_θ - 1) * K ^ (-β₁ * r) * K ^ (γ * δ₁) = K ^ (-(γ * δ₁) - 1) := by
        rw [← Real.rpow_add hK_pos, ← Real.rpow_add hK_pos]; congr 1
        linarith [hK_exp₁]
      have hstep := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hh_bound (Real.rpow_nonneg hK_pos.le (r * β_θ - 1 - β₁ * r)))
        ((by positivity : 0 ≤ (8 : ℝ) ^ r * M₁ ^ r))
      refine (le_of_eq ?_).trans (hstep.trans_eq ?_)
      · have h1 : K ^ (r * β_θ - 1) * K ^ (-β₁ * r) = K ^ (r * β_θ - 1 - β₁ * r) := by
          rw [← Real.rpow_add hK_pos]; congr 1; ring
        calc
          (8 : ℝ) ^ r * (K ^ (r * β_θ - 1) * ((K ^ (-β₁ * r) * M₁ ^ r) *
              ‖WithLp.toLp p₁ h_k‖ ^ r))
            = (8 : ℝ) ^ r * M₁ ^ r *
                ((K ^ (r * β_θ - 1) * K ^ (-β₁ * r)) * ‖WithLp.toLp p₁ h_k‖ ^ r) := by ring
          _ = (8 : ℝ) ^ r * M₁ ^ r * (K ^ (r * β_θ - 1 - β₁ * r) * ‖WithLp.toLp p₁ h_k‖ ^ r) := by
                rw [h1]
      · dsimp only at hh_bound ⊢
        rw [hR_δ]
        have h2 : K ^ (r * β_θ - 1 - β₁ * r) * K ^ (γ * δ₁) = K ^ (-(γ * δ₁) - 1) := by
          rw [← Real.rpow_add hK_pos]; congr 1; linarith [hK_exp₁]
        calc
          (8 : ℝ) ^ r * M₁ ^ r * (K ^ (r * β_θ - 1 - β₁ * r) *
              (C_head * (X ^ δ₁ * K ^ (γ * δ₁)) *
                ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ((i : ℕ) + 1 : ℝ) ≤ R_fn k),
                  ((i : ℕ) + 1 : ℝ) ^ δ₁ * b i ^ r))
            = (8 : ℝ) ^ r * M₁ ^ r * X ^ δ₁ *
                ((K ^ (r * β_θ - 1 - β₁ * r) * K ^ (γ * δ₁)) *
                  (C_head * ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ((i : ℕ) + 1 : ℝ) ≤ R_fn k),
                    ((i : ℕ) + 1 : ℝ) ^ δ₁ * b i ^ r)) := by ring
          _ = _ := by rw [h2]
  -- Bound head K-sum per index i:
  have hhead_K : ∀ i : Fin M,
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ((i : ℕ) + 1 : ℝ) ≤ R_fn k),
        ((k : ℕ) + 1 : ℝ) ^ (-(γ * δ₁) - 1) ≤
        C_K_head * X ^ δ₁ * ((i : ℕ) + 1 : ℝ) ^ (-δ₁) := by
    intro i
    set I : ℝ := ((i : ℕ) + 1 : ℝ)
    have hI : 0 < I := by positivity
    rcases lt_or_gt_of_ne hγ_ne with hγ_neg | hγ_pos
    · have habs : |γ| = -γ := abs_of_neg hγ_neg
      have hγ'_pos : 0 < -γ := neg_pos.mpr hγ_neg
      set R_i : ℝ := (X / I) ^ (1 / (-γ))
      have hR_i_pos : 0 < R_i := by positivity
      have hsub : Finset.univ.filter (fun k : Fin N ↦ I ≤ R_fn k) ⊆
          Finset.univ.filter (fun k : Fin N ↦ ((k : ℕ) + 1 : ℝ) ≤ R_i) := by
        intro k hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
        have hIK : I ≤ X * ((k : ℕ) + 1 : ℝ) ^ γ := (Finset.mem_filter.mp hk).2
        have hK_pos : (0 : ℝ) < ((k : ℕ) + 1 : ℝ) := by positivity
        have hK_pow : ((k : ℕ) + 1 : ℝ) ^ (-γ) ≤ X / I := by
          rw [le_div_iff₀ hI]
          have hmul := mul_le_mul_of_nonneg_right hIK (Real.rpow_nonneg hK_pos.le (-γ))
          rw [mul_assoc, ← Real.rpow_add hK_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
          linarith
        calc
          ((k : ℕ) + 1 : ℝ)
            = (((k : ℕ) + 1 : ℝ) ^ (-γ)) ^ (1 / (-γ)) := by
                rw [← Real.rpow_mul hK_pos.le, mul_one_div_cancel hγ'_pos.ne', Real.rpow_one]
          _ ≤ R_i := Real.rpow_le_rpow (by positivity) hK_pow (by positivity)
      calc
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ I ≤ R_fn k),
            ((k : ℕ) + 1 : ℝ) ^ (-(γ * δ₁) - 1)
          ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ((k : ℕ) + 1 : ℝ) ≤ R_i),
              ((k : ℕ) + 1 : ℝ) ^ (|γ| * δ₁ - 1) := by
              refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
                Real.rpow_nonneg (by positivity) _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
              congr 1; rw [habs]; ring
        _ ≤ C_k2 * R_i ^ (|γ| * δ₁) := hk2 N hR_i_pos
        _ ≤ C_K_head * R_i ^ ((-γ) * δ₁) := by
              rw [habs]
              exact mul_le_mul_of_nonneg_right (by dsimp [C_K_head]; linarith) (by positivity)
        _ = C_K_head * X ^ δ₁ * I ^ (-δ₁) := by
              dsimp [R_i]
              rw [← Real.rpow_mul (by positivity)]
              have hexp : 1 / (-γ) * ((-γ) * δ₁) = δ₁ := by field_simp [hγ'_pos.ne']
              rw [hexp, Real.div_rpow hX_pos.le hI.le, div_eq_mul_inv,
                ← Real.rpow_neg hI.le, mul_assoc]
    · have habs : |γ| = γ := abs_of_pos hγ_pos
      set R_i : ℝ := (I / X) ^ (1 / γ)
      have hR_i_pos : 0 < R_i := by positivity
      have hsub : Finset.univ.filter (fun k : Fin N ↦ I ≤ R_fn k) ⊆
          Finset.univ.filter (fun k : Fin N ↦ R_i ≤ ((k : ℕ) + 1 : ℝ)) := by
        intro k hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
        have hIK : I ≤ X * ((k : ℕ) + 1 : ℝ) ^ γ := (Finset.mem_filter.mp hk).2
        have hK_pos : (0 : ℝ) < ((k : ℕ) + 1 : ℝ) := by positivity
        have hdiv_le : I / X ≤ ((k : ℕ) + 1 : ℝ) ^ γ := (div_le_iff₀' hX_pos).mpr hIK
        calc
          R_i ≤ (((k : ℕ) + 1 : ℝ) ^ γ) ^ (1 / γ) :=
                Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
          _ = ((k : ℕ) + 1 : ℝ) := by
                rw [← Real.rpow_mul hK_pos.le, mul_one_div_cancel hγ_pos.ne', Real.rpow_one]
      calc
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ I ≤ R_fn k),
            ((k : ℕ) + 1 : ℝ) ^ (-(γ * δ₁) - 1)
          ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ R_i ≤ ((k : ℕ) + 1 : ℝ)),
              ((k : ℕ) + 1 : ℝ) ^ (-(|γ| * δ₁) - 1) := by
              refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
                Real.rpow_nonneg (by positivity) _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
              congr 1; rw [habs]
        _ ≤ C_k1 * R_i ^ (-(|γ| * δ₁)) := hk1 N hR_i_pos
        _ ≤ C_K_head * R_i ^ (-(γ * δ₁)) := by
              rw [habs]
              exact mul_le_mul_of_nonneg_right (by dsimp [C_K_head]; linarith) (by positivity)
        _ = C_K_head * X ^ δ₁ * I ^ (-δ₁) := by
              dsimp [R_i]
              rw [← Real.rpow_mul (by positivity)]
              have hexp : 1 / γ * (-(γ * δ₁)) = -δ₁ := by field_simp [hγ_pos.ne']
              rw [hexp, Real.div_rpow hI.le hX_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg hX_pos.le, neg_neg]
              ring
  -- Bound tail K-sum per index i:
  have htail_K : ∀ i : Fin M,
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ R_fn k / 2 < ((i : ℕ) + 1 : ℝ)),
        ((k : ℕ) + 1 : ℝ) ^ (r * (β_θ - β₀) - 1) ≤
        C_K_tail * X ^ (-Δ₀) * ((i : ℕ) + 1 : ℝ) ^ Δ₀ := by
    intro i
    set I : ℝ := ((i : ℕ) + 1 : ℝ)
    have hI : 0 < I := by positivity
    rcases lt_or_gt_of_ne hγ_ne with hγ_neg | hγ_pos
    · have habs : |γ| = -γ := abs_of_neg hγ_neg
      have hγ'_pos : 0 < -γ := neg_pos.mpr hγ_neg
      set R_i : ℝ := (X / (2 * I)) ^ (1 / (-γ))
      have hR_i_pos : 0 < R_i := by positivity
      have hsub : Finset.univ.filter (fun k : Fin N ↦ R_fn k / 2 < I) ⊆
          Finset.univ.filter (fun k : Fin N ↦ R_i ≤ ((k : ℕ) + 1 : ℝ)) := by
        intro k hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
        have hIK : (X * ((k : ℕ) + 1 : ℝ) ^ γ) / 2 < I := (Finset.mem_filter.mp hk).2
        have hK_pos : (0 : ℝ) < ((k : ℕ) + 1 : ℝ) := by positivity
        have hK_pow : X / (2 * I) ≤ ((k : ℕ) + 1 : ℝ) ^ (-γ) := by
          rw [div_le_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_right hIK.le (Real.rpow_nonneg hK_pos.le (-γ))
          have h1 : (X * ((k : ℕ) + 1 : ℝ) ^ γ) / 2 * ((k : ℕ) + 1 : ℝ) ^ (-γ) = X / 2 := by
            rw [div_mul_eq_mul_div, mul_assoc, ← Real.rpow_add hK_pos, add_neg_cancel,
              Real.rpow_zero, mul_one]
          rw [h1] at hmul; linarith
        calc
          R_i ≤ (((k : ℕ) + 1 : ℝ) ^ (-γ)) ^ (1 / (-γ)) :=
                Real.rpow_le_rpow (by positivity) hK_pow (by positivity)
          _ = ((k : ℕ) + 1 : ℝ) := by
                rw [← Real.rpow_mul hK_pos.le, mul_one_div_cancel hγ'_pos.ne', Real.rpow_one]
      calc
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ R_fn k / 2 < I),
            ((k : ℕ) + 1 : ℝ) ^ (r * (β_θ - β₀) - 1)
          ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ R_i ≤ ((k : ℕ) + 1 : ℝ)),
              ((k : ℕ) + 1 : ℝ) ^ (-(|γ| * Δ₀) - 1) := by
              refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
                Real.rpow_nonneg (by positivity) _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
              congr 1; rw [hK_exp₀, habs]; ring
        _ ≤ C_k4 * R_i ^ (-(|γ| * Δ₀)) := hk4 N hR_i_pos
        _ ≤ (C_k3 + C_k4) * R_i ^ (-((-γ) * Δ₀)) := by
              rw [habs]
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = C_K_tail * X ^ (-Δ₀) * I ^ Δ₀ := by
              dsimp [R_i, C_K_tail]
              rw [← Real.rpow_mul (by positivity)]
              have hexp : 1 / (-γ) * (-((-γ) * Δ₀)) = -Δ₀ := by field_simp [hγ'_pos.ne']
              rw [hexp, Real.div_rpow hX_pos.le (by positivity), div_eq_mul_inv,
                ← Real.rpow_neg (by positivity : 0 ≤ 2 * I), neg_neg,
                Real.mul_rpow zero_le_two hI.le]
              ring
    · have habs : |γ| = γ := abs_of_pos hγ_pos
      set R_i : ℝ := ((2 * I) / X) ^ (1 / γ)
      have hR_i_pos : 0 < R_i := by positivity
      have hsub : Finset.univ.filter (fun k : Fin N ↦ R_fn k / 2 < I) ⊆
          Finset.univ.filter (fun k : Fin N ↦ ((k : ℕ) + 1 : ℝ) ≤ R_i) := by
        intro k hk
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
        have hIK : (X * ((k : ℕ) + 1 : ℝ) ^ γ) / 2 < I := (Finset.mem_filter.mp hk).2
        have hK_pos : (0 : ℝ) < ((k : ℕ) + 1 : ℝ) := by positivity
        have hK_pow : ((k : ℕ) + 1 : ℝ) ^ γ ≤ (2 * I) / X := by
          rw [le_div_iff₀' hX_pos]; linarith
        calc
          ((k : ℕ) + 1 : ℝ)
            = (((k : ℕ) + 1 : ℝ) ^ γ) ^ (1 / γ) := by
                rw [← Real.rpow_mul hK_pos.le, mul_one_div_cancel hγ_pos.ne', Real.rpow_one]
          _ ≤ R_i := Real.rpow_le_rpow (by positivity) hK_pow (by positivity)
      calc
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ R_fn k / 2 < I),
            ((k : ℕ) + 1 : ℝ) ^ (r * (β_θ - β₀) - 1)
          ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ((k : ℕ) + 1 : ℝ) ≤ R_i),
              ((k : ℕ) + 1 : ℝ) ^ (|γ| * Δ₀ - 1) := by
              refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
                Real.rpow_nonneg (by positivity) _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
              congr 1; rw [hK_exp₀, habs]
        _ ≤ C_k3 * R_i ^ (|γ| * Δ₀) := hk3 N hR_i_pos
        _ ≤ (C_k3 + C_k4) * R_i ^ (γ * Δ₀) := by
              rw [habs]
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = C_K_tail * X ^ (-Δ₀) * I ^ Δ₀ := by
              dsimp [R_i, C_K_tail]
              rw [← Real.rpow_mul (by positivity)]
              have hexp : 1 / γ * (γ * Δ₀) = Δ₀ := by field_simp [hγ_pos.ne']
              rw [hexp, Real.div_rpow (by positivity) hX_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg hX_pos.le, Real.mul_rpow zero_le_two hI.le]
              ring
  -- Swap sums and assemble!
  have hsum_b : ∑ i : Fin M, b i ^ r = ‖WithLp.toLp p f‖ ^ r := by
    rw [PiLp.norm_eq_sum hr,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hr.ne', Real.rpow_one]
    exact (sum_rpow_eq_sum_nonincreasingEnum (fun x : α ↦ ‖f x‖) r).symm
  have htail_tot :
      ∑ k : Fin N, (8 : ℝ) ^ r * M₀ ^ r * (((k : ℕ) + 1 : ℝ) ^ (r * (β_θ - β₀) - 1) *
        (C_tail * ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ R_fn k / 2 < ((i : ℕ) + 1 : ℝ)),
          ((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r)) ≤
      (8 : ℝ) ^ r * (C_tail * C_K_tail) * (M₀ ^ (1 - θ) * M₁ ^ θ * ‖WithLp.toLp p f‖) ^ r := by
    have hfub : ∑ k : Fin N, ((k : ℕ) + 1 : ℝ) ^ (r * (β_θ - β₀) - 1) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ R_fn k / 2 < ((i : ℕ) + 1 : ℝ)),
          ((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r =
        ∑ i : Fin M, (((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r) *
          ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ R_fn k / 2 < ((i : ℕ) + 1 : ℝ)),
            ((k : ℕ) + 1 : ℝ) ^ (r * (β_θ - β₀) - 1) := by
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    have hfact : ∑ k : Fin N, (8 : ℝ) ^ r * M₀ ^ r * (((k : ℕ) + 1 : ℝ) ^ (r * (β_θ - β₀) - 1) *
        (C_tail * ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ R_fn k / 2 < ((i : ℕ) + 1 : ℝ)),
          ((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r)) =
        ((8 : ℝ) ^ r * M₀ ^ r * C_tail) *
          ∑ k : Fin N, ((k : ℕ) + 1 : ℝ) ^ (r * (β_θ - β₀) - 1) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ R_fn k / 2 < ((i : ℕ) + 1 : ℝ)),
              ((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfact, hfub]
    have hsum_i : ∑ i : Fin M, (((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ R_fn k / 2 < ((i : ℕ) + 1 : ℝ)),
          ((k : ℕ) + 1 : ℝ) ^ (r * (β_θ - β₀) - 1) ≤
        C_K_tail * X ^ (-Δ₀) * ∑ i : Fin M, b i ^ r := by
      calc
        _ ≤ ∑ i : Fin M, (((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r) *
              (C_K_tail * X ^ (-Δ₀) * ((i : ℕ) + 1 : ℝ) ^ Δ₀) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (htail_K i)
                (mul_nonneg (Real.rpow_nonneg (by positivity) _)
                  (Real.rpow_nonneg (norm_nonneg _) _))
        _ = C_K_tail * X ^ (-Δ₀) * ∑ i : Fin M, b i ^ r := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hI_cancel : ((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * ((i : ℕ) + 1 : ℝ) ^ Δ₀ = 1 := by
                rw [← Real.rpow_add (by positivity)]
                convert Real.rpow_zero (((i : ℕ) + 1 : ℝ)) using 2
                dsimp [Δ₀]; linarith [hr_α_θ]
              calc
                (((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r) *
                    (C_K_tail * X ^ (-Δ₀) * ((i : ℕ) + 1 : ℝ) ^ Δ₀)
                  = C_K_tail * X ^ (-Δ₀) *
                      ((((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * ((i : ℕ) + 1 : ℝ) ^ Δ₀) * b i ^ r) := by
                      ring
                _ = C_K_tail * X ^ (-Δ₀) * b i ^ r := by rw [hI_cancel, one_mul]
    have hbal : M₀ ^ r * X ^ (-Δ₀) = (M₀ ^ (1 - θ) * M₁ ^ θ) ^ r := by
      have hΔ₀_eq : Δ₀ = r * θ * (α₁ - α₀) := by dsimp [Δ₀]; rw [hα_θ]; ring
      rw [hΔ₀_eq]; exact rpow_balance_zero hM₀ hM₁ hα_Δ.ne'
    calc
      ((8 : ℝ) ^ r * M₀ ^ r * C_tail) * _
        ≤ ((8 : ℝ) ^ r * M₀ ^ r * C_tail) * (C_K_tail * X ^ (-Δ₀) * ∑ i : Fin M, b i ^ r) :=
            mul_le_mul_of_nonneg_left hsum_i (by positivity)
      _ = (8 : ℝ) ^ r * (C_tail * C_K_tail) * ((M₀ ^ r * X ^ (-Δ₀)) * ‖WithLp.toLp p f‖ ^ r) := by
            rw [hsum_b]; ring
      _ = (8 : ℝ) ^ r * (C_tail * C_K_tail) *
            (M₀ ^ (1 - θ) * M₁ ^ θ * ‖WithLp.toLp p f‖) ^ r := by
            rw [hbal, ← Real.mul_rpow (by positivity) (norm_nonneg _)]
  have hhead_tot :
      ∑ k : Fin N, (8 : ℝ) ^ r * M₁ ^ r * X ^ δ₁ *
        (((k : ℕ) + 1 : ℝ) ^ (-(γ * δ₁) - 1) *
          (C_head * ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ((i : ℕ) + 1 : ℝ) ≤ R_fn k),
            ((i : ℕ) + 1 : ℝ) ^ δ₁ * b i ^ r)) ≤
      (8 : ℝ) ^ r * (C_head * C_K_head) * (M₀ ^ (1 - θ) * M₁ ^ θ * ‖WithLp.toLp p f‖) ^ r := by
    have hfub : ∑ k : Fin N, ((k : ℕ) + 1 : ℝ) ^ (-(γ * δ₁) - 1) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ((i : ℕ) + 1 : ℝ) ≤ R_fn k),
          ((i : ℕ) + 1 : ℝ) ^ δ₁ * b i ^ r =
        ∑ i : Fin M, (((i : ℕ) + 1 : ℝ) ^ δ₁ * b i ^ r) *
          ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ((i : ℕ) + 1 : ℝ) ≤ R_fn k),
            ((k : ℕ) + 1 : ℝ) ^ (-(γ * δ₁) - 1) := by
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    have hfact : ∑ k : Fin N, (8 : ℝ) ^ r * M₁ ^ r * X ^ δ₁ *
        (((k : ℕ) + 1 : ℝ) ^ (-(γ * δ₁) - 1) *
          (C_head * ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ((i : ℕ) + 1 : ℝ) ≤ R_fn k),
            ((i : ℕ) + 1 : ℝ) ^ δ₁ * b i ^ r)) =
        ((8 : ℝ) ^ r * M₁ ^ r * X ^ δ₁ * C_head) *
          ∑ k : Fin N, ((k : ℕ) + 1 : ℝ) ^ (-(γ * δ₁) - 1) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ((i : ℕ) + 1 : ℝ) ≤ R_fn k),
              ((i : ℕ) + 1 : ℝ) ^ δ₁ * b i ^ r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hfact, hfub]
    have hsum_i : ∑ i : Fin M, (((i : ℕ) + 1 : ℝ) ^ δ₁ * b i ^ r) *
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ ((i : ℕ) + 1 : ℝ) ≤ R_fn k),
          ((k : ℕ) + 1 : ℝ) ^ (-(γ * δ₁) - 1) ≤
        C_K_head * X ^ δ₁ * ∑ i : Fin M, b i ^ r := by
      calc
        _ ≤ ∑ i : Fin M, (((i : ℕ) + 1 : ℝ) ^ δ₁ * b i ^ r) *
              (C_K_head * X ^ δ₁ * ((i : ℕ) + 1 : ℝ) ^ (-δ₁)) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hhead_K i)
                (mul_nonneg (Real.rpow_nonneg (by positivity) _)
                  (Real.rpow_nonneg (norm_nonneg _) _))
        _ = C_K_head * X ^ δ₁ * ∑ i : Fin M, b i ^ r := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hI_cancel : ((i : ℕ) + 1 : ℝ) ^ δ₁ * ((i : ℕ) + 1 : ℝ) ^ (-δ₁) = 1 := by
                rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
              calc
                (((i : ℕ) + 1 : ℝ) ^ δ₁ * b i ^ r) *
                    (C_K_head * X ^ δ₁ * ((i : ℕ) + 1 : ℝ) ^ (-δ₁))
                  = C_K_head * X ^ δ₁ *
                      ((((i : ℕ) + 1 : ℝ) ^ δ₁ * ((i : ℕ) + 1 : ℝ) ^ (-δ₁)) * b i ^ r) := by ring
                _ = C_K_head * X ^ δ₁ * b i ^ r := by rw [hI_cancel, one_mul]
    have hbal : M₁ ^ r * (X ^ δ₁ * X ^ δ₁) = (M₀ ^ (1 - θ) * M₁ ^ θ) ^ r := by
      rw [← Real.rpow_add hX_pos]
      have h2δ₁ : δ₁ + δ₁ = r * (1 - θ) * (α₁ - α₀) := by dsimp [δ₁, Δ₁]; rw [hα_θ]; ring
      rw [h2δ₁]; exact rpow_balance_one hM₀ hM₁ hα_Δ.ne'
    calc
      ((8 : ℝ) ^ r * M₁ ^ r * X ^ δ₁ * C_head) * _
        ≤ ((8 : ℝ) ^ r * M₁ ^ r * X ^ δ₁ * C_head) *
            (C_K_head * X ^ δ₁ * ∑ i : Fin M, b i ^ r) :=
            mul_le_mul_of_nonneg_left hsum_i (by positivity)
      _ = (8 : ℝ) ^ r * (C_head * C_K_head) *
            ((M₁ ^ r * (X ^ δ₁ * X ^ δ₁)) * ‖WithLp.toLp p f‖ ^ r) := by
            rw [hsum_b]; ring
      _ = (8 : ℝ) ^ r * (C_head * C_K_head) *
            (M₀ ^ (1 - θ) * M₁ ^ θ * ‖WithLp.toLp p f‖) ^ r := by
            rw [hbal, ← Real.mul_rpow (by positivity) (norm_nonneg _)]
  have htot : ∑ k : Fin N, ((k : ℕ) + 1 : ℝ) ^ (r * β_θ - 1) * a k ^ r ≤
      (C_tot ^ (1 / r) * M₀ ^ (1 - θ) * M₁ ^ θ * ‖WithLp.toLp p f‖) ^ r := by
    calc
      ∑ k : Fin N, ((k : ℕ) + 1 : ℝ) ^ (r * β_θ - 1) * a k ^ r
        ≤ (∑ k : Fin N, (8 : ℝ) ^ r * M₀ ^ r * (((k : ℕ) + 1 : ℝ) ^ (r * (β_θ - β₀) - 1) *
            (C_tail * ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ R_fn k / 2 < ((i : ℕ) + 1 : ℝ)),
              ((i : ℕ) + 1 : ℝ) ^ (r * α₀ - 1) * b i ^ r))) +
          ∑ k : Fin N, (8 : ℝ) ^ r * M₁ ^ r * X ^ δ₁ *
            (((k : ℕ) + 1 : ℝ) ^ (-(γ * δ₁) - 1) *
              (C_head * ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ((i : ℕ) + 1 : ℝ) ≤ R_fn k),
                ((i : ℕ) + 1 : ℝ) ^ δ₁ * b i ^ r)) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun k _ ↦ hpt k
      _ ≤ C_tot * (M₀ ^ (1 - θ) * M₁ ^ θ * ‖WithLp.toLp p f‖) ^ r := by
            dsimp [C_tot]; linarith [htail_tot, hhead_tot]
      _ = ((C_tot ^ (1 / r)) ^ r) * (M₀ ^ (1 - θ) * M₁ ^ θ * ‖WithLp.toLp p f‖) ^ r := by
            rw [← Real.rpow_mul hC_tot_pos.le, one_div_mul_cancel hr.ne', Real.rpow_one]
      _ = (C_tot ^ (1 / r) * M₀ ^ (1 - θ) * M₁ ^ θ * ‖WithLp.toLp p f‖) ^ r := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            congr 1; ring
  calc
    (∑ k : Fin N, ((k : ℕ) + 1 : ℝ) ^ (r * β_θ - 1) * a k ^ r) ^ (1 / r)
      ≤ ((C_tot ^ (1 / r) * M₀ ^ (1 - θ) * M₁ ^ θ * ‖WithLp.toLp p f‖) ^ r) ^ (1 / r) :=
          Real.rpow_le_rpow
            (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
              (Real.rpow_nonneg (ha k) _))
            htot (by positivity)
    _ = C_tot ^ (1 / r) * M₀ ^ (1 - θ) * M₁ ^ θ * ‖WithLp.toLp p f‖ := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hr.ne', Real.rpow_one]

private lemma marcinkiewicz_core {p₀ p₁ p : ℝ≥0∞} {β₀ β₁ β_θ θ : ℝ}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (hβ : β₀ ≠ β₁) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp_inv : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hβ_θ : β_θ = (1 - θ) * β₀ + θ * β₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type u} [Fintype α] (N : ℕ) {M₀ M₁ : ℝ}, 0 ≤ M₀ → 0 ≤ M₁ →
      ∀ (f : α → ℂ) (a : Fin N → ℝ), (∀ k, 0 ≤ a k) →
        (∀ (k : Fin N) (g h : α → ℂ), g + h = f →
          a k ≤ 4 * (((k : ℕ) + 1 : ℝ) ^ (-β₀) * M₀ * ‖WithLp.toLp p₀ g‖ +
            ((k : ℕ) + 1 : ℝ) ^ (-β₁) * M₁ * ‖WithLp.toLp p₁ h‖)) →
        (∑ k : Fin N, ((k : ℕ) + 1 : ℝ) ^ (p.toReal * β_θ - 1) * a k ^ p.toReal) ^
            (1 / p.toReal) ≤
          C * M₀ ^ (1 - θ) * M₁ ^ θ * ‖WithLp.toLp p f‖ := by
  have : Fact (1 ≤ p₀) := ⟨hp₀⟩
  have : Fact (1 ≤ p₁) := ⟨hp₁⟩
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hα_θ : (p⁻¹).toReal = (1 - θ) * (p₀⁻¹).toReal + θ * (p₁⁻¹).toReal := by
    have hof := TauCeti.inv_eq_ofReal_of_inv_eq (zero_lt_one.trans_le hp₀).ne'
      (zero_lt_one.trans_le hp₁).ne' (Set.Ioo_subset_Icc_self hθ) hp_inv
    rw [hof, ENNReal.toReal_ofReal
      (add_nonneg (mul_nonneg h1θ.le ENNReal.toReal_nonneg)
        (mul_nonneg hθ.1.le ENNReal.toReal_nonneg))]
  suffices hpos : ∃ C : ℝ, 0 < C ∧ ∀ {α : Type u} [Fintype α] (N : ℕ) {M₀ M₁ : ℝ},
      0 < M₀ → 0 < M₁ → ∀ (f : α → ℂ) (a : Fin N → ℝ), (∀ k, 0 ≤ a k) →
        (∀ (k : Fin N) (g h : α → ℂ), g + h = f →
          a k ≤ 4 * (((k : ℕ) + 1 : ℝ) ^ (-β₀) * M₀ * ‖WithLp.toLp p₀ g‖ +
            ((k : ℕ) + 1 : ℝ) ^ (-β₁) * M₁ * ‖WithLp.toLp p₁ h‖)) →
        (∑ k : Fin N, ((k : ℕ) + 1 : ℝ) ^ (p.toReal * β_θ - 1) * a k ^ p.toReal) ^
            (1 / p.toReal) ≤
          C * M₀ ^ (1 - θ) * M₁ ^ θ * ‖WithLp.toLp p f‖ by
    obtain ⟨C, hC, hcore⟩ := hpos
    refine ⟨C, hC, fun {α} _ N M₀ M₁ hM₀ hM₁ f a ha hsplit ↦ ?_⟩
    rcases eq_or_lt_of_le hM₀ with rfl | hM₀_pos
    · have ha0 : ∀ k : Fin N, a k = 0 := fun k ↦ by
        have hk := hsplit k f 0 (add_zero f)
        simp only [mul_zero, zero_mul, WithLp.toLp_zero, norm_zero, add_zero] at hk
        exact le_antisymm hk (ha k)
      have hlhs : (∑ k : Fin N, ((k : ℕ) + 1 : ℝ) ^ (p.toReal * β_θ - 1) * a k ^ p.toReal) ^
          (1 / p.toReal) = 0 := by
        simp [ha0, Real.zero_rpow hr.ne', Real.zero_rpow (inv_ne_zero hr.ne')]
      rw [hlhs]; positivity
    · rcases eq_or_lt_of_le hM₁ with rfl | hM₁_pos
      · have ha0 : ∀ k : Fin N, a k = 0 := fun k ↦ by
          have hk := hsplit k 0 f (zero_add f)
          simp only [WithLp.toLp_zero, norm_zero, mul_zero, zero_mul, add_zero] at hk
          exact le_antisymm hk (ha k)
        have hlhs : (∑ k : Fin N, ((k : ℕ) + 1 : ℝ) ^ (p.toReal * β_θ - 1) * a k ^ p.toReal) ^
            (1 / p.toReal) = 0 := by
          simp [ha0, Real.zero_rpow hr.ne', Real.zero_rpow (inv_ne_zero hr.ne')]
        rw [hlhs]; positivity
      · exact hcore (α := α) N hM₀_pos hM₁_pos f a ha hsplit
  rcases lt_trichotomy (p₀⁻¹).toReal (p₁⁻¹).toReal with hlt | heq | hgt
  · exact marcinkiewicz_core_lt hp₀ hp₁ hp hp_top hβ hθ hlt hα_θ hβ_θ
  · have hp₀₁ : p₀ = p₁ := by
      have h0 : p₀⁻¹ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hp₀)
      have h1 : p₁⁻¹ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hp₁)
      exact inv_inj.mp ((ENNReal.toReal_eq_toReal_iff' h0 h1).mp heq)
    subst hp₀₁
    have hp_eq : p = p₀ := by
      have hsum : ENNReal.ofReal (1 - θ) + ENNReal.ofReal θ = 1 := by
        rw [← ENNReal.ofReal_add h1θ.le hθ.1.le, sub_add_cancel, ENNReal.ofReal_one]
      rw [← add_mul, hsum, one_mul, inv_inj] at hp_inv
      exact hp_inv
    subst hp_eq
    rcases lt_or_gt_of_ne hβ with hβ_lt | hβ_gt
    · obtain ⟨C, hC, hcore⟩ := marcinkiewicz_core_eq_lt hr hβ_lt
        (⟨h1θ, by linarith [hθ.1]⟩ : 1 - θ ∈ Set.Ioo (0 : ℝ) 1)
        (by rw [hβ_θ]; ring : β_θ = (1 - (1 - θ)) * β₁ + (1 - θ) * β₀)
      refine ⟨C, hC, fun {α} _ N M₀ M₁ hM₀ hM₁ f a ha hsplit ↦ ?_⟩
      have hb₁ : ∀ k : Fin N, a k ≤ 4 * (((k : ℕ) + 1 : ℝ) ^ (-β₁) * M₁ * ‖WithLp.toLp p f‖) :=
        fun k ↦ by simpa using hsplit k 0 f (zero_add f)
      have hb₀ : ∀ k : Fin N, a k ≤ 4 * (((k : ℕ) + 1 : ℝ) ^ (-β₀) * M₀ * ‖WithLp.toLp p f‖) :=
        fun k ↦ by simpa using hsplit k f 0 (add_zero f)
      have hres := hcore N hM₁ hM₀ (norm_nonneg _) a ha hb₁ hb₀
      refine hres.trans_eq ?_
      have h1 : 1 - (1 - θ) = θ := by ring
      rw [h1]; ring
    · obtain ⟨C, hC, hcore⟩ := marcinkiewicz_core_eq_lt hr hβ_gt hθ hβ_θ
      refine ⟨C, hC, fun {α} _ N M₀ M₁ hM₀ hM₁ f a ha hsplit ↦ ?_⟩
      have hb₀ : ∀ k : Fin N, a k ≤ 4 * (((k : ℕ) + 1 : ℝ) ^ (-β₀) * M₀ * ‖WithLp.toLp p f‖) :=
        fun k ↦ by simpa using hsplit k f 0 (add_zero f)
      have hb₁ : ∀ k : Fin N, a k ≤ 4 * (((k : ℕ) + 1 : ℝ) ^ (-β₁) * M₁ * ‖WithLp.toLp p f‖) :=
        fun k ↦ by simpa using hsplit k 0 f (zero_add f)
      exact hcore N hM₀ hM₁ (norm_nonneg _) a ha hb₀ hb₁
  · obtain ⟨C, hC, hcore⟩ := marcinkiewicz_core_lt (β_θ := β_θ) hp₁ hp₀ hp hp_top hβ.symm
      (⟨h1θ, by linarith [hθ.1]⟩ : 1 - θ ∈ Set.Ioo (0 : ℝ) 1) hgt
      (by rw [hα_θ]; ring) (by rw [hβ_θ]; ring)
    refine ⟨C, hC, fun {α} _ N M₀ M₁ hM₀ hM₁ f a ha hsplit ↦ ?_⟩
    have hres := hcore (α := α) N hM₁ hM₀ f a ha fun k g h hgh ↦ by
      have hk := hsplit k h g (add_comm g h ▸ hgh)
      linarith
    refine hres.trans_eq ?_
    have h1 : 1 - (1 - θ) = θ := by ring
    rw [h1]; ring

private lemma levelSet_bound_of_weak {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    {T : (α → ℂ) →ₗ[ℂ] (β → ℂ)} {p₀ q₀ : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hq₀ : 1 ≤ q₀)
    (hq₀_top : q₀ ≠ ∞) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hweak : ∀ (f : α → ℂ) {lam : ℝ}, 0 < lam →
      ((Finset.univ.filter fun y : β ↦ lam ≤ ‖T f y‖).card : ℝ) ≤
        (M₀ * ‖WithLp.toLp p₀ f‖ / lam) ^ q₀.toReal)
    (g : α → ℂ) {lam : ℝ} (hlam : 0 < lam) {K : ℕ} (hK : 1 ≤ K)
    (hcard : (K : ℝ) / 2 ≤ ((Finset.univ.filter fun y : β ↦ lam ≤ ‖T g y‖).card : ℝ)) :
    lam ≤ 2 * (K : ℝ) ^ (-(q₀⁻¹).toReal) * M₀ * ‖WithLp.toLp p₀ g‖ := by
  have : Fact (1 ≤ p₀) := ⟨hp₀⟩
  set r₀ : ℝ := q₀.toReal
  have hr₀ : 0 < r₀ := ENNReal.toReal_pos (zero_lt_one.trans_le hq₀).ne' hq₀_top
  have hr₀_ge1 : 1 ≤ r₀ := by simpa [r₀] using ENNReal.toReal_mono hq₀_top hq₀
  have hinv : (q₀⁻¹).toReal = 1 / r₀ := by rw [ENNReal.toReal_inv, one_div]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hle := hcard.trans (hweak g hlam)
  have hpow := Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ 1 / r₀)
  rw [← Real.rpow_mul (by positivity : 0 ≤ M₀ * ‖WithLp.toLp p₀ g‖ / lam),
    mul_one_div_cancel hr₀.ne', Real.rpow_one, Real.div_rpow hK_pos.le zero_le_two] at hpow
  have h2_le : (2 : ℝ) ^ (1 / r₀) ≤ 2 := by
    calc
      (2 : ℝ) ^ (1 / r₀) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (div_le_one_of_le₀ hr₀_ge1 hr₀.le)
      _ = 2 := Real.rpow_one 2
  have hK_div : (K : ℝ) ^ (1 / r₀) / 2 ≤ (K : ℝ) ^ (1 / r₀) / (2 : ℝ) ^ (1 / r₀) :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg hK_pos.le _) (by positivity) h2_le
  have hchain : (K : ℝ) ^ (1 / r₀) / 2 ≤ M₀ * ‖WithLp.toLp p₀ g‖ / lam := hK_div.trans hpow
  have hmul := mul_le_mul_of_nonneg_left hchain
    (by positivity : 0 ≤ 2 * lam * (K : ℝ) ^ (-(1 / r₀)))
  rw [hinv]
  have hlhs : 2 * lam * (K : ℝ) ^ (-(1 / r₀)) * ((K : ℝ) ^ (1 / r₀) / 2) = lam := by
    have hK_cancel : (K : ℝ) ^ (-(1 / r₀)) * (K : ℝ) ^ (1 / r₀) = 1 := by
      rw [← Real.rpow_add hK_pos, neg_add_cancel, Real.rpow_zero]
    calc
      2 * lam * (K : ℝ) ^ (-(1 / r₀)) * ((K : ℝ) ^ (1 / r₀) / 2)
        = lam * ((K : ℝ) ^ (-(1 / r₀)) * (K : ℝ) ^ (1 / r₀)) := by ring
      _ = lam := by rw [hK_cancel, mul_one]
  have hrhs : 2 * lam * (K : ℝ) ^ (-(1 / r₀)) * (M₀ * ‖WithLp.toLp p₀ g‖ / lam) =
      2 * (K : ℝ) ^ (-(1 / r₀)) * M₀ * ‖WithLp.toLp p₀ g‖ := by
    field_simp [hlam.ne']
  linarith

private lemma levelSet_bound_of_strong {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    {T : (α → ℂ) →ₗ[ℂ] (β → ℂ)} {p₁ q₁ : ℝ≥0∞} (hp₁ : 1 ≤ p₁) (hq₁ : 1 ≤ q₁)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hstrong : ∀ f : α → ℂ, ‖WithLp.toLp q₁ (T f)‖ ≤ M₁ * ‖WithLp.toLp p₁ f‖)
    (h : α → ℂ) {lam : ℝ} (hlam : 0 < lam) {K : ℕ} (hK : 1 ≤ K)
    (hcard : (K : ℝ) / 2 ≤ ((Finset.univ.filter fun y : β ↦ lam ≤ ‖T h y‖).card : ℝ)) :
    lam ≤ 2 * (K : ℝ) ^ (-(q₁⁻¹).toReal) * M₁ * ‖WithLp.toLp p₁ h‖ := by
  have : Fact (1 ≤ p₁) := ⟨hp₁⟩
  have : Fact (1 ≤ q₁) := ⟨hq₁⟩
  rcases eq_or_ne q₁ ∞ with rfl | hq₁_top
  · have hK_pos : (0 : ℝ) < (K : ℝ) / 2 := by
      have : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
      positivity
    have hne : (Finset.univ.filter fun y : β ↦ lam ≤ ‖T h y‖).Nonempty := by
      refine Finset.card_pos.mp ?_
      have : (0 : ℝ) < ((Finset.univ.filter fun y : β ↦ lam ≤ ‖T h y‖).card : ℝ) :=
        hK_pos.trans_le hcard
      exact_mod_cast this
    obtain ⟨y₀, hy₀⟩ := hne
    have hle_sup : lam ≤ ‖WithLp.toLp ∞ (T h)‖ :=
      (Finset.mem_filter.mp hy₀).2.trans (PiLp.norm_apply_le (WithLp.toLp ∞ (T h)) y₀)
    have h1 : lam ≤ M₁ * ‖WithLp.toLp p₁ h‖ := hle_sup.trans (hstrong h)
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, neg_zero, Real.rpow_zero, mul_one]
    have hnn : 0 ≤ M₁ * ‖WithLp.toLp p₁ h‖ := by positivity
    linarith
  · refine levelSet_bound_of_weak hp₁ hq₁ hq₁_top hM₁ (fun f {t} ht ↦ ?_) h hlam hK hcard
    set r₁ : ℝ := q₁.toReal
    have hr₁ : 0 < r₁ := ENNReal.toReal_pos (zero_lt_one.trans_le hq₁).ne' hq₁_top
    set S := Finset.univ.filter fun y : β ↦ t ≤ ‖T f y‖
    have hcheb : (S.card : ℝ) * t ^ r₁ ≤ (M₁ * ‖WithLp.toLp p₁ f‖) ^ r₁ := by
      calc
        (S.card : ℝ) * t ^ r₁ = ∑ _y ∈ S, t ^ r₁ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ S, ‖T f y‖ ^ r₁ := Finset.sum_le_sum fun y hy ↦
              Real.rpow_le_rpow ht.le (Finset.mem_filter.mp hy).2 hr₁.le
        _ ≤ ∑ y : β, ‖T f y‖ ^ r₁ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ ↦
                Real.rpow_nonneg (norm_nonneg _) _
        _ = ‖WithLp.toLp q₁ (T f)‖ ^ r₁ := by
              rw [PiLp.norm_eq_sum hr₁, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦
                Real.rpow_nonneg (norm_nonneg _) _), one_div_mul_cancel hr₁.ne', Real.rpow_one]
        _ ≤ (M₁ * ‖WithLp.toLp p₁ f‖) ^ r₁ :=
              Real.rpow_le_rpow (norm_nonneg _) (hstrong f) hr₁.le
    rw [Real.div_rpow (by positivity) ht.le]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos ht r₁)).mpr hcheb

/-- Full finite-domain real / Marcinkiewicz interpolation from a weak-type $(p_0, q_0)$
distributional bound ($q_0 < \infty$) and a strong-type $(p_1, q_1)$ bound ($q_0 \neq q_1$)
whenever $p_\theta \le q_\theta$. -/
theorem piLp_real_marcinkiewicz_le {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₀_top : q₀ ≠ ∞)
    (hq₁ : 1 ≤ q₁) (hqq : q₀ ≠ q₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hpq : p ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type u} {β : Type v} [Fintype α] [Fintype β]
      (T : (α → ℂ) →ₗ[ℂ] (β → ℂ)) {M₀ M₁ : ℝ}, 0 ≤ M₀ → 0 ≤ M₁ →
      (∀ (f : α → ℂ) {lam : ℝ}, 0 < lam →
        ((Finset.univ.filter fun y : β ↦ lam ≤ ‖T f y‖).card : ℝ) ≤
          (M₀ * ‖WithLp.toLp p₀ f‖ / lam) ^ q₀.toReal) →
      (∀ f : α → ℂ, ‖WithLp.toLp q₁ (T f)‖ ≤ M₁ * ‖WithLp.toLp p₁ f‖) →
      ∀ f : α → ℂ, ‖WithLp.toLp q (T f)‖ ≤ C * M₀ ^ (1 - θ) * M₁ ^ θ * ‖WithLp.toLp p f‖ := by
  have hθ_Icc : θ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hθ
  have hp_ge1 : 1 ≤ p := TauCeti.one_le_of_inv_eq hp₀ hp₁ hθ_Icc hp
  have hq_ge1 : 1 ≤ q := TauCeti.one_le_of_inv_eq hq₀ hq₁ hθ_Icc hq
  have : Fact (1 ≤ p₀) := ⟨hp₀⟩
  have : Fact (1 ≤ p₁) := ⟨hp₁⟩
  have : Fact (1 ≤ p) := ⟨hp_ge1⟩
  have : Fact (1 ≤ q) := ⟨hq_ge1⟩
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ.2
  have hq_top : q ≠ ∞ := by
    rintro rfl
    have hpos : 0 < ENNReal.ofReal (1 - θ) * q₀⁻¹ :=
      ENNReal.mul_pos (ENNReal.ofReal_pos.mpr h1θ).ne' (ENNReal.inv_ne_zero.mpr hq₀_top)
    have hle : ENNReal.ofReal (1 - θ) * q₀⁻¹ ≤ (∞ : ℝ≥0∞)⁻¹ := hq ▸ le_self_add
    simp only [ENNReal.inv_top, nonpos_iff_eq_zero] at hle
    exact hpos.ne' hle
  have hp_top : p ≠ ∞ := ne_top_of_le_ne_top hq_top hpq
  set β₀ : ℝ := (q₀⁻¹).toReal
  set β₁ : ℝ := (q₁⁻¹).toReal
  set β_θ : ℝ := (q⁻¹).toReal
  have hβ_ne : β₀ ≠ β₁ := fun heq ↦ hqq <| by
    have h0 : q₀⁻¹ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hq₀)
    have h1 : q₁⁻¹ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hq₁)
    exact inv_inj.mp ((ENNReal.toReal_eq_toReal_iff' h0 h1).mp heq)
  have hβ_θ : β_θ = (1 - θ) * β₀ + θ * β₁ := by
    have hof := TauCeti.inv_eq_ofReal_of_inv_eq (zero_lt_one.trans_le hq₀).ne'
      (zero_lt_one.trans_le hq₁).ne' hθ_Icc hq
    dsimp [β_θ, β₀, β₁]
    rw [hof, ENNReal.toReal_ofReal
      (add_nonneg (mul_nonneg h1θ.le ENNReal.toReal_nonneg)
        (mul_nonneg hθ.1.le ENNReal.toReal_nonneg))]
  obtain ⟨C, hC, hcore⟩ := marcinkiewicz_core hp₀ hp₁ hp_ge1 hp_top hβ_ne hθ hp hβ_θ
  refine ⟨C, hC, fun {α β} _ _ T M₀ M₁ hM₀ hM₁ hweak hstrong f ↦ ?_⟩
  set N : ℕ := Fintype.card β
  set eY := nonincreasingEnum (fun y : β ↦ ‖T f y‖)
  set a : Fin N → ℝ := fun k ↦ ‖T f (eY k)‖
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ norm_nonneg _
  have ha_anti : Antitone a := antitone_nonincreasingEnum (fun y : β ↦ ‖T f y‖)
  have hsplit : ∀ (k : Fin N) (g h : α → ℂ), g + h = f →
      a k ≤ 4 * (((k : ℕ) + 1 : ℝ) ^ (-β₀) * M₀ * ‖WithLp.toLp p₀ g‖ +
        ((k : ℕ) + 1 : ℝ) ^ (-β₁) * M₁ * ‖WithLp.toLp p₁ h‖) := by
    intro k g h hgh
    rcases eq_or_lt_of_le (ha_nn k) with hk0 | hk_pos
    · rw [← hk0]; positivity
    · classical
      set S := Finset.univ.filter fun y : β ↦ a k ≤ ‖T f y‖
      set S_g := Finset.univ.filter fun y : β ↦ a k / 2 ≤ ‖T g y‖
      set S_h := Finset.univ.filter fun y : β ↦ a k / 2 ≤ ‖T h y‖
      have hsub : S ⊆ S_g ∪ S_h := by
        intro y hy
        by_contra hnot
        rw [Finset.mem_union, not_or] at hnot
        have hyg : ‖T g y‖ < a k / 2 :=
          lt_of_not_ge fun hge ↦ hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hge⟩)
        have hyh : ‖T h y‖ < a k / 2 :=
          lt_of_not_ge fun hge ↦ hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hge⟩)
        have hfy : a k ≤ ‖T f y‖ := (Finset.mem_filter.mp hy).2
        have htri : ‖T f y‖ ≤ ‖T g y‖ + ‖T h y‖ := by
          rw [← hgh, T.map_add, Pi.add_apply]; exact norm_add_le _ _
        linarith
      have hcard_sum : (k : ℕ) + 1 ≤ S_g.card + S_h.card :=
        (index_add_one_le_card_filter (fun y : β ↦ ‖T f y‖) k).trans <|
          (Finset.card_le_card hsub).trans (Finset.card_union_le S_g S_h)
      have hreal_sum : ((k : ℕ) + 1 : ℝ) ≤ (S_g.card : ℝ) + (S_h.card : ℝ) := by
        exact_mod_cast hcard_sum
      have hhalf : ((k : ℕ) + 1 : ℝ) / 2 ≤ (S_g.card : ℝ) ∨
          ((k : ℕ) + 1 : ℝ) / 2 ≤ (S_h.card : ℝ) := by
        by_contra! hboth; linarith [hboth.1, hboth.2]
      have hK1 : 1 ≤ (k : ℕ) + 1 := Nat.le_add_left 1 _
      have hlam_pos : 0 < a k / 2 := half_pos hk_pos
      have hnn_g : 0 ≤ ((k : ℕ) + 1 : ℝ) ^ (-β₀) * M₀ * ‖WithLp.toLp p₀ g‖ := by positivity
      have hnn_h : 0 ≤ ((k : ℕ) + 1 : ℝ) ^ (-β₁) * M₁ * ‖WithLp.toLp p₁ h‖ := by positivity
      rcases hhalf with hg_ge | hh_ge
      · have hb := levelSet_bound_of_weak hp₀ hq₀ hq₀_top hM₀ hweak g hlam_pos hK1
          (by simpa [Nat.cast_add, Nat.cast_one] using hg_ge)
        simp only [Nat.cast_add, Nat.cast_one] at hb
        linarith
      · have hb := levelSet_bound_of_strong hp₁ hq₁ hM₁ hstrong h hlam_pos hK1
          (by simpa [Nat.cast_add, Nat.cast_one] using hh_ge)
        simp only [Nat.cast_add, Nat.cast_one] at hb
        linarith
  have hr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp_ge1).ne' hp_top
  have hs : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq_ge1).ne' hq_top
  have hrs : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hpq
  have hnorm_q : ‖WithLp.toLp q (T f)‖ = (∑ k : Fin N, a k ^ q.toReal) ^ (1 / q.toReal) := by
    rw [PiLp.norm_eq_sum hs]
    congr 1
    exact sum_rpow_eq_sum_nonincreasingEnum (fun y : β ↦ ‖T f y‖) q.toReal
  have hexp_eq : p.toReal / q.toReal = p.toReal * β_θ := by
    dsimp [β_θ]; rw [ENNReal.toReal_inv, div_eq_mul_inv]
  calc
    ‖WithLp.toLp q (T f)‖
      = (∑ k : Fin N, a k ^ q.toReal) ^ (1 / q.toReal) := hnorm_q
    _ ≤ (∑ k : Fin N, ((k : ℝ) + 1) ^ (p.toReal / q.toReal - 1) * a k ^ p.toReal) ^
          (1 / p.toReal) := sum_rpow_le_lorentz_sum hr hrs ha_nn ha_anti
    _ = (∑ k : Fin N, ((k : ℕ) + 1 : ℝ) ^ (p.toReal * β_θ - 1) * a k ^ p.toReal) ^
          (1 / p.toReal) := by rw [hexp_eq]
    _ ≤ C * M₀ ^ (1 - θ) * M₁ ^ θ * ‖WithLp.toLp p f‖ :=
          hcore (α := α) N hM₀ hM₁ f a ha_nn hsplit

end Marcinkiewicz

end Papers.arxiv_2608_14059
