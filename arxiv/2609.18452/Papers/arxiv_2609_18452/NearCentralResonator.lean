module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahammad Mostafa Hossain, "Extreme Values of
   Quadratic Dirichlet $L$-functions over Monic Irreducible Polynomials in $\mathbb{F}_q[t]$",
   arXiv:2609.18452v3, https://arxiv.org/abs/2609.18452. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18452.NearCentralDefs

import PaperLib.NumberTheory.FunctionField.PrimePolyAsymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Repaired Lemma 5.1 and Degree Bound for the Near-Central Resonator (Section 5.1)

Proves the repaired Lemma 5.1 (`card_nearResonatorSet_le_uniform`, `card_nearResonatorSet_le`)
and the degree bound (`natDegree_le_of_mem_nearResonatorSet_uniform`,
`natDegree_le_of_mem_nearResonatorSet`) for the rescaled near-central resonator of
Hossain (`arXiv:2609.18452v2`, Section 5.1).
-/

public section

open Polynomial

namespace Papers.arxiv_2609_18452

/-! ### 4. Repaired Lemma 5.1 and Degree Bound on `nearResonatorSet` -/

section Lemma51

private lemma card_nearResonatorSet_le_prod_choose {F : Type*} [Field F] [Finite F]
    (N : ℕ) (κ' a' γ' : ℝ) :
    (nearResonatorSet F N κ' a' γ').card ≤
      ∏ k ∈ Finset.Icc 1 (nearKMax N γ'),
        ∑ j ∈ Finset.range (Nat.floor (nearTheta F N κ' a' k) + 1),
          (nearBlockPrimes F N k).card.choose j := by
  classical
  set K := nearKMax N γ'
  let B : ℕ → Finset (Finset F[X]) := fun k ↦
    (nearBlockPrimes F N k).powerset.filter
      (fun T ↦ T.card ≤ Nat.floor (nearTheta F N κ' a' k))
  let Φ : F[X] → ∀ k ∈ Finset.Icc 1 K, Finset F[X] :=
    fun f k _ ↦ (nearBlockPrimes F N k).filter (· ∣ f)
  have hmaps : ∀ f ∈ nearResonatorSet F N κ' a' γ', Φ f ∈ (Finset.Icc 1 K).pi B := by
    intro f hf
    rw [Finset.mem_pi]
    intro k hk
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.filter_subset _ _, (mem_nearResonatorSet_iff.mp hf).2 k hk⟩
  have hinj : Set.InjOn Φ (nearResonatorSet F N κ' a' γ' : Set F[X]) := by
    intro f₁ hf₁ f₂ hf₂ heq
    obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp (mem_nearResonatorSet_iff.mp hf₁).1
    obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp (mem_nearResonatorSet_iff.mp hf₂).1
    rw [Finset.mem_powerset] at hS₁ hS₂
    have hfilt : (nearPrimes F N γ').filter (· ∣ ∏ P ∈ S₁, P) =
        (nearPrimes F N γ').filter (· ∣ ∏ P ∈ S₂, P) := by
      ext P
      simp only [Finset.mem_filter, mem_nearPrimes_iff]
      constructor <;> rintro ⟨⟨k, hk, hPk⟩, hd⟩
      · have hmem : P ∈ Φ (∏ Q ∈ S₁, Q) k hk := Finset.mem_filter.mpr ⟨hPk, hd⟩
        rw [heq] at hmem
        exact ⟨⟨k, hk, hPk⟩, (Finset.mem_filter.mp hmem).2⟩
      · have hmem : P ∈ Φ (∏ Q ∈ S₂, Q) k hk := Finset.mem_filter.mpr ⟨hPk, hd⟩
        rw [← heq] at hmem
        exact ⟨⟨k, hk, hPk⟩, (Finset.mem_filter.mp hmem).2⟩
    rw [filter_dvd_prod_nearPrimes hS₁, filter_dvd_prod_nearPrimes hS₂] at hfilt
    rw [hfilt]
  have hle : (nearResonatorSet F N κ' a' γ').card ≤ ((Finset.Icc 1 K).pi B).card :=
    Finset.card_le_card_of_injOn Φ hmaps hinj
  rw [Finset.card_pi] at hle
  refine hle.trans_eq (Finset.prod_congr rfl fun k _ ↦ ?_)
  have hpart : B k = (Finset.range (Nat.floor (nearTheta F N κ' a' k) + 1)).biUnion
      (fun j ↦ (nearBlockPrimes F N k).powersetCard j) := by
    ext T
    simp only [B, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨fun ⟨hsub, hle⟩ ↦ ⟨T.card, by omega, hsub, rfl⟩,
      fun ⟨j, hj, hsub, hcard⟩ ↦ ⟨hsub, by omega⟩⟩
  rw [hpart, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun j _ ↦ Finset.card_powersetCard j _
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun T hTi hTj ↦
      hij ((Finset.mem_powersetCard.mp hTi).2.symm.trans (Finset.mem_powersetCard.mp hTj).2)

private lemma nearTheta_le_card_nearBlockPrimes {F : Type*} [Field F] [Finite F]
    {N k K : ℕ} {κ' a' : ℝ}
    (ha' : 0 < a') (hκ' : 0 < κ')
    (hL₁ : 1 < Real.log N) (hL₂ : 1 < Real.log (Real.log N))
    (hL₃_ge2 : 2 ≤ Real.log (Real.log (Real.log N)))
    (hL₃_le_L₂ : Real.log (Real.log (Real.log N)) ≤ Real.log (Real.log N))
    (h2sub_ge : 1 / 2 ≤ 2 - 2 * nearSigma N κ')
    (hK_le_L₂ : (K : ℝ) ≤ Real.log (Real.log N))
    (hL₃_M₁ : (a' * (4 / Real.log (Nat.card F) + 4) / Real.log (Nat.card F)) ^ 2 ≤
      Real.log (Real.log (Real.log N)))
    (hk1 : 1 ≤ k) (hk_le : k ≤ K) :
    nearTheta F N κ' a' k ≤ ((nearBlockPrimes F N k).card : ℝ) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  set L₁ := Real.log (N : ℝ)
  set L₂ := Real.log L₁
  set L₃ := Real.log L₂
  set m : ℕ := nearBaseDeg F N + k + 1
  have hM_low : (Nat.card F : ℝ) ^ m / (2 * (m : ℝ)) ≤ ((nearBlockPrimes F N k).card : ℝ) := by
    rw [nearBlockPrimes_def, Polynomial.card_monicIrreduciblesFinset]
    have hnat : (Nat.card F : ℝ) ^ m ≤
        2 * (m : ℝ) * (Polynomial.monicIrreducibleCount F m : ℝ) := by
      exact_mod_cast Polynomial.natCard_pow_le_two_mul_monicIrreducibleCount F (by omega)
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hqm_ge : L₁ * L₂ ≤ (Nat.card F : ℝ) ^ m := by
    have hq0 : (0 : ℝ) < (Nat.card F : ℝ) := by linarith
    set x : ℝ := Real.logb (Nat.card F) (L₁ * L₂)
    have hqx : (Nat.card F : ℝ) ^ x = L₁ * L₂ := Real.rpow_logb hq0 hq.ne' (by nlinarith)
    have hlt : x < (nearBaseDeg F N : ℝ) + 1 := Nat.lt_floor_add_one x
    calc L₁ * L₂ = (Nat.card F : ℝ) ^ x := hqx.symm
      _ ≤ (Nat.card F : ℝ) ^ (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hq.le (by simp only [m]; push_cast; linarith)
      _ = (Nat.card F : ℝ) ^ m := Real.rpow_natCast _ _
  have hm_le : (m : ℝ) ≤ (2 / Real.log (Nat.card F) + 2) * L₂ := by
    have hx_le : Real.logb (Nat.card F) (L₁ * L₂) ≤ 2 * L₂ / Real.log (Nat.card F) := by
      dsimp only [Real.logb]
      rw [Real.log_mul (by linarith) (by linarith)]
      exact div_le_div_of_nonneg_right (by linarith) hlq.le
    have hfl : (nearBaseDeg F N : ℝ) ≤ Real.logb (Nat.card F) (L₁ * L₂) :=
      Nat.floor_le (Real.logb_pos hq (by nlinarith)).le
    have hk_r : (k : ℝ) ≤ L₂ := (by exact_mod_cast hk_le : (k : ℝ) ≤ (K : ℝ)).trans hK_le_L₂
    simp only [m]; push_cast
    have : (2 / Real.log (Nat.card F) + 2) * L₂ =
        2 * L₂ / Real.log (Nat.card F) + 2 * L₂ := by ring
    linarith
  have hM_ge : L₁ / (4 / Real.log (Nat.card F) + 4) ≤ ((nearBlockPrimes F N k).card : ℝ) := by
    have h1 : L₁ * L₂ / (2 * ((2 / Real.log (Nat.card F) + 2) * L₂)) ≤
        (Nat.card F : ℝ) ^ m / (2 * (m : ℝ)) :=
      div_le_div₀ (by positivity) hqm_ge (by positivity) (by nlinarith)
    have h2 : L₁ * L₂ / (2 * ((2 / Real.log (Nat.card F) + 2) * L₂)) =
        L₁ / (4 / Real.log (Nat.card F) + 4) := by
      have hL₂_ne : L₂ ≠ 0 := by linarith
      field_simp [hL₂_ne, hlq.ne']; ring
    linarith
  have hL₃_pow_pos : 0 < L₃ ^ (2 - 2 * nearSigma N κ') := Real.rpow_pos_of_pos (by linarith) _
  have hL₃_sqrt : Real.sqrt L₃ ≤ L₃ ^ (2 - 2 * nearSigma N κ') := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) h2sub_ge
  have hΘ_up : nearTheta F N κ' a' k ≤ a' * L₁ / (Real.log (Nat.card F) * Real.sqrt L₃) := by
    rw [nearTheta_def, rpow_log_two_sub_two_sigma hL₁ (by linarith) κ']
    have hexp1 : Real.exp (-2 * κ') ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hk2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith
    have hden : Real.log (Nat.card F) * Real.sqrt L₃ ≤
        Real.log (Nat.card F) * (k : ℝ) ^ 2 * L₃ ^ (2 - 2 * nearSigma N κ') := by
      have hstep1 : Real.log (Nat.card F) * Real.sqrt L₃ ≤
          Real.log (Nat.card F) * L₃ ^ (2 - 2 * nearSigma N κ') :=
        mul_le_mul_of_nonneg_left hL₃_sqrt hlq.le
      have hstep2 : Real.log (Nat.card F) * L₃ ^ (2 - 2 * nearSigma N κ') ≤
          Real.log (Nat.card F) * (k : ℝ) ^ 2 * L₃ ^ (2 - 2 * nearSigma N κ') := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hk2 hlq.le) hL₃_pow_pos.le
        linarith
      linarith
    have hnum : a' * (L₁ * Real.exp (-2 * κ')) ≤ a' * L₁ := by
      nlinarith [mul_pos ha' (by linarith : 0 < L₁)]
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  have hsqrt_ge :
      a' * (4 / Real.log (Nat.card F) + 4) / Real.log (Nat.card F) ≤ Real.sqrt L₃ := by
    have hnn : 0 ≤ a' * (4 / Real.log (Nat.card F) + 4) / Real.log (Nat.card F) := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hL₃_M₁
  have hcmp : a' * L₁ / (Real.log (Nat.card F) * Real.sqrt L₃) ≤
      L₁ / (4 / Real.log (Nat.card F) + 4) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hsqrt_ge
      (by positivity : 0 ≤ Real.log (Nat.card F) * L₁)
    have hsimp : a' * (4 / Real.log (Nat.card F) + 4) / Real.log (Nat.card F) *
        (Real.log (Nat.card F) * L₁) = a' * L₁ * (4 / Real.log (Nat.card F) + 4) := by
      field_simp [hlq.ne']
    linarith
  linarith

/-- Helper: upper bound on `ln(|P_k| / Θ_k) + 1` for each block `k ∈ [1, K]`. -/
private lemma nearResonator_log_ratio_le {F : Type*} [Field F] [Finite F]
    {N k : ℕ} {κ κ' a' B_const : ℝ}
    (ha1 : 1 < a') (hκhi : κ' ≤ 2 * κ)
    (hL₁ : 1 < Real.log (N : ℝ)) (hL₂ : 1 < Real.log (Real.log (N : ℝ)))
    (hL₃_ge2 : 2 ≤ Real.log (Real.log (Real.log (N : ℝ))))
    (h2sub_lt : 2 - 2 * nearSigma N κ' < 1)
    (hk1 : 1 ≤ k)
    (hΘ_eq : nearTheta F N κ' a' k =
      a' * Real.exp (-2 * κ') * Real.log (N : ℝ) /
        (Real.log (Nat.card F) * (k : ℝ) ^ 2 *
          Real.log (Real.log (Real.log (N : ℝ))) ^ (2 - 2 * nearSigma N κ')))
    (hΘ_pos : 0 < nearTheta F N κ' a' k)
    (hΘ_le_M : nearTheta F N κ' a' k ≤ ((nearBlockPrimes F N k).card : ℝ))
    (hB_ge : Real.log (Nat.card F) + 2 * Real.log (Real.log (Nat.card F)) + 4 * κ + 1 ≤
      B_const) :
    Real.log (((nearBlockPrimes F N k).card : ℝ) / nearTheta F N κ' a' k) + 1 ≤
      (k : ℝ) * Real.log (Nat.card F) + 2 * Real.log (k : ℝ) +
        (Real.log (Real.log (Real.log (Real.log (N : ℝ)))) + B_const) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  set L₁ := Real.log (N : ℝ)
  set L₃ := Real.log (Real.log (Real.log (N : ℝ)))
  have hL₃_pow_pos : 0 < L₃ ^ (2 - 2 * nearSigma N κ') := Real.rpow_pos_of_pos (by linarith) _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hM_pos : (0 : ℝ) < ((nearBlockPrimes F N k).card : ℝ) := lt_of_lt_of_le hΘ_pos hΘ_le_M
  have hrat_le : ((nearBlockPrimes F N k).card : ℝ) / nearTheta F N κ' a' k ≤
      (Real.log (Nat.card F) ^ 2 * (Nat.card F : ℝ) ^ (k + 1) * (k : ℝ) ^ 2 *
        L₃ ^ (2 - 2 * nearSigma N κ')) / (a' * Real.exp (-2 * κ')) := by
    rw [hΘ_eq]
    calc ((nearBlockPrimes F N k).card : ℝ) /
          (a' * Real.exp (-2 * κ') * L₁ /
            (Real.log (Nat.card F) * (k : ℝ) ^ 2 * L₃ ^ (2 - 2 * nearSigma N κ')))
      _ ≤ (Real.log (Nat.card F) * (Nat.card F : ℝ) ^ (k + 1) * L₁) /
          (a' * Real.exp (-2 * κ') * L₁ /
            (Real.log (Nat.card F) * (k : ℝ) ^ 2 * L₃ ^ (2 - 2 * nearSigma N κ'))) :=
          div_le_div_of_nonneg_right (card_nearBlockPrimes_le hL₁ hL₂) (by positivity)
      _ = _ := by
          field_simp [(by linarith : L₁ ≠ 0), (by positivity : a' * Real.exp (-2 * κ') ≠ 0),
            hlq.ne', hk_pos.ne', hL₃_pow_pos.ne']
  have hlog_le := Real.log_le_log (div_pos hM_pos hΘ_pos) hrat_le
  have hnum_pos : 0 < Real.log (Nat.card F) ^ 2 * (Nat.card F : ℝ) ^ (k + 1) * (k : ℝ) ^ 2 *
      L₃ ^ (2 - 2 * nearSigma N κ') := by positivity
  have hden_pos : 0 < a' * Real.exp (-2 * κ') := by positivity
  have hlog_rhs : Real.log ((Real.log (Nat.card F) ^ 2 * (Nat.card F : ℝ) ^ (k + 1) *
        (k : ℝ) ^ 2 * L₃ ^ (2 - 2 * nearSigma N κ')) / (a' * Real.exp (-2 * κ'))) =
      2 * Real.log (Real.log (Nat.card F)) + ((k : ℝ) + 1) * Real.log (Nat.card F) +
        2 * Real.log (k : ℝ) + (2 - 2 * nearSigma N κ') * Real.log L₃ -
        (Real.log a' + (-2 * κ')) := by
    rw [Real.log_div hnum_pos.ne' hden_pos.ne',
      Real.log_mul (by positivity) hL₃_pow_pos.ne',
      Real.log_mul (by positivity) (pow_pos hk_pos 2).ne',
      Real.log_mul (pow_pos hlq 2).ne' (pow_pos (by linarith : (0 : ℝ) < Nat.card F) _).ne',
      Real.log_mul (by linarith : a' ≠ 0) (Real.exp_pos _).ne',
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_rpow (by linarith),
      Real.log_exp]
    push_cast; ring
  rw [hlog_rhs] at hlog_le
  have hlog_a : 0 < Real.log a' := Real.log_pos ha1
  have hlog_L₃_nn : 0 ≤ Real.log L₃ := Real.log_nonneg (by linarith)
  have h2sub_log : (2 - 2 * nearSigma N κ') * Real.log L₃ ≤ Real.log L₃ := by nlinarith
  linarith

/-- Helper: upper bound on $L_3^{2\sigma - 1}$ in Lemma 5.1. -/
private lemma nearResonator_rpow_err_le {L₂ L₃ σ κ κ' a' γ' : ℝ}
    (hκ : 0 < κ) (hκlo : κ / 2 ≤ κ') (hκhi : κ' ≤ 2 * κ)
    (hγ0 : 0 < γ') (ha1 : 1 < a') (hag : a' * γ' < 1)
    (hL₂ : 1 < L₂) (hL₃_ge2 : 2 ≤ L₃) (hL₃_def : L₃ = Real.log L₂)
    (hσ_def : σ = 1 / 2 + κ' / L₂)
    (hM₃ : (8 * κ / Real.log (2 / (1 + a' * γ'))) ^ 2 ≤ L₂) :
    L₃ ^ (2 * σ - 1) ≤ 2 / (1 + a' * γ') := by
  have hrat_gt : 1 < 2 / (1 + a' * γ') := by rw [one_lt_div (by positivity)]; linarith
  have hlog_rat : 0 < Real.log (2 / (1 + a' * γ')) := Real.log_pos hrat_gt
  have hL₃_pos : 0 < L₃ := by linarith
  have hL₂_pos : 0 < L₂ := by linarith
  rw [Real.rpow_def_of_pos hL₃_pos]
  have hexp_le : Real.log L₃ * (2 * σ - 1) ≤ Real.log (2 / (1 + a' * γ')) := by
    have h2s : 2 * σ - 1 = 2 * κ' / L₂ := by rw [hσ_def]; ring
    rw [h2s]
    have h1 : Real.log L₃ ≤ L₃ := by linarith [Real.log_le_sub_one_of_pos hL₃_pos]
    have h2 : L₃ ≤ 2 * Real.sqrt L₂ := by rw [hL₃_def]; exact log_le_two_sqrt hL₂_pos
    have hsq_ge : 8 * κ / Real.log (2 / (1 + a' * γ')) ≤ Real.sqrt L₂ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 * κ / Real.log (2 / (1 + a' * γ')))]
      exact Real.sqrt_le_sqrt hM₃
    calc Real.log L₃ * (2 * κ' / L₂)
      _ ≤ (2 * Real.sqrt L₂) * (4 * κ / L₂) :=
          mul_le_mul (by linarith) (div_le_div_of_nonneg_right (by linarith) hL₂_pos.le)
            (div_nonneg (by linarith) hL₂_pos.le) (by positivity)
      _ = 8 * κ / Real.sqrt L₂ := by
          have hsq : Real.sqrt L₂ * Real.sqrt L₂ = L₂ := Real.mul_self_sqrt hL₂_pos.le
          field_simp [(Real.sqrt_pos.mpr hL₂_pos).ne', hL₂_pos.ne']; nlinarith
      _ ≤ Real.log (2 / (1 + a' * γ')) := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr hL₂_pos)]
          have := (div_le_iff₀ hlog_rat).mp hsq_ge
          linarith
  exact (Real.exp_le_exp.mpr hexp_le).trans_eq (Real.exp_log (by positivity))

/-- Helper: algebraic closure of the entropy sum bound in Lemma 5.1. -/
private lemma nearResonator_entropy_closure
    {L₁ L₂ L₃ σ κ κ' a' γ' lq B_const E_const : ℝ} {K : ℕ}
    (hlq : 0 < lq) (hκ : 0 < κ) (hκlo : κ / 2 ≤ κ') (hκhi : κ' ≤ 2 * κ)
    (hγ0 : 0 < γ') (ha1 : 1 < a') (hag : a' * γ' < 1)
    (hL₁ : 1 < L₁) (hL₂ : 1 < L₂) (hL₃_ge2 : 2 ≤ L₃) (hL₃_def : L₃ = Real.log L₂)
    (hσ_def : σ = 1 / 2 + κ' / L₂)
    (hB_nn : 0 ≤ B_const)
    (hE_def : E_const = a' + (a' / lq) * (12 + 2 * B_const))
    (hM₂ : (2 * E_const / (1 - a' * γ')) ^ 2 ≤ L₃)
    (hM₃ : (8 * κ / Real.log (2 / (1 + a' * γ'))) ^ 2 ≤ L₂)
    (hK1 : 1 ≤ K) (hK_le : (K : ℝ) ≤ L₂ ^ γ') :
    (a' * L₁ / L₃ ^ (2 - 2 * σ)) * (∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹) +
      (a' * L₁ / (lq * L₃ ^ (2 - 2 * σ))) *
        (2 * ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) / (k : ℝ) ^ 2 +
          (Real.log L₃ + B_const) * ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹) ≤ L₁ := by
  have hL₃_pos : 0 < L₃ := by linarith
  have hL₂_pos : 0 < L₂ := by linarith
  have ha_pos : 0 < a' := by linarith
  have hL₁_pos : 0 < L₁ := by linarith
  have hgap : 0 < 1 - a' * γ' := by linarith
  have hE_pos : 0 < E_const := by rw [hE_def]; positivity
  have hL₃_err : L₃ ^ (2 * σ - 1) ≤ 2 / (1 + a' * γ') :=
    nearResonator_rpow_err_le hκ hκlo hκhi hγ0 ha1 hag hL₂ hL₃_ge2 hL₃_def hσ_def hM₃
  have hinv_sum : ∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹ ≤ γ' * L₃ + 1 := by
    have hlogK : Real.log (K : ℝ) ≤ γ' * L₃ :=
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < K)) hK_le).trans_eq
        (by rw [Real.log_rpow hL₂_pos, hL₃_def])
    linarith [sum_Icc_inv_le_log_add_one hK1]
  have hL₃_inv : (L₃ ^ (2 - 2 * σ))⁻¹ = L₃ ^ (2 * σ - 1) / L₃ := by
    rw [← Real.rpow_neg hL₃_pos.le, div_eq_mul_inv,
      ← Real.rpow_neg_one L₃, ← Real.rpow_add hL₃_pos]; congr 1; ring
  have hE_le : E_const / Real.sqrt L₃ ≤ (1 - a' * γ') / 2 := by
    have hsqrt_L₃_ge : 2 * E_const / (1 - a' * γ') ≤ Real.sqrt L₃ := by
      rw [← Real.sqrt_sq (div_nonneg (by linarith) hgap.le)]
      exact Real.sqrt_le_sqrt hM₂
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hL₃_pos)]
    have := (div_le_iff₀ hgap).mp hsqrt_L₃_ge
    linarith
  have hinv_L₃_le : L₃⁻¹ ≤ (Real.sqrt L₃)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr hL₃_pos) (Real.sqrt_le_iff.mpr ⟨hL₃_pos.le, by
      rw [sq]; exact le_mul_of_one_le_right hL₃_pos.le (by linarith)⟩)
  have hlog_div : Real.log L₃ / L₃ ≤ 2 / Real.sqrt L₃ := by
    have hsq : Real.sqrt L₃ * Real.sqrt L₃ = L₃ := Real.mul_self_sqrt hL₃_pos.le
    calc Real.log L₃ / L₃ ≤ (2 * Real.sqrt L₃) / L₃ :=
          div_le_div_of_nonneg_right (log_le_two_sqrt hL₃_pos) hL₃_pos.le
      _ = 2 / Real.sqrt L₃ := by
          rw [div_eq_div_iff hL₃_pos.ne' (Real.sqrt_pos.mpr hL₃_pos).ne']
          calc 2 * Real.sqrt L₃ * Real.sqrt L₃ = 2 * (Real.sqrt L₃ * Real.sqrt L₃) := by ring
            _ = 2 * L₃ := by rw [hsq]
  have hlogL₃_nn : 0 ≤ Real.log L₃ := Real.log_nonneg (by linarith)
  have hrpow_pos : 0 < L₃ ^ (2 - 2 * σ) := Real.rpow_pos_of_pos hL₃_pos _
  have hstepA : (a' * L₁ / L₃ ^ (2 - 2 * σ)) * (∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹) ≤
      L₁ * L₃ ^ (2 * σ - 1) * (a' * γ' + a' / L₃) := by
    have h1 := mul_le_mul_of_nonneg_left hinv_sum
      (div_nonneg (mul_nonneg ha_pos.le hL₁_pos.le) hrpow_pos.le)
    refine h1.trans_eq ?_
    rw [div_eq_mul_inv, hL₃_inv]; field_simp [hL₃_pos.ne']
  have hstepB : (a' * L₁ / (lq * L₃ ^ (2 - 2 * σ))) *
      (2 * ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) / (k : ℝ) ^ 2 +
        (Real.log L₃ + B_const) * ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹) ≤
      L₁ * L₃ ^ (2 * σ - 1) *
        ((a' / lq) * (8 / L₃ + 2 * (Real.log L₃ / L₃) + 2 * B_const / L₃)) := by
    have hbrack : 2 * ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) / (k : ℝ) ^ 2 +
        (Real.log L₃ + B_const) * ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹ ≤
        8 + 2 * Real.log L₃ + 2 * B_const := by
      have h1 := sum_Icc_log_div_sq_le_four K
      have h2 := mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le_two K) (add_nonneg hlogL₃_nn hB_nn)
      linarith
    have hcoef_nn : 0 ≤ a' * L₁ / (lq * L₃ ^ (2 - 2 * σ)) :=
      div_nonneg (mul_nonneg ha_pos.le hL₁_pos.le) (mul_nonneg hlq.le hrpow_pos.le)
    refine (mul_le_mul_of_nonneg_left hbrack hcoef_nn).trans_eq ?_
    rw [div_eq_mul_inv, mul_inv, hL₃_inv]; field_simp [hlq.ne', hL₃_pos.ne']
  have hcomb : a' * γ' + a' / L₃ +
      (a' / lq) * (8 / L₃ + 2 * (Real.log L₃ / L₃) + 2 * B_const / L₃) ≤
      a' * γ' + E_const / Real.sqrt L₃ := by
    have h1 : a' / L₃ ≤ a' / Real.sqrt L₃ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_L₃_le ha_pos.le
    have h2 : 8 / L₃ ≤ 8 / Real.sqrt L₃ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hinv_L₃_le (by norm_num)
    have h3 : 2 * B_const / L₃ ≤ 2 * B_const / Real.sqrt L₃ := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv_L₃_le (by linarith)
    have h4 : 8 / L₃ + 2 * (Real.log L₃ / L₃) + 2 * B_const / L₃ ≤
        (12 + 2 * B_const) / Real.sqrt L₃ := by
      have : (12 + 2 * B_const) / Real.sqrt L₃ =
          8 / Real.sqrt L₃ + 2 * (2 / Real.sqrt L₃) + 2 * B_const / Real.sqrt L₃ := by ring
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (div_nonneg ha_pos.le hlq.le)
    have hE_eq : E_const / Real.sqrt L₃ =
        a' / Real.sqrt L₃ + (a' / lq) * ((12 + 2 * B_const) / Real.sqrt L₃) := by
      rw [hE_def]; ring
    linarith
  have hfac_nn : 0 ≤ L₁ * L₃ ^ (2 * σ - 1) :=
    mul_nonneg hL₁_pos.le (Real.rpow_nonneg hL₃_pos.le _)
  have hbound1 :
      (a' * L₁ / L₃ ^ (2 - 2 * σ)) * (∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹) +
        (a' * L₁ / (lq * L₃ ^ (2 - 2 * σ))) *
          (2 * ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) / (k : ℝ) ^ 2 +
            (Real.log L₃ + B_const) * ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹) ≤
      L₁ * L₃ ^ (2 * σ - 1) * (a' * γ' + E_const / Real.sqrt L₃) := by
    calc _ ≤ L₁ * L₃ ^ (2 * σ - 1) * (a' * γ' + a' / L₃) +
          L₁ * L₃ ^ (2 * σ - 1) *
            ((a' / lq) * (8 / L₃ + 2 * (Real.log L₃ / L₃) + 2 * B_const / L₃)) :=
          add_le_add hstepA hstepB
      _ = L₁ * L₃ ^ (2 * σ - 1) *
            (a' * γ' + a' / L₃ +
              (a' / lq) * (8 / L₃ + 2 * (Real.log L₃ / L₃) + 2 * B_const / L₃)) := by ring
      _ ≤ L₁ * L₃ ^ (2 * σ - 1) * (a' * γ' + E_const / Real.sqrt L₃) :=
          mul_le_mul_of_nonneg_left hcomb hfac_nn
  have hfinal : L₁ * L₃ ^ (2 * σ - 1) * (a' * γ' + E_const / Real.sqrt L₃) ≤ L₁ := by
    have h1 : a' * γ' + E_const / Real.sqrt L₃ ≤ (1 + a' * γ') / 2 := by linarith
    have hnn_term : 0 ≤ a' * γ' + E_const / Real.sqrt L₃ :=
      add_nonneg (mul_nonneg ha_pos.le hγ0.le) (div_nonneg hE_pos.le (Real.sqrt_nonneg _))
    have hden_pos : 0 < 1 + a' * γ' := add_pos zero_lt_one (mul_pos ha_pos hγ0)
    have h2 : L₃ ^ (2 * σ - 1) * (a' * γ' + E_const / Real.sqrt L₃) ≤ 1 := by
      have hmul := mul_le_mul hL₃_err h1 hnn_term (div_nonneg (by norm_num) hden_pos.le)
      refine hmul.trans_eq ?_
      field_simp [hden_pos.ne']
    rw [mul_assoc]
    exact mul_le_of_le_one_right hL₁_pos.le h2
  exact hbound1.trans hfinal

/-- **Repaired Lemma 5.1 (uniform in $\kappa' \in [\kappa/2, 2\kappa]$)**:
for $1 < a' < 1/\gamma'$ and sufficiently large $N$, the rescaled resonator satisfies
$|\mathcal{R}| \le N$. -/
theorem card_nearResonatorSet_le_uniform (F : Type*) [Field F] [Finite F]
    {κ a' γ' : ℝ} (hκ : 0 < κ) (hγ0 : 0 < γ') (hγ1 : γ' < 1)
    (ha1 : 1 < a') (hag : a' * γ' < 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ κ' : ℝ, κ / 2 ≤ κ' → κ' ≤ 2 * κ →
      (nearResonatorSet F N κ' a' γ').card ≤ N := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  let B_const : ℝ := |Real.log (Nat.card F) + 2 * Real.log (Real.log (Nat.card F)) + 4 * κ + 1| + 1
  let E_const : ℝ := a' + (a' / Real.log (Nat.card F)) * (12 + 2 * B_const)
  let M₁ : ℝ := (a' * (4 / Real.log (Nat.card F) + 4) / Real.log (Nat.card F)) ^ 2
  let M₂ : ℝ := (2 * E_const / (1 - a' * γ')) ^ 2
  let M₃ : ℝ := (8 * κ / Real.log (2 / (1 + a' * γ'))) ^ 2 + 8 * κ
  obtain ⟨N₀, hN₀⟩ := exists_large_N (max (max M₁ M₂) M₃)
  refine ⟨N₀, fun N hN κ' hκlo hκhi ↦ ?_⟩
  obtain ⟨_, hL₁, hL₂, hL₃, hexpL₃, _, hexpL₁⟩ := hN₀ N hN
  set L₁ := Real.log (N : ℝ)
  set L₂ := Real.log L₁
  set L₃ := Real.log L₂
  set K := nearKMax N γ'
  have hL₃_M₁ : M₁ ≤ L₃ := ((le_max_left _ _).trans (le_max_left _ _)).trans
    ((le_max_left _ _).trans hL₃)
  have hL₃_M₂ : M₂ ≤ L₃ := ((le_max_right _ _).trans (le_max_left _ _)).trans
    ((le_max_left _ _).trans hL₃)
  have hL₃_M₃ : M₃ ≤ L₃ := (le_max_right _ _).trans ((le_max_left _ _).trans hL₃)
  have hL₃_ge2 : 2 ≤ L₃ := (le_max_right _ _).trans hL₃
  have hL₃_le_L₂ : L₃ ≤ L₂ := by
    have := Real.add_one_le_exp L₃; rw [hexpL₃] at this; linarith
  have hσ_lo : 1 / 2 < nearSigma N κ' := by
    rw [nearSigma_def]; have : 0 < κ' / L₂ := div_pos (by linarith) (by linarith); linarith
  have h2sub_ge : 1 / 2 ≤ 2 - 2 * nearSigma N κ' := by
    rw [nearSigma_def]
    have h8kM₃ : 8 * κ ≤ M₃ := by
      dsimp only [M₃]; linarith [sq_nonneg (8 * κ / Real.log (2 / (1 + a' * γ')))]
    have h1 : 2 * κ' / L₂ ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : 2 - 2 * (1 / 2 + κ' / L₂) = 1 - 2 * κ' / L₂ := by ring
    change 1 / 2 ≤ 2 - 2 * (1 / 2 + κ' / L₂); linarith
  have h2sub_lt : 2 - 2 * nearSigma N κ' < 1 := by linarith
  have hK1 : 1 ≤ K := Nat.le_floor (by simpa using Real.one_le_rpow hL₂.le hγ0.le)
  have hK_le : (K : ℝ) ≤ L₂ ^ γ' := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  have hK_le_L₂ : (K : ℝ) ≤ L₂ :=
    hK_le.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hL₂.le hγ1.le)
  have hL₃_pow_pos : 0 < L₃ ^ (2 - 2 * nearSigma N κ') := Real.rpow_pos_of_pos (by linarith) _
  have hΘ_eq : ∀ k ∈ Finset.Icc 1 K,
      nearTheta F N κ' a' k =
        a' * Real.exp (-2 * κ') * L₁ /
          (Real.log (Nat.card F) * (k : ℝ) ^ 2 * L₃ ^ (2 - 2 * nearSigma N κ')) := fun k _ ↦ by
    rw [nearTheta_def, rpow_log_two_sub_two_sigma hL₁ (by linarith) κ']; ring
  have hΘ_pos : ∀ k ∈ Finset.Icc 1 K, 0 < nearTheta F N κ' a' k := fun k hk ↦ by
    rw [hΘ_eq k hk]
    have hk1 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    positivity
  have hΘ_le_M : ∀ k ∈ Finset.Icc 1 K,
      nearTheta F N κ' a' k ≤ ((nearBlockPrimes F N k).card : ℝ) := fun k hk ↦
    nearTheta_le_card_nearBlockPrimes (by linarith) (by linarith) hL₁ hL₂ hL₃_ge2 hL₃_le_L₂
      h2sub_ge hK_le_L₂ hL₃_M₁ (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  have hcard_exp : ((nearResonatorSet F N κ' a' γ').card : ℝ) ≤
      Real.exp (∑ k ∈ Finset.Icc 1 K,
        nearTheta F N κ' a' k *
          (Real.log (((nearBlockPrimes F N k).card : ℝ) / nearTheta F N κ' a' k) + 1)) := by
    have h1 : ((nearResonatorSet F N κ' a' γ').card : ℝ) ≤
        ∏ k ∈ Finset.Icc 1 K,
          ∑ j ∈ Finset.range (Nat.floor (nearTheta F N κ' a' k) + 1),
            ((nearBlockPrimes F N k).card.choose j : ℝ) := by
      exact_mod_cast card_nearResonatorSet_le_prod_choose N κ' a' γ'
    calc ((nearResonatorSet F N κ' a' γ').card : ℝ)
      _ ≤ ∏ k ∈ Finset.Icc 1 K,
            ∑ j ∈ Finset.range (Nat.floor (nearTheta F N κ' a' k) + 1),
              ((nearBlockPrimes F N k).card.choose j : ℝ) := h1
      _ ≤ ∏ k ∈ Finset.Icc 1 K,
            Real.exp (nearTheta F N κ' a' k *
              (Real.log (((nearBlockPrimes F N k).card : ℝ) / nearTheta F N κ' a' k) + 1)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
            fun k hk ↦ sum_choose_le_exp (hΘ_pos k hk) (hΘ_le_M k hk)
      _ = Real.exp (∑ k ∈ Finset.Icc 1 K,
            nearTheta F N κ' a' k *
              (Real.log (((nearBlockPrimes F N k).card : ℝ) / nearTheta F N κ' a' k) + 1)) :=
          (Real.exp_sum _ _).symm
  have hB_ge : Real.log (Nat.card F) + 2 * Real.log (Real.log (Nat.card F)) + 4 * κ + 1 ≤
      B_const := by
    dsimp only [B_const]; linarith [le_abs_self
      (Real.log (Nat.card F) + 2 * Real.log (Real.log (Nat.card F)) + 4 * κ + 1)]
  have hB_nn : 0 ≤ B_const := by dsimp only [B_const]; positivity
  have hterm_le : ∀ k ∈ Finset.Icc 1 K,
      nearTheta F N κ' a' k *
        (Real.log (((nearBlockPrimes F N k).card : ℝ) / nearTheta F N κ' a' k) + 1) ≤
      (a' * L₁ / L₃ ^ (2 - 2 * nearSigma N κ')) * ((k : ℝ))⁻¹ +
      (a' * L₁ / (Real.log (Nat.card F) * L₃ ^ (2 - 2 * nearSigma N κ'))) *
        (2 * (Real.log (k : ℝ) / (k : ℝ) ^ 2) + (Real.log L₃ + B_const) * ((k : ℝ) ^ 2)⁻¹) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlog_bd := nearResonator_log_ratio_le ha1 hκhi hL₁ hL₂ hL₃_ge2 h2sub_lt hk1
      (hΘ_eq k hk) (hΘ_pos k hk) (hΘ_le_M k hk) hB_ge
    have hexp1 : Real.exp (-2 * κ') ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hΘ_le : nearTheta F N κ' a' k ≤
        a' * L₁ / (Real.log (Nat.card F) * (k : ℝ) ^ 2 * L₃ ^ (2 - 2 * nearSigma N κ')) := by
      rw [hΘ_eq k hk]
      exact div_le_div_of_nonneg_right
        (by nlinarith [mul_pos (by linarith : 0 < a') (by linarith : 0 < L₁)]) (by positivity)
    have hpos_rhs : 0 ≤ (k : ℝ) * Real.log (Nat.card F) + 2 * Real.log (k : ℝ) +
        (Real.log L₃ + B_const) := by
      have : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
      have : 0 ≤ Real.log L₃ := Real.log_nonneg (by linarith)
      positivity
    have h2 := (mul_le_mul_of_nonneg_left hlog_bd (hΘ_pos k hk).le).trans
      (mul_le_mul_of_nonneg_right hΘ_le hpos_rhs)
    refine h2.trans_eq ?_
    field_simp [hlq.ne', hk_pos.ne', hL₃_pow_pos.ne']; ring
  have hsplit : ∑ k ∈ Finset.Icc 1 K,
        nearTheta F N κ' a' k *
          (Real.log (((nearBlockPrimes F N k).card : ℝ) / nearTheta F N κ' a' k) + 1) ≤
      (a' * L₁ / L₃ ^ (2 - 2 * nearSigma N κ')) * (∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹) +
      (a' * L₁ / (Real.log (Nat.card F) * L₃ ^ (2 - 2 * nearSigma N κ'))) *
        (2 * ∑ k ∈ Finset.Icc 1 K, Real.log (k : ℝ) / (k : ℝ) ^ 2 +
          (Real.log L₃ + B_const) * ∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹) := by
    refine (Finset.sum_le_sum hterm_le).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hM₃_le_L₂ : (8 * κ / Real.log (2 / (1 + a' * γ'))) ^ 2 ≤ L₂ := by
    have : (8 * κ / Real.log (2 / (1 + a' * γ'))) ^ 2 ≤ M₃ := by dsimp only [M₃]; linarith
    linarith
  have hsum_le := hsplit.trans (nearResonator_entropy_closure hlq hκ hκlo hκhi hγ0 ha1 hag
    hL₁ hL₂ hL₃_ge2 rfl rfl hB_nn rfl hL₃_M₂ hM₃_le_L₂ hK1 hK_le)
  have hreal : ((nearResonatorSet F N κ' a' γ').card : ℝ) ≤ (N : ℝ) :=
    (hcard_exp.trans (Real.exp_le_exp.mpr hsum_le)).trans_eq hexpL₁
  exact_mod_cast hreal

/-- **Repaired Lemma 5.1**: for $1 < a' < 1/\gamma'$ and sufficiently large $N$,
$|\mathcal{R}| \le N$. -/
theorem card_nearResonatorSet_le (F : Type*) [Field F] [Finite F]
    {κ a' γ' : ℝ} (hκ : 0 < κ) (hγ0 : 0 < γ') (hγ1 : γ' < 1)
    (ha1 : 1 < a') (hag : a' * γ' < 1) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (nearResonatorSet F N κ a' γ').card ≤ N := by
  obtain ⟨N₀, hN₀⟩ := card_nearResonatorSet_le_uniform F hκ hγ0 hγ1 ha1 hag
  exact ⟨N₀, fun N hN ↦ hN₀ N hN κ (by linarith) (by linarith)⟩

/-- **Degree bound on $\mathcal{R}$ (uniform in $\kappa' \in [\kappa/2, 2\kappa]$)**:
every $H \in \mathcal{R}$ satisfies $\mathbf{d}(H) \le C \ln N \ln_2 N$ (line 965). -/
theorem natDegree_le_of_mem_nearResonatorSet_uniform (F : Type*) [Field F] [Finite F]
    {κ a' γ' : ℝ} (hκ : 0 < κ) (hγ0 : 0 < γ') (hγ1 : γ' < 1) (ha1 : 1 < a') :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ κ' : ℝ, κ / 2 ≤ κ' → κ' ≤ 2 * κ →
      ∀ H ∈ nearResonatorSet F N κ' a' γ',
        (H.natDegree : ℝ) ≤ C * Real.log N * Real.log (Real.log N) := by
  classical
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := F))
  have hlq : 0 < Real.log (Nat.card F) := Real.log_pos hq
  refine ⟨a' * (4 / Real.log (Nat.card F) + 6) / Real.log (Nat.card F), by positivity, ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_large_N (8 * κ)
  refine ⟨N₀, fun N hN κ' hκlo hκhi H hH ↦ ?_⟩
  obtain ⟨_, hL₁, hL₂, hL₃, hexpL₃, _, _⟩ := hN₀ N hN
  set L₁ := Real.log (N : ℝ)
  set L₂ := Real.log L₁
  set L₃ := Real.log L₂
  set K := nearKMax N γ'
  have hL₃_ge2 : 2 ≤ L₃ := (le_max_right _ _).trans hL₃
  have hL₃_le_L₂ : L₃ ≤ L₂ := by
    have := Real.add_one_le_exp L₃; rw [hexpL₃] at this; linarith
  have h2sub_pos : 0 ≤ 2 - 2 * nearSigma N κ' := by
    rw [nearSigma_def]
    have h8k : 8 * κ ≤ L₂ := (le_max_left _ _).trans hL₃ |> fun h ↦ by linarith
    have hdiv : 2 * κ' / L₂ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h2 : 2 - 2 * (1 / 2 + κ' / L₂) = 1 - 2 * κ' / L₂ := by ring
    change 0 ≤ 2 - 2 * (1 / 2 + κ' / L₂)
    linarith
  have hL₃_pow_ge1 : 1 ≤ L₃ ^ (2 - 2 * nearSigma N κ') :=
    Real.one_le_rpow (by linarith) h2sub_pos
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp (mem_nearResonatorSet_iff.mp hH).1
  rw [Finset.mem_powerset] at hS
  have hdeg_eq : (∏ P ∈ S, P).natDegree = ∑ P ∈ S, P.natDegree :=
    Polynomial.natDegree_prod_of_monic _ _ fun P hP ↦ (mem_nearPrimes_monic_irreducible (hS hP)).1
  have hS_part : S = (Finset.Icc 1 K).biUnion (fun k ↦ (nearBlockPrimes F N k).filter
      (· ∣ ∏ Q ∈ S, Q)) := by
    ext P
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hPS
      obtain ⟨k, hk, hPk⟩ := Finset.mem_biUnion.mp (hS hPS)
      exact ⟨k, hk, hPk, Finset.dvd_prod_of_mem _ hPS⟩
    · rintro ⟨k, hk, hPk, hdvd⟩
      exact (dvd_prod_nearPrimes_iff hS (Finset.mem_biUnion.mpr ⟨k, hk, hPk⟩)).mp hdvd
  have hdeg_split : ((∏ P ∈ S, P).natDegree : ℝ) =
      ∑ k ∈ Finset.Icc 1 K,
        (((nearBlockPrimes F N k).filter (· ∣ ∏ Q ∈ S, Q)).card : ℝ) *
          ((nearBaseDeg F N + k + 1 : ℕ) : ℝ) := by
    rw [hdeg_eq]
    conv_lhs => rw [hS_part]
    rw [Finset.sum_biUnion]
    · push_cast
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hconst : ∑ P ∈ (nearBlockPrimes F N k).filter (· ∣ ∏ Q ∈ S, Q), (P.natDegree : ℝ) =
          ∑ _P ∈ (nearBlockPrimes F N k).filter (· ∣ ∏ Q ∈ S, Q),
            ((nearBaseDeg F N + k + 1 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun P hP ↦ by
          exact_mod_cast (Polynomial.mem_monicIrreduciblesFinset.mp
            (Finset.mem_filter.mp hP).1).2.2
      rw [hconst, Finset.sum_const, nsmul_eq_mul]; push_cast; ring
    · intro k₁ _ k₂ _ hne
      exact (disjoint_nearBlockPrimes hne).mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)
  have hm0_le : (nearBaseDeg F N : ℝ) ≤ 2 * L₂ / Real.log (Nat.card F) := by
    have hfl : (nearBaseDeg F N : ℝ) ≤ Real.logb (Nat.card F) (L₁ * L₂) :=
      Nat.floor_le (Real.logb_pos hq (by nlinarith)).le
    dsimp only [Real.logb] at hfl
    rw [Real.log_mul (by linarith) (by linarith)] at hfl
    exact hfl.trans (div_le_div_of_nonneg_right (by linarith) hlq.le)
  have hK1 : 1 ≤ K := Nat.le_floor (by simpa using Real.one_le_rpow hL₂.le hγ0.le)
  have hK_le : (K : ℝ) ≤ L₂ ^ γ' := Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  have hinv_sum : ∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹ ≤ L₂ := by
    have hlogK : Real.log (K : ℝ) ≤ γ' * L₃ := by
      calc Real.log (K : ℝ) ≤ Real.log (L₂ ^ γ') :=
            Real.log_le_log (by exact_mod_cast (by omega : 0 < K)) hK_le
        _ = γ' * L₃ := Real.log_rpow (by linarith) γ'
    have h1 := sum_Icc_inv_le_log_add_one hK1
    have h2 : γ' * L₃ + 1 ≤ L₂ := by
      have := Real.add_one_le_exp L₃; rw [hexpL₃] at this; nlinarith
    linarith
  rw [hdeg_split]
  calc ∑ k ∈ Finset.Icc 1 K,
        (((nearBlockPrimes F N k).filter (· ∣ ∏ Q ∈ S, Q)).card : ℝ) *
          ((nearBaseDeg F N + k + 1 : ℕ) : ℝ)
    _ ≤ ∑ k ∈ Finset.Icc 1 K,
          (a' * L₁ / (Real.log (Nat.card F) * (k : ℝ) ^ 2)) *
            ((2 * L₂ / Real.log (Nat.card F) + 1) + (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hcard_le : (((nearBlockPrimes F N k).filter (· ∣ ∏ Q ∈ S, Q)).card : ℝ) ≤
            nearTheta F N κ' a' k := by
          have hfl := (mem_nearResonatorSet_iff.mp hH).2 k hk
          have hΘ_nn : 0 ≤ nearTheta F N κ' a' k := by
            rw [nearTheta_def, rpow_log_two_sub_two_sigma hL₁ (by linarith) κ']; positivity
          exact (by exact_mod_cast hfl : _ ≤ ((Nat.floor (nearTheta F N κ' a' k) : ℕ) : ℝ)).trans
            (Nat.floor_le hΘ_nn)
        have hΘ_le : nearTheta F N κ' a' k ≤ a' * L₁ / (Real.log (Nat.card F) * (k : ℝ) ^ 2) := by
          rw [nearTheta_def, rpow_log_two_sub_two_sigma hL₁ (by linarith) κ']
          have hexp1 : Real.exp (-2 * κ') ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have hnum : a' * (L₁ * Real.exp (-2 * κ')) ≤ a' * L₁ := by
            nlinarith [mul_pos (by linarith : 0 < a') (by linarith : 0 < L₁)]
          have hden : Real.log (Nat.card F) * (k : ℝ) ^ 2 ≤
              Real.log (Nat.card F) * (k : ℝ) ^ 2 * L₃ ^ (2 - 2 * nearSigma N κ') := by
            have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
            nlinarith [mul_pos hlq (sq_pos_of_pos hk_pos)]
          exact div_le_div₀ (by positivity) hnum (by positivity) hden
        refine mul_le_mul (hcard_le.trans hΘ_le) ?_ (by positivity) (by positivity)
        push_cast; linarith
    _ = (a' * L₁ / Real.log (Nat.card F)) *
          ((2 * L₂ / Real.log (Nat.card F) + 1) * (∑ k ∈ Finset.Icc 1 K, ((k : ℝ) ^ 2)⁻¹) +
            ∑ k ∈ Finset.Icc 1 K, ((k : ℝ))⁻¹) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        field_simp [hlq.ne', hk_pos.ne']
    _ ≤ (a' * L₁ / Real.log (Nat.card F)) * ((2 * L₂ / Real.log (Nat.card F) + 1) * 2 + L₂) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsq := sum_Icc_inv_sq_le_two K
        nlinarith [show (0 : ℝ) ≤ 2 * L₂ / Real.log (Nat.card F) + 1 by positivity]
    _ ≤ (a' * (4 / Real.log (Nat.card F) + 6) / Real.log (Nat.card F)) * L₁ * L₂ := by
        have hstep : (2 * L₂ / Real.log (Nat.card F) + 1) * 2 + L₂ ≤
            (4 / Real.log (Nat.card F) + 6) * L₂ := by
          have : (4 / Real.log (Nat.card F) + 6) * L₂ =
              4 * L₂ / Real.log (Nat.card F) + 6 * L₂ := by ring
          have : (2 * L₂ / Real.log (Nat.card F) + 1) * 2 + L₂ =
              4 * L₂ / Real.log (Nat.card F) + 2 + L₂ := by ring
          linarith
        have hmul := mul_le_mul_of_nonneg_left hstep
          (by positivity : 0 ≤ a' * L₁ / Real.log (Nat.card F))
        have hrhs : a' * L₁ / Real.log (Nat.card F) * ((4 / Real.log (Nat.card F) + 6) * L₂) =
            a' * (4 / Real.log (Nat.card F) + 6) / Real.log (Nat.card F) * L₁ * L₂ := by ring
        linarith

/-- **Degree bound on $\mathcal{R}$**: every $H \in \mathcal{R}$ satisfies
$\mathbf{d}(H) \le C \ln N \ln_2 N$ (line 965 of `version_2.tex`). -/
theorem natDegree_le_of_mem_nearResonatorSet (F : Type*) [Field F] [Finite F]
    {κ a' γ' : ℝ} (hκ : 0 < κ) (hγ0 : 0 < γ') (hγ1 : γ' < 1) (ha1 : 1 < a') :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ H ∈ nearResonatorSet F N κ a' γ',
      (H.natDegree : ℝ) ≤ C * Real.log N * Real.log (Real.log N) := by
  obtain ⟨C, hC, N₀, hN₀⟩ := natDegree_le_of_mem_nearResonatorSet_uniform F hκ hγ0 hγ1 ha1
  exact ⟨C, hC, N₀, fun N hN ↦ hN₀ N hN κ (by linarith) (by linarith)⟩

end Lemma51

end Papers.arxiv_2609_18452
