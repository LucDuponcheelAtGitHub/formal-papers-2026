module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Moeller, "Gelfand and sampling
   numbers of weighted Wiener spaces", arXiv:2611.12558 (v1), https://arxiv.org/abs/2611.12558.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2611_12558.GelfandBlocks
public import Papers.arxiv_2611_12558.HarmonicAndApprox

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Gelfand Numbers of Weighted Wiener Space Embeddings

This file formalizes Section 5 of arXiv:2611.12558v1: exact asymptotic orders for the Gelfand
numbers `c_m(id : A^{r+s}_θ(𝕋^d) → A^s_η(𝕋^d))` across all four parameter regimes
(`thm:gel_th>eta`, `thm:gel_th<eta<2`, `thm:gel_2<th<eta`, and `thm:gel_th<2<eta`), together with
the dyadic-to-continuous monotonicity transfer lemma and hyperbolic-layer tail estimates.
-/

public section

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2611_12558

/-! ### 1. Dyadic Monotonicity Transfer and `invLayerIndex` Asymptotics -/

/-- Canonical asymptotic template `m^(-α) * (log m)^β` used throughout Sections 5–7. -/
def powLog (α β : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) ^ (-α) * (Real.log m) ^ β

theorem powLog_def (α β : ℝ) (m : ℕ) :
    powLog α β m = (m : ℝ) ^ (-α) * (Real.log m) ^ β := by
  rw [powLog]

private theorem powLog_pos {α β : ℝ} {m : ℕ} (hm : 2 ≤ m) : 0 < powLog α β m := by
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (Real.log_pos hm1) _)

private theorem powLog_dyadic_equiv (α β : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n m : ℕ, 2 ≤ n → 2 ^ n ≤ m → m ≤ 2 ^ (n + 1) →
      c₁ * powLog α β (2 ^ n) ≤ powLog α β m ∧ powLog α β m ≤ c₂ * powLog α β (2 ^ n) := by
  refine ⟨(2 : ℝ) ^ (-|α| - |β|), (2 : ℝ) ^ (|α| + |β|), by positivity, by positivity, ?_⟩
  intro n m hn hlow hhigh
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2n_nat_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast (pow_pos zero_lt_two n)
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le h2n_pos (by exact_mod_cast hlow)
  have hm_ge : (2 : ℝ) ^ n ≤ (m : ℝ) := by exact_mod_cast hlow
  have hm_le : (m : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
    have : (m : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by exact_mod_cast hhigh
    simpa [pow_succ'] using this
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2n : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have hlog_ge : (n : ℝ) * Real.log 2 ≤ Real.log m := by
    rw [← hlog2n]
    exact Real.log_le_log h2n_nat_pos (by exact_mod_cast hlow)
  have hlog_le : Real.log m ≤ 2 * ((n : ℝ) * Real.log 2) := by
    calc Real.log m ≤ Real.log ((2 ^ (n + 1) : ℕ) : ℝ) :=
          Real.log_le_log hm_pos (by exact_mod_cast hhigh)
      _ = ((n + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      _ ≤ 2 * ((n : ℝ) * Real.log 2) := by
          push_cast; nlinarith
  have hlog2n_pos : 0 < Real.log ((2 ^ n : ℕ) : ℝ) := by
    rw [hlog2n]; exact mul_pos (by positivity) hlog2
  have hlog_ge' : Real.log ((2 ^ n : ℕ) : ℝ) ≤ Real.log m := by rw [hlog2n]; exact hlog_ge
  have hlog_le' : Real.log m ≤ 2 * Real.log ((2 ^ n : ℕ) : ℝ) := by rw [hlog2n]; exact hlog_le
  have hlogm_pos : 0 < Real.log m := lt_of_lt_of_le hlog2n_pos hlog_ge'
  have hr1 : (2 : ℝ) ^ (-|α|) * ((2 ^ n : ℕ) : ℝ) ^ (-α) ≤ (m : ℝ) ^ (-α) ∧
      (m : ℝ) ^ (-α) ≤ (2 : ℝ) ^ |α| * ((2 ^ n : ℕ) : ℝ) ^ (-α) := by
    have hm_le' : (m : ℝ) ≤ 2 * ((2 ^ n : ℕ) : ℝ) := by simpa using hm_le
    have hm_ge' : ((2 ^ n : ℕ) : ℝ) ≤ m := by simpa using hm_ge
    by_cases hα : 0 ≤ -α
    · have h1 := Real.rpow_le_rpow h2n_nat_pos.le hm_ge' hα
      have h2 := (Real.rpow_le_rpow hm_pos.le hm_le' hα).trans_eq
        (Real.mul_rpow zero_le_two h2n_nat_pos.le)
      have ha1 : (2 : ℝ) ^ (-|α|) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (abs_nonneg _))
      have ha2 : (2 : ℝ) ^ (-α) ≤ (2 : ℝ) ^ |α| :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [← abs_neg α]; exact le_abs_self _)
      exact ⟨(mul_le_of_le_one_left (Real.rpow_nonneg h2n_nat_pos.le _) ha1).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right ha2 (Real.rpow_nonneg h2n_nat_pos.le _))⟩
    · have hα_neg : -α ≤ 0 := le_of_not_ge hα
      have h1 : (2 : ℝ) ^ (-α) * ((2 ^ n : ℕ) : ℝ) ^ (-α) ≤ (m : ℝ) ^ (-α) :=
        (Real.mul_rpow zero_le_two h2n_nat_pos.le).symm.trans_le
          (Real.rpow_le_rpow_of_nonpos hm_pos hm_le' hα_neg)
      have h2 := Real.rpow_le_rpow_of_nonpos h2n_nat_pos hm_ge' hα_neg
      have ha1 : (2 : ℝ) ^ (-|α|) ≤ (2 : ℝ) ^ (-α) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [← abs_neg α]; exact neg_abs_le _)
      have ha2 : (1 : ℝ) ≤ (2 : ℝ) ^ |α| :=
        Real.one_le_rpow one_le_two (abs_nonneg _)
      exact ⟨(mul_le_mul_of_nonneg_right ha1 (Real.rpow_nonneg h2n_nat_pos.le _)).trans h1,
        h2.trans (le_mul_of_one_le_left (Real.rpow_nonneg h2n_nat_pos.le _) ha2)⟩
  have hr2 : (2 : ℝ) ^ (-|β|) * (Real.log ((2 ^ n : ℕ) : ℝ)) ^ β ≤ (Real.log m) ^ β ∧
      (Real.log m) ^ β ≤ (2 : ℝ) ^ |β| * (Real.log ((2 ^ n : ℕ) : ℝ)) ^ β := by
    by_cases hβ : 0 ≤ β
    · have h1 := Real.rpow_le_rpow hlog2n_pos.le hlog_ge' hβ
      have h2 := (Real.rpow_le_rpow hlogm_pos.le hlog_le' hβ).trans_eq
        (Real.mul_rpow zero_le_two hlog2n_pos.le)
      have hb1 : (2 : ℝ) ^ (-|β|) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (abs_nonneg _))
      have hb2 : (2 : ℝ) ^ β ≤ (2 : ℝ) ^ |β| :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (le_abs_self _)
      exact ⟨(mul_le_of_le_one_left (Real.rpow_nonneg hlog2n_pos.le _) hb1).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right hb2 (Real.rpow_nonneg hlog2n_pos.le _))⟩
    · have hβ_neg : β ≤ 0 := le_of_not_ge hβ
      have h1 : (2 : ℝ) ^ β * (Real.log ((2 ^ n : ℕ) : ℝ)) ^ β ≤ (Real.log m) ^ β :=
        (Real.mul_rpow zero_le_two hlog2n_pos.le).symm.trans_le
          (Real.rpow_le_rpow_of_nonpos hlogm_pos hlog_le' hβ_neg)
      have h2 := Real.rpow_le_rpow_of_nonpos hlog2n_pos hlog_ge' hβ_neg
      have hb1 : (2 : ℝ) ^ (-|β|) ≤ (2 : ℝ) ^ β :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (neg_abs_le _)
      have hb2 : (1 : ℝ) ≤ (2 : ℝ) ^ |β| :=
        Real.one_le_rpow one_le_two (abs_nonneg _)
      exact ⟨(mul_le_mul_of_nonneg_right hb1 (Real.rpow_nonneg hlog2n_pos.le _)).trans h1,
        h2.trans (le_mul_of_one_le_left (Real.rpow_nonneg hlog2n_pos.le _) hb2)⟩
  dsimp only [powLog]
  refine ⟨?_, ?_⟩
  · calc (2 : ℝ) ^ (-|α| - |β|) * (((2 ^ n : ℕ) : ℝ) ^ (-α) * (Real.log ((2 ^ n : ℕ) : ℝ)) ^ β)
        = ((2 : ℝ) ^ (-|α|) * ((2 ^ n : ℕ) : ℝ) ^ (-α)) *
            ((2 : ℝ) ^ (-|β|) * (Real.log ((2 ^ n : ℕ) : ℝ)) ^ β) := by
          rw [sub_eq_add_neg, Real.rpow_add two_pos]; ring
      _ ≤ (m : ℝ) ^ (-α) * (Real.log m) ^ β :=
          mul_le_mul hr1.1 hr2.1 (by positivity) (by positivity)
  · calc (m : ℝ) ^ (-α) * (Real.log m) ^ β
        ≤ ((2 : ℝ) ^ |α| * ((2 ^ n : ℕ) : ℝ) ^ (-α)) *
            ((2 : ℝ) ^ |β| * (Real.log ((2 ^ n : ℕ) : ℝ)) ^ β) :=
          mul_le_mul hr1.2 hr2.2 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (|α| + |β|) *
            (((2 ^ n : ℕ) : ℝ) ^ (-α) * (Real.log ((2 ^ n : ℕ) : ℝ)) ^ β) := by
          rw [Real.rpow_add two_pos]; ring

private theorem powLog_dyadic_shift (α β : ℝ) (k : ℕ) :
    AsympEq (fun n ↦ powLog α β (2 ^ (n + k))) (fun n ↦ powLog α β (2 ^ n)) := by
  induction k with
  | zero => exact AsympEq.refl _
  | succ k ih =>
    obtain ⟨c₁, c₂, hc₁, hc₂, hdy⟩ := powLog_dyadic_equiv α β
    have hstep : AsympEq (fun n ↦ powLog α β (2 ^ (n + k + 1)))
        (fun n ↦ powLog α β (2 ^ (n + k))) := by
      rw [asympEq_iff]
      refine ⟨(asympLe_iff _ _).mpr ⟨c₂, hc₂, 2, fun n hn ↦ ?_⟩,
        (asympLe_iff _ _).mpr ⟨c₁⁻¹, by positivity, 2, fun n hn ↦ ?_⟩⟩
      · exact (hdy (n + k) (2 ^ (n + k + 1)) (by omega)
          (Nat.pow_le_pow_right (by omega) (by omega)) le_rfl).2
      · rw [le_inv_mul_iff₀ hc₁]
        exact (hdy (n + k) (2 ^ (n + k + 1)) (by omega)
          (Nat.pow_le_pow_right (by omega) (by omega)) le_rfl).1
    exact AsympEq.trans hstep ih

theorem asympLe_of_antitone_dyadic {a : ℕ → ℝ} (ha_anti : ∀ m n : ℕ, 1 ≤ m → m ≤ n → a n ≤ a m)
    {C₀ : ℕ} (hC₀ : 1 ≤ C₀) (α β : ℝ)
    (hdy : AsympLe (fun n ↦ a (C₀ * 2 ^ n)) (fun n ↦ powLog α β (2 ^ n))) :
    AsympLe a (powLog α β) := by
  let k₀ : ℕ := Nat.clog 2 C₀
  have hC₀_le : C₀ ≤ 2 ^ k₀ := Nat.le_pow_clog one_lt_two C₀
  obtain ⟨C, hC, n₀, hn₀⟩ := (asympLe_iff _ _).mp hdy
  obtain ⟨c₁, c₂, hc₁, hc₂, heqv⟩ := powLog_dyadic_equiv α β
  obtain ⟨Cs, hCs, ns, hns⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp (powLog_dyadic_shift α β k₀)).2
  set n₁ := max (max n₀ ns) 2
  refine (asympLe_iff _ _).mpr ⟨C * Cs * c₁⁻¹, by positivity, 2 ^ (n₁ + k₀), fun m hm ↦ ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm
  set t : ℕ := Nat.log 2 m
  have ht_ge : n₁ + k₀ ≤ t := (Nat.le_log_iff_pow_le one_lt_two hm_pos.ne').mpr hm
  set n : ℕ := t - k₀
  have hn_eq : n + k₀ = t := Nat.sub_add_cancel (by omega)
  have hn_ge1 : n₀ ≤ n := by omega
  have hn_ge2 : ns ≤ n := by omega
  have hn_ge3 : 2 ≤ t := by omega
  have h2t_le : 2 ^ t ≤ m := Nat.pow_log_le_self 2 hm_pos.ne'
  have hm_lt : m < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self one_lt_two m
  have hC0_le_m : C₀ * 2 ^ n ≤ m := by
    calc C₀ * 2 ^ n ≤ 2 ^ k₀ * 2 ^ n := Nat.mul_le_mul_right _ hC₀_le
      _ = 2 ^ (n + k₀) := by rw [add_comm, pow_add]
      _ = 2 ^ t := by rw [hn_eq]
      _ ≤ m := h2t_le
  have h1 : a m ≤ a (C₀ * 2 ^ n) :=
    ha_anti (C₀ * 2 ^ n) m (Nat.mul_pos hC₀ Nat.one_le_two_pow) hC0_le_m
  have h2 : a (C₀ * 2 ^ n) ≤ C * powLog α β (2 ^ n) := hn₀ n hn_ge1
  have h3 : powLog α β (2 ^ n) ≤ Cs * powLog α β (2 ^ (n + k₀)) := hns n hn_ge2
  have h4 : powLog α β (2 ^ (n + k₀)) ≤ c₁⁻¹ * powLog α β m := by
    rw [le_inv_mul_iff₀ hc₁, hn_eq]
    exact (heqv t m hn_ge3 h2t_le hm_lt.le).1
  calc a m ≤ C * powLog α β (2 ^ n) := h1.trans h2
    _ ≤ C * (Cs * powLog α β (2 ^ (n + k₀))) := mul_le_mul_of_nonneg_left h3 hC.le
    _ ≤ C * (Cs * (c₁⁻¹ * powLog α β m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 hCs.le) hC.le
    _ = (C * Cs * c₁⁻¹) * powLog α β m := by ring

theorem asympLe_dyadic_of_antitone {a : ℕ → ℝ} (ha_anti : ∀ m n : ℕ, 1 ≤ m → m ≤ n → a n ≤ a m)
    (α β : ℝ) (hdy : AsympLe (fun n ↦ powLog α β (2 ^ n)) (fun n ↦ a (2 ^ n))) :
    AsympLe (powLog α β) a := by
  obtain ⟨C, hC, n₀, hn₀⟩ := (asympLe_iff _ _).mp hdy
  obtain ⟨c₁, c₂, hc₁, hc₂, heqv⟩ := powLog_dyadic_equiv α β
  obtain ⟨Cs, hCs, ns, hns⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp (powLog_dyadic_shift α β 1)).2
  set n₁ := max (max n₀ ns) 2
  refine (asympLe_iff _ _).mpr ⟨c₂ * Cs * C, by positivity, 2 ^ n₁, fun m hm ↦ ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm
  set n : ℕ := Nat.log 2 m
  have hn_ge : n₁ ≤ n := (Nat.le_log_iff_pow_le one_lt_two hm_pos.ne').mpr hm
  have h2n_le : 2 ^ n ≤ m := Nat.pow_log_le_self 2 hm_pos.ne'
  have hm_lt : m < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self one_lt_two m
  have h1 : powLog α β m ≤ c₂ * powLog α β (2 ^ n) :=
    (heqv n m (by omega) h2n_le hm_lt.le).2
  have h2 : powLog α β (2 ^ n) ≤ Cs * powLog α β (2 ^ (n + 1)) := hns n (by omega)
  have h3 : powLog α β (2 ^ (n + 1)) ≤ C * a (2 ^ (n + 1)) := hn₀ (n + 1) (by omega)
  have h4 : a (2 ^ (n + 1)) ≤ a m := ha_anti m (2 ^ (n + 1)) hm_pos hm_lt.le
  calc powLog α β m ≤ c₂ * powLog α β (2 ^ n) := h1
    _ ≤ c₂ * (Cs * powLog α β (2 ^ (n + 1))) := mul_le_mul_of_nonneg_left h2 hc₂.le
    _ ≤ c₂ * (Cs * (C * a (2 ^ (n + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hCs.le) hc₂.le
    _ ≤ c₂ * (Cs * (C * a m)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h4 hC.le) hCs.le) hc₂.le
    _ = (c₂ * Cs * C) * a m := by ring

theorem quasiGelfandNumber_toReal_antitone {E F : Type*} [AddCommGroup E] [Module ℂ E] [Norm E]
    [AddCommGroup F] [Module ℂ F] [Norm F] {T : E →ₗ[ℂ] F}
    (hT : PaperLib.NormedSpace.quasiOpENorm T < ⊤) :
    ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      (PaperLib.NormedSpace.quasiGelfandNumber T n).toReal ≤
        (PaperLib.NormedSpace.quasiGelfandNumber T m).toReal :=
  fun m _n _ hmn ↦ ENNReal.toReal_mono
    ((PaperLib.NormedSpace.antitone_quasiGelfandNumber T (Nat.zero_le m)).trans_lt
      ((quasiGelfandNumber_zero_eq T).symm ▸ hT)).ne
    (PaperLib.NormedSpace.antitone_quasiGelfandNumber T hmn)

theorem invLayerIndex_bounds (d : ℕ) (_hd : 1 ≤ d) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      1 ≤ invLayerIndex d n ∧
      (n : ℝ) / 2 ≤ (invLayerIndex d n : ℝ) ∧
      (invLayerIndex d n : ℝ) ≤ (n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n ∧
      (n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n - 1 ≤ (invLayerIndex d n : ℝ) ∧
      (invLayerIndex d n : ℝ) ≤ n ∧
      (4 : ℝ) < n := by
  set A : ℝ := ((d - 1 : ℕ) : ℝ) / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (64 * A ^ 2 + 4)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hn_gt : 64 * A ^ 2 + 4 < (n : ℝ) := hn₀.trans_le (by exact_mod_cast hn)
  have hlog_le := Real.log_le_rpow_div
    (by positivity : (0 : ℝ) ≤ n) (by norm_num : (0 : ℝ) < 1 / 2)
  have hle_sqrt : 8 * A ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    simpa [Real.sqrt_sq (by positivity : 0 ≤ 8 * A)] using
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg A] : (8 * A) ^ 2 ≤ (n : ℝ))
  have hsub_le : ((d - 1 : ℕ) : ℝ) * Real.logb 2 n ≤ (n : ℝ) / 2 - 1 := by
    rw [Real.logb, mul_div_left_comm, show ((d - 1 : ℕ) : ℝ) / Real.log 2 = A from rfl]
    have h1 : A * Real.log n ≤ 2 * A * (n : ℝ) ^ (1 / 2 : ℝ) := by
      calc A * Real.log n ≤ A * ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = 2 * A * (n : ℝ) ^ (1 / 2 : ℝ) := by ring
    have hs2 : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = n := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
    have hA_nn : 0 ≤ A := by positivity
    have hs_nn : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
    nlinarith [sq_nonneg ((n : ℝ) ^ (1 / 2 : ℝ) - 4 * A)]
  have hx_nn : 0 ≤ (n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n := by linarith
  have h1_le : 1 ≤ Nat.floor ((n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n) :=
    Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤
      (n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n))
  have hfl := Nat.lt_floor_add_one ((n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n)
  have hlogb_nn : 0 ≤ ((d - 1 : ℕ) : ℝ) * Real.logb 2 n :=
    mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg one_lt_two (by nlinarith [sq_nonneg A]))
  rw [invLayerIndex_def]
  exact ⟨h1_le, by linarith, Nat.floor_le hx_nn, by linarith,
    (Nat.floor_le hx_nn).trans (by linarith), by nlinarith [sq_nonneg A]⟩

theorem rpow_invLayerIndex_asymp (d : ℕ) (hd : 1 ≤ d) (t : ℝ) :
    AsympEq (fun n ↦ (2 : ℝ) ^ (-t * (invLayerIndex d n : ℝ)))
      (fun n ↦ (2 : ℝ) ^ (-t * (n : ℝ)) * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * t)) := by
  obtain ⟨n₀, hn₀⟩ := invLayerIndex_bounds d hd
  have h2_eq : ∀ n : ℕ, n₀ ≤ n →
      (2 : ℝ) ^ (-t * ((n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n)) =
        (2 : ℝ) ^ (-t * (n : ℝ)) * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * t) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by linarith [(hn₀ n hn).2.2.2.2.2]
    rw [mul_sub, Real.rpow_sub two_pos, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
    congr 1
    rw [show -(-t * (((d - 1 : ℕ) : ℝ) * Real.logb 2 n)) =
        Real.logb 2 n * (((d - 1 : ℕ) : ℝ) * t) by ring,
      Real.rpow_mul zero_le_two, Real.rpow_logb two_pos (by norm_num) hn_pos]
  rw [asympEq_iff]
  refine ⟨(asympLe_iff _ _).mpr ⟨(2 : ℝ) ^ |t|, by positivity, n₀, fun n hn ↦ ?_⟩,
    (asympLe_iff _ _).mpr ⟨(2 : ℝ) ^ |t|, by positivity, n₀, fun n hn ↦ ?_⟩⟩
  · obtain ⟨_, _, hL_le, hL_ge, _, _⟩ := hn₀ n hn
    rw [← h2_eq n hn]
    have hdiff : -t * (invLayerIndex d n : ℝ) ≤
        -t * ((n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n) + |t| := by
      have h1 : (invLayerIndex d n : ℝ) - ((n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n) ∈
          Set.Icc (-1 : ℝ) 0 := ⟨by linarith, by linarith⟩
      nlinarith [neg_abs_le t, le_abs_self t]
    calc (2 : ℝ) ^ (-t * (invLayerIndex d n : ℝ))
        ≤ (2 : ℝ) ^ (-t * ((n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n) + |t|) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hdiff
      _ = (2 : ℝ) ^ |t| * (2 : ℝ) ^ (-t * ((n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n)) := by
          rw [Real.rpow_add two_pos]; ring
  · obtain ⟨_, _, hL_le, hL_ge, _, _⟩ := hn₀ n hn
    rw [← h2_eq n hn]
    have hdiff : -t * ((n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n) ≤
        -t * (invLayerIndex d n : ℝ) + |t| := by
      nlinarith [neg_abs_le t, le_abs_self t]
    calc (2 : ℝ) ^ (-t * ((n : ℝ) - ((d - 1 : ℕ) : ℝ) * Real.logb 2 n))
        ≤ (2 : ℝ) ^ (-t * (invLayerIndex d n : ℝ) + |t|) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hdiff
      _ = (2 : ℝ) ^ |t| * (2 : ℝ) ^ (-t * (invLayerIndex d n : ℝ)) := by
          rw [Real.rpow_add two_pos]; ring

theorem invLayerIndex_rpow_asymp (d : ℕ) (hd : 1 ≤ d) (γ : ℝ) :
    AsympEq (fun n ↦ (invLayerIndex d n : ℝ) ^ γ) (fun n ↦ (n : ℝ) ^ γ) := by
  obtain ⟨n₀, hn₀⟩ := invLayerIndex_bounds d hd
  rw [asympEq_iff]
  refine ⟨(asympLe_iff _ _).mpr ⟨(2 : ℝ) ^ |γ|, by positivity, n₀, fun n hn ↦ ?_⟩,
    (asympLe_iff _ _).mpr ⟨(2 : ℝ) ^ |γ|, by positivity, n₀, fun n hn ↦ ?_⟩⟩
  · obtain ⟨hL1, hLn2, _, _, hLn, hn4⟩ := hn₀ n hn
    have hLpos : (0 : ℝ) < invLayerIndex d n := by exact_mod_cast hL1
    have hnpos : (0 : ℝ) < n := by linarith
    by_cases hγ : 0 ≤ γ
    · exact (Real.rpow_le_rpow hLpos.le hLn hγ).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hnpos.le _)
          (Real.one_le_rpow one_le_two (abs_nonneg _)))
    · have hγ_neg : γ ≤ 0 := le_of_not_ge hγ
      calc (invLayerIndex d n : ℝ) ^ γ ≤ ((n : ℝ) / 2) ^ γ :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hLn2 hγ_neg
        _ = (2 : ℝ) ^ (-γ) * (n : ℝ) ^ γ := by
            rw [div_eq_inv_mul, Real.mul_rpow (by positivity) hnpos.le,
              Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
        _ ≤ (2 : ℝ) ^ |γ| * (n : ℝ) ^ γ :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_abs γ)) (by positivity)
  · obtain ⟨hL1, hLn2, _, _, hLn, hn4⟩ := hn₀ n hn
    have hLpos : (0 : ℝ) < invLayerIndex d n := by exact_mod_cast hL1
    have hnpos : (0 : ℝ) < n := by linarith
    by_cases hγ : 0 ≤ γ
    · calc (n : ℝ) ^ γ = (2 : ℝ) ^ γ * ((n : ℝ) / 2) ^ γ := by
            rw [← Real.mul_rpow zero_le_two (by positivity)]; congr 1; ring
        _ ≤ (2 : ℝ) ^ |γ| * (invLayerIndex d n : ℝ) ^ γ :=
            mul_le_mul (Real.rpow_le_rpow_of_exponent_le one_le_two (le_abs_self γ))
              (Real.rpow_le_rpow (by positivity) hLn2 hγ) (by positivity) (by positivity)
    · have hγ_neg : γ ≤ 0 := le_of_not_ge hγ
      exact (Real.rpow_le_rpow_of_nonpos hLpos hLn hγ_neg).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg hLpos.le _)
          (Real.one_le_rpow one_le_two (abs_nonneg _)))

/-! ### 2. Hyperbolic-Layer Disjointness, Operator Norms, and Tail Estimates -/

/-- Distinct hyperbolic layers `hypLayer d j` are pairwise disjoint in `ℤ^d`. -/
theorem pairwiseDisjoint_hypLayer (d : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (hypLayer d) := by
  intro i _ j _ hij
  change Disjoint (hypLayer d i) (hypLayer d j)
  rw [Finset.disjoint_left]; intro k hi hj
  rw [mem_hypLayer] at hi hj
  obtain ⟨mi, hmi_norm, hmi_box⟩ := hi
  obtain ⟨mj, hmj_norm, hmj_box⟩ := hj
  have huniq := (existsUnique_dyadicIntBox d k).unique hmi_box hmj_box
  exact hij (by rw [← hmi_norm, huniq, hmj_norm])

private lemma lp_finset_sum_apply {α ι : Type*} {p : ℝ≥0∞}
    (s : Finset ι) (f : ι → lp (fun _ : α ↦ ℂ) p) (k : α) :
    (∑ j ∈ s, f j) k = ∑ j ∈ s, f j k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

theorem diagOp_sub_sum_hypLayer_apply {d : ℕ} {t : ℝ} {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (hEmb : HasWeightedEmbedding θ η t) (M : ℕ)
    (x : lp (fun _ : Fin d → ℤ ↦ ℂ) θ) (k : Fin d → ℤ) :
    (diagOp d t hθ hη hEmb - ∑ j ∈ Finset.range (M + 1),
      blockDiagOp d t (hypLayer d j) hθ hη) x k =
      if k ∈ hypCross d M then 0 else ((omegaWeight k ^ (-t) : ℝ) : ℂ) * x k := by
  rw [LinearMap.sub_apply, lp.coeFn_sub, Pi.sub_apply, diagOp_apply, LinearMap.sum_apply,
    lp_finset_sum_apply]
  have hsum_ite : ∑ j ∈ Finset.range (M + 1),
      blockDiagOp d t (hypLayer d j) hθ hη x k =
      if k ∈ hypCross d M then ((omegaWeight k ^ (-t) : ℝ) : ℂ) * x k else 0 := by
    by_cases hk : k ∈ hypCross d M
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
      rw [mem_hypCross] at hk
      obtain ⟨j₀, hj₀M, hj₀_mem⟩ := hk
      have hj₀_rng : j₀ ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by
        have hnot : k ∉ hypLayer d j := fun hmem ↦
          Finset.disjoint_left.mp
            (pairwiseDisjoint_hypLayer d (Set.mem_univ j) (Set.mem_univ j₀) hne) hmem hj₀_mem
        rw [blockDiagOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot])
        (fun h ↦ absurd hj₀_rng h), blockDiagOp_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd hj₀_mem h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hnot : k ∉ hypLayer d j := fun hmem ↦
        hk (mem_hypCross.mpr ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), hmem⟩)
      rw [blockDiagOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  rw [hsum_ite]
  split_ifs <;> simp

private theorem lp_ofReal_norm_eq_eLpNorm {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] {p : ℝ≥0∞} (hp0 : 0 < p)
    (y : lp (fun _ : α ↦ ℂ) p) :
    ENNReal.ofReal ‖y‖ = eLpNorm (fun k ↦ ‖y k‖) p Measure.count := by
  by_cases hα : Nonempty α
  · rcases eq_or_ne p ⊤ with rfl | hptop
    · rw [eLpNorm_exponent_top, eLpNormEssSup_count, lp.norm_eq_ciSup]
      · have hb : BddAbove (Set.range fun k : α ↦ ‖y k‖) := (lp.memℓp y).bddAbove
        refine le_antisymm ?_ (iSup_le fun k ↦ by
          rw [Real.eNorm_eq_ofReal (norm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (le_ciSup hb k))
        have hle : ENNReal.ofReal (⨆ k, ‖y k‖) ≤ ⨆ k, ENNReal.ofReal ‖y k‖ := by
          rcases eq_or_lt_of_le (Real.iSup_nonneg fun k : α ↦ norm_nonneg (y k)) with h0 | hpos
          · rw [← h0, ENNReal.ofReal_zero]; exact bot_le
          · by_contra! hlt
            have hne : (⨆ k, ENNReal.ofReal ‖y k‖) ≠ ⊤ :=
              ne_top_of_lt (hlt.trans_le ENNReal.ofReal_lt_top.le)
            have hlt_real : (⨆ k, ENNReal.ofReal ‖y k‖).toReal < ⨆ k, ‖y k‖ :=
              (ENNReal.ofReal_lt_ofReal_iff hpos).mp (by rwa [ENNReal.ofReal_toReal hne])
            have hleM : (⨆ k, ‖y k‖) ≤ (⨆ k, ENNReal.ofReal ‖y k‖).toReal := ciSup_le fun k ↦
              (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
                ((le_iSup (fun m ↦ ENNReal.ofReal ‖y m‖) k).trans (ENNReal.ofReal_toReal hne).ge)
            linarith
        refine hle.trans (iSup_le fun k ↦ ?_)
        rw [← Real.eNorm_eq_ofReal (norm_nonneg (y k))]
        exact le_iSup (fun m ↦ ‖‖y m‖‖ₑ) k
      · exact (measurable_of_countable _).aestronglyMeasurable
    · have hpt : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hptop
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0.ne' hptop
        (measurable_of_countable _).aestronglyMeasurable, lintegral_count]
      simp_rw [Real.eNorm_eq_ofReal (norm_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpt.le]
      have hsum : Summable (fun k : α ↦ ‖y k‖ ^ p.toReal) := (lp.memℓp y).summable hpt
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum,
        ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun k ↦ by positivity) (by positivity)]
      congr 1
      exact lp.norm_eq_tsum_rpow hpt y
  · rw [not_nonempty_iff] at hα
    have hy0 : y = 0 := by ext k; exact (hα.false k).elim
    simp [hy0]

private def finSuppScale (d : ℕ) (s : ℝ) :
    ((Fin d → ℤ) →₀ ℂ) →ₗ[ℂ] ((Fin d → ℤ) →₀ ℂ) where
  toFun c :=
    { support := c.support
      toFun := fun k ↦ ((omegaWeight k ^ s : ℝ) : ℂ) * c k
      mem_support_toFun := fun k ↦ by
        simp [(Real.rpow_pos_of_pos (omegaWeight_pos k) s).ne'] }
  map_add' c₁ c₂ := by ext k; simp [mul_add]
  map_smul' a c := by ext k; simp; ring

private def finSuppToWiener (d : ℕ) (r : ℝ) {θ : ℝ≥0∞} (hθ : 0 < θ) :
    ((Fin d → ℤ) →₀ ℂ) →ₗ[ℂ] WeightedWienerSpace d r θ :=
  (trigToWiener d r hθ).comp (finSuppScale d (-r))

private lemma coeffMap_finSuppToWiener_wg (d : ℕ) (r : ℝ) {θ : ℝ≥0∞} (hθ : 0 < θ)
    (c : (Fin d → ℤ) →₀ ℂ) :
    WeightedWienerSpace.coeffMap d r hθ (finSuppToWiener d r hθ c) =
      lpOfFinsupp (Fin d → ℤ) θ c := by
  ext k
  rw [WeightedWienerSpace.coeffMap_apply, finSuppToWiener, LinearMap.comp_apply,
    trigToWiener_toLpOne, WeightedWienerSpace.mFourierCoeff_ae_eq
      (ContinuousMap.coeFn_toLp (p := 1) (μ := volume) (𝕜 := ℂ) _),
    mFourierCoeff_trigToCont, finSuppScale, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.coe_mk,
    lpOfFinsupp_apply]
  have h1 : ((omegaWeight k ^ r : ℝ) : ℂ) * (((omegaWeight k ^ (-r) : ℝ) : ℂ) * c k) =
      ((omegaWeight k ^ r * omegaWeight k ^ (-r) : ℝ) : ℂ) * c k := by push_cast; ring
  rw [h1, ← Real.rpow_add (omegaWeight_pos k), add_neg_cancel, Real.rpow_zero]
  simp

private lemma norm_finSuppToWiener_wg (d : ℕ) (r : ℝ) {θ : ℝ≥0∞} (hθ : 0 < θ)
    (c : (Fin d → ℤ) →₀ ℂ) :
    ‖finSuppToWiener d r hθ c‖ = ‖lpOfFinsupp (Fin d → ℤ) θ c‖ := by
  rw [← WeightedWienerSpace.norm_coeffMap hθ, coeffMap_finSuppToWiener_wg]

private lemma lp_norm_trunc_le_wg {α : Type*} [DecidableEq α] {θ : ℝ≥0∞} (hθ : 0 < θ)
    (F : Finset α) (x : lp (fun _ : α ↦ ℂ) θ) :
    ‖lpOfFinsupp α θ (truncFinsupp F ⇑x)‖ ≤ ‖x‖ := by
  have hqn := lp_isQuasiNorm α hθ
  by_cases hα : Nonempty α
  · have hpt (k : α) : ‖lpOfFinsupp α θ (truncFinsupp F ⇑x) k‖ ≤ ‖x k‖ := by
      rw [lpOfFinsupp_apply, truncFinsupp_apply]; split_ifs <;> simp
    by_cases htop : θ = ⊤
    · subst htop; rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup]
      exact ciSup_le fun k ↦
        (hpt k).trans ((lp.norm_apply_le_norm (by simp) x k).trans_eq (lp.norm_eq_ciSup x))
    · have hpt_pos : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' htop
      refine (Real.rpow_le_rpow_iff (hqn.norm_nonneg _) (hqn.norm_nonneg _) hpt_pos).mp ?_
      rw [lp.norm_rpow_eq_tsum hpt_pos, lp.norm_rpow_eq_tsum hpt_pos]
      exact Summable.tsum_le_tsum (fun k ↦ Real.rpow_le_rpow (norm_nonneg _) (hpt k) hpt_pos.le)
        ((lp.memℓp _).summable hpt_pos) ((lp.memℓp _).summable hpt_pos)
  · rw [not_nonempty_iff] at hα
    have h1 : lpOfFinsupp α θ (truncFinsupp F ⇑x) = 0 := by ext k; exact (hα.false k).elim
    rw [h1, hqn.norm_zero]; exact hqn.norm_nonneg x

theorem quasiOpENorm_diagOp_sub_hypCross_le {d : ℕ} {r s : ℝ} {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (hEmb_em : HasWeightedEmbedding θ η ((r + s) - s))
    (hEmb0 : HasWeightedEmbedding θ η (r - 0)) (M : ℕ) :
    PaperLib.NormedSpace.quasiOpENorm (diagOp d (r - 0) hθ hη hEmb0 -
        ∑ j ∈ Finset.range (M + 1), blockDiagOp d (r - 0) (hypLayer d j) hθ hη) ≤
      eBestTrigApprox (embedSpace d hθ hη hEmb_em) (trigToWiener d s hη)
        (hypCross d M : Set (Fin d → ℤ)) := by
  let hEmb0' : HasWeightedEmbedding θ η (r - 0) := hEmb0
  have hshift := eBestTrigApprox_wiener_shift_eq hθ hη hEmb_em hEmb0' (hypCross d M)
  rw [hshift, eLpNorm_wiener_tail_eq hθ hη hEmb0' (hypCross d M)]
  rw [PaperLib.NormedSpace.quasiOpENorm_def]
  refine iSup_le fun x ↦ ?_
  set R := diagOp d (r - 0) hθ hη hEmb0 -
    ∑ j ∈ Finset.range (M + 1), blockDiagOp d (r - 0) (hypLayer d j) hθ hη
  have hnorm_eq : ENNReal.ofReal ‖R x.1‖ = eLpNorm (fun k : Fin d → ℤ ↦
      if k ∈ hypCross d M then 0 else omegaWeight k ^ (-r) * ‖x.1 k‖) η Measure.count := by
    rw [lp_ofReal_norm_eq_eLpNorm hη]
    refine eLpNorm_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only [R]
    rw [diagOp_sub_sum_hypLayer_apply hθ hη hEmb0 M x.1 k]
    split_ifs with hk
    · simp
    · rw [sub_zero, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _)]
  rw [hnorm_eq, eLpNorm_count_eq_iSup_finset _ (fun k ↦ by
    split_ifs with hk
    · exact le_rfl
    · exact mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _)) hη]
  refine iSup_le fun F ↦ ?_
  let fF : WeightedWienerSpace d r θ := finSuppToWiener d r hθ (truncFinsupp F ⇑x.1)
  have hfF_le : ‖fF‖ ≤ 1 := by
    dsimp only [fF]; rw [norm_finSuppToWiener_wg]
    exact (lp_norm_trunc_le_wg hθ F x.1).trans x.2
  refine le_iSup_of_le ⟨fF, hfF_le⟩ ?_
  refine eLpNorm_mono (measurable_of_countable _).aestronglyMeasurable fun k ↦ ?_
  have hcoeff : UnitAddTorus.mFourierCoeff fF.toLpOne k =
      if k ∈ F then ((omegaWeight k ^ (-r) : ℝ) : ℂ) * x.1 k else 0 := by
    have hcm := congrArg (fun u : lp (fun _ : Fin d → ℤ ↦ ℂ) θ ↦ u k)
      (coeffMap_finSuppToWiener_wg d r hθ (truncFinsupp F ⇑x.1))
    rw [WeightedWienerSpace.coeffMap_apply, lpOfFinsupp_apply, truncFinsupp_apply] at hcm
    have hmul := congrArg (fun z : ℂ ↦ ((omegaWeight k ^ (-r) : ℝ) : ℂ) * z) hcm
    dsimp only at hmul
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (omegaWeight_pos k), neg_add_cancel,
      Real.rpow_zero, Complex.ofReal_one, one_mul] at hmul
    rw [hmul]; split_ifs <;> simp
  rw [hcoeff]
  by_cases hkF : k ∈ F <;> by_cases hkQ : k ∈ hypCross d M
  · simp [hkF, hkQ]
  · simp [hkF, hkQ, Real.rpow_zero, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _)]
  · simp [hkF, hkQ]
  · simp [hkF, hkQ]

theorem quasiGelfandNumber_lpFiniteId_eq_zero_of_le (N m : ℕ) {p q : ℝ≥0∞}
    (hm : N ≤ m) :
    PaperLib.NormedSpace.quasiGelfandNumber (PaperLib.NormedSpace.lpFiniteId ℂ N p q) m = 0 := by
  refine quasiGelfandNumber_eq_zero_of_rank_range_le _ (lp.norm_zero) ?_
  let coeLM : lp (fun _ : Fin N ↦ ℂ) q →ₗ[ℂ] (Fin N → ℂ) :=
    ⟨⟨fun x ↦ ⇑x, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hcoe_inj : Function.Injective coeLM := fun _ _ h ↦ by ext k; exact congrFun h k
  calc Module.rank ℂ (LinearMap.range (PaperLib.NormedSpace.lpFiniteId ℂ N p q))
      ≤ Module.rank ℂ (lp (fun _ : Fin N ↦ ℂ) q) := Submodule.rank_le _
    _ ≤ Module.rank ℂ (Fin N → ℂ) := LinearMap.rank_le_of_injective coeLM hcoe_inj
    _ = N := by simp
    _ ≤ m := by exact_mod_cast hm

private theorem lp_linearMapOfLE_norm_le (α : Type*) {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q)
    (x : lp (fun _ : α ↦ ℂ) p) :
    ‖lp.linearMapOfLE ℂ (fun _ : α ↦ ℂ) hpq x‖ ≤ ‖x‖ := by
  rcases eq_or_ne p ⊤ with rfl | hptop
  · obtain rfl : q = ⊤ := top_le_iff.mp hpq
    rfl
  · rcases eq_or_ne q ⊤ with rfl | hqtop
    · rw [lp.norm_eq_ciSup]
      exact lp.norm_le_of_forall_le (lp.norm_nonneg' x) fun k ↦ by
        simpa using lp.norm_apply_le_norm hp.ne' x k
    · have hppt : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hptop
      have hqpt : 0 < q.toReal := ENNReal.toReal_pos (lt_of_lt_of_le hp hpq).ne' hqtop
      have hle_real : p.toReal ≤ q.toReal := ENNReal.toReal_mono hqtop hpq
      exact lp.norm_le_of_tsum_le hqpt (lp.norm_nonneg' x) <| by
        rcases eq_or_lt_of_le (lp.norm_nonneg' x) with hx0 | hxp
        · have hx0' : x = 0 := lp.norm_eq_zero_iff.mp hx0.symm
          simp [hx0', Real.zero_rpow hqpt.ne']
        · have hsum_div : ∑' k : α, (‖x k‖ / ‖x‖) ^ q.toReal ≤
              ∑' k : α, (‖x k‖ / ‖x‖) ^ p.toReal := by
            have hs_p : Summable (fun k : α ↦ (‖x k‖ / ‖x‖) ^ p.toReal) :=
              ((lp.memℓp x).summable hppt).div_const (‖x‖ ^ p.toReal) |>.congr fun k ↦ by
                rw [Real.div_rpow (norm_nonneg _) hxp.le]
            have hpt_le (k : α) : (‖x k‖ / ‖x‖) ^ q.toReal ≤ (‖x k‖ / ‖x‖) ^ p.toReal :=
              Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (norm_nonneg _) hxp.le)
                ((div_le_one hxp).mpr (lp.norm_apply_le_norm hp.ne' x k)) hppt.le hle_real
            exact Summable.tsum_le_tsum hpt_le
              (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt_le hs_p) hs_p
          have heq1 : ∑' k : α, (‖x k‖ / ‖x‖) ^ p.toReal = 1 := by
            simp_rw [Real.div_rpow (norm_nonneg _) hxp.le, div_eq_mul_inv, tsum_mul_right]
            rw [← div_eq_mul_inv, ← lp.norm_rpow_eq_tsum hppt x,
              div_self (Real.rpow_pos_of_pos hxp _).ne']
          rw [heq1] at hsum_div
          have hmul : (∑' k : α, (‖x k‖ / ‖x‖) ^ q.toReal) =
              (∑' k : α, ‖x k‖ ^ q.toReal) / ‖x‖ ^ q.toReal := by
            simp_rw [Real.div_rpow (norm_nonneg _) hxp.le, div_eq_mul_inv, tsum_mul_right]
          rw [hmul] at hsum_div
          exact (div_le_one (Real.rpow_pos_of_pos hxp _)).mp hsum_div

theorem quasiOpENorm_lpFiniteId_le_one (N : ℕ) {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) :
    PaperLib.NormedSpace.quasiOpENorm (PaperLib.NormedSpace.lpFiniteId ℂ N p q) ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  refine PaperLib.NormedSpace.quasiOpENorm_le_of_forall fun x hx ↦ ?_
  have hEq : PaperLib.NormedSpace.lpFiniteId ℂ N p q x =
      lp.linearMapOfLE ℂ (fun _ : Fin N ↦ ℂ) hpq x := by
    ext k; simp [PaperLib.NormedSpace.lpFiniteId_apply]
  rw [hEq]
  exact (lp_linearMapOfLE_norm_le (Fin N) hp hpq x).trans hx

theorem quasiOpENorm_diagOp_zero_le_one (d : ℕ) {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q)
    (hEmb : HasWeightedEmbedding p q 0) :
    PaperLib.NormedSpace.quasiOpENorm (diagOp d 0 hp (lt_of_lt_of_le hp hpq) hEmb) ≤ 1 := by
  rw [← ENNReal.ofReal_one]
  refine PaperLib.NormedSpace.quasiOpENorm_le_of_forall fun x hx ↦ ?_
  have hEq : diagOp d 0 hp (lt_of_lt_of_le hp hpq) hEmb x =
      lp.linearMapOfLE ℂ (fun _ : Fin d → ℤ ↦ ℂ) hpq x := by
    ext k; simp [diagOp_apply]
  rw [hEq]
  exact (lp_linearMapOfLE_norm_le (Fin d → ℤ) hp hpq x).trans hx

theorem invExponent_le_of_le {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) :
    PaperLib.NormedSpace.invExponent q ≤ PaperLib.NormedSpace.invExponent p := by
  have hnn (x : ℝ≥0∞) : 0 ≤ PaperLib.NormedSpace.invExponent x := by
    rw [PaperLib.NormedSpace.invExponent_def]; split_ifs <;> positivity
  rcases eq_or_ne q ⊤ with rfl | hqtop
  · rw [PaperLib.NormedSpace.invExponent_top]; exact hnn p
  · have hptop : p ≠ ⊤ := (lt_of_le_of_lt hpq (lt_top_iff_ne_top.mpr hqtop)).ne
    have hpt : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hptop
    rw [PaperLib.NormedSpace.invExponent_of_ne_top hptop,
      PaperLib.NormedSpace.invExponent_of_ne_top hqtop]
    exact one_div_le_one_div_of_le hpt (ENNReal.toReal_mono hqtop hpq)

theorem blockDiagOp_hypLayer_quasiGelfandNumber_zero {d : ℕ} {t : ℝ} {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (j : ℕ) :
    PaperLib.NormedSpace.quasiGelfandNumber (blockDiagOp d t (hypLayer d j) hθ hη) (layerCard d j) =
      0 := by
  have hle := quasiGelfandNumber_blockDiagOp_le (hypLayer d j) hθ hη
    (M_S := (2 : ℝ) ^ (-t * ((j : ℝ) - d)) + (2 : ℝ) ^ (-t * (j : ℝ))) (by positivity)
    (fun k hk ↦ by
      obtain ⟨hlow, hhigh⟩ := omegaWeight_mem_hypLayer_bounds hk
      rcases le_or_gt 0 (-t) with ht | ht
      · refine (Real.rpow_le_rpow (omegaWeight_nonneg k) hhigh ht).trans ?_
        rw [← Real.rpow_mul zero_le_two, mul_comm (j : ℝ)]
        exact le_add_of_nonneg_left (by positivity)
      · refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos two_pos _) hlow ht.le).trans ?_
        rw [← Real.rpow_mul zero_le_two, mul_comm ((j : ℝ) - d)]
        exact le_add_of_nonneg_right (by positivity)) (layerCard d j)
  rw [card_hypLayer, quasiGelfandNumber_lpFiniteId_eq_zero_of_le (layerCard d j) (layerCard d j)
    le_rfl, mul_zero] at hle
  exact le_antisymm hle bot_le

theorem quasiOpENorm_diagOp_lt_top (d : ℕ) (t : ℝ) {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (hEmb : HasWeightedEmbedding θ η t) :
    PaperLib.NormedSpace.quasiOpENorm (diagOp d t hθ hη hEmb) < ⊤ := by
  obtain ⟨C, _, hC⟩ := exists_diagOp_bound d t hθ hη hEmb
  exact (PaperLib.NormedSpace.quasiOpENorm_le_of_forall fun x hx ↦
    (hC x).trans (mul_le_of_le_one_right (by positivity) hx)).trans_lt ENNReal.ofReal_lt_top

theorem quasiGelfandNumber_embedSpace_toReal_antitone (d : ℕ) {r s : ℝ} (hs : 0 ≤ s) {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (hEmb : HasWeightedEmbedding θ η (r - s)) :
    ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) n).toReal ≤
        (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) m).toReal := by
  intro m n hm hmn
  rw [quasiGelfandNumber_embedSpace_eq d hθ hη hs hEmb,
    quasiGelfandNumber_embedSpace_eq d hθ hη hs hEmb]
  exact quasiGelfandNumber_toReal_antitone
    (quasiOpENorm_diagOp_lt_top d (r - s) hθ hη hEmb) m n hm hmn

/-! ### 3. Main Gelfand-Number Asymptotics (`thm:gel_th>eta`, `thm:gel_2<th<eta`) -/

/-- **Theorem `thm:gel_th>eta`**: for `0 < η ≤ θ ≤ ∞`, `s ≥ 0`, and `r > 1/η - 1/θ`,
`c_m(id : A^{r+s}_θ(𝕋^d) → A^s_η(𝕋^d)) ≍ m^{-(r - 1/η + 1/θ)} (log m)^{(d - 1) r}`. -/
theorem quasiGelfandNumber_wiener_ge_eta {d : ℕ} (hd : 1 ≤ d) {r s : ℝ} (hs : 0 ≤ s)
    {θ η : ℝ≥0∞} (hθ : 0 < θ) (hη : 0 < η) (hηθ : η ≤ θ)
    (hr : PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ < r) :
    let hEmb : HasWeightedEmbedding θ η ((r + s) - s) := by
      rw [hasWeightedEmbedding_iff, add_sub_cancel_right]
      rcases eq_or_lt_of_le hηθ with rfl | hlt
      · exact Or.inl ⟨le_rfl, by simpa using hr.le⟩
      · exact Or.inr ⟨hlt, hr⟩
    AsympEq
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) m).toReal)
      (fun m ↦ (m : ℝ) ^ (-(r - PaperLib.NormedSpace.invExponent η +
        PaperLib.NormedSpace.invExponent θ)) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
  intro hEmb
  have hEmb0 : HasWeightedEmbedding θ η (r - 0) := by convert hEmb using 1; ring
  have hinv_diff : 0 ≤ PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ := by
    rw [sub_nonneg]; exact invExponent_le_of_le hη hηθ
  have hr_pos : 0 < r := lt_of_le_of_lt hinv_diff hr
  set α : ℝ := r - PaperLib.NormedSpace.invExponent η + PaperLib.NormedSpace.invExponent θ
  set β : ℝ := ((d - 1 : ℕ) : ℝ) * r
  have hpow_eq : (fun m : ℕ ↦ (m : ℝ) ^ (-α) * (Real.log m) ^ β) = powLog α β := rfl
  rw [hpow_eq, asympEq_iff]
  have hanti := quasiGelfandNumber_embedSpace_toReal_antitone d hs hθ hη hEmb
  -- Upper bound via hyperbolic cross truncation at `L(n)`
  have hupper : AsympLe
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) m).toReal)
      (powLog α β) := by
    have hL_asymp := (invLayerIndex_asymp d hd).1
    obtain ⟨cL, hcL, nL, hLcard⟩ := (asympLe_iff _ _).mp ((asympEq_iff _ _).mp hL_asymp).1
    obtain ⟨C₀, hC₀_ge, hC₀_val⟩ : ∃ C₀ : ℕ, 1 ≤ C₀ ∧ 2 * cL ≤ C₀ :=
      ⟨max (Nat.ceil (2 * cL)) 1, le_max_right _ _,
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)⟩
    refine asympLe_of_antitone_dyadic hanti hC₀_ge α β ?_
    have htail_asymp := ((asympEq_iff _ _).mp
      (eBestTrigApprox_wiener_hypCross_asymp hd hθ hη hs (r := r) (s := s) (by
        rw [max_eq_right hinv_diff]; exact hr))).1
    obtain ⟨Ct, hCt, nt, hnt⟩ := (asympLe_iff _ _).mp htail_asymp
    obtain ⟨n₀, hn₀⟩ := invLayerIndex_bounds d hd
    have hp := lpSubaddExp_pos hη
    have hpow_r := ((asympEq_iff _ _).mp (rpow_invLayerIndex_asymp d hd α)).1
    obtain ⟨Cr, hCr, nr, hnr⟩ := (asympLe_iff _ _).mp hpow_r
    have hpow_g := ((asympEq_iff _ _).mp
      (invLayerIndex_rpow_asymp d hd ((PaperLib.NormedSpace.invExponent η -
        PaperLib.NormedSpace.invExponent θ) *
        ((d - 1 : ℕ) : ℝ)))).1
    obtain ⟨Cg, hCg, ng, hng⟩ := (asympLe_iff _ _).mp hpow_g
    set N₀ := max (max nL (2 * nt)) (max n₀ (max nr (max ng 2)))
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine (asympLe_iff _ _).mpr
      ⟨Ct * Cr * Cg * (Real.log 2) ^ (-β), by positivity, N₀, fun n hn ↦ ?_⟩
    have hnL : nL ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hnt' : 2 * nt ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn₀' : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnr' : nr ≤ n := le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    have hng' : ng ≤ n := le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
    set L := invLayerIndex d n
    have hL_ge : nt ≤ L := by
      have h1 : (n : ℝ) / 2 ≤ L := (hn₀ n hn₀').2.1
      have h2 : (2 * nt : ℝ) ≤ n := by exact_mod_cast hnt'
      exact_mod_cast (by linarith : (nt : ℝ) ≤ L)
    have hm_sum : ∑ j ∈ Finset.range (L + 1), layerCard d j ≤ C₀ * 2 ^ n := by
      have hs1 := sum_layerCard_le d L hd
      have hs2 := hLcard n hnL
      have hreal : (∑ j ∈ Finset.range (L + 1), layerCard d j : ℝ) ≤ (C₀ * 2 ^ n : ℝ) := by
        calc (∑ j ∈ Finset.range (L + 1), layerCard d j : ℝ)
            ≤ 2 * (layerCard d L : ℝ) := by exact_mod_cast hs1
          _ ≤ 2 * (cL * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hs2 zero_le_two
          _ = (2 * cL) * (2 : ℝ) ^ n := by ring
          _ ≤ (C₀ : ℝ) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hC₀_val (by positivity)
      exact_mod_cast hreal
    have hgn_le : PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (C₀ * 2 ^ n) ≤
        eBestTrigApprox (embedSpace d hθ hη hEmb) (trigToWiener d s hη)
          (hypCross d L : Set (Fin d → ℤ)) := by
      rw [quasiGelfandNumber_embedSpace_eq d hθ hη hs hEmb]
      refine (PaperLib.NormedSpace.antitone_quasiGelfandNumber _ hm_sum).trans ?_
      have hdiag_eq : diagOp d ((r + s) - s) hθ hη hEmb =
          (∑ j ∈ Finset.range (L + 1), blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) +
            (diagOp d ((r + s) - s) hθ hη hEmb -
              ∑ j ∈ Finset.range (L + 1), blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) :=
        (add_sub_cancel _ _).symm
      have hq_pow := quasiGelfandNumber_sum_add_tail_le hp
        (by simp : ‖(0 : lp (fun _ : Fin d → ℤ ↦ ℂ) η)‖ = 0)
        (fun x ↦ (lp_isQuasiNorm _ hη).norm_nonneg x) (lp_norm_add_rpow_le _ hη)
        (Finset.range (L + 1)) (fun j ↦ blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη)
        (diagOp d ((r + s) - s) hθ hη hEmb -
          ∑ j ∈ Finset.range (L + 1), blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη)
        (fun j ↦ layerCard d j)
      rw [← hdiag_eq] at hq_pow
      have hsum0 : ∑ j ∈ Finset.range (L + 1),
          PaperLib.NormedSpace.quasiGelfandNumber
            (blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) (layerCard d j) ^
            lpSubaddExp η = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [blockDiagOp_hypLayer_quasiGelfandNumber_zero hθ hη j, ENNReal.zero_rpow_of_pos hp]
      rw [hsum0, zero_add, ENNReal.rpow_le_rpow_iff hp] at hq_pow
      refine hq_pow.trans ?_
      have hEmb_r : diagOp d ((r + s) - s) hθ hη hEmb = diagOp d (r - 0) hθ hη hEmb0 := by
        ext x k; simp [diagOp_apply]
      have hblk_r : (∑ j ∈ Finset.range (L + 1),
          blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) =
          ∑ j ∈ Finset.range (L + 1), blockDiagOp d (r - 0) (hypLayer d j) hθ hη :=
        Finset.sum_congr rfl fun j _ ↦ by ext x k; simp [blockDiagOp_apply]
      rw [hEmb_r, hblk_r]
      exact quasiOpENorm_diagOp_sub_hypCross_le hθ hη hEmb hEmb0 L
    have htail_nt := hnt L hL_ge
    have hlt_top : eBestTrigApprox (embedSpace d hθ hη hEmb) (trigToWiener d s hη)
        (hypCross d L : Set (Fin d → ℤ)) < ⊤ := by
      obtain ⟨C_e, hCe, hbe⟩ := exists_embedSpace_bound d hθ hη hEmb
      rw [eBestTrigApprox_def]
      refine (iSup_le (a := ENNReal.ofReal C_e) fun f ↦
        iInf_le_of_le ⟨0, by simp⟩ ?_).trans_lt ENNReal.ofReal_lt_top
      rw [map_zero, sub_zero]
      exact ENNReal.ofReal_le_ofReal ((hbe f.1).trans (mul_le_of_le_one_right hCe.le f.2))
    have hgn_real :
        (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (C₀ * 2 ^ n)).toReal ≤
        (eBestTrigApprox (embedSpace d hθ hη hEmb) (trigToWiener d s hη)
          (hypCross d L : Set (Fin d → ℤ))).toReal :=
      ENNReal.toReal_mono hlt_top.ne hgn_le
    have htail_sim : (eBestTrigApprox (embedSpace d hθ hη hEmb) (trigToWiener d s hη)
        (hypCross d L : Set (Fin d → ℤ))).toReal ≤
        Ct * ((2 : ℝ) ^ (-α * (L : ℝ)) *
          (L : ℝ) ^ ((PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ) *
            ((d - 1 : ℕ) : ℝ))) := by
      rcases eq_or_lt_of_le hηθ with rfl | hlt
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h)] at htail_nt
        refine htail_nt.trans_eq (congrArg (Ct * ·) ?_)
        have h0 : PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent η = 0 :=
          sub_self _
        rw [h0, zero_mul, Real.rpow_zero, mul_one]; congr 1; simp [α]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt.not_ge)] at htail_nt
        refine htail_nt.trans_eq (congrArg (Ct * ·) ?_)
        congr 1; congr 1; simp [α]; ring
    have h2L : (2 : ℝ) ^ (-α * (L : ℝ)) ≤
        Cr * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * α)) :=
      hnr n hnr'
    have hLg : (L : ℝ) ^ ((PaperLib.NormedSpace.invExponent η -
      PaperLib.NormedSpace.invExponent θ) *
          ((d - 1 : ℕ) : ℝ)) ≤
        Cg * (n : ℝ) ^ ((PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ) *
          ((d - 1 : ℕ) : ℝ)) :=
      hng n hng'
    have hlog2n : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hpow2_eq : ((2 ^ n : ℕ) : ℝ) ^ (-α) = (2 : ℝ) ^ (-α * (n : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 n, ← Real.rpow_mul zero_le_two,
        mul_comm]
    have hn_pos : (0 : ℝ) < n := by
      have : (4 : ℝ) < n := (hn₀ n hn₀').2.2.2.2.2
      linarith
    have hL_pow_eq : (2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * α) *
        (n : ℝ) ^ ((PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ) *
          ((d - 1 : ℕ) : ℝ)) =
        ((2 ^ n : ℕ) : ℝ) ^ (-α) * (n : ℝ) ^ β := by
      rw [hpow2_eq, mul_assoc, ← Real.rpow_add hn_pos]
      congr 2; simp only [α, β]; ring
    have hn_log : (n : ℝ) ^ β = (Real.log 2) ^ (-β) * (Real.log ((2 ^ n : ℕ) : ℝ)) ^ β := by
      rw [hlog2n, Real.mul_rpow hn_pos.le hlog2_pos.le, mul_left_comm,
        ← Real.rpow_add hlog2_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    calc (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (C₀ * 2 ^ n)).toReal
        ≤ Ct * ((2 : ℝ) ^ (-α * (L : ℝ)) *
            (L : ℝ) ^ ((PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ) *
              ((d - 1 : ℕ) : ℝ))) := hgn_real.trans htail_sim
      _ ≤ Ct * ((Cr * ((2 : ℝ) ^ (-α * (n : ℝ)) * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * α))) *
            (Cg * (n : ℝ) ^ ((PaperLib.NormedSpace.invExponent η -
              PaperLib.NormedSpace.invExponent θ) *
              ((d - 1 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h2L hLg (by positivity) (by positivity)) hCt.le
      _ = (Ct * Cr * Cg) * (((2 ^ n : ℕ) : ℝ) ^ (-α) * (n : ℝ) ^ β) := by
          rw [← hL_pow_eq]; ring
      _ = (Ct * Cr * Cg * (Real.log 2) ^ (-β)) * powLog α β (2 ^ n) := by
          rw [hn_log]; dsimp only [powLog]; ring
  -- Lower bound via single hyperbolic layer `L(n) + c_d` and `lem:gel_rev`
  have hlower : AsympLe (powLog α β)
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) m).toReal) := by
    refine asympLe_dyadic_of_antitone hanti α β ?_
    obtain ⟨c_d, n_cd, hcd⟩ := (invLayerIndex_asymp d hd).2
    obtain ⟨n₀, hn₀⟩ := invLayerIndex_bounds d hd
    have hpow_r := ((asympEq_iff _ _).mp (rpow_invLayerIndex_asymp d hd r)).2
    obtain ⟨Cr, hCr, nr, hnr⟩ := (asympLe_iff _ _).mp hpow_r
    set n₁ := max (max n_cd n₀) (max nr 2)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine (asympLe_iff _ _).mpr ⟨Cr * (2 : ℝ) ^ (r * ((c_d + 1 : ℕ) : ℝ)) * (Real.log 2) ^ β,
        by positivity, n₁, fun n hn ↦ ?_⟩
    have hncd : n_cd ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn₀' : n₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hnr' : nr ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    set J := invLayerIndex d n + c_d
    set N := layerCard d J
    have hN_ge : 2 * 2 ^ n ≤ N := by
      have := hcd n hncd
      rwa [pow_succ'] at this
    have hm_lt_N : 2 ^ n < N := by
      have hpos : 0 < 2 ^ n := Nat.one_le_two_pow
      linarith
    have hc_S : ∀ k ∈ hypLayer d J,
        (2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) ≤ omegaWeight k ^ (-(r - 0)) :=
      fun k hk ↦ by
        obtain ⟨_, hhigh⟩ := omegaWeight_mem_hypLayer_bounds hk
        have h := Real.rpow_le_rpow_of_nonpos (omegaWeight_pos k) hhigh (neg_nonpos.mpr hr_pos.le)
        rw [← Real.rpow_mul zero_le_two, mul_comm (J : ℝ)] at h
        have hstep : (2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-r * (J : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          push_cast; nlinarith
        simpa using hstep.trans h
    have hblk_le := quasiGelfandNumber_lpFiniteId_le_diagOp (hypLayer d J) hθ hη hEmb0
      (c_S := (2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ))) (by positivity) hc_S (2 ^ n)
    rw [card_hypLayer, quasiGelfandNumber_lpFiniteId_rev N (2 ^ n) hη hηθ hm_lt_N,
      ← ENNReal.ofReal_mul (by positivity)] at hblk_le
    have hdiag_eq : PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (2 ^ n) =
        PaperLib.NormedSpace.quasiGelfandNumber (diagOp d (r - 0) hθ hη hEmb0) (2 ^ n) := by
      rw [quasiGelfandNumber_embedSpace_eq d hθ hη hs hEmb]
      congr 1; ext x k; simp [diagOp_apply]
    have hlt_top : PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (2 ^ n) ≠
      ⊤ := by
      rw [hdiag_eq]
      exact ((PaperLib.NormedSpace.antitone_quasiGelfandNumber _ (Nat.zero_le _)).trans_lt
        ((quasiGelfandNumber_zero_eq (diagOp d (r - 0) hθ hη hEmb0)).symm ▸
          quasiOpENorm_diagOp_lt_top d (r - 0) hθ hη hEmb0)).ne
    have hreal_le : (2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) *
        ((N - 2 ^ n : ℕ) : ℝ) ^ (PaperLib.NormedSpace.invExponent η -
          PaperLib.NormedSpace.invExponent θ) ≤
        (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (2 ^ n)).toReal := by
      rw [hdiag_eq]
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
        (hblk_le.trans (ENNReal.ofReal_toReal (by rwa [← hdiag_eq])).ge)
    have hNm_ge : (2 ^ n : ℝ) ≤ ((N - 2 ^ n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.le_sub_of_add_le (by linarith : 2 ^ n + 2 ^ n ≤ N))
    have hrev_ge : ((2 ^ n : ℕ) : ℝ) ^ (PaperLib.NormedSpace.invExponent η -
      PaperLib.NormedSpace.invExponent θ) ≤
        ((N - 2 ^ n : ℕ) : ℝ) ^ (PaperLib.NormedSpace.invExponent η -
          PaperLib.NormedSpace.invExponent θ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hNm_ge) hinv_diff
    have h2J_eq : (2 : ℝ) ^ (-r * (invLayerIndex d n : ℝ)) =
        (2 : ℝ) ^ (r * ((c_d + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) := by
      have hJ : ((J + 1 : ℕ) : ℝ) = (invLayerIndex d n : ℝ) + ((c_d + 1 : ℕ) : ℝ) := by
        dsimp [J]; push_cast; ring
      rw [← Real.rpow_add two_pos]; congr 1; rw [hJ]; ring
    have hnr_le := hnr n hnr'
    have hlog2n : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hn_pos : (0 : ℝ) < n := by
      have : (4 : ℝ) < n := (hn₀ n hn₀').2.2.2.2.2
      linarith
    have hpow2_eq : ((2 ^ n : ℕ) : ℝ) ^ (-r) = (2 : ℝ) ^ (-r * (n : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 n, ← Real.rpow_mul zero_le_two,
        mul_comm]
    calc powLog α β (2 ^ n)
        = ((2 ^ n : ℕ) : ℝ) ^ (-r) *
            ((2 ^ n : ℕ) : ℝ) ^ (PaperLib.NormedSpace.invExponent η -
              PaperLib.NormedSpace.invExponent θ) *
            ((n : ℝ) ^ β * (Real.log 2) ^ β) := by
          dsimp only [powLog]
          rw [hlog2n, Real.mul_rpow hn_pos.le hlog2_pos.le,
            ← Real.rpow_add (by exact_mod_cast (pow_pos zero_lt_two n) :
              (0 : ℝ) < ((2 ^ n : ℕ) : ℝ))]
          congr 2; simp only [α]; ring
      _ = ((2 : ℝ) ^ (-r * (n : ℝ)) * (n : ℝ) ^ β) *
            ((2 ^ n : ℕ) : ℝ) ^ (PaperLib.NormedSpace.invExponent η -
              PaperLib.NormedSpace.invExponent θ) *
            (Real.log 2) ^ β := by
          rw [hpow2_eq]; ring
      _ ≤ (Cr * (2 : ℝ) ^ (-r * (invLayerIndex d n : ℝ))) *
            ((N - 2 ^ n : ℕ) : ℝ) ^ (PaperLib.NormedSpace.invExponent η -
              PaperLib.NormedSpace.invExponent θ) *
            (Real.log 2) ^ β := by gcongr
      _ = (Cr * (2 : ℝ) ^ (r * ((c_d + 1 : ℕ) : ℝ)) * (Real.log 2) ^ β) *
            ((2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) *
              ((N - 2 ^ n : ℕ) : ℝ) ^ (PaperLib.NormedSpace.invExponent η -
                PaperLib.NormedSpace.invExponent θ)) := by
          rw [h2J_eq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hreal_le (by positivity)
  exact ⟨hupper, hlower⟩

/-- **Theorem `thm:gel_2<th<eta`**: for `2 ≤ θ ≤ η ≤ ∞`, `s ≥ 0`, and `r > 0`,
`c_m(id : A^{r+s}_θ(𝕋^d) → A^s_η(𝕋^d)) ≍ m^{-r} (log m)^{(d - 1) r}`. -/
theorem quasiGelfandNumber_wiener_two_le {d : ℕ} (hd : 1 ≤ d) {r s : ℝ} (hs : 0 ≤ s)
    (hr : 0 < r) {θ η : ℝ≥0∞} (h2θ : 2 ≤ θ) (hθη : θ ≤ η) :
    let hEmb : HasWeightedEmbedding θ η ((r + s) - s) := by
      rw [hasWeightedEmbedding_iff, add_sub_cancel_right]
      exact Or.inl ⟨hθη, hr.le⟩
    AsympEq
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber
        (embedSpace d (lt_of_lt_of_le (by norm_num) h2θ)
          (lt_of_lt_of_le (lt_of_lt_of_le (by norm_num) h2θ) hθη) hEmb) m).toReal)
      (fun m ↦ (m : ℝ) ^ (-r) * (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
  intro hEmb
  have hθ : 0 < θ := lt_of_lt_of_le (by norm_num) h2θ
  have hη : 0 < η := lt_of_lt_of_le hθ hθη
  have h2η : 2 ≤ η := le_trans h2θ hθη
  have hEmb0 : HasWeightedEmbedding θ η (r - 0) := by convert hEmb using 1; ring
  set β : ℝ := ((d - 1 : ℕ) : ℝ) * r
  have hpow_eq : (fun m : ℕ ↦ (m : ℝ) ^ (-r) * (Real.log m) ^ β) = powLog r β := rfl
  rw [hpow_eq, asympEq_iff]
  have hanti := quasiGelfandNumber_embedSpace_toReal_antitone d hs hθ hη hEmb
  -- Upper bound via hyperbolic cross truncation at `L(n)`
  have hupper : AsympLe
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) m).toReal)
      (powLog r β) := by
    have hL_asymp := (invLayerIndex_asymp d hd).1
    obtain ⟨cL, hcL, nL, hLcard⟩ := (asympLe_iff _ _).mp ((asympEq_iff _ _).mp hL_asymp).1
    obtain ⟨C₀, hC₀_ge, hC₀_val⟩ : ∃ C₀ : ℕ, 1 ≤ C₀ ∧ 2 * cL ≤ C₀ :=
      ⟨max (Nat.ceil (2 * cL)) 1, le_max_right _ _,
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)⟩
    refine asympLe_of_antitone_dyadic hanti hC₀_ge r β ?_
    have hr_tail : max 0 (PaperLib.NormedSpace.invExponent η -
      PaperLib.NormedSpace.invExponent θ) < r := by
      have hsub : PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ ≤ 0 :=
        sub_nonpos.mpr (invExponent_le_of_le hθ hθη)
      simpa [max_eq_left hsub] using hr
    have htail_asymp := ((asympEq_iff _ _).mp
      (eBestTrigApprox_wiener_hypCross_asymp hd hθ hη hs (r := r) (s := s) hr_tail)).1
    obtain ⟨Ct, hCt, nt, hnt⟩ := (asympLe_iff _ _).mp htail_asymp
    obtain ⟨n₀, hn₀⟩ := invLayerIndex_bounds d hd
    have hp := lpSubaddExp_pos hη
    have hpow_r := ((asympEq_iff _ _).mp (rpow_invLayerIndex_asymp d hd r)).1
    obtain ⟨Cr, hCr, nr, hnr⟩ := (asympLe_iff _ _).mp hpow_r
    set N₀ := max (max nL (2 * nt)) (max n₀ (max nr 2))
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine (asympLe_iff _ _).mpr ⟨Ct * Cr * (Real.log 2) ^ (-β), by positivity, N₀, fun n hn ↦ ?_⟩
    have hnL : nL ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hnt' : 2 * nt ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn₀' : n₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnr' : nr ≤ n := le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    set L := invLayerIndex d n
    have hL_ge : nt ≤ L := by
      have h1 : (n : ℝ) / 2 ≤ L := (hn₀ n hn₀').2.1
      have h2 : (2 * nt : ℝ) ≤ n := by exact_mod_cast hnt'
      exact_mod_cast (by linarith : (nt : ℝ) ≤ L)
    have hm_sum : ∑ j ∈ Finset.range (L + 1), layerCard d j ≤ C₀ * 2 ^ n := by
      have hs1 := sum_layerCard_le d L hd
      have hs2 := hLcard n hnL
      have hreal : (∑ j ∈ Finset.range (L + 1), layerCard d j : ℝ) ≤ (C₀ * 2 ^ n : ℝ) := by
        calc (∑ j ∈ Finset.range (L + 1), layerCard d j : ℝ)
            ≤ 2 * (layerCard d L : ℝ) := by exact_mod_cast hs1
          _ ≤ 2 * (cL * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hs2 zero_le_two
          _ = (2 * cL) * (2 : ℝ) ^ n := by ring
          _ ≤ (C₀ : ℝ) * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hC₀_val (by positivity)
      exact_mod_cast hreal
    have hgn_le : PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (C₀ * 2 ^ n) ≤
        eBestTrigApprox (embedSpace d hθ hη hEmb) (trigToWiener d s hη)
          (hypCross d L : Set (Fin d → ℤ)) := by
      rw [quasiGelfandNumber_embedSpace_eq d hθ hη hs hEmb]
      refine (PaperLib.NormedSpace.antitone_quasiGelfandNumber _ hm_sum).trans ?_
      have hdiag_eq : diagOp d ((r + s) - s) hθ hη hEmb =
          (∑ j ∈ Finset.range (L + 1), blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) +
            (diagOp d ((r + s) - s) hθ hη hEmb -
              ∑ j ∈ Finset.range (L + 1), blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) :=
        (add_sub_cancel _ _).symm
      have hq_pow := quasiGelfandNumber_sum_add_tail_le hp
        (by simp : ‖(0 : lp (fun _ : Fin d → ℤ ↦ ℂ) η)‖ = 0)
        (fun x ↦ (lp_isQuasiNorm _ hη).norm_nonneg x) (lp_norm_add_rpow_le _ hη)
        (Finset.range (L + 1)) (fun j ↦ blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη)
        (diagOp d ((r + s) - s) hθ hη hEmb -
          ∑ j ∈ Finset.range (L + 1), blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη)
        (fun j ↦ layerCard d j)
      rw [← hdiag_eq] at hq_pow
      have hsum0 : ∑ j ∈ Finset.range (L + 1),
          PaperLib.NormedSpace.quasiGelfandNumber
            (blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) (layerCard d j) ^
            lpSubaddExp η = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          rw [blockDiagOp_hypLayer_quasiGelfandNumber_zero hθ hη j, ENNReal.zero_rpow_of_pos hp]
      rw [hsum0, zero_add, ENNReal.rpow_le_rpow_iff hp] at hq_pow
      refine hq_pow.trans ?_
      have hEmb_r : diagOp d ((r + s) - s) hθ hη hEmb = diagOp d (r - 0) hθ hη hEmb0 := by
        ext x k; simp [diagOp_apply]
      have hblk_r : (∑ j ∈ Finset.range (L + 1),
          blockDiagOp d ((r + s) - s) (hypLayer d j) hθ hη) =
          ∑ j ∈ Finset.range (L + 1), blockDiagOp d (r - 0) (hypLayer d j) hθ hη :=
        Finset.sum_congr rfl fun j _ ↦ by ext x k; simp [blockDiagOp_apply]
      rw [hEmb_r, hblk_r]
      exact quasiOpENorm_diagOp_sub_hypCross_le hθ hη hEmb hEmb0 L
    have hlt_top : eBestTrigApprox (embedSpace d hθ hη hEmb) (trigToWiener d s hη)
        (hypCross d L : Set (Fin d → ℤ)) < ⊤ := by
      obtain ⟨C_e, hCe, hbe⟩ := exists_embedSpace_bound d hθ hη hEmb
      rw [eBestTrigApprox_def]
      refine (iSup_le (a := ENNReal.ofReal C_e) fun f ↦
        iInf_le_of_le ⟨0, by simp⟩ ?_).trans_lt ENNReal.ofReal_lt_top
      rw [map_zero, sub_zero]
      exact ENNReal.ofReal_le_ofReal ((hbe f.1).trans (mul_le_of_le_one_right hCe.le f.2))
    have hgn_real :
        (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (C₀ * 2 ^ n)).toReal ≤
        (eBestTrigApprox (embedSpace d hθ hη hEmb) (trigToWiener d s hη)
          (hypCross d L : Set (Fin d → ℤ))).toReal :=
      ENNReal.toReal_mono hlt_top.ne hgn_le
    have htail_nt := hnt L hL_ge
    have htail_le : (eBestTrigApprox (embedSpace d hθ hη hEmb) (trigToWiener d s hη)
        (hypCross d L : Set (Fin d → ℤ))).toReal ≤ Ct * (2 : ℝ) ^ (-r * (L : ℝ)) := by
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hθη h)] at htail_nt
      simpa [mul_comm] using htail_nt
    have h2L : (2 : ℝ) ^ (-r * (L : ℝ)) ≤
        Cr * ((2 : ℝ) ^ (-r * (n : ℝ)) * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * r)) :=
      hnr n hnr'
    have hlog2n : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hpow2_eq : ((2 ^ n : ℕ) : ℝ) ^ (-r) = (2 : ℝ) ^ (-r * (n : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 n, ← Real.rpow_mul zero_le_two,
        mul_comm]
    have hn_log : (n : ℝ) ^ β = (Real.log 2) ^ (-β) * (Real.log ((2 ^ n : ℕ) : ℝ)) ^ β := by
      have hn_pos : (0 : ℝ) < n := by
        have : (4 : ℝ) < n := (hn₀ n hn₀').2.2.2.2.2
        linarith
      rw [hlog2n, Real.mul_rpow hn_pos.le hlog2_pos.le, mul_left_comm,
        ← Real.rpow_add hlog2_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    calc (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (C₀ * 2 ^ n)).toReal
        ≤ Ct * (2 : ℝ) ^ (-r * (L : ℝ)) := hgn_real.trans htail_le
      _ ≤ Ct * (Cr * ((2 : ℝ) ^ (-r * (n : ℝ)) * (n : ℝ) ^ β)) :=
          mul_le_mul_of_nonneg_left h2L hCt.le
      _ = (Ct * Cr * (Real.log 2) ^ (-β)) * powLog r β (2 ^ n) := by
          rw [← hpow2_eq, hn_log]; dsimp only [powLog]; ring
  -- Lower bound via `ℓ_2^{N} → ℓ_η^{N}` on `hypLayer d (L(n) + c_d)` and `lem:gel_1<p<2`
  have hlower : AsympLe (powLog r β)
      (fun m ↦ (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) m).toReal) := by
    refine asympLe_dyadic_of_antitone hanti r β ?_
    obtain ⟨c₁, _c₂, hc₁, _hc₂, hvyb⟩ :=
      vybiral_lpFiniteId_ge_two_bounds (p := 2) (q := η) one_lt_two le_rfl h2η
    obtain ⟨c_d, n_cd, hcd⟩ := (invLayerIndex_asymp d hd).2
    obtain ⟨n₀, hn₀⟩ := invLayerIndex_bounds d hd
    have hpow_r := ((asympEq_iff _ _).mp (rpow_invLayerIndex_asymp d hd r)).2
    obtain ⟨Cr, hCr, nr, hnr⟩ := (asympLe_iff _ _).mp hpow_r
    set n₁ := max (max n_cd n₀) (max nr 2)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hc_sqrt_pos : 0 < c₁ * Real.sqrt (1 / 2) :=
      mul_pos hc₁ (Real.sqrt_pos.mpr (by norm_num))
    refine (asympLe_iff _ _).mpr
      ⟨Cr * (2 : ℝ) ^ (r * ((c_d + 1 : ℕ) : ℝ)) * (Real.log 2) ^ β *
          (c₁ * Real.sqrt (1 / 2))⁻¹,
        by positivity, n₁, fun n hn ↦ ?_⟩
    have hncd : n_cd ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn₀' : n₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hnr' : nr ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    set J := invLayerIndex d n + c_d
    set N := layerCard d J
    have hN_ge : 2 * 2 ^ n ≤ N := by
      have := hcd n hncd
      rwa [pow_succ'] at this
    have hm_lt_N : 2 ^ n < N := by
      have hpos : 0 < 2 ^ n := Nat.one_le_two_pow
      linarith
    have hm_ge1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hvyb_n := (hvyb N (2 ^ n) hm_ge1 hm_lt_N).1
    have h2N : ((2 ^ n : ℕ) : ℝ) ≤ (N : ℝ) / 2 := by
      have : 2 * ((2 ^ n : ℕ) : ℝ) ≤ N := by exact_mod_cast hN_ge
      linarith
    have hmin_eq :
        min 1 ((N : ℝ) ^ (1 - 1 / (2 : ℝ)) * ((2 ^ n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) = 1 := by
      rw [min_eq_left]
      have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast pow_pos zero_lt_two n
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast (lt_trans hm_ge1 hm_lt_N)
      calc (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow one_le_two (by norm_num)
        _ ≤ ((N : ℝ) / ((2 ^ n : ℕ) : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by
              rw [le_div_iff₀ h2n_pos]; exact_mod_cast hN_ge) (by norm_num)
        _ = (N : ℝ) ^ (1 - 1 / (2 : ℝ)) * ((2 ^ n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [div_eq_mul_inv, Real.mul_rpow hN_pos.le (inv_nonneg.mpr h2n_pos.le),
              Real.inv_rpow h2n_pos.le, ← Real.rpow_neg h2n_pos.le]
            congr 1; norm_num
    have hsqrt_ge : Real.sqrt (1 / 2) ≤ Real.sqrt (1 - ((2 ^ n : ℕ) : ℝ) / N) := by
      refine Real.sqrt_le_sqrt ?_
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast (lt_trans hm_ge1 hm_lt_N)
      have hdiv : ((2 ^ n : ℕ) : ℝ) / N ≤ 1 / 2 := (div_le_iff₀ hN_pos).mpr (by linarith)
      linarith
    have hrhs_ge : c₁ * Real.sqrt (1 / 2) ≤
        c₁ * max ((N : ℝ) ^ (PaperLib.NormedSpace.invExponent η - 1 / (2 : ℝ)))
          (min 1 ((N : ℝ) ^ (1 - 1 / (2 : ℝ)) * ((2 ^ n : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) *
            Real.sqrt (1 - ((2 ^ n : ℕ) : ℝ) / N)) := by
      refine mul_le_mul_of_nonneg_left ?_ hc₁.le
      refine le_trans ?_ (le_max_right _ _)
      rw [hmin_eq, one_mul]
      exact hsqrt_ge
    have h2θ' : ENNReal.ofReal 2 ≤ θ := by simpa using h2θ
    have hcomp : PaperLib.NormedSpace.quasiGelfandNumber
          (PaperLib.NormedSpace.lpFiniteId ℂ N (ENNReal.ofReal 2) η) (2 ^ n) ≤
        PaperLib.NormedSpace.quasiGelfandNumber (PaperLib.NormedSpace.lpFiniteId ℂ N θ η) (2 ^ n)
          := by
      have hfac : PaperLib.NormedSpace.lpFiniteId ℂ N (ENNReal.ofReal 2) η =
          (PaperLib.NormedSpace.lpFiniteId ℂ N θ η).comp
            (PaperLib.NormedSpace.lpFiniteId ℂ N (ENNReal.ofReal 2) θ) := by
        ext x k; simp [PaperLib.NormedSpace.lpFiniteId_apply]
      have hlt_R :
          PaperLib.NormedSpace.quasiGelfandNumber (PaperLib.NormedSpace.lpFiniteId ℂ N θ η)
            (2 ^ n) < ⊤ :=
        (PaperLib.NormedSpace.antitone_quasiGelfandNumber _ (Nat.zero_le _)).trans_lt
          ((quasiGelfandNumber_zero_eq (PaperLib.NormedSpace.lpFiniteId ℂ N θ η)).symm ▸
            ((quasiOpENorm_lpFiniteId_le_one N hθ hθη).trans_lt ENNReal.one_lt_top))
      have hlt_S :
          PaperLib.NormedSpace.quasiOpENorm
            (PaperLib.NormedSpace.lpFiniteId ℂ N (ENNReal.ofReal 2) θ) < ⊤ :=
        (quasiOpENorm_lpFiniteId_le_one N (by norm_num) h2θ').trans_lt ENNReal.one_lt_top
      rw [hfac]
      refine (quasiGelfandNumber_comp_le_right (lp_isQuasiNorm _ hθ) (lp_isQuasiNorm _ hη)
        _ _ (2 ^ n) hlt_R hlt_S).trans ?_
      exact mul_le_of_le_one_right bot_le (quasiOpENorm_lpFiniteId_le_one N (by norm_num) h2θ')
    have hc_S : ∀ k ∈ hypLayer d J,
        (2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) ≤ omegaWeight k ^ (-(r - 0)) :=
      fun k hk ↦ by
        obtain ⟨_, hhigh⟩ := omegaWeight_mem_hypLayer_bounds hk
        have h := Real.rpow_le_rpow_of_nonpos (omegaWeight_pos k) hhigh (neg_nonpos.mpr hr.le)
        rw [← Real.rpow_mul zero_le_two, mul_comm (J : ℝ)] at h
        have hstep :
            (2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-r * (J : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          push_cast; nlinarith
        simpa using hstep.trans h
    have hblk_le := quasiGelfandNumber_lpFiniteId_le_diagOp (hypLayer d J) hθ hη hEmb0
      (c_S := (2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ))) (by positivity) hc_S (2 ^ n)
    rw [card_hypLayer] at hblk_le
    have hlow_en :
        ENNReal.ofReal ((2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) * (c₁ * Real.sqrt (1 / 2))) ≤
          PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (2 ^ n) := by
      have hdiag_eq : PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (2 ^ n) =
          PaperLib.NormedSpace.quasiGelfandNumber (diagOp d (r - 0) hθ hη hEmb0) (2 ^ n) := by
        rw [quasiGelfandNumber_embedSpace_eq d hθ hη hs hEmb]
        congr 1; ext x k; simp [diagOp_apply]
      rw [hdiag_eq, ENNReal.ofReal_mul (by positivity)]
      have h1 : ENNReal.ofReal (2 ^ (-r * ((J + 1 : ℕ) : ℝ))) *
            ENNReal.ofReal (c₁ * Real.sqrt (1 / 2)) ≤
          ENNReal.ofReal (2 ^ (-r * ((J + 1 : ℕ) : ℝ))) *
            PaperLib.NormedSpace.quasiGelfandNumber
              (PaperLib.NormedSpace.lpFiniteId ℂ N (ENNReal.ofReal 2) η) (2 ^ n) := by
        gcongr
        exact (ENNReal.ofReal_le_ofReal hrhs_ge).trans hvyb_n
      have h2 : ENNReal.ofReal (2 ^ (-r * ((J + 1 : ℕ) : ℝ))) *
            PaperLib.NormedSpace.quasiGelfandNumber
              (PaperLib.NormedSpace.lpFiniteId ℂ N (ENNReal.ofReal 2) η) (2 ^ n) ≤
          ENNReal.ofReal (2 ^ (-r * ((J + 1 : ℕ) : ℝ))) *
            PaperLib.NormedSpace.quasiGelfandNumber (PaperLib.NormedSpace.lpFiniteId ℂ N θ η)
              (2 ^ n) := by
        gcongr
      exact h1.trans (h2.trans hblk_le)
    have hreal_le : (2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) * (c₁ * Real.sqrt (1 / 2)) ≤
        (PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (2 ^ n)).toReal := by
      have hne_top :
          PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) (2 ^ n) ≠ ⊤ := by
        rw [quasiGelfandNumber_embedSpace_eq d hθ hη hs hEmb]
        exact ((PaperLib.NormedSpace.antitone_quasiGelfandNumber _ (Nat.zero_le _)).trans_lt
          ((quasiGelfandNumber_zero_eq (diagOp d ((r + s) - s) hθ hη hEmb)).symm ▸
            quasiOpENorm_diagOp_lt_top d ((r + s) - s) hθ hη hEmb)).ne
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
        (hlow_en.trans (ENNReal.ofReal_toReal hne_top).ge)
    have h2J_eq : (2 : ℝ) ^ (-r * (invLayerIndex d n : ℝ)) =
        (2 : ℝ) ^ (r * ((c_d + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) := by
      have hJ : ((J + 1 : ℕ) : ℝ) = (invLayerIndex d n : ℝ) + ((c_d + 1 : ℕ) : ℝ) := by
        dsimp [J]; push_cast; ring
      rw [← Real.rpow_add two_pos]; congr 1; rw [hJ]; ring
    have hnr_le := hnr n hnr'
    have hlog2n : Real.log ((2 ^ n : ℕ) : ℝ) = (n : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have hn_pos : (0 : ℝ) < n := by
      have : (4 : ℝ) < n := (hn₀ n hn₀').2.2.2.2.2
      linarith
    have hpow2_eq : ((2 ^ n : ℕ) : ℝ) ^ (-r) = (2 : ℝ) ^ (-r * (n : ℝ)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 n, ← Real.rpow_mul zero_le_two,
        mul_comm]
    calc powLog r β (2 ^ n)
        = ((2 : ℝ) ^ (-r * (n : ℝ)) * (n : ℝ) ^ β) * (Real.log 2) ^ β := by
          dsimp only [powLog]
          rw [hpow2_eq, hlog2n, Real.mul_rpow hn_pos.le hlog2_pos.le]; ring
      _ ≤ (Cr * (2 : ℝ) ^ (-r * (invLayerIndex d n : ℝ))) * (Real.log 2) ^ β := by gcongr
      _ = (Cr * (2 : ℝ) ^ (r * ((c_d + 1 : ℕ) : ℝ)) * (Real.log 2) ^ β *
            (c₁ * Real.sqrt (1 / 2))⁻¹) *
            ((2 : ℝ) ^ (-r * ((J + 1 : ℕ) : ℝ)) * (c₁ * Real.sqrt (1 / 2))) := by
          rw [h2J_eq]
          field_simp [hc_sqrt_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hreal_le (by positivity)
  exact ⟨hupper, hlower⟩

end Papers.arxiv_2611_12558
