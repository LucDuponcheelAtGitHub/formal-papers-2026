module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Alekseev, "Spectral Structure of the
   Mixed Hessian of the Dispersionless Toda $τ$-Function", arXiv:2603.23424 (v2),
   https://arxiv.org/abs/2603.23424. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23424.EntrywiseLogTail

/-!
# Entrywise Initial and Middle Harmonic Bounds

This module proves the middle-range logarithmic envelope (`mid_harm_bound`) and the initial-range
exponential-gap bound (`initPart_bound`) for Lemma `\ref{lem:entrywise-log}`
(`appendices/app-rankone.tex`) in Oleg Alekseev, *Spectral Structure of the Mixed Hessian of the
Dispersionless Toda $\tau$-Function* (`arXiv:2603.23424v2`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2603_23424

noncomputable section

theorem spikeCoeffProd_fac {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) (β : ℝ) (j₁ j₂ : ℕ) :
    (blockIndex s q j₁ : ℝ) * MVal s ^ blockIndex s q j₁ *
        (blockIndex s q j₂ : ℝ) * MVal s ^ blockIndex s q j₂ /
        (Real.sqrt ((blockIndex s q j₁ : ℝ) * blockIndex s q j₂) *
          blockWeight s q β j₁ * blockWeight s q β j₂) =
      (2 * Real.pi * ((s : ℝ) - 1) / (s : ℝ)) *
        (weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂) := by
  have hs_pos : (0 : ℝ) < s := by positivity
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs; linarith
  have hp1 : 1 ≤ blockIndex s q j₁ := blockIndex_pos s hq j₁
  have hp2 : 1 ≤ blockIndex s q j₂ := blockIndex_pos s hq j₂
  have hA1 := raneyAmp_def s (blockIndex s q j₁)
  have hA2 := raneyAmp_def s (blockIndex s q j₂)
  have hpi_sq : Real.sqrt (2 * Real.pi * (s : ℝ) * ((s : ℝ) - 1)) ^ 2 =
      2 * Real.pi * (s : ℝ) * ((s : ℝ) - 1) := Real.sq_sqrt (by positivity)
  have hw1 := blockWeight_ne_zero hs hq β j₁
  have hw2 := blockWeight_ne_zero hs hq β j₂
  have hsqrt1 : Real.sqrt (blockIndex s q j₁ : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hp1)
  have hsqrt2 : Real.sqrt (blockIndex s q j₂ : ℝ) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hp2)
  have hpi_ne : Real.sqrt (2 * Real.pi * (s : ℝ) * ((s : ℝ) - 1)) ≠ 0 := by positivity
  rw [weightedSpikeVecCoeff_def, weightedSpikeVecCoeff_def, spikeAmp_def, spikeAmp_def,
    hA1, hA2, Real.sqrt_mul (Nat.cast_nonneg _)]
  field_simp [hw1, hw2, hsqrt1, hsqrt2, hpi_ne, hs_pos.ne']
  rw [hpi_sq]
  ring

theorem mid_harm_bound {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} :
    ∃ C_mh > 0, ∀ {ζ : ℝ}, 0 ≤ ζ → ζ ≤ zetaC s →
      ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ →
        (∑ m ∈ Finset.Ico (2 * blockIndex s q j₂) (logCutoff s q j₂),
            gramTerm s q β ζ j₁ j₂ m) +
          (∑ m ∈ Finset.range (logCutoff s q j₂), mainLogTerm s q β ζ j₁ j₂ m) ≤
          C_mh * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ *
            (1 + Real.log (blockIndex s q j₂ : ℝ)) := by
  obtain ⟨CU, hCU, _, hCU_bd⟩ := raneyCoeff_uniform_bound hs
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs; linarith
  have hs_pos : (0 : ℝ) < s := by positivity
  let α_s : ℝ := 2 * Real.pi * ((s : ℝ) - 1) / (s : ℝ)
  let K_mid : ℝ := ((s + 1 : ℝ) ^ 2) * CU ^ 2 * α_s
  let C_mh : ℝ := (K_mid + 1) * (1 + Real.log 2 + 2)
  refine ⟨C_mh, by positivity, fun {ζ} hζ0 hζ {j₁ j₂} _h12 ↦ ?_⟩
  let p₁ := blockIndex s q j₁
  let p₂ := blockIndex s q j₂
  let Δ := j₂ - j₁
  let N₀ := logCutoff s q j₂
  have hzc : 0 < zetaC s := zetaC_pos hs
  have hp1 : 1 ≤ p₁ := blockIndex_pos s hq j₁
  have hp2 : 1 ≤ p₂ := blockIndex_pos s hq j₂
  have ⟨hη0, hη1⟩ := eta_nonneg_le_one hs hζ0 hζ
  have hd1 := weightedSpikeVecCoeff_pos hs hq β j₁
  have hd2 := weightedSpikeVecCoeff_pos hs hq β j₂
  let d12 : ℝ := weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂
  have hd12_fac := spikeCoeffProd_fac hs hq β j₁ j₂
  have hmid_term : ∀ m ∈ Finset.Ico (2 * p₂) N₀,
      gramTerm s q β ζ j₁ j₂ m ≤ K_mid * d12 / ((m + 1 : ℕ) : ℝ) := by
    intro m hm
    have hm_ge : 2 * p₂ ≤ m := (Finset.mem_Ico.mp hm).1
    have hr1 := hCU_bd p₁ (m + Δ) hp1
    have hr2 := hCU_bd p₂ m hp2
    have hr1_nn : (0 : ℝ) ≤ raneyCoeff s (p₁ : ℤ) (m + Δ) := by
      exact_mod_cast raneyCoeff_natCast_nonneg s p₁ (m + Δ)
    have hr2_nn : (0 : ℝ) ≤ raneyCoeff s (p₂ : ℤ) m := by
      exact_mod_cast raneyCoeff_natCast_nonneg s p₂ m
    have hp2m : ((p₂ + s * m : ℕ) : ℝ) ≤ (s + 1 : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      have : (p₂ : ℝ) ≤ m := by exact_mod_cast (by omega : p₂ ≤ m)
      push_cast; nlinarith
    have hm_den_pos : (0 : ℝ) < ((1 + m : ℕ) : ℝ) := by positivity
    have h1m_le : ((1 + m : ℕ) : ℝ) ≤ ((1 + (m + Δ) : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 + m ≤ 1 + (m + Δ))
    have hpow_le : ((1 + (m + Δ) : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) ≤
        ((1 + m : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring,
        Real.rpow_neg (by positivity), Real.rpow_neg hm_den_pos.le]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hm_den_pos.le h1m_le (by norm_num))
    have hrpow_sq : ((1 + m : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) *
        ((1 + m : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) =
        1 / ((m + 1 : ℕ) : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_add hm_den_pos,
        show (-(3 : ℝ) / 2 + -(3 : ℝ) / 2) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hm_den_pos.le, Real.rpow_natCast, show 1 + m = m + 1 by omega, one_div]
    have hη_le : (zetaC s)⁻¹ ^ (m + Δ) * (zetaC s)⁻¹ ^ m * ζ ^ (2 * m + Δ) ≤ 1 := by
      rw [inv_zetaC_mul_zeta_pow s ζ m Δ]
      have h1 : (ζ / zetaC s) ^ Δ ≤ 1 := pow_le_one₀ hη0 hη1
      have h2 : ((ζ / zetaC s) ^ 2) ^ m ≤ 1 := pow_le_one₀ (sq_nonneg _) (by nlinarith)
      nlinarith [pow_nonneg hη0 Δ, pow_nonneg (sq_nonneg (ζ / zetaC s)) m]
    have hw1 := (blockWeight_pos hs hq β j₁).le
    have hw2 := (blockWeight_pos hs hq β j₂).le
    have hden : 0 ≤ Real.sqrt ((p₁ : ℝ) * p₂) * blockWeight s q β j₁ * blockWeight s q β j₂ :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hw1) hw2
    rw [gramTerm_def]
    calc
      ((p₂ + s * m : ℕ) : ℝ) ^ 2 /
          (Real.sqrt ((p₁ : ℝ) * p₂) * blockWeight s q β j₁ * blockWeight s q β j₂) *
          (raneyCoeff s (p₁ : ℤ) (m + Δ) : ℝ) * (raneyCoeff s (p₂ : ℤ) m : ℝ) *
          ζ ^ (2 * m + Δ)
        ≤ ((s + 1 : ℝ) * ((m + 1 : ℕ) : ℝ)) ^ 2 /
            (Real.sqrt ((p₁ : ℝ) * p₂) * blockWeight s q β j₁ * blockWeight s q β j₂) *
            (CU * p₁ * MVal s ^ p₁ * (zetaC s)⁻¹ ^ (m + Δ) *
              ((1 + (m + Δ) : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) *
            (CU * p₂ * MVal s ^ p₂ * (zetaC s)⁻¹ ^ m *
              ((1 + m : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) * ζ ^ (2 * m + Δ) := by
            have := (inv_pos.mpr hzc).le
            have := (MVal_pos hs).le
            have hpow_nn : 0 ≤ ζ ^ (2 * m + Δ) := pow_nonneg hζ0 _
            gcongr
      _ = ((s + 1 : ℝ) ^ 2 * CU ^ 2 *
            ((p₁ : ℝ) * MVal s ^ p₁ * (p₂ : ℝ) * MVal s ^ p₂ /
              (Real.sqrt ((p₁ : ℝ) * p₂) * blockWeight s q β j₁ * blockWeight s q β j₂))) *
            ((m + 1 : ℕ) : ℝ) ^ 2 *
            (((1 + (m + Δ) : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) *
              ((1 + m : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) *
            ((zetaC s)⁻¹ ^ (m + Δ) * (zetaC s)⁻¹ ^ m * ζ ^ (2 * m + Δ)) := by ring
      _ ≤ K_mid * d12 * ((m + 1 : ℕ) : ℝ) ^ 2 *
            (((1 + m : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) * ((1 + m : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) * 1 := by
            have hd12_fac' : (p₁ : ℝ) * MVal s ^ p₁ * (p₂ : ℝ) * MVal s ^ p₂ /
                (Real.sqrt ((p₁ : ℝ) * p₂) * blockWeight s q β j₁ * blockWeight s q β j₂) =
                α_s * d12 := hd12_fac
            rw [hd12_fac']
            have hKm : (s + 1 : ℝ) ^ 2 * CU ^ 2 * (α_s * d12) = K_mid * d12 := by
              dsimp only [K_mid]; ring
            rw [hKm]
            have hcoef_nn : 0 ≤ K_mid * d12 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
              have : 0 ≤ d12 := mul_nonneg hd1.le hd2.le; positivity
            exact mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow_le (by positivity)) hcoef_nn)
              hη_le (by positivity) (by positivity)
      _ = K_mid * d12 / ((m + 1 : ℕ) : ℝ) := by
            rw [hrpow_sq, mul_one]
            have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hm1_ne]
  have hharm_term : ∀ m ∈ Finset.range N₀,
      mainLogTerm s q β ζ j₁ j₂ m ≤ d12 / ((m + 1 : ℕ) : ℝ) := fun m _ ↦ by
    rw [mainLogTerm_def]
    have h1 : (ζ / zetaC s) ^ Δ ≤ 1 := pow_le_one₀ hη0 hη1
    have h2 : ((ζ / zetaC s) ^ 2) ^ m ≤ 1 := pow_le_one₀ (sq_nonneg _) (by nlinarith)
    have h0 : 0 ≤ d12 := mul_nonneg hd1.le hd2.le
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc
      d12 * (ζ / zetaC s) ^ Δ * ((ζ / zetaC s) ^ 2) ^ m ≤ d12 * 1 * 1 := by gcongr
      _ = d12 := by ring
  have hN_ge1 : 1 ≤ N₀ := le_trans (by norm_num) (two_le_logCutoff hq j₂)
  have hsum_harm := harmonic_sum_le hN_ge1
  have hlogN : 1 + Real.log (N₀ : ℝ) ≤ (1 + Real.log 2 + 2) * (1 + Real.log (p₂ : ℝ)) := by
    have hN_le : N₀ ≤ 2 * p₂ ^ 2 := by
      dsimp only [N₀]
      rw [logCutoff_def]
      exact max_le (by nlinarith [hp2]) (by nlinarith)
    have hN_le_r : (N₀ : ℝ) ≤ 2 * (p₂ : ℝ) ^ 2 := by exact_mod_cast hN_le
    have hlog_le : Real.log (N₀ : ℝ) ≤ Real.log (2 * (p₂ : ℝ) ^ 2) :=
      Real.log_le_log (by positivity) hN_le_r
    have hlog_eq : Real.log (2 * (p₂ : ℝ) ^ 2) = Real.log 2 + 2 * Real.log (p₂ : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
    have hp2_ge1 : (1 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast hp2
    have hlogp_nn : 0 ≤ Real.log (p₂ : ℝ) := Real.log_nonneg hp2_ge1
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  have hS1 : ∑ m ∈ Finset.Ico (2 * p₂) N₀, gramTerm s q β ζ j₁ j₂ m ≤
      K_mid * d12 * (1 + Real.log (N₀ : ℝ)) := by
    calc
      ∑ m ∈ Finset.Ico (2 * p₂) N₀, gramTerm s q β ζ j₁ j₂ m
        ≤ ∑ m ∈ Finset.Ico (2 * p₂) N₀, K_mid * d12 / ((m + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum hmid_term
      _ ≤ ∑ m ∈ Finset.range N₀, K_mid * d12 / ((m + 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun _ _ _ ↦ by
            have : 0 ≤ d12 := mul_nonneg hd1.le hd2.le; positivity)
          exact Finset.mem_range.mpr (Finset.mem_Ico.mp hm).2
      _ = K_mid * d12 * ∑ m ∈ Finset.range N₀, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ K_mid * d12 * (1 + Real.log (N₀ : ℝ)) := by
          have : 0 ≤ d12 := mul_nonneg hd1.le hd2.le; gcongr
  have hS2 : ∑ m ∈ Finset.range N₀, mainLogTerm s q β ζ j₁ j₂ m ≤
      d12 * (1 + Real.log (N₀ : ℝ)) := by
    calc
      ∑ m ∈ Finset.range N₀, mainLogTerm s q β ζ j₁ j₂ m
        ≤ ∑ m ∈ Finset.range N₀, d12 / ((m + 1 : ℕ) : ℝ) := Finset.sum_le_sum hharm_term
      _ = d12 * ∑ m ∈ Finset.range N₀, (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ d12 * (1 + Real.log (N₀ : ℝ)) := by
          have : 0 ≤ d12 := mul_nonneg hd1.le hd2.le; gcongr
  calc
    (∑ m ∈ Finset.Ico (2 * p₂) N₀, gramTerm s q β ζ j₁ j₂ m) +
        (∑ m ∈ Finset.range N₀, mainLogTerm s q β ζ j₁ j₂ m)
      ≤ (K_mid + 1) * d12 * (1 + Real.log (N₀ : ℝ)) := by linarith
    _ ≤ (K_mid + 1) * d12 * ((1 + Real.log 2 + 2) * (1 + Real.log (p₂ : ℝ))) := by
        have : 0 ≤ d12 := mul_nonneg hd1.le hd2.le; gcongr
    _ = C_mh * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ *
          (1 + Real.log (p₂ : ℝ)) := by
        dsimp only [C_mh, d12]; ring

theorem initPart_bound {s q : ℕ} (hs : 2 ≤ s) (hq : 1 ≤ q) {β : ℝ} :
    ∃ C_init > 0, ∀ {ζ : ℝ}, 0 ≤ ζ → ζ ≤ zetaC s →
      ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ →
        ∑ m ∈ Finset.range (2 * blockIndex s q j₂), gramTerm s q β ζ j₁ j₂ m ≤
          C_init * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ := by
  obtain ⟨CU, hCU, _, hCU_bd⟩ := raneyCoeff_uniform_bound hs
  obtain ⟨CG, hCG, cG, hcG, hCG_bd⟩ := raneyCoeff_uniform_gap hs (by norm_num : (0 : ℝ) < 1 / 2)
  have hs1_pos : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := Nat.ofNat_le_cast.mpr hs; linarith
  have hs_pos : (0 : ℝ) < s := by positivity
  have hlogM : 0 < Real.log (MVal s) := Real.log_pos (one_lt_MVal hs)
  let α_s : ℝ := 2 * Real.pi * ((s : ℝ) - 1) / (s : ℝ)
  let C₀ : ℝ := CU * α_s / Real.log (MVal s)
  let C₁ : ℝ := 2 * (1 + 2 * (s : ℝ)) ^ 2 * CU * CG * α_s * (2 / cG ^ 2)
  refine ⟨C₀ + C₁, by positivity, fun {ζ} hζ0 hζ {j₁ j₂} _h12 ↦ ?_⟩
  let p₁ := blockIndex s q j₁
  let p₂ := blockIndex s q j₂
  let Δ := j₂ - j₁
  have hzc : 0 < zetaC s := zetaC_pos hs
  have hp1 : 1 ≤ p₁ := blockIndex_pos s hq j₁
  have hp2 : 1 ≤ p₂ := blockIndex_pos s hq j₂
  have ⟨hη0, hη1⟩ := eta_nonneg_le_one hs hζ0 hζ
  have hd1 := weightedSpikeVecCoeff_pos hs hq β j₁
  have hd2 := weightedSpikeVecCoeff_pos hs hq β j₂
  let d12 : ℝ := weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂
  have hd12_fac := spikeCoeffProd_fac hs hq β j₁ j₂
  have h2p2_eq : 2 * p₂ = (2 * p₂ - 1) + 1 := by omega
  rw [show 2 * blockIndex s q j₂ = (2 * p₂ - 1) + 1 from h2p2_eq, Finset.sum_range_succ']
  have hm0 : gramTerm s q β ζ j₁ j₂ 0 ≤ C₀ * d12 := by
    have hr1 := hCU_bd p₁ Δ hp1
    have hr1_nn : (0 : ℝ) ≤ raneyCoeff s (p₁ : ℤ) Δ := by
      exact_mod_cast raneyCoeff_natCast_nonneg s p₁ Δ
    have hpow1 : ((1 + Δ : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) ≤ 1 := by
      have hge : (1 : ℝ) ≤ ((1 + Δ : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 1 + Δ)
      rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hge (by norm_num))
    have hηΔ : (zetaC s)⁻¹ ^ Δ * ζ ^ Δ ≤ 1 := by
      rw [← mul_pow, mul_comm, ← div_eq_mul_inv]
      exact pow_le_one₀ hη0 hη1
    have hM_bd := mul_inv_MVal_pow_le hs p₂
    have hMpow_ne : MVal s ^ p₂ ≠ 0 := pow_ne_zero _ (MVal_pos hs).ne'
    have hw1 := (blockWeight_pos hs hq β j₁).le
    have hw2 := (blockWeight_pos hs hq β j₂).le
    rw [gramTerm_def]
    simp only [mul_zero, add_zero, zero_add, raneyCoeff_zero_right, Int.cast_one, mul_one]
    calc
      (p₂ : ℝ) ^ 2 / (Real.sqrt ((p₁ : ℝ) * p₂) * blockWeight s q β j₁ * blockWeight s q β j₂) *
          (raneyCoeff s (p₁ : ℤ) Δ : ℝ) * ζ ^ Δ
        ≤ (p₂ : ℝ) ^ 2 / (Real.sqrt ((p₁ : ℝ) * p₂) * blockWeight s q β j₁ *
            blockWeight s q β j₂) * (CU * p₁ * MVal s ^ p₁ * (zetaC s)⁻¹ ^ Δ * 1) * ζ ^ Δ := by
            have := (inv_pos.mpr hzc).le
            have := (MVal_pos hs).le
            have hpow_nn : 0 ≤ ζ ^ Δ := pow_nonneg hζ0 _
            gcongr
            exact hr1.trans (mul_le_mul_of_nonneg_left hpow1 (by positivity))
      _ = CU * ((p₁ : ℝ) * MVal s ^ p₁ * (p₂ : ℝ) * MVal s ^ p₂ /
            (Real.sqrt ((p₁ : ℝ) * p₂) * blockWeight s q β j₁ * blockWeight s q β j₂)) *
            ((p₂ : ℝ) / MVal s ^ p₂) * ((zetaC s)⁻¹ ^ Δ * ζ ^ Δ) := by
            field_simp [hMpow_ne]
      _ ≤ CU * (α_s * d12) * (1 / Real.log (MVal s)) * 1 := by
            have hd12_fac' : (p₁ : ℝ) * MVal s ^ p₁ * (p₂ : ℝ) * MVal s ^ p₂ /
                (Real.sqrt ((p₁ : ℝ) * p₂) * blockWeight s q β j₁ * blockWeight s q β j₂) =
                α_s * d12 := hd12_fac
            rw [hd12_fac']
            have : 0 ≤ CU * (α_s * d12) := mul_nonneg hCU.le (mul_nonneg (by positivity)
              (mul_nonneg hd1.le hd2.le))
            gcongr
      _ = C₀ * d12 := by dsimp only [C₀]; ring
  have hm_step : ∀ k ∈ Finset.range (2 * p₂ - 1),
      gramTerm s q β ζ j₁ j₂ (k + 1) ≤
        C₁ * d12 / (((1 + k : ℕ) : ℝ) * ((1 + k + 1 : ℕ) : ℝ)) := by
    intro k hk
    have hk_lt : k < 2 * p₂ - 1 := Finset.mem_range.mp hk
    have hm1 : 1 ≤ k + 1 := by omega
    have hm_lt : k + 1 < 2 * p₂ := by omega
    have hθ : (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ p₂ := by
      have : ((k + 1 : ℕ) : ℝ) < 2 * p₂ := by exact_mod_cast hm_lt
      linarith
    have hr1 := hCU_bd p₁ ((k + 1) + Δ) hp1
    have hr2 := hCG_bd p₂ (k + 1) hp2 hm1 hθ
    have hr1_nn : (0 : ℝ) ≤ raneyCoeff s (p₁ : ℤ) ((k + 1) + Δ) := by
      exact_mod_cast raneyCoeff_natCast_nonneg s p₁ ((k + 1) + Δ)
    have hr2_nn : (0 : ℝ) ≤ raneyCoeff s (p₂ : ℤ) (k + 1) := by
      exact_mod_cast raneyCoeff_natCast_nonneg s p₂ (k + 1)
    have hm_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm1
    have hpow1_le : ((1 + ((k + 1) + Δ) : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) ≤
        ((k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
        Real.rpow_neg hm_pos.le]
      exact inv_anti₀ (by positivity)
        (Real.rpow_le_rpow hm_pos.le
          (by exact_mod_cast (by omega : k + 1 ≤ 1 + ((k + 1) + Δ))) (by norm_num))
    have hm_rpow3 : ((k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) * ((k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) ≤
        2 / (((1 + k : ℕ) : ℝ) * ((1 + k + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hm_pos, show (-(3 : ℝ) / 2 + -(3 : ℝ) / 2) = -((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hm_pos.le, Real.rpow_natCast, show 1 + k = k + 1 by omega]
      have hden_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 3 := by positivity
      rw [inv_eq_one_div, div_le_div_iff₀ hden_pos (by positivity)]
      have hmp : ((k + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      calc
        1 * (((k + 1 : ℕ) : ℝ) * ((k + 1 + 1 : ℕ) : ℝ))
          = ((k + 1 : ℕ) : ℝ) * ((k + 1 + 1 : ℕ) : ℝ) := one_mul _
        _ ≤ ((k + 1 : ℕ) : ℝ) * (2 * ((k + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hmp (by positivity)
        _ ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ 3 := by
          have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hm1
          nlinarith
    have hp2m : ((p₂ + s * (k + 1) : ℕ) : ℝ) ≤ (1 + 2 * (s : ℝ)) * p₂ := by
      have : (k : ℝ) + 1 ≤ 2 * p₂ := by exact_mod_cast hm_lt.le
      push_cast; nlinarith
    have hη_le : (zetaC s)⁻¹ ^ ((k + 1) + Δ) * (zetaC s)⁻¹ ^ (k + 1) *
        ζ ^ (2 * (k + 1) + Δ) ≤ 1 := by
      rw [inv_zetaC_mul_zeta_pow s ζ (k + 1) Δ]
      have h1 : (ζ / zetaC s) ^ Δ ≤ 1 := pow_le_one₀ hη0 hη1
      have h2 : ((ζ / zetaC s) ^ 2) ^ (k + 1) ≤ 1 := pow_le_one₀ (sq_nonneg _) (by nlinarith)
      nlinarith [pow_nonneg hη0 Δ, pow_nonneg (sq_nonneg (ζ / zetaC s)) (k + 1)]
    have hexp_bd : (p₂ : ℝ) ^ 2 * Real.exp (-cG * p₂) ≤ 2 / cG ^ 2 :=
      sq_mul_exp_neg_le hcG (Nat.cast_nonneg _)
    have hw1 := (blockWeight_pos hs hq β j₁).le
    have hw2 := (blockWeight_pos hs hq β j₂).le
    rw [gramTerm_def]
    calc
      ((p₂ + s * (k + 1) : ℕ) : ℝ) ^ 2 /
          (Real.sqrt ((p₁ : ℝ) * p₂) * blockWeight s q β j₁ * blockWeight s q β j₂) *
          (raneyCoeff s (p₁ : ℤ) ((k + 1) + Δ) : ℝ) * (raneyCoeff s (p₂ : ℤ) (k + 1) : ℝ) *
          ζ ^ (2 * (k + 1) + Δ)
        ≤ ((1 + 2 * (s : ℝ)) * p₂) ^ 2 /
            (Real.sqrt ((p₁ : ℝ) * p₂) * blockWeight s q β j₁ * blockWeight s q β j₂) *
            (CU * p₁ * MVal s ^ p₁ * (zetaC s)⁻¹ ^ ((k + 1) + Δ) *
              ((k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) *
            (CG * p₂ * MVal s ^ p₂ * (zetaC s)⁻¹ ^ (k + 1) *
              ((k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) * Real.exp (-cG * p₂)) *
            ζ ^ (2 * (k + 1) + Δ) := by
            have := (inv_pos.mpr hzc).le
            have := (MVal_pos hs).le
            have hpow_nn : 0 ≤ ζ ^ (2 * (k + 1) + Δ) := pow_nonneg hζ0 _
            gcongr
            exact hr1.trans (mul_le_mul_of_nonneg_left hpow1_le (by positivity))
      _ = (1 + 2 * (s : ℝ)) ^ 2 * CU * CG *
            ((p₁ : ℝ) * MVal s ^ p₁ * (p₂ : ℝ) * MVal s ^ p₂ /
              (Real.sqrt ((p₁ : ℝ) * p₂) * blockWeight s q β j₁ * blockWeight s q β j₂)) *
            ((p₂ : ℝ) ^ 2 * Real.exp (-cG * p₂)) *
            (((k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) * ((k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2)) *
            ((zetaC s)⁻¹ ^ ((k + 1) + Δ) * (zetaC s)⁻¹ ^ (k + 1) * ζ ^ (2 * (k + 1) + Δ)) := by
            ring
      _ ≤ (1 + 2 * (s : ℝ)) ^ 2 * CU * CG * (α_s * d12) * (2 / cG ^ 2) *
            (2 / (((1 + k : ℕ) : ℝ) * ((1 + k + 1 : ℕ) : ℝ))) * 1 := by
            have hd12_fac' : (p₁ : ℝ) * MVal s ^ p₁ * (p₂ : ℝ) * MVal s ^ p₂ /
                (Real.sqrt ((p₁ : ℝ) * p₂) * blockWeight s q β j₁ * blockWeight s q β j₂) =
                α_s * d12 := hd12_fac
            rw [hd12_fac']
            have h0 : 0 ≤ (1 + 2 * (s : ℝ)) ^ 2 * CU * CG * (α_s * d12) := by
              have : 0 ≤ d12 := mul_nonneg hd1.le hd2.le; positivity
            gcongr
      _ = C₁ * d12 / (((1 + k : ℕ) : ℝ) * ((1 + k + 1 : ℕ) : ℝ)) := by
            dsimp only [C₁]; ring
  have hsum_range_le : ∑ k ∈ Finset.range (2 * p₂ - 1),
      (1 : ℝ) / (((1 + k : ℕ) : ℝ) * ((1 + k + 1 : ℕ) : ℝ)) ≤ 1 := by
    have hsum1 := (telescoping_inv_mul_tail (N := 1) le_rfl).summable
    calc
      ∑ k ∈ Finset.range (2 * p₂ - 1),
          (1 : ℝ) / (((1 + k : ℕ) : ℝ) * ((1 + k + 1 : ℕ) : ℝ))
        ≤ ∑' k : ℕ, (1 : ℝ) / (((1 + k : ℕ) : ℝ) * ((1 + k + 1 : ℕ) : ℝ)) :=
          hsum1.sum_le_tsum _ (fun _ _ ↦ by positivity)
      _ = 1 := by rw [(telescoping_inv_mul_tail (N := 1) le_rfl).tsum_eq]; norm_num
  have hrest_bd : ∑ k ∈ Finset.range (2 * p₂ - 1), gramTerm s q β ζ j₁ j₂ (k + 1) ≤ C₁ * d12 := by
    calc
      ∑ k ∈ Finset.range (2 * p₂ - 1), gramTerm s q β ζ j₁ j₂ (k + 1)
        ≤ ∑ k ∈ Finset.range (2 * p₂ - 1),
            C₁ * d12 / (((1 + k : ℕ) : ℝ) * ((1 + k + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hm_step
      _ = C₁ * d12 * ∑ k ∈ Finset.range (2 * p₂ - 1),
            (1 : ℝ) / (((1 + k : ℕ) : ℝ) * ((1 + k + 1 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ C₁ * d12 * 1 := by
          have : 0 ≤ C₁ * d12 := mul_nonneg (by positivity) (mul_nonneg hd1.le hd2.le)
          gcongr
      _ = C₁ * d12 := mul_one _
  calc
    (∑ k ∈ Finset.range (2 * p₂ - 1), gramTerm s q β ζ j₁ j₂ (k + 1)) +
        gramTerm s q β ζ j₁ j₂ 0
      ≤ C₁ * d12 + C₀ * d12 := add_le_add hrest_bd hm0
    _ = (C₀ + C₁) * weightedSpikeVecCoeff s q β j₁ * weightedSpikeVecCoeff s q β j₂ := by
        dsimp only [d12]; ring

end

end Papers.arxiv_2603_23424
