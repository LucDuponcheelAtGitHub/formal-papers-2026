module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Scholten,
   "Long Time Behaviour of the Two-Component Becker--Döring System",
   arXiv:2609.29891 (v2), https://arxiv.org/abs/2609.29891v2.
   Original paper copyright (c) 2026 Jens Scholten, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2609_29891.MildSolutions

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Strict Positivity of Global Mild Solutions on $(0, \infty)$

This module establishes strict positivity on $(0, \infty) \times \Omega$ for global mild solutions
of the two-component Becker--Döring system (`arXiv:2609.29891v2`, Introduction, Theorem 1.3
statement): under sublinear strictly positive coagulation rates, strictly positive fragmentation
rates, and strictly positive initial Type I and Type II monomer masses, every global mild solution
satisfies $c_p(t) > 0$ for all $t > 0$ and all $p \in \Omega$.

## Main declarations

* `strictPos_of_isMildSolution`: strict positivity $c_p(t) > 0$ for all $t > 0$ and $p \in \Omega$.

## Source correspondence

* Strict positivity on $(0, \infty)$: `Introduction.tex` line 99 (`arXiv:2609.29891v2`).

## Formalization Notes

None.
-/

public section

open scoped ENNReal Interval

namespace Papers.arxiv_2609_29891

/-! ### Continuity and Integral Lower-Bound Persistence Helpers -/

private lemma continuousOn_fluxR_sp (a b : ℕ × ℕ → ℝ) {c : ℝ → ℕ × ℕ → ℝ} {A : Set ℝ}
    (hc : ∀ q ∈ Omega, ContinuousOn (fun τ ↦ c τ q) A) {q : ℕ × ℕ} (hq : q ∈ Omega) :
    ContinuousOn (fun τ ↦ fluxR a b (c τ) q) A :=
  ((continuousOn_const.mul (hc (1, 0) one_zero_mem_Omega)).mul (hc q hq)).sub
    (continuousOn_const.mul (hc (q.1 + 1, q.2) (succ_fst_mem_Omega q)))

private lemma continuousOn_fluxS_sp (aDot bDot : ℕ × ℕ → ℝ) {c : ℝ → ℕ × ℕ → ℝ} {A : Set ℝ}
    (hc : ∀ q ∈ Omega, ContinuousOn (fun τ ↦ c τ q) A) {q : ℕ × ℕ} (hq : q ∈ Omega) :
    ContinuousOn (fun τ ↦ fluxS aDot bDot (c τ) q) A :=
  ((continuousOn_const.mul (hc (0, 1) zero_one_mem_Omega)).mul (hc q hq)).sub
    (continuousOn_const.mul (hc (q.1, q.2 + 1) (succ_snd_mem_Omega q)))

private lemma continuousOn_cluster_rhs_sp (a aDot b bDot : ℕ × ℕ → ℝ) {c : ℝ → ℕ × ℕ → ℝ}
    {A : Set ℝ} (hc : ∀ q ∈ Omega, ContinuousOn (fun τ ↦ c τ q) A) (p : ℕ × ℕ) :
    ContinuousOn (fun τ ↦ delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p) A := by
  have hExt : ∀ F : ℝ → ℕ × ℕ → ℝ, (∀ q ∈ Omega, ContinuousOn (fun τ ↦ F τ q) A) →
      ∀ q, ContinuousOn (fun τ ↦ extOmega (F τ) q) A := fun F hF q ↦ by
    by_cases hq : 1 ≤ q.1 + q.2
    · simpa only [extOmega_of_mem hq] using hF q hq
    · exact continuousOn_const.congr fun τ _ ↦ by
        rw [extOmega_def, ite_eq_right_iff]; exact fun h ↦ absurd h hq
  have hR := hExt _ fun q hq ↦ continuousOn_fluxR_sp a b hc hq
  have hS := hExt _ fun q hq ↦ continuousOn_fluxS_sp aDot bDot hc hq
  refine ContinuousOn.add ?_ ?_
  · by_cases h0 : p.1 = 0
    · exact (hR p).congr fun τ _ ↦ by
        rw [delr_def, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), sub_zero]
    · exact ((hR p).sub (hR (p.1 - 1, p.2))).congr fun τ _ ↦ by
        rw [delr_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]; rfl
  · by_cases h0 : p.2 = 0
    · exact (hS p).congr fun τ _ ↦ by
        rw [dels_def, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), sub_zero]
    · exact ((hS p).sub (hS (p.1, p.2 - 1))).congr fun τ _ ↦ by
        rw [dels_def, ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]; rfl

private lemma pos_of_integral_lower_bound {u : ℝ → ℝ} {Λ s t₀ : ℝ}
    (hΛ : 0 ≤ Λ) (hst : s ≤ t₀) (hcont : ContinuousOn u (Set.Icc s t₀))
    (hnn : ∀ τ ∈ Set.Icc s t₀, 0 ≤ u τ)
    (hlow : ∀ a b : ℝ, s ≤ a → a ≤ b → b ≤ t₀ → u b - u a ≥ -Λ * ∫ τ in a..b, u τ)
    (hpos : 0 < u s) : 0 < u t₀ := by
  by_contra hnot
  have hu0 : u t₀ = 0 := le_antisymm (not_lt.mp hnot) (hnn t₀ ⟨hst, le_rfl⟩)
  let δ : ℝ := 1 / (2 * (Λ + 1))
  have hδ : 0 < δ := by positivity
  have hstep : ∀ a b : ℝ, s ≤ a → a ≤ b → b ≤ t₀ → b - a ≤ δ → u b = 0 → u a = 0 := by
    intro a b hsa hab hbt hba hub
    obtain ⟨r₀, hr₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩
      (hcont.mono (Set.Icc_subset_Icc hsa hbt))
    have hint_le : ∫ τ in r₀..b, u τ ≤ (b - r₀) * u r₀ := by
      have hmono := intervalIntegral.integral_mono_on hr₀.2
        ((hcont.mono (Set.Icc_subset_Icc (hsa.trans hr₀.1) hbt)).intervalIntegrable_of_Icc hr₀.2)
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        fun τ hτ ↦ hmax ⟨hr₀.1.trans hτ.1, hτ.2⟩
      simpa only [intervalIntegral.integral_const, smul_eq_mul] using hmono
    have hlow_r := hlow r₀ b (hsa.trans hr₀.1) hr₀.2 hbt
    rw [hub, zero_sub] at hlow_r
    have hur0_nn : 0 ≤ u r₀ := hnn r₀ ⟨hsa.trans hr₀.1, hr₀.2.trans hbt⟩
    have hbr_le : b - r₀ ≤ δ := by linarith [hr₀.1]
    have hΛδ : Λ * δ ≤ 1 / 2 := by
      dsimp only [δ]
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (Λ + 1))]; linarith
    have hm1 := mul_le_mul_of_nonneg_left hint_le hΛ
    have hm2 : Λ * ((b - r₀) * u r₀) ≤ (Λ * δ) * u r₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbr_le hΛ) hur0_nn
    have hm3 : (Λ * δ) * u r₀ ≤ (1 / 2) * u r₀ := mul_le_mul_of_nonneg_right hΛδ hur0_nn
    have hur0_zero : u r₀ = 0 := le_antisymm (by linarith) hur0_nn
    exact le_antisymm ((hmax ⟨le_rfl, hab⟩).trans_eq hur0_zero) (hnn a ⟨hsa, hab.trans hbt⟩)
  obtain ⟨n, hn⟩ := exists_nat_gt ((t₀ - s) / δ)
  let N : ℕ := n + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hgrid_step : (t₀ - s) / (N : ℝ) ≤ δ := by
    rw [div_le_iff₀ hN_pos]
    have h1 : (t₀ - s) / δ < (N : ℝ) := lt_trans hn (by exact_mod_cast Nat.lt_succ_self n)
    linarith [(div_lt_iff₀ hδ).mp h1]
  have hind : ∀ k : ℕ, k ≤ N → u (t₀ - (k : ℝ) * ((t₀ - s) / (N : ℝ))) = 0 := fun k hk ↦ by
    induction k with
    | zero => simpa using hu0
    | succ k ih =>
      have hkN : k ≤ N := Nat.le_of_succ_le hk
      let b : ℝ := t₀ - (k : ℝ) * ((t₀ - s) / (N : ℝ))
      let a : ℝ := t₀ - ((k + 1 : ℕ) : ℝ) * ((t₀ - s) / (N : ℝ))
      have hsa : s ≤ a := by
        dsimp only [a]
        have hle : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
          (div_le_one hN_pos).mpr (by exact_mod_cast hk)
        have hm := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hst)
        rw [one_mul, div_mul_eq_mul_div, mul_div_assoc] at hm; linarith
      have hab : a ≤ b := by
        dsimp only [a, b]; push_cast
        have hnn_step : 0 ≤ (t₀ - s) / (N : ℝ) := div_nonneg (sub_nonneg.mpr hst) hN_pos.le
        linarith
      have hbt : b ≤ t₀ := by
        dsimp only [b]
        have hnn_term : 0 ≤ (k : ℝ) * ((t₀ - s) / (N : ℝ)) :=
          mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sub_nonneg.mpr hst) hN_pos.le)
        linarith
      have hba : b - a ≤ δ := by dsimp only [a, b]; push_cast; linarith [hgrid_step]
      exact hstep a b hsa hab hbt hba (ih hkN)
  have h0 := hind N le_rfl
  rw [mul_div_cancel₀ _ hN_pos.ne', sub_sub_cancel] at h0; linarith

/-! ### Strict Positivity Theorem -/

/-- **Strict positivity of global mild solutions**: every global mild solution with sublinear
strictly positive coagulation and strictly positive fragmentation rates starting from initial
data with positive Type I and Type II masses satisfies $c_p(t) > 0$ for all $t > 0$ and all
$p \in \Omega$. -/
theorem strictPos_of_isMildSolution {a aDot b bDot c0 : ℕ × ℕ → ℝ} {c : ℝ → ℕ × ℕ → ℝ}
    (hCoag : HasSublinearCoag a aDot)
    (hPos : ∀ p ∈ Omega, 0 < a p ∧ 0 < aDot p ∧ 0 < b (p.1 + 1, p.2) ∧ 0 < bDot (p.1, p.2 + 1))
    (hSol : IsGlobalMildSolution a aDot b bDot c0 c)
    (hρ : 0 < typeIMass c0) (hσ : 0 < typeIIMass c0) :
    ∀ t > 0, ∀ p ∈ Omega, 0 < c t p := by
  have hRates : ∀ p ∈ Omega, 0 ≤ a p ∧ 0 ≤ aDot p ∧
      0 ≤ b (p.1 + 1, p.2) ∧ 0 ≤ bDot (p.1, p.2 + 1) := fun p hp ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := hPos p hp
    exact ⟨h1.le, h2.le, h3.le, h4.le⟩
  obtain ⟨_, C, hC⟩ := hCoag
  have hC_nn : 0 ≤ C := by
    have h10 := hC (1, 0) one_zero_mem_Omega
    have h0 := hRates (1, 0) one_zero_mem_Omega
    norm_num at h10; linarith
  have hc0X : InXPlus c0 := hSol.inXPlus_init
  let B : ℝ := typeIMass c0 + typeIIMass c0
  have hB_nn : 0 ≤ B := add_nonneg (typeIMass_nonneg hc0X) (typeIIMass_nonneg hc0X)
  have hB_bd : ∀ τ ≥ 0, bdNorm (c τ) = B := fun τ hτ ↦ by
    have hdom : τ ∈ timeDom ⊤ := by simp [hτ]
    rw [bdNorm_eq_add_masses (hSol.2.1 τ hdom),
      typeIMass_eq_of_isMildSolution hSol hRates hdom,
      typeIIMass_eq_of_isMildSolution hSol hRates hdom]
  have hmon_le : ∀ τ ≥ 0, c τ (1, 0) ≤ B ∧ c τ (0, 1) ≤ B := fun τ hτ ↦ by
    have hdom : τ ∈ timeDom ⊤ := by simp [hτ]
    have hcx := hSol.2.1 τ hdom
    have h1 := monomer_fst_le_typeIMass hcx
    have h2 := monomer_snd_le_typeIIMass hcx
    rw [typeIMass_eq_of_isMildSolution hSol hRates hdom] at h1
    rw [typeIIMass_eq_of_isMildSolution hSol hRates hdom] at h2
    exact ⟨by linarith [typeIIMass_nonneg hc0X], by linarith [typeIMass_nonneg hc0X]⟩
  have hcont : ∀ p ∈ Omega, ContinuousOn (fun τ ↦ c τ p) (Set.Ici 0) := fun p hp ↦ by
    simpa only [timeDom_top] using hSol.2.2.2.1 p hp
  have hcontIcc : ∀ {s t : ℝ}, 0 ≤ s → ∀ p ∈ Omega,
      ContinuousOn (fun τ ↦ c τ p) (Set.Icc s t) :=
    fun hs p hp ↦ (hcont p hp).mono fun _ h ↦ hs.trans h.1
  have hdiff_ge2 : ∀ p : ℕ × ℕ, 2 ≤ p.1 + p.2 → ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ →
      c t₂ p - c t₁ p =
        -∫ τ in t₁..t₂, (delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p) := by
    intro p hp2 t₁ t₂ ht₁ ht₁₂
    have hdom1 : t₁ ∈ timeDom ⊤ := by simp [ht₁]
    have hdom2 : t₂ ∈ timeDom ⊤ := by simp [ht₁.trans ht₁₂]
    have hcont_f := continuousOn_cluster_rhs_sp a aDot b bDot (hcontIcc le_rfl (t := t₂)) p
    have hsub := intervalIntegral.integral_interval_sub_left
      (hcont_f.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) (ht₁.trans ht₁₂))
      ((hcont_f.mono (Set.Icc_subset_Icc_right ht₁₂)).intervalIntegrable_of_Icc
        (μ := MeasureTheory.volume) ht₁)
    rw [(hSol.2.2.2.2.2.2 t₂ hdom2).2.2 p hp2, (hSol.2.2.2.2.2.2 t₁ hdom1).2.2 p hp2]; linarith
  have hInt_mon : ∀ (isR : Bool) {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
      IntervalIntegrable (fun τ ↦
        fluxR a b (c τ) (if isR then (1, 0) else (0, 1)) +
          fluxS aDot bDot (c τ) (if isR then (1, 0) else (0, 1)) +
          ∑' q : Omega, if isR then fluxR a b (c τ) q.1 else fluxS aDot bDot (c τ) q.1)
        MeasureTheory.volume t₁ t₂ := by
    intro isR t₁ t₂ ht₁ ht₁₂
    have hdom2 : t₂ ∈ timeDom ⊤ := by simp [ht₁.trans ht₁₂]
    cases isR with
    | true =>
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁₂).mpr
        ((((continuousOn_fluxR_sp a b (hcontIcc ht₁) one_zero_mem_Omega).add
            (continuousOn_fluxS_sp aDot bDot (hcontIcc ht₁)
              one_zero_mem_Omega)).integrableOn_Icc).add
          ((hSol.integrableOn_fluxR_tsum hRates hdom2).mono_set (Set.Icc_subset_Icc_left ht₁)))
    | false =>
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁₂).mpr
        ((((continuousOn_fluxR_sp a b (hcontIcc ht₁) zero_one_mem_Omega).add
            (continuousOn_fluxS_sp aDot bDot (hcontIcc ht₁)
              zero_one_mem_Omega)).integrableOn_Icc).add
          ((hSol.integrableOn_fluxS_tsum hRates hdom2).mono_set (Set.Icc_subset_Icc_left ht₁)))
  have hdiff_mon : ∀ (isR : Bool) (t₁ t₂ : ℝ), 0 ≤ t₁ → t₁ ≤ t₂ →
      c t₂ (if isR then (1, 0) else (0, 1)) - c t₁ (if isR then (1, 0) else (0, 1)) =
        -∫ τ in t₁..t₂, (fluxR a b (c τ) (if isR then (1, 0) else (0, 1)) +
          fluxS aDot bDot (c τ) (if isR then (1, 0) else (0, 1)) +
          ∑' q : Omega, if isR then fluxR a b (c τ) q.1 else fluxS aDot bDot (c τ) q.1) := by
    intro isR t₁ t₂ ht₁ ht₁₂
    have hdom1 : t₁ ∈ timeDom ⊤ := by simp [ht₁]
    have hdom2 : t₂ ∈ timeDom ⊤ := by simp [ht₁.trans ht₁₂]
    have hsub := intervalIntegral.integral_interval_sub_left
      (hInt_mon isR le_rfl (ht₁.trans ht₁₂)) (hInt_mon isR le_rfl ht₁)
    cases isR with
    | true =>
      simp only [↓reduceIte] at hsub ⊢
      rw [(hSol.2.2.2.2.2.2 t₂ hdom2).1, (hSol.2.2.2.2.2.2 t₁ hdom1).1]; linarith
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hsub ⊢
      rw [(hSol.2.2.2.2.2.2 t₂ hdom2).2.1, (hSol.2.2.2.2.2.2 t₁ hdom1).2.1]; linarith
  have hae_sum_mon : ∀ (isR : Bool) {t₁ t₂ : ℝ}, 0 ≤ t₁ → t₁ ≤ t₂ →
      ∀ᵐ τ ∂(MeasureTheory.volume.restrict (Set.Icc t₁ t₂)),
        Summable (fun q : Omega ↦
          if isR then fluxR a b (c τ) q.1 else fluxS aDot bDot (c τ) q.1) := by
    intro isR t₁ t₂ ht₁ ht₁₂
    have hdom2 : t₂ ∈ timeDom ⊤ := by simp [ht₁.trans ht₁₂]
    cases isR with
    | true =>
      have hI := (hSol.integrableOn_weighted_flux_tsum hRates zero_le_one
        (wR := fun _ ↦ 1) (wS := fun _ ↦ 0) (fun _ _ ↦ by simp) hdom2).1
      filter_upwards [MeasureTheory.ae_mono
        (MeasureTheory.Measure.restrict_mono (Set.Icc_subset_Icc_left ht₁) le_rfl) hI] with τ hs
      simpa using hs
    | false =>
      have hI := (hSol.integrableOn_weighted_flux_tsum hRates zero_le_one
        (wR := fun _ ↦ 0) (wS := fun _ ↦ 1) (fun _ _ ↦ by simp) hdom2).1
      filter_upwards [MeasureTheory.ae_mono
        (MeasureTheory.Measure.restrict_mono (Set.Icc_subset_Icc_left ht₁) le_rfl) hI] with τ hs
      simpa using hs
  -- Persistence: if `c s p > 0`, then `c t p > 0` for all `t ≥ s`.
  have hpersist : ∀ p ∈ Omega, ∀ s t : ℝ, 0 ≤ s → s ≤ t → 0 < c s p → 0 < c t p := by
    have hpersist_mon : ∀ (isR : Bool) (s t : ℝ), 0 ≤ s → s ≤ t →
        0 < c s (if isR then (1, 0) else (0, 1)) → 0 < c t (if isR then (1, 0) else (0, 1)) := by
      intro isR s t hs hst hcs
      let p0 : ℕ × ℕ := if isR then (1, 0) else (0, 1)
      have hp0_om : p0 ∈ Omega := by cases isR <;> simp [p0]
      let Λ : ℝ := (a p0 + aDot p0 + C) * B
      have hΛ : 0 ≤ Λ :=
        mul_nonneg (by linarith [(hRates p0 hp0_om).1, (hRates p0 hp0_om).2.1]) hB_nn
      refine pos_of_integral_lower_bound hΛ hst (hcontIcc hs p0 hp0_om)
        (fun τ hτ ↦ (hSol.2.1 τ (by simp [hs.trans hτ.1])).nonneg hp0_om)
        (fun t₁ t₂ h1 h12 _ ↦ ?_) hcs
      rw [show c t₂ p0 - c t₁ p0 = -∫ τ in t₁..t₂,
          (fluxR a b (c τ) p0 + fluxS aDot bDot (c τ) p0 +
            ∑' q : Omega, if isR then fluxR a b (c τ) q.1 else fluxS aDot bDot (c τ) q.1) from
        hdiff_mon isR t₁ t₂ (hs.trans h1) h12]
      have hae_le : (fun τ ↦ fluxR a b (c τ) p0 + fluxS aDot bDot (c τ) p0 +
          ∑' q : Omega, if isR then fluxR a b (c τ) q.1 else fluxS aDot bDot (c τ) q.1)
          ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc t₁ t₂)] (fun τ ↦ Λ * c τ p0) := by
        filter_upwards [hae_sum_mon isR (hs.trans h1) h12,
          MeasureTheory.ae_restrict_mem measurableSet_Icc] with τ hsumF hτ
        have hτ0 : 0 ≤ τ := (hs.trans h1).trans hτ.1
        have hcx := hSol.2.1 τ (by simp [hτ0])
        have hp0_nn := hcx.nonneg hp0_om
        have hfl1 : fluxR a b (c τ) p0 ≤ a p0 * B * c τ p0 := by
          rw [fluxR_apply]
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmon_le τ hτ0).1
            (hRates p0 hp0_om).1) hp0_nn
          have hb := mul_nonneg (hRates p0 hp0_om).2.2.1 (hcx.nonneg (succ_fst_mem_Omega p0))
          linarith
        have hfl2 : fluxS aDot bDot (c τ) p0 ≤ aDot p0 * B * c τ p0 := by
          rw [fluxS_apply]
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmon_le τ hτ0).2
            (hRates p0 hp0_om).2.1) hp0_nn
          have hb := mul_nonneg (hRates p0 hp0_om).2.2.2 (hcx.nonneg (succ_snd_mem_Omega p0))
          linarith
        have hsum_bd : (∑' q : Omega, if isR then fluxR a b (c τ) q.1 else
            fluxS aDot bDot (c τ) q.1) ≤ C * B * c τ p0 := by
          have hdom_s : Summable (fun q : Omega ↦
              C * c τ p0 * (((q.1.1 + q.1.2 : ℕ) : ℝ) * c τ q.1)) :=
            hcx.summable_weighted.mul_left (C * c τ p0)
          have hle_q : ∀ q : Omega, (if isR then fluxR a b (c τ) q.1 else
              fluxS aDot bDot (c τ) q.1) ≤
              C * c τ p0 * (((q.1.1 + q.1.2 : ℕ) : ℝ) * c τ q.1) := fun q ↦ by
            cases isR with
            | true =>
              simp only [↓reduceIte, p0]; rw [fluxR_apply]
              have ha_le : a q.1 ≤ C * ((q.1.1 + q.1.2 : ℕ) : ℝ) := by
                linarith [hC q.1 q.2, (hRates q.1 q.2).2.1]
              have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha_le
                (hcx.nonneg one_zero_mem_Omega)) (hcx.nonneg q.2)
              have hb := mul_nonneg (hRates q.1 q.2).2.2.1 (hcx.nonneg (succ_fst_mem_Omega q.1))
              linarith
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, p0]; rw [fluxS_apply]
              have ha_le : aDot q.1 ≤ C * ((q.1.1 + q.1.2 : ℕ) : ℝ) := by
                linarith [hC q.1 q.2, (hRates q.1 q.2).1]
              have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha_le
                (hcx.nonneg zero_one_mem_Omega)) (hcx.nonneg q.2)
              have hb := mul_nonneg (hRates q.1 q.2).2.2.2 (hcx.nonneg (succ_snd_mem_Omega q.1))
              linarith
          have hts := hsumF.tsum_le_tsum hle_q hdom_s
          have hB_eq : ∑' q : Omega, ((q.1.1 + q.1.2 : ℕ) : ℝ) * c τ q.1 = B := by
            rw [← hB_bd τ hτ0, bdNorm_def]
            exact tsum_congr fun q ↦ by rw [abs_of_nonneg (hcx.nonneg q.2)]
          rw [tsum_mul_left, hB_eq] at hts
          linarith
        dsimp only [Λ]; linarith
      have hint_mono := intervalIntegral.integral_mono_ae_restrict h12
        (hInt_mon isR (hs.trans h1) h12)
        (((hcontIcc (hs.trans h1) p0 hp0_om).const_mul Λ).intervalIntegrable_of_Icc h12) hae_le
      rw [intervalIntegral.integral_const_mul] at hint_mono; linarith
    intro p hp s t hs hst hcs
    by_cases hp10 : p = (1, 0)
    · subst hp10; exact hpersist_mon true s t hs hst hcs
    · by_cases hp01 : p = (0, 1)
      · subst hp01; exact hpersist_mon false s t hs hst hcs
      · have hp2 : 2 ≤ p.1 + p.2 := by
          have h1 := mem_Omega_iff.mp hp; by_contra hlt
          rcases (show (p.1 = 1 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 = 1) by omega) with
            ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact hp10 (Prod.ext h1' h2')
          · exact hp01 (Prod.ext h1' h2')
        let Λ : ℝ := a p * B + aDot p * B + (if p.1 = 0 then 0 else b p) +
          (if p.2 = 0 then 0 else bDot p)
        have hΛ : 0 ≤ Λ := by
          have hb1 : 0 ≤ if p.1 = 0 then 0 else b p := by
            split_ifs with h0
            · exact le_rfl
            · have hpm : (p.1 - 1, p.2) ∈ Omega := by rw [mem_Omega_iff]; omega
              have hpeq : ((p.1 - 1) + 1, p.2) = p := Prod.ext (by omega) rfl
              simpa only [hpeq] using (hRates _ hpm).2.2.1
          have hb2 : 0 ≤ if p.2 = 0 then 0 else bDot p := by
            split_ifs with h0
            · exact le_rfl
            · have hpm : (p.1, p.2 - 1) ∈ Omega := by rw [mem_Omega_iff]; omega
              have hpeq : (p.1, (p.2 - 1) + 1) = p := Prod.ext rfl (by omega)
              simpa only [hpeq] using (hRates _ hpm).2.2.2
          exact add_nonneg (add_nonneg (add_nonneg
            (mul_nonneg (hRates p hp).1 hB_nn) (mul_nonneg (hRates p hp).2.1 hB_nn)) hb1) hb2
        refine pos_of_integral_lower_bound hΛ hst (hcontIcc hs p hp)
          (fun τ hτ ↦ (hSol.2.1 τ (by simp [hs.trans hτ.1])).nonneg hp)
          (fun t₁ t₂ h1 h12 _ ↦ ?_) hcs
        rw [hdiff_ge2 p hp2 t₁ t₂ (hs.trans h1) h12]
        have hle_pt : ∀ τ ∈ Set.Icc t₁ t₂,
            delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p ≤ Λ * c τ p := fun τ hτ ↦ by
          have hτ0 : 0 ≤ τ := (hs.trans h1).trans hτ.1
          have hcx := hSol.2.1 τ (by simp [hτ0]); have hcp := hcx.nonneg hp
          have hR_le : delr (fluxR a b (c τ)) p ≤
              (a p * B + (if p.1 = 0 then 0 else b p)) * c τ p := by
            rw [delr_def, extOmega_of_mem hp, fluxR_apply]
            have h1' : a p * c τ (1, 0) * c τ p - b (p.1 + 1, p.2) * c τ (p.1 + 1, p.2) ≤
                a p * B * c τ p := by
              have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmon_le τ hτ0).1
                (hRates p hp).1) hcp
              have hb := mul_nonneg (hRates p hp).2.2.1 (hcx.nonneg (succ_fst_mem_Omega p))
              linarith
            by_cases h0 : p.1 = 0
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
                ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), sub_zero, add_zero]; linarith
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
                ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
              have hpm : (p.1 - 1, p.2) ∈ Omega := by rw [mem_Omega_iff]; omega
              have hpeq : ((p.1 - 1) + 1, p.2) = p := Prod.ext (by omega) rfl
              rw [extOmega_of_mem hpm, fluxR_apply, hpeq]
              have ha_nn' : 0 ≤ a (p.1 - 1, p.2) * c τ (1, 0) * c τ (p.1 - 1, p.2) :=
                mul_nonneg (mul_nonneg (hRates _ hpm).1 (hcx.nonneg one_zero_mem_Omega))
                  (hcx.nonneg hpm)
              linarith
          have hS_le : dels (fluxS aDot bDot (c τ)) p ≤
              (aDot p * B + (if p.2 = 0 then 0 else bDot p)) * c τ p := by
            rw [dels_def, extOmega_of_mem hp, fluxS_apply]
            have h1' : aDot p * c τ (0, 1) * c τ p - bDot (p.1, p.2 + 1) * c τ (p.1, p.2 + 1) ≤
                aDot p * B * c τ p := by
              have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmon_le τ hτ0).2
                (hRates p hp).2.1) hcp
              have hb := mul_nonneg (hRates p hp).2.2.2 (hcx.nonneg (succ_snd_mem_Omega p))
              linarith
            by_cases h0 : p.2 = 0
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
                ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), sub_zero, add_zero]; linarith
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
                ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
              have hpm : (p.1, p.2 - 1) ∈ Omega := by rw [mem_Omega_iff]; omega
              have hpeq : (p.1, (p.2 - 1) + 1) = p := Prod.ext rfl (by omega)
              rw [extOmega_of_mem hpm, fluxS_apply, hpeq]
              have ha_nn' : 0 ≤ aDot (p.1, p.2 - 1) * c τ (0, 1) * c τ (p.1, p.2 - 1) :=
                mul_nonneg (mul_nonneg (hRates _ hpm).2.1 (hcx.nonneg zero_one_mem_Omega))
                  (hcx.nonneg hpm)
              linarith
          dsimp only [Λ]; linarith
        have hmono := intervalIntegral.integral_mono_on h12
          ((continuousOn_cluster_rhs_sp a aDot b bDot
              (hcontIcc (hs.trans h1)) p).intervalIntegrable_of_Icc
            (μ := MeasureTheory.volume) h12)
          (((hcontIcc (hs.trans h1) p hp).const_mul Λ).intervalIntegrable_of_Icc
            (μ := MeasureTheory.volume) h12) hle_pt
        rw [intervalIntegral.integral_const_mul] at hmono; linarith
  -- Step 1: Monomers `(1, 0)` and `(0, 1)` are strictly positive for all `t > 0`.
  have hmon_pos : ∀ (isR : Bool) (t : ℝ), 0 < t → 0 < c t (if isR then (1, 0) else (0, 1)) := by
    intro isR
    let m0 : ℕ × ℕ := if isR then (1, 0) else (0, 1)
    have hm0_om : m0 ∈ Omega := by cases isR <;> simp [m0]
    obtain ⟨p0, hp0_coord, hc0_p0⟩ : ∃ p0 : Omega,
        (if isR then 1 ≤ p0.1.1 else 1 ≤ p0.1.2) ∧ 0 < c 0 p0.1 := by
      have hex : ∃ p0 : Omega, 0 < ((if isR then p0.1.1 else p0.1.2 : ℕ) : ℝ) * c0 p0.1 := by
        by_contra hnot; push Not at hnot
        have hts0 : ∑' p : Omega, ((if isR then p.1.1 else p.1.2 : ℕ) : ℝ) * c0 p.1 = 0 :=
          (tsum_congr fun p ↦ le_antisymm (hnot p)
            (mul_nonneg (Nat.cast_nonneg _) (hc0X.nonneg p.2))).trans tsum_zero
        cases isR with
        | true => simp only [↓reduceIte] at hts0; rw [← typeIMass_def] at hts0; linarith
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hts0
          rw [← typeIIMass_def] at hts0; linarith
      obtain ⟨p0, hp0⟩ := hex
      refine ⟨p0, ?_, ?_⟩
      · cases isR with
        | true =>
          simp only [↓reduceIte] at hp0 ⊢
          by_contra h0; have : p0.1.1 = 0 := by omega
          simp [this] at hp0
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hp0 ⊢
          by_contra h0; have : p0.1.2 = 0 := by omega
          simp [this] at hp0
      · rw [hSol.2.2.1 p0.1 p0.2]; by_contra hle; push Not at hle
        have : ((if isR then p0.1.1 else p0.1.2 : ℕ) : ℝ) * c0 p0.1 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle
        linarith
    have hp0_pos : ∀ τ ≥ 0, 0 < c τ p0.1 := fun τ hτ ↦ hpersist p0.1 p0.2 0 τ le_rfl hτ hc0_p0
    intro t ht
    change 0 < c t m0
    by_cases hmeq : p0.1 = m0
    · rw [← hmeq]; exact hp0_pos t ht.le
    · by_contra hnot
      have hzero_on : ∀ τ ∈ Set.Icc 0 t, c τ m0 = 0 := fun τ hτ ↦ by
        by_contra hne
        have hpos' : 0 < c τ m0 := lt_of_le_of_ne
          ((hSol.2.1 τ (by simp [hτ.1])).nonneg hm0_om) (Ne.symm hne)
        exact hnot (hpersist m0 hm0_om τ t hτ.1 hτ.2 hpos')
      let q0 : ℕ × ℕ := if isR then (p0.1.1 - 1, p0.1.2) else (p0.1.1, p0.1.2 - 1)
      have hq_om : q0 ∈ Omega := by
        rw [mem_Omega_iff]; by_contra hlt
        cases isR with
        | true =>
          simp only [q0, m0, ↓reduceIte] at hlt hmeq hp0_coord ⊢
          exact hmeq (Prod.ext (by omega) (by omega))
        | false =>
          simp only [q0, m0, Bool.false_eq_true, ↓reduceIte] at hlt hmeq hp0_coord ⊢
          exact hmeq (Prod.ext (by omega) (by omega))
      have h0eq : 0 = -∫ τ in (0 : ℝ)..t,
          (fluxR a b (c τ) m0 + fluxS aDot bDot (c τ) m0 +
            ∑' q : Omega, if isR then fluxR a b (c τ) q.1 else fluxS aDot bDot (c τ) q.1) := by
        have hd := hdiff_mon isR 0 t le_rfl ht.le
        rw [hzero_on t ⟨ht.le, le_rfl⟩, hzero_on 0 ⟨le_rfl, ht.le⟩, sub_self] at hd; exact hd
      let bCoeff : ℝ := if isR then b p0.1 else bDot p0.1
      have hb_pos : 0 < bCoeff := by
        cases isR with
        | true =>
          simp only [bCoeff, ↓reduceIte] at hp0_coord ⊢
          have hpeq : ((p0.1.1 - 1) + 1, p0.1.2) = p0.1 := Prod.ext (by omega) rfl
          simpa only [q0, ↓reduceIte, hpeq] using (hPos q0 hq_om).2.2.1
        | false =>
          simp only [bCoeff, Bool.false_eq_true, ↓reduceIte] at hp0_coord ⊢
          have hpeq : (p0.1.1, (p0.1.2 - 1) + 1) = p0.1 := Prod.ext rfl (by omega)
          simpa only [q0, Bool.false_eq_true, ↓reduceIte, hpeq] using (hPos q0 hq_om).2.2.2
      have hae_le : (fun τ ↦ fluxR a b (c τ) m0 + fluxS aDot bDot (c τ) m0 +
            ∑' q : Omega, if isR then fluxR a b (c τ) q.1 else fluxS aDot bDot (c τ) q.1)
          ≤ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 t)] (fun τ ↦ -(bCoeff * c τ p0.1)) := by
        filter_upwards [hae_sum_mon isR le_rfl ht.le,
          MeasureTheory.ae_restrict_mem measurableSet_Icc] with τ hsumF hτ
        have hcx := hSol.2.1 τ (by simp [hτ.1]); have hz := hzero_on τ hτ
        have hfl1 : fluxR a b (c τ) m0 ≤ 0 := by
          rw [fluxR_apply, hz, mul_zero, zero_sub]
          exact neg_nonpos.mpr (mul_nonneg (hRates m0 hm0_om).2.2.1
            (hcx.nonneg (succ_fst_mem_Omega m0)))
        have hfl2 : fluxS aDot bDot (c τ) m0 ≤ 0 := by
          rw [fluxS_apply, hz, mul_zero, zero_sub]
          exact neg_nonpos.mpr (mul_nonneg (hRates m0 hm0_om).2.2.2
            (hcx.nonneg (succ_snd_mem_Omega m0)))
        have hneg_sum : (∑' q : Omega, if isR then fluxR a b (c τ) q.1 else
            fluxS aDot bDot (c τ) q.1) ≤ -(bCoeff * c τ p0.1) := by
          have hle_single := hsumF.neg.le_tsum (⟨q0, hq_om⟩ : Omega) fun q _ ↦ by
            cases isR with
            | true =>
              simp only [↓reduceIte] at hz ⊢
              simp only [m0, ↓reduceIte] at hz
              rw [fluxR_apply, hz, mul_zero, zero_mul, zero_sub, neg_neg]
              exact mul_nonneg (hRates q.1 q.2).2.2.1 (hcx.nonneg (succ_fst_mem_Omega q.1))
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hz ⊢
              simp only [m0, Bool.false_eq_true, ↓reduceIte] at hz
              rw [fluxS_apply, hz, mul_zero, zero_mul, zero_sub, neg_neg]
              exact mul_nonneg (hRates q.1 q.2).2.2.2 (hcx.nonneg (succ_snd_mem_Omega q.1))
          rw [tsum_neg] at hle_single
          have hterm_eq : -(if isR then fluxR a b (c τ) q0 else fluxS aDot bDot (c τ) q0) =
              bCoeff * c τ p0.1 := by
            cases isR with
            | true =>
              simp only [q0, m0, bCoeff, ↓reduceIte] at hz hp0_coord ⊢
              rw [fluxR_apply, hz, mul_zero, zero_mul, zero_sub, neg_neg,
                show ((p0.1.1 - 1) + 1, p0.1.2) = p0.1 from Prod.ext (by omega) rfl]
            | false =>
              simp only [q0, m0, bCoeff, Bool.false_eq_true, ↓reduceIte] at hz hp0_coord ⊢
              rw [fluxS_apply, hz, mul_zero, zero_mul, zero_sub, neg_neg,
                show (p0.1.1, (p0.1.2 - 1) + 1) = p0.1 from Prod.ext rfl (by omega)]
          dsimp only [Pi.neg_apply] at hle_single; linarith
        linarith
      have hmono := intervalIntegral.integral_mono_ae_restrict ht.le (hInt_mon isR le_rfl ht.le)
        (((((hcontIcc le_rfl p0.1 p0.2).const_mul bCoeff).intervalIntegrable_of_Icc ht.le)).neg)
        hae_le
      have hpos_int : 0 < ∫ τ in (0 : ℝ)..t, bCoeff * c τ p0.1 :=
        intervalIntegral.integral_pos ht ((hcontIcc le_rfl p0.1 p0.2).const_mul bCoeff)
          (fun τ hτ ↦ mul_nonneg hb_pos.le (hp0_pos τ hτ.1.le).le)
          ⟨t / 2, ⟨by linarith, by linarith⟩, mul_pos hb_pos (hp0_pos (t / 2) (by linarith))⟩
      change _ ≤ ∫ τ in (0 : ℝ)..t, -(bCoeff * c τ p0.1) at hmono
      rw [intervalIntegral.integral_neg] at hmono; linarith
  -- Step 2: Upward induction on total cluster size `n = r + s ≥ 1` via coagulation.
  have hind : ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ × ℕ, p.1 + p.2 = n → ∀ t > 0, 0 < c t p := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro p hp t ht
      rcases (show (p.1 = 1 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 = 1) by omega) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [show p = (1, 0) from Prod.ext h1 h2]; exact hmon_pos true t ht
      · rw [show p = (0, 1) from Prod.ext h1 h2]; exact hmon_pos false t ht
    | succ k hk ih =>
      intro p hp t ht
      have hp2 : 2 ≤ p.1 + p.2 := by omega
      have hp_om : p ∈ Omega := by rw [mem_Omega_iff]; omega
      by_contra hnot
      have hzero_on : ∀ τ ∈ Set.Icc (t / 2) t, c τ p = 0 := fun τ hτ ↦ by
        by_contra hne
        have hτ0 : 0 ≤ τ := by linarith [hτ.1]
        have hpos' : 0 < c τ p := lt_of_le_of_ne ((hSol.2.1 τ (by simp [hτ0])).nonneg hp_om)
          (Ne.symm hne)
        exact hnot (hpersist p hp_om τ t hτ0 hτ.2 hpos')
      have hd := hdiff_ge2 p hp2 (t / 2) t (by linarith) (by linarith)
      rw [hzero_on t ⟨by linarith, le_rfl⟩, hzero_on (t / 2) ⟨le_rfl, by linarith⟩, sub_self] at hd
      have hInt_rhs : IntervalIntegrable
          (fun τ ↦ delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p)
          MeasureTheory.volume (t / 2) t :=
        (continuousOn_cluster_rhs_sp a aDot b bDot
          (hcontIcc (by linarith)) p).intervalIntegrable_of_Icc (by linarith)
      by_cases hr : 1 ≤ p.1
      · let q : ℕ × ℕ := (p.1 - 1, p.2)
        have hq_sum : q.1 + q.2 = k := by dsimp only [q]; omega
        have hq_om : q ∈ Omega := by rw [mem_Omega_iff, hq_sum]; exact hk
        have hpeq : (q.1 + 1, q.2) = p := Prod.ext (by dsimp only [q]; omega) rfl
        have hle_pt : ∀ τ ∈ Set.Icc (t / 2) t,
            delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p ≤
              -(a q * c τ (1, 0) * c τ q) := fun τ hτ ↦ by
          have hτ0 : 0 ≤ τ := by linarith [hτ.1]
          have hcx := hSol.2.1 τ (by simp [hτ0]); have hz := hzero_on τ hτ
          have hR_le : delr (fluxR a b (c τ)) p ≤ -(a q * c τ (1, 0) * c τ q) := by
            rw [delr_def, extOmega_of_mem hp_om, ite_eq_right_iff.mpr (by omega),
              extOmega_of_mem hq_om, fluxR_apply, fluxR_apply, hpeq, hz, mul_zero, mul_zero,
              zero_sub, sub_zero]
            have hb_nn := mul_nonneg (hRates p hp_om).2.2.1 (hcx.nonneg (succ_fst_mem_Omega p))
            linarith
          have hS_le : dels (fluxS aDot bDot (c τ)) p ≤ 0 := by
            rw [dels_def, extOmega_of_mem hp_om, fluxS_apply, hz, mul_zero, zero_sub]
            have hb_nn := mul_nonneg (hRates p hp_om).2.2.2 (hcx.nonneg (succ_snd_mem_Omega p))
            by_cases h0 : p.2 = 0
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), sub_zero]; linarith
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
              have hqs : (p.1, p.2 - 1) ∈ Omega := by rw [mem_Omega_iff]; omega
              have hpeq' : (p.1, (p.2 - 1) + 1) = p := Prod.ext rfl (by omega)
              rw [extOmega_of_mem hqs, fluxS_apply, hpeq', hz, mul_zero, sub_zero]
              have ha_nn' := mul_nonneg (mul_nonneg (hRates _ hqs).2.1
                (hcx.nonneg zero_one_mem_Omega)) (hcx.nonneg hqs)
              linarith
          linarith
        have hcont_g : ContinuousOn (fun τ ↦ a q * c τ (1, 0) * c τ q) (Set.Icc (t / 2) t) :=
          (continuousOn_const.mul (hcontIcc (by linarith) (1, 0) one_zero_mem_Omega)).mul
            (hcontIcc (by linarith) q hq_om)
        have hmono := intervalIntegral.integral_mono_on (by linarith) hInt_rhs
          (hcont_g.neg.intervalIntegrable_of_Icc (by linarith)) hle_pt
        have hpos_int : 0 < ∫ τ in (t / 2)..t, a q * c τ (1, 0) * c τ q :=
          intervalIntegral.integral_pos (by linarith) hcont_g
            (fun τ hτ ↦ mul_nonneg (mul_nonneg (hRates q hq_om).1
              (hmon_pos true τ (by linarith [hτ.1])).le) (ih q hq_sum τ (by linarith [hτ.1])).le)
            ⟨3 * t / 4, ⟨by linarith, by linarith⟩,
              mul_pos (mul_pos (hPos q hq_om).1 (hmon_pos true (3 * t / 4) (by linarith)))
                (ih q hq_sum (3 * t / 4) (by linarith))⟩
        change _ ≤ ∫ τ in (t / 2)..t, -(a q * c τ (1, 0) * c τ q) at hmono
        rw [intervalIntegral.integral_neg] at hmono; linarith
      · have hs_ge1 : 1 ≤ p.2 := by omega
        let q : ℕ × ℕ := (p.1, p.2 - 1)
        have hq_sum : q.1 + q.2 = k := by dsimp only [q]; omega
        have hq_om : q ∈ Omega := by rw [mem_Omega_iff, hq_sum]; exact hk
        have hpeq : (q.1, q.2 + 1) = p := Prod.ext rfl (by dsimp only [q]; omega)
        have hle_pt : ∀ τ ∈ Set.Icc (t / 2) t,
            delr (fluxR a b (c τ)) p + dels (fluxS aDot bDot (c τ)) p ≤
              -(aDot q * c τ (0, 1) * c τ q) := fun τ hτ ↦ by
          have hτ0 : 0 ≤ τ := by linarith [hτ.1]
          have hcx := hSol.2.1 τ (by simp [hτ0]); have hz := hzero_on τ hτ
          have hR_le : delr (fluxR a b (c τ)) p ≤ 0 := by
            rw [delr_def, extOmega_of_mem hp_om, fluxR_apply, hz, mul_zero, zero_sub,
              ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : p.1 = 0) h), sub_zero]
            exact neg_nonpos.mpr (mul_nonneg (hRates p hp_om).2.2.1
              (hcx.nonneg (succ_fst_mem_Omega p)))
          have hS_le : dels (fluxS aDot bDot (c τ)) p ≤ -(aDot q * c τ (0, 1) * c τ q) := by
            rw [dels_def, extOmega_of_mem hp_om, ite_eq_right_iff.mpr (by omega),
              extOmega_of_mem hq_om, fluxS_apply, fluxS_apply, hpeq, hz, mul_zero, mul_zero,
              zero_sub, sub_zero]
            have hb_nn := mul_nonneg (hRates p hp_om).2.2.2 (hcx.nonneg (succ_snd_mem_Omega p))
            linarith
          linarith
        have hcont_g : ContinuousOn (fun τ ↦ aDot q * c τ (0, 1) * c τ q) (Set.Icc (t / 2) t) :=
          (continuousOn_const.mul (hcontIcc (by linarith) (0, 1) zero_one_mem_Omega)).mul
            (hcontIcc (by linarith) q hq_om)
        have hmono := intervalIntegral.integral_mono_on (by linarith) hInt_rhs
          (hcont_g.neg.intervalIntegrable_of_Icc (by linarith)) hle_pt
        have hpos_int : 0 < ∫ τ in (t / 2)..t, aDot q * c τ (0, 1) * c τ q :=
          intervalIntegral.integral_pos (by linarith) hcont_g
            (fun τ hτ ↦ mul_nonneg (mul_nonneg (hRates q hq_om).2.1
              (hmon_pos false τ (by linarith [hτ.1])).le) (ih q hq_sum τ (by linarith [hτ.1])).le)
            ⟨3 * t / 4, ⟨by linarith, by linarith⟩,
              mul_pos (mul_pos (hPos q hq_om).2.1 (hmon_pos false (3 * t / 4) (by linarith)))
                (ih q hq_sum (3 * t / 4) (by linarith))⟩
        change _ ≤ ∫ τ in (t / 2)..t, -(aDot q * c τ (0, 1) * c τ q) at hmono
        rw [intervalIntegral.integral_neg] at hmono; linarith
  exact fun t ht p hp ↦ hind (p.1 + p.2) (mem_Omega_iff.mp hp) p rfl t ht

end Papers.arxiv_2609_29891
