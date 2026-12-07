module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Penafiel, Kádmo Laxa,
   "Metastability and phase transition in a social network model with multiple opinions",
   arXiv:2607.19651v1, https://arxiv.org/abs/2607.19651v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19651.BiasedExistence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Biased Concentration of `\mu^{\alpha,\beta}` and Fast Ladder Hitting (`Theorem 2_2`)

This module formalizes Theorem 27 from Appendix C of
Penafiel and Laxa (`arXiv:2607.19651`) for the communication-biased model (`0 < α < 1 / (M - 1)`):
- `biased_totalRate_ne_zero_ge`: uniform exponential total-rate lower bound
  `exp(β * (M - 1) * α)` on `BiasedState N M α` (from Remark 8).
- `theorem_2_2_part1` (Theorem 27, Part 1): concentration of the continuous-time
  invariant probability measure `\mu^{\alpha,\beta}` on `\mathcal{L}_\alpha` with deficit
  `O(e^{-\beta (M - 1) \alpha})`.
- `theorem_2_2_part2_le`, `theorem_2_2_part2`, and `theorem_2_2_part2_uniform`
  (Theorem 27, Part 2): uniform fast hitting of `\mathcal{L}_\alpha` on the
  timescale `e^{-\beta (M - 1) \alpha (1 - \delta)}`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_19651

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

private theorem m_sub_one_pos_bc {M : ℕ} (hM : 2 ≤ M) : 0 < (M : ℝ) - 1 := by
  have : (2 : ℝ) ≤ M := by exact_mod_cast hM
  linarith

/-! ### Jump-rate lower bound and Theorem 27 -/

/-- Every communication-biased state `u ∈ \mathcal{S}^\alpha` has total exit rate at least
`exp(β * (M - 1) * α)` (Remark 8). -/
theorem biased_totalRate_ne_zero_ge {N M : ℕ} [NeZero M] (hN : 2 ≤ N) (hM : 2 ≤ M)
    {α β : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / ((M : ℝ) - 1)) (hβ : 0 ≤ β) (u : BiasedState N M α) :
    Real.exp (β * (((M : ℝ) - 1) * α)) ≤ (biasedProcess N M hM α β).totalRate u := by
  have h := (rem_jumpratelowerboundalpha hN hM hα0 hα hβ u).2
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  linarith

/-- Part 1 of Theorem 27: for `3 ≤ N`, `2 ≤ M`, and `0 < α < 1 / (M - 1)`,
there exists `C > 0` depending only on `M, N, α` such that
`\mu^{\alpha,\beta}(\mathcal{L}_\alpha) ≥ 1 - C e^{-\beta (M - 1) \alpha}` for all `β ≥ 0`. -/
theorem theorem_2_2_part1 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ} (hβ : 0 ≤ β),
      1 - C * Real.exp (-β * (((M : ℝ) - 1) * α)) ≤
        (biasedInvariantMeasure hN hM hα0 hα hβ).real
          (biasedSet (totalBiasedLadderSet N M α)) := by
  classical
  obtain ⟨C_tilde, hC_tilde_pos, hprop⟩ := theo2prop1_2 hN hM hα0 hα
  let K₀ := biasedHorizon M N α
  let boxFin := (biasedBoundedBox_finite (N := N) hM hα0).toFinset
  let C_num : ℝ := (boxFin.card : ℝ) * C_tilde + 1
  let C_den : ℝ := (M * N : ℝ) * ((2 * M * N : ℝ) ^ K₀)
  let C : ℝ := max 1 (C_num * C_den)
  have hMsub := m_sub_one_pos_bc hM
  have hγ : 0 < gammaParam M α := gammaParam_pos_of_lt hα
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {β} hβ ↦ ?_⟩
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · exact (show 1 - C * Real.exp (-0 * (((M : ℝ) - 1) * α)) ≤ 0 by
      simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
      linarith [le_max_left (1 : ℝ) (C_num * C_den)]).trans measureReal_nonneg
  · let P := biasedProcess N M hM α β
    let μ := biasedEmbeddedInvariant hN hM hα0 hα hβ
    let π := biasedInvariantMeasure hN hM hα0 hα hβ
    let L : Set (BiasedState N M α) := biasedSet (totalBiasedLadderSet N M α)
    let W : ℝ := (P.rateWeightedMeasure μ Set.univ).toReal
    let w : BiasedState N M α → ℝ := fun s ↦ (P.totalRate s)⁻¹ * μ.real {s}
    have hπ_eq (s) : π.real {s} = W⁻¹ * w s := by
      dsimp only [π]; rw [biasedInvariantMeasure_def]
      exact P.stationaryMeasureOfEmbedded_real_singleton μ s
    have hW_ne0 : W ≠ 0 := fun h0 ↦ by
      have h1 := tsum_measureReal_singleton_univ π
      have hz : (∑' s : BiasedState N M α, π.real {s}) = 0 := by
        simp_rw [hπ_eq, h0, inv_zero, zero_mul, tsum_zero]
      linarith
    have hW_pos : 0 < W := lt_of_le_of_ne ENNReal.toReal_nonneg hW_ne0.symm
    have hW_mul (A : Set (BiasedState N M α)) : W * π.real A = ∑' s, A.indicator w s := by
      rw [measureReal_eq_tsum_indicator π A, ← tsum_mul_left]
      exact tsum_congr fun s ↦ by
        by_cases hs : s ∈ A <;> simp [hs, hπ_eq s, ← mul_assoc, mul_inv_cancel₀ hW_ne0]
    have hsumm_term (A : Set (BiasedState N M α)) : Summable (A.indicator w) :=
      (Summable.mul_left (M : ℝ)⁻¹ (summable_measureReal_singleton μ)).of_nonneg_of_le
        (fun s ↦ Set.indicator_apply_nonneg fun _ ↦
          mul_nonneg (inv_nonneg.mpr (P.totalRate_pos s).le) measureReal_nonneg)
        fun s ↦ by
          by_cases hs : s ∈ A
          · rw [Set.indicator_of_mem hs]
            exact mul_le_mul_of_nonneg_right (inv_anti₀ (Nat.cast_pos.mpr (NeZero.pos M))
              (biased_totalRate_ge hM α β s)) measureReal_nonneg
          · rw [Set.indicator_of_notMem hs]; positivity
    have hμL_ge : ((2 * M * N : ℝ) ^ K₀)⁻¹ ≤ μ.real L := by
      have hprob_comp : ENNReal.ofReal (zetaAlphaBeta N M α β ^ K₀) ≤ μ L := by
        dsimp only [μ]
        rw [← Kernel.Invariant.pow_comp (biasedEmbeddedInvariant_invariant hN hM hα0 hα hβ) K₀,
          Measure.bind_apply (DiscreteMeasurableSpace.forall_measurableSet L)
            (P.embeddedKernel ^ K₀).aemeasurable]
        calc ENNReal.ofReal (zetaAlphaBeta N M α β ^ K₀)
            = ∫⁻ _, ENNReal.ofReal (zetaAlphaBeta N M α β ^ K₀) ∂μ := by simp
          _ ≤ ∫⁻ v, (P.embeddedKernel ^ K₀) v L ∂μ := lintegral_mono fun v ↦ by
            rw [P.embeddedKernel_pow_apply v K₀ L]
            exact (prop4_2 hM hα hβ v K₀).trans (measure_mono fun ω hω ↦ mem_biasedSet_iff.mpr
              (prop3_2 (by omega : 2 ≤ N) hM hα0 hα β v fun j hj ↦
                (Set.mem_iInter.mp ((Set.mem_iInter.mp hω) j)) (Finset.mem_range.mpr hj)))
      have hreal := ENNReal.toReal_mono (measure_ne_top μ L) hprob_comp
      rw [ENNReal.toReal_ofReal (pow_nonneg (zetaAlphaBeta_pos N M α β).le _)] at hreal
      have hzeta_ge : (2 * M * N : ℝ)⁻¹ ≤ zetaAlphaBeta N M α β := by
        rw [zetaAlphaBeta_def, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
        have hexp : (1 : ℝ) ≤ Real.exp ((β / 2) * gammaParam M α) :=
          Real.one_le_exp (mul_nonneg (div_nonneg hβ two_pos.le) hγ.le)
        have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
        have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
        nlinarith [show (1 : ℝ) ≤ (M : ℝ) * (N : ℝ) by nlinarith]
      rw [← inv_pow]; exact (pow_le_pow_left₀ (by positivity) hzeta_ge K₀).trans hreal
    have hL_rate_le (l : BiasedState N M α) (hl : l ∈ L) :
        P.totalRate l ≤ (M * N : ℝ) * Real.exp (β * ((N : ℝ) - 1)) := by
      obtain ⟨o, ho⟩ := mem_totalBiasedLadderSet_iff.mp (mem_biasedSet_iff.mp hl)
      rcases mem_biasedLadderSet_iff.mp ho with ⟨_, ⟨f, hf⟩, hother⟩
      have hle_N1 (a : Fin N) (p : Fin M) : l.val a p ≤ (N : ℝ) - 1 := by
        by_cases hpo : p = o
        · subst hpo; rw [hf a, ← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ N)]
          exact_mod_cast Nat.le_pred_of_lt (f a).2
        · rw [hother a p hpo, hf a]
          have hnp : -gammaParam M α * ((f a : ℕ) : ℝ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (Nat.cast_nonneg _)
          have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
          linarith
      rw [biasedProcess_totalRate]
      refine (Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun a _ ↦
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hle_N1 a p) hβ)).trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hWL_ge : (C_den * Real.exp (β * ((N : ℝ) - 1)))⁻¹ ≤ W * π.real L := by
      let c_inv : ℝ := ((M * N : ℝ) * Real.exp (β * ((N : ℝ) - 1)))⁻¹
      have htsum_ge : c_inv * μ.real L ≤ W * π.real L := by
        rw [hW_mul L, measureReal_eq_tsum_indicator μ L, ← tsum_mul_left]
        simp_rw [show ∀ s, c_inv * L.indicator (fun x ↦ μ.real {x}) s =
          L.indicator (fun x ↦ c_inv * μ.real {x}) s from
            fun s ↦ by by_cases hs : s ∈ L <;> simp [hs]]
        refine Summable.tsum_le_tsum (fun s ↦ ?_)
          ((Summable.mul_left c_inv (summable_measureReal_singleton μ)).of_nonneg_of_le
            (fun _ ↦ Set.indicator_apply_nonneg fun _ ↦ by positivity) fun s ↦ by
              by_cases hs : s ∈ L
              · simp only [Set.indicator_of_mem hs, le_refl]
              · simp only [Set.indicator_of_notMem hs]; positivity) (hsumm_term L)
        by_cases hs : s ∈ L
        · simp only [Set.indicator_of_mem hs]
          exact mul_le_mul_of_nonneg_right
            (inv_anti₀ (P.totalRate_pos s) (hL_rate_le s hs)) measureReal_nonneg
        · simp [hs]
      calc (C_den * Real.exp (β * ((N : ℝ) - 1)))⁻¹
          = c_inv * ((2 * M * N : ℝ) ^ K₀)⁻¹ := by
            dsimp [C_den, c_inv]; rw [mul_inv, mul_inv]; ring
        _ ≤ c_inv * μ.real L := mul_le_mul_of_nonneg_left hμL_ge (by positivity)
        _ ≤ W * π.real L := htsum_ge
    let E : ℝ := Real.exp (-β * ((N : ℝ) - 1 + ((M : ℝ) - 1) * α))
    let A₂ : Set (BiasedState N M α) := biasedBoundedBox N M α ∩ Lᶜ
    let A₃ : Set (BiasedState N M α) := (biasedBoundedBox N M α)ᶜ ∩ Lᶜ
    have hWLc_le : W * π.real Lᶜ ≤ ∑' s, A₂.indicator w s + ∑' s, A₃.indicator w s := by
      rw [hW_mul Lᶜ, ← (hsumm_term A₂).tsum_add (hsumm_term A₃)]
      refine Summable.tsum_le_tsum (fun s ↦ ?_) (hsumm_term Lᶜ)
        ((hsumm_term A₂).add (hsumm_term A₃))
      have hind (S : Set (BiasedState N M α)) : 0 ≤ S.indicator w s :=
        Set.indicator_apply_nonneg fun _ ↦
          mul_nonneg (inv_nonneg.mpr (P.totalRate_pos s).le) measureReal_nonneg
      by_cases hsL : s ∈ L
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hsL)]
        linarith [hind A₂, hind A₃]
      · rw [Set.indicator_of_mem (Set.mem_compl hsL)]
        by_cases hbox : s ∈ biasedBoundedBox N M α
        · rw [Set.indicator_of_mem (show s ∈ A₂ from ⟨hbox, hsL⟩)]; linarith [hind A₃]
        · rw [Set.indicator_of_mem (show s ∈ A₃ from ⟨hbox, hsL⟩)]; linarith [hind A₂]
    have hf₂_bd : ∑' s, A₂.indicator w s ≤ (boxFin.card : ℝ) * C_tilde * E := by
      rw [tsum_eq_sum (s := boxFin) fun s hs ↦ Set.indicator_of_notMem
        (fun (h : s ∈ A₂) ↦ hs ((biasedBoundedBox_finite hM hα0).mem_toFinset.mpr h.1)) _]
      refine (Finset.sum_le_sum fun s _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc])
      by_cases hcond : s ∈ A₂
      · rw [Set.indicator_of_mem hcond]
        have hnot_hat : s.val ∉ totalBiasedHatLadderSet N M α := fun hhat ↦ by
          obtain ⟨o, ho⟩ := mem_totalBiasedHatLadderSet_iff.mp hhat
          rcases mem_biasedHatLadderSet_iff.mp ho with ⟨hsS, hk, hinj, _, hother⟩
          let k_fun : Fin N → ℕ := fun a ↦ Classical.choose (hk a)
          have hkf (a) : s.val a o = (k_fun a : ℝ) := Classical.choose_spec (hk a)
          let kn : Fin N → Fin N := fun a ↦ ⟨k_fun a, by
            exact_mod_cast (hkf a) ▸ (mem_biasedBoundedBox_iff.mp hcond.1 a o).2⟩
          have hinj_kn : Function.Injective kn := fun a b hab ↦ hinj
            (by dsimp only; rw [hkf a, hkf b, show k_fun a = k_fun b from congrArg Fin.val hab])
          exact hcond.2 (mem_biasedSet_iff.mpr (mem_totalBiasedLadderSet_iff.mpr ⟨o,
            mem_biasedLadderSet_iff.mpr ⟨hsS, ⟨Equiv.ofBijective kn
              ((Fintype.bijective_iff_injective_and_card kn).mpr ⟨hinj_kn, rfl⟩),
              fun a ↦ hkf a⟩, hother⟩⟩))
        have hinv : (P.totalRate s)⁻¹ ≤ Real.exp (-β * (((M : ℝ) - 1) * α)) := by
          rw [show -β * (((M : ℝ) - 1) * α) = -(β * (((M : ℝ) - 1) * α)) by ring, Real.exp_neg]
          exact inv_anti₀ (Real.exp_pos _)
            (biased_totalRate_ne_zero_ge (by omega : 2 ≤ N) hM hα0.le hα hβ s)
        calc w s = (P.totalRate s)⁻¹ * μ.real {s} := rfl
          _ ≤ Real.exp (-β * (((M : ℝ) - 1) * α)) *
              (C_tilde * Real.exp (-β * ((N : ℝ) - 1))) :=
            mul_le_mul hinv (hprop hβ_pos hnot_hat) measureReal_nonneg (Real.exp_pos _).le
          _ = C_tilde * E := by
            dsimp [E]; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      · rw [Set.indicator_of_notMem hcond]; positivity
    have hf₃_bd : ∑' s, A₃.indicator w s ≤ E := by
      have hle_term (s : BiasedState N M α) :
          A₃.indicator w s ≤ Real.exp (-β * (N : ℝ)) * μ.real {s} := by
        by_cases hs : s ∈ A₃
        · rw [Set.indicator_of_mem hs]
          have hmax_ge : (N : ℝ) ≤ maxEntry s.val := by
            by_contra hlt; push Not at hlt; apply hs.1; rw [mem_biasedBoundedBox_iff]; intro a o
            have hupper (p : Fin M) : s.val a p < (N : ℝ) := (le_maxEntry s.val a p).trans_lt hlt
            refine ⟨?_, hupper o⟩
            rcases mem_biasedStateSpace_iff.mp s.mem with ⟨c, _, _, hrow⟩
            have hsum_nn : 0 ≤ ∑ p : Fin M, s.val a p := by
              rw [Finset.sum_congr rfl fun p _ ↦ hrow a p, sum_biasedRow hM α (c a)]
              positivity
            have hsplit := Finset.add_sum_erase Finset.univ (fun p ↦ s.val a p) (mem_univ o)
            have hne : (Finset.univ.erase o : Finset (Fin M)).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem (mem_univ o), Finset.card_univ,
                Fintype.card_fin]; omega
            have hsum_lt := Finset.sum_lt_sum_of_nonempty hne fun p _ ↦ hupper p
            have hconst : ∑ _ ∈ Finset.univ.erase o, (N : ℝ) = ((M - 1 : ℕ) : ℝ) * (N : ℝ) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ o), Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
            have hMN : ((M - 1 : ℕ) : ℝ) * (N : ℝ) ≤ ((M * N : ℕ) : ℝ) := by
              push_cast [Nat.cast_sub (by omega : 1 ≤ M)]; linarith [Nat.cast_nonneg (α := ℝ) N]
            linarith
          obtain ⟨a₀, o₀, hao₀⟩ := exists_eq_maxEntry s.val
          have hrate_ge : Real.exp (β * (N : ℝ)) ≤ P.totalRate s := by
            rw [biasedProcess_totalRate]
            exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hao₀ ▸ hmax_ge) hβ)).trans
              ((Finset.single_le_sum (f := fun b ↦ Real.exp (β * s.val b o₀))
                (fun _ _ ↦ (Real.exp_pos _).le) (mem_univ a₀)).trans
                (Finset.single_le_sum (f := fun p ↦ ∑ b : Fin N, Real.exp (β * s.val b p))
                  (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le) (mem_univ o₀)))
          have hinv : (P.totalRate s)⁻¹ ≤ Real.exp (-β * (N : ℝ)) := by
            rw [show -β * (N : ℝ) = -(β * (N : ℝ)) by ring, Real.exp_neg]
            exact inv_anti₀ (Real.exp_pos _) hrate_ge
          exact mul_le_mul_of_nonneg_right hinv measureReal_nonneg
        · rw [Set.indicator_of_notMem hs]; positivity
      have hE_ge : Real.exp (-β * (N : ℝ)) ≤ E := Real.exp_le_exp.mpr <| by
        have hαM : ((M : ℝ) - 1) * α < 1 := by
          have := (lt_div_iff₀ hMsub).mp hα; linarith
        nlinarith
      calc ∑' s, A₃.indicator w s ≤ ∑' s, Real.exp (-β * (N : ℝ)) * μ.real {s} :=
            Summable.tsum_le_tsum hle_term (hsumm_term A₃)
              ((summable_measureReal_singleton μ).mul_left _)
        _ = Real.exp (-β * (N : ℝ)) := by
            rw [tsum_mul_left, tsum_measureReal_singleton_univ μ, mul_one]
        _ ≤ E := hE_ge
    have hB_le : W * π.real Lᶜ ≤ C_num * E := by
      have := add_le_add hf₂_bd hf₃_bd
      linarith [show (boxFin.card : ℝ) * C_tilde * E + E = C_num * E by dsimp [C_num]; ring]
    have hπ_split : π.real L = 1 - π.real Lᶜ := by
      have h := measureReal_compl (μ := π) (DiscreteMeasurableSpace.forall_measurableSet L)
      rw [probReal_univ] at h; linarith
    have hL_le_W : W * π.real L ≤ W := by
      simpa [probReal_univ] using mul_le_mul_of_nonneg_left
        (measureReal_mono (Set.subset_univ L) (measure_ne_top π Set.univ)) hW_pos.le
    have hratio : π.real Lᶜ ≤ (C_num * C_den) * Real.exp (-β * (((M : ℝ) - 1) * α)) := calc
      π.real Lᶜ = (W * π.real Lᶜ) / W := by field_simp [hW_ne0]
      _ ≤ (W * π.real Lᶜ) / (W * π.real L) :=
        div_le_div_of_nonneg_left (mul_nonneg hW_pos.le measureReal_nonneg)
          (lt_of_lt_of_le (by positivity) hWL_ge) hL_le_W
      _ ≤ (C_num * E) / (C_den * Real.exp (β * ((N : ℝ) - 1)))⁻¹ :=
        div_le_div₀ (by positivity) hB_le (by positivity) hWL_ge
      _ = (C_num * C_den) * Real.exp (-β * (((M : ℝ) - 1) * α)) := by
        rw [div_inv_eq_mul]; dsimp [E]
        rw [mul_assoc C_num, mul_left_comm (Real.exp _), ← Real.exp_add]; ring_nf
    have hratio_C : π.real Lᶜ ≤ C * Real.exp (-β * (((M : ℝ) - 1) * α)) :=
      hratio.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    rw [hπ_split]; linarith

/-- Uniform explicit tail bound for hitting `\mathcal{L}_\alpha` from any state
`u ∈ \mathcal{S}^\alpha` (Theorem 27, Part 2 and Lemma 28). -/
theorem theorem_2_2_part2_le {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) {β : ℝ} (hβ : 0 ≤ β)
    (u : BiasedState N M α) {t : ℝ} (ht : 0 ≤ t) :
    (markJumpClockMeasure (Fin N × Fin M)).real
        {ω | ENNReal.ofReal t < (biasedProcess N M hM α β).hittingTime
          u (biasedSet (totalBiasedLadderSet N M α)) ω} ≤
      (1 - zetaAlphaBeta N M α β ^ biasedHorizon M N α) + (biasedHorizon M N α : ℝ) *
        Real.exp (-Real.exp (β * (((M : ℝ) - 1) * α)) * (t / (biasedHorizon M N α : ℝ))) := by
  let P := biasedProcess N M hM α β; let K₀ := biasedHorizon M N α
  let F := ⋂ j ∈ Finset.range K₀, nearGreedyEvent hM α β u j
  have hhit : ∀ ω ∈ F, P.stateAtStep u ω K₀ ∈ biasedSet (totalBiasedLadderSet N M α) :=
    fun ω hω ↦ mem_biasedSet_iff.mpr (prop3_2 (by omega : 2 ≤ N) hM hα0 hα β u fun j hj ↦
      (Set.mem_iInter.mp ((Set.mem_iInter.mp hω) j)) (Finset.mem_range.mpr hj))
  have hK₀_pos : 0 < K₀ := Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_biasedHorizon M N α)
  have hbound := P.markJumpClockMeasure_hittingTime_gt_of_prefix_totalRate_ge u
    (biasedSet (totalBiasedLadderSet N M α)) hK₀_pos hhit ht
    fun ω _ j _ ↦ biased_totalRate_ne_zero_ge (by omega : 2 ≤ N) hM hα0.le hα hβ _
  have hF_meas : MeasurableSet F := by
    rw [show F = ⋂ j ∈ Finset.range K₀,
        {ω | IsNearGreedyPair α (P.stateAtStep u ω j).val (P.markAtStep u ω j)} by
      ext ω; simp [F, P]]
    exact Finset.measurableSet_biInter _ fun j _ ↦
      (P.isPrefixMeasurableSet_step_mark_pred u j
        (fun s i ↦ IsNearGreedyPair α s.val i)).measurableSet
  have hF_compl : (markJumpClockMeasure (Fin N × Fin M)).real Fᶜ ≤
      1 - zetaAlphaBeta N M α β ^ K₀ := by
    rw [measureReal_compl hF_meas, probReal_univ]
    have hF_ge := ENNReal.toReal_mono (measure_ne_top _ _) (prop4_2 hM hα hβ u K₀)
    rw [ENNReal.toReal_ofReal (pow_nonneg (zetaAlphaBeta_pos N M α β).le _)] at hF_ge
    change zetaAlphaBeta N M α β ^ K₀ ≤ (markJumpClockMeasure (Fin N × Fin M)).real F at hF_ge
    linarith
  have hreal_bd := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hbound
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at hreal_bd
  exact hreal_bd.trans (add_le_add hF_compl le_rfl)

private lemma tendsto_theorem_2_2_part2_rhs {N M : ℕ} (hM : 2 ≤ M)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun β : ℝ ↦
        (1 - zetaAlphaBeta N M α β ^ biasedHorizon M N α) + (biasedHorizon M N α : ℝ) *
          Real.exp (-Real.exp (β * (((M : ℝ) - 1) * α)) *
            (Real.exp (-β * (((M : ℝ) - 1) * α) * (1 - δ)) / (biasedHorizon M N α : ℝ))))
      Filter.atTop (nhds 0) :=
  tendsto_pow_add_double_exp (mul_pos (m_sub_one_pos_bc hM) hα0) hδ (biasedHorizon M N α)
    (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_biasedHorizon M N α))
    (zetaAlphaBeta_tendsto_one N M hα)

/-- Part 2 of Theorem 27 (uniform supremum convergence): for `3 ≤ N`, `2 ≤ M`,
`0 < α < 1 / (M - 1)`, and any fixed `δ > 0`,
`\sup_{u ∈ \mathcal{S}^\alpha \setminus \{0\}} \mathbb{P}(R^{\alpha,\beta,u}(\mathcal{L}_\alpha) >`
`e^{-\beta (M - 1) \alpha (1 - \delta)}) \to 0` as `\beta \to +\infty`. -/
theorem theorem_2_2_part2 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun β : ℝ ↦ sSup
      ((fun u : BiasedState N M α ↦ (markJumpClockMeasure (Fin N × Fin M)).real
        {ω | ENNReal.ofReal (Real.exp (-β * (((M : ℝ) - 1) * α) * (1 - δ))) <
          (biasedProcess N M hM α β).hittingTime
            u (biasedSet (totalBiasedLadderSet N M α)) ω}) ''
        {u : BiasedState N M α | u.val ≠ 0}))
      Filter.atTop (nhds 0) := by
  let S_ne : Set (BiasedState N M α) := {u | u.val ≠ 0}
  have hSne : S_ne.Nonempty := ⟨canonBiasedLadder α (0 : Fin M), fun h0 ↦
    biasedStateSpace_zero_notin (by omega : 2 ≤ N) hM hα0.ne'
      (h0 ▸ (canonBiasedLadder (N := N) α (0 : Fin M)).mem)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_theorem_2_2_part2_rhs (N := N) hM hα0 hα hδ) (Filter.Eventually.of_forall fun _ ↦ by
      obtain ⟨u₀, hu₀⟩ := hSne
      exact le_trans measureReal_nonneg
        (le_csSup ⟨1, by rintro _ ⟨u, _, rfl⟩; exact measureReal_le_one⟩ ⟨u₀, hu₀, rfl⟩))
    (Filter.eventually_atTop.mpr ⟨0, fun β hβ ↦ csSup_le (hSne.image _) fun _ ⟨u, _, hu_eq⟩ ↦
      hu_eq ▸ theorem_2_2_part2_le hN hM hα0 hα hβ u (Real.exp_pos _).le⟩)

/-- Uniform `ε`-`β₀` form of Part 2 of Theorem 27 for all
`u : BiasedState N M α`. -/
theorem theorem_2_2_part2_uniform {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / ((M : ℝ) - 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ ε > 0, ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ u : BiasedState N M α,
      (markJumpClockMeasure (Fin N × Fin M)).real
        {ω | ENNReal.ofReal (Real.exp (-β * (((M : ℝ) - 1) * α) * (1 - δ))) <
          (biasedProcess N M hM α β).hittingTime
            u (biasedSet (totalBiasedLadderSet N M α)) ω} ≤ ε := by
  intro ε hε
  obtain ⟨β₁, hβ₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_theorem_2_2_part2_rhs (N := N) (M := M) hM hα0 hα hδ).eventually (Iic_mem_nhds hε))
  exact ⟨max 0 β₁, fun β hβ u ↦ (theorem_2_2_part2_le hN hM hα0 hα
    ((le_max_left 0 β₁).trans hβ) u (Real.exp_pos _).le).trans
    (hβ₁ β ((le_max_right 0 β₁).trans hβ))⟩

end Papers.arxiv_2607_19651
