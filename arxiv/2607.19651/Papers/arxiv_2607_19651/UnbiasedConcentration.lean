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

public import Papers.arxiv_2607_19651.UnbiasedExistence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Concentration of `\mu^\beta` and Fast Ladder Hitting (`Theorem 2`, `theo2coro2`)

This module formalizes the concentration and fast-consensus results of Section 5.2
in Penafiel and Laxa (`arXiv:2607.19651`) for the unbiased model:
- `theorem_2_part1` (Theorem 2, Part 1): concentration of the continuous-time
  invariant measure `\mu^\beta` on the ladder set `\mathcal{L}`.
- `theorem_2_part2_le`, `theorem_2_part2`, and `theorem_2_part2_uniform`
  (Theorem 2, Part 2): uniform fast hitting of `\mathcal{L}` from `u \ne 0`.
- `theo2coro2_independent_lower`, `theo2coro2_independent_false`, `theo2coro2_literal_false`,
  `hasLaw_unbiasedZero_jumpTime_one`, `theo2coro2_repaired_add_le`, and `theo2coro2_repaired`
  (Corollary 11): refutation of the independent-`\tau` formulation together
  with the sharp coupled `T_1^{\beta,0}` repair and step-one exponential domination bound.
-/

public section

namespace Papers.arxiv_2607_19651

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

private theorem m_sub_one_pos_uc {M : ℕ} (hM : 2 ≤ M) : 0 < (M : ℝ) - 1 := by
  have : (2 : ℝ) ≤ M := by exact_mod_cast hM
  linarith

private theorem one_div_sub_pos_uc {M : ℕ} (hM : 2 ≤ M) : 0 < 1 / ((M : ℝ) - 1) :=
  div_pos zero_lt_one (m_sub_one_pos_uc hM)

/-! ### Theorem 2: Concentration of `\mu^\beta` and fast hitting of `\mathcal{L}` -/

private lemma unbiasedZero_notMem_totalLadderSet {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) :
    unbiasedZero N M ∉ unbiasedSet (totalLadderSet N M) := by
  intro hmem; obtain ⟨o, ho⟩ := mem_totalLadderSet_iff.mp (mem_unbiasedSet_iff.mp hmem)
  rcases mem_ladderSet_iff.mp ho with ⟨_, ⟨f, hf⟩, _⟩
  have h1 := hf (f.symm ⟨1, by omega⟩)
  rw [val_unbiasedZero, Matrix.zero_apply, Equiv.apply_symm_apply] at h1; norm_num at h1

private lemma unbiased_piOp_ne_zero_of_isGreedyPair {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 2 ≤ N) (hM : 2 ≤ M) {v : Matrix (Fin N) (Fin M) ℝ} (hv : v ∈ unbiasedStateSpace N M)
    {a : Fin N} {o : Fin M} (hg : IsGreedyPair v (a, o)) : piOp a o v ≠ 0 := by
  intro h0; have hv_eq := piOp_eq_zero_iff_preZeroMatrix hv a o h0
  let b₁ : Fin N := ⟨if a.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hb₁ : b₁ ≠ a := fun h ↦ by
    have hv' := congrArg Fin.val h; dsimp [b₁] at hv'; split_ifs at hv' <;> omega
  let p₁ : Fin M := ⟨if o.1 = 0 then 1 else 0, by have := hM; split_ifs <;> omega⟩
  have hp₁ : p₁ ≠ o := fun h ↦ by
    have hv' := congrArg Fin.val h; dsimp [p₁] at hv'; split_ifs at hv' <;> omega
  have h1 : v a o = 0 := by rw [hv_eq]; simp [preZeroMatrix_apply]
  have h2 : v b₁ p₁ = 1 / ((M : ℝ) - 1) := by
    rw [hv_eq]; simp [preZeroMatrix_apply, hb₁, hp₁]
  linarith [one_div_sub_pos_uc hM, isGreedyPair_iff.mp hg, le_maxEntry v b₁ p₁]

/-- Part 1 of Theorem 2: there exists `C > 0` depending only on `N, M` such that
`\mu^\beta(\mathcal{L}) \ge 1 - C e^{-\beta / (M - 1)}` for all `β ≥ 0`. -/
theorem theorem_2_part1 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ} (hβ : 0 ≤ β),
      1 - C * Real.exp (-β / ((M : ℝ) - 1)) ≤
        (unbiasedInvariantMeasure hN hM hβ).real (unbiasedSet (totalLadderSet N M)) := by
  classical
  let K₀ := (M + 1) * N; let boxFin := (unbiasedBoundedBox_finite (N := N) hM).toFinset
  let C_num : ℝ := ((N * M : ℝ) ^ (K₀ + 2)) + (boxFin.card : ℝ) * ((N * M : ℝ) ^ (K₀ + 1)) + 1
  let C_den : ℝ := (M * N : ℝ) * ((2 * M * N : ℝ) ^ K₀)
  let C : ℝ := max 1 (C_num * C_den)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun {β} hβ ↦ ?_⟩
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · exact (show 1 - C * Real.exp (-0 / ((M : ℝ) - 1)) ≤ 0 by
      simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
      linarith [le_max_left (1 : ℝ) (C_num * C_den)]).trans measureReal_nonneg
  · let P := unbiasedProcess N M hM β; let μ := unbiasedEmbeddedInvariant hN hM hβ
    let π := unbiasedInvariantMeasure hN hM hβ; let L := unbiasedSet (totalLadderSet N M)
    let W : ℝ := (P.rateWeightedMeasure μ Set.univ).toReal
    let w : UnbiasedState N M → ℝ := fun s ↦ (P.totalRate s)⁻¹ * μ.real {s}
    have hπ_eq (s) : π.real {s} = W⁻¹ * w s := by
      dsimp only [π]; rw [unbiasedInvariantMeasure_def]
      exact P.stationaryMeasureOfEmbedded_real_singleton μ s
    have hW_ne0 : W ≠ 0 := fun h0 ↦ by
      have h1 := tsum_measureReal_singleton_univ π
      have hz : (∑' s : UnbiasedState N M, π.real {s}) = 0 := by
        simp_rw [hπ_eq, h0, inv_zero, zero_mul, tsum_zero]
      linarith
    have hW_pos : 0 < W := lt_of_le_of_ne ENNReal.toReal_nonneg hW_ne0.symm
    have hW_mul (A : Set (UnbiasedState N M)) : W * π.real A = ∑' s, A.indicator w s := by
      rw [measureReal_eq_tsum_indicator π A, ← tsum_mul_left]
      exact tsum_congr fun s ↦ by
        by_cases hs : s ∈ A <;> simp [hs, hπ_eq s, ← mul_assoc, mul_inv_cancel₀ hW_ne0]
    have hsumm_term (A : Set (UnbiasedState N M)) : Summable (A.indicator w) :=
      (Summable.mul_left (M : ℝ)⁻¹ (summable_measureReal_singleton μ)).of_nonneg_of_le
        (fun s ↦ Set.indicator_apply_nonneg fun _ ↦
          mul_nonneg (inv_nonneg.mpr (P.totalRate_pos s).le) measureReal_nonneg)
        fun s ↦ by
          by_cases hs : s ∈ A
          · rw [Set.indicator_of_mem hs]
            exact mul_le_mul_of_nonneg_right (inv_anti₀ (Nat.cast_pos.mpr (NeZero.pos M))
              (unbiased_totalRate_ge hM β s)) measureReal_nonneg
          · rw [Set.indicator_of_notMem hs]; positivity
    have hμL_ge : ((2 * M * N : ℝ) ^ K₀)⁻¹ ≤ μ.real L := by
      have hprob_comp : ENNReal.ofReal (zetaBeta N M β ^ K₀) ≤ μ L := by
        dsimp only [μ]
        rw [← Kernel.Invariant.pow_comp (unbiasedEmbeddedInvariant_invariant hN hM hβ) K₀,
          Measure.bind_apply (DiscreteMeasurableSpace.forall_measurableSet L)
            (P.embeddedKernel ^ K₀).aemeasurable]
        calc ENNReal.ofReal (zetaBeta N M β ^ K₀)
            = ∫⁻ _, ENNReal.ofReal (zetaBeta N M β ^ K₀) ∂μ := by simp
          _ ≤ ∫⁻ v, (P.embeddedKernel ^ K₀) v L ∂μ := lintegral_mono fun v ↦ by
            rw [P.embeddedKernel_pow_apply v K₀ L]
            exact (prop4 hM hβ v K₀).trans (measure_mono fun ω hω ↦ mem_unbiasedSet_iff.mpr
              (prop3 (by omega : 2 ≤ N) hM β v fun j hj ↦
                (Set.mem_iInter.mp ((Set.mem_iInter.mp hω) j)) (Finset.mem_range.mpr hj)))
      have hreal := ENNReal.toReal_mono (measure_ne_top μ L) hprob_comp
      rw [ENNReal.toReal_ofReal (pow_nonneg (zetaBeta_pos N M β).le _)] at hreal
      have hzeta_ge : (2 * M * N : ℝ)⁻¹ ≤ zetaBeta N M β := by
        rw [zetaBeta_def, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
        have hexp : (1 : ℝ) ≤ Real.exp (β / ((M : ℝ) - 1)) :=
          Real.one_le_exp (div_nonneg hβ (m_sub_one_pos_uc hM).le)
        have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
        have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
        nlinarith [show (1 : ℝ) ≤ (M : ℝ) * (N : ℝ) by nlinarith]
      rw [← inv_pow]; exact (pow_le_pow_left₀ (by positivity) hzeta_ge K₀).trans hreal
    have hL_rate_le (l : UnbiasedState N M) (hl : l ∈ L) :
        P.totalRate l ≤ (M * N : ℝ) * Real.exp (β * ((N : ℝ) - 1)) := by
      obtain ⟨o, ho⟩ := mem_totalLadderSet_iff.mp (mem_unbiasedSet_iff.mp hl)
      rcases mem_ladderSet_iff.mp ho with ⟨_, ⟨f, hf⟩, hother⟩
      have hle_N1 (a : Fin N) (p : Fin M) : l.val a p ≤ (N : ℝ) - 1 := by
        by_cases hpo : p = o
        · subst hpo; rw [hf a, ← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ N)]
          exact_mod_cast Nat.le_pred_of_lt (f a).2
        · rw [hother a p hpo, hf a]
          have hnp : -((f a : ℕ) : ℝ) / ((M : ℝ) - 1) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _))
              (m_sub_one_pos_uc hM).le
          have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
          linarith
      rw [unbiasedProcess_totalRate]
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
          = c_inv * ((2 * M * N : ℝ) ^ K₀)⁻¹ := by dsimp [C_den, c_inv]; rw [mul_inv, mul_inv]; ring
        _ ≤ c_inv * μ.real L := mul_le_mul_of_nonneg_left hμL_ge (by positivity)
        _ ≤ W * π.real L := htsum_ge
    let E : ℝ := Real.exp (-β * ((N : ℝ) - 1 + 1 / ((M : ℝ) - 1)))
    let A₁ : Set (UnbiasedState N M) := {unbiasedZero N M}
    let A₂ : Set (UnbiasedState N M) := unbiasedBoundedBox N M ∩ Lᶜ ∩ {unbiasedZero N M}ᶜ
    let A₃ : Set (UnbiasedState N M) := (unbiasedBoundedBox N M)ᶜ ∩ Lᶜ
    have hWLc_le : W * π.real Lᶜ ≤
        ∑' s, A₁.indicator w s + ∑' s, A₂.indicator w s + ∑' s, A₃.indicator w s := by
      rw [hW_mul Lᶜ, ← (hsumm_term A₁).tsum_add (hsumm_term A₂),
        ← ((hsumm_term A₁).add (hsumm_term A₂)).tsum_add (hsumm_term A₃)]
      refine Summable.tsum_le_tsum (fun s ↦ ?_) (hsumm_term Lᶜ)
        (((hsumm_term A₁).add (hsumm_term A₂)).add (hsumm_term A₃))
      have hind (S : Set (UnbiasedState N M)) : 0 ≤ S.indicator w s :=
        Set.indicator_apply_nonneg fun _ ↦
          mul_nonneg (inv_nonneg.mpr (P.totalRate_pos s).le) measureReal_nonneg
      by_cases hsL : s ∈ L
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hsL)]
        linarith [hind A₁, hind A₂, hind A₃]
      · rw [Set.indicator_of_mem (Set.mem_compl hsL)]
        by_cases h0 : s = unbiasedZero N M
        · rw [Set.indicator_of_mem h0]; linarith [hind A₂, hind A₃]
        · by_cases hbox : s ∈ unbiasedBoundedBox N M
          · rw [Set.indicator_of_mem (show s ∈ A₂ from ⟨⟨hbox, hsL⟩, h0⟩)]
            linarith [hind A₁, hind A₃]
          · rw [Set.indicator_of_mem (show s ∈ A₃ from ⟨hbox, hsL⟩)]
            linarith [hind A₁, hind A₂]
    have hf₁_bd : ∑' s, A₁.indicator w s ≤ ((N * M : ℝ) ^ (K₀ + 2)) * E := by
      rw [tsum_eq_single (unbiasedZero N M) fun s hs ↦ Set.indicator_of_notMem hs _,
        Set.indicator_of_mem (Set.mem_singleton _)]
      have hr : (1 : ℝ) ≤ P.totalRate (unbiasedZero N M) :=
        (by exact_mod_cast NeZero.pos M : (1 : ℝ) ≤ M).trans
          (unbiased_totalRate_ge hM β (unbiasedZero N M))
      exact (mul_le_of_le_one_left measureReal_nonneg (inv_le_one_of_one_le₀ hr)).trans
        (theo2coro1 hN hM hβ_pos)
    have hf₂_bd : ∑' s, A₂.indicator w s ≤ (boxFin.card : ℝ) * ((N * M : ℝ) ^ (K₀ + 1)) * E := by
      rw [tsum_eq_sum (s := boxFin) fun s hs ↦ Set.indicator_of_notMem
        (fun (h : s ∈ A₂) ↦ hs ((unbiasedBoundedBox_finite hM).mem_toFinset.mpr h.1.1)) _]
      refine (Finset.sum_le_sum fun s _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc])
      by_cases hcond : s ∈ A₂
      · rw [Set.indicator_of_mem hcond]
        have hnot_hat : s.val ∉ totalHatLadderSet N M := fun hhat ↦ by
          obtain ⟨o, ho⟩ := mem_totalHatLadderSet_iff.mp hhat
          rcases mem_hatLadderSet_iff.mp ho with ⟨hsS, hk, hinj, _, hother⟩
          let k_fun : Fin N → ℕ := fun a ↦ Classical.choose (hk a)
          have hkf (a) : s.val a o = (k_fun a : ℝ) := Classical.choose_spec (hk a)
          let kn : Fin N → Fin N := fun a ↦ ⟨k_fun a, by
            exact_mod_cast (hkf a) ▸ (mem_unbiasedBoundedBox_iff.mp hcond.1.1 a o).2⟩
          have hinj_kn : Function.Injective kn := fun a b hab ↦ hinj
            (by dsimp only; rw [hkf a, hkf b, show k_fun a = k_fun b from congrArg Fin.val hab])
          exact hcond.1.2 (mem_unbiasedSet_iff.mpr (mem_totalLadderSet_iff.mpr ⟨o,
            mem_ladderSet_iff.mpr ⟨hsS, ⟨Equiv.ofBijective kn
              ((Fintype.bijective_iff_injective_and_card kn).mpr ⟨hinj_kn, rfl⟩),
              fun a ↦ hkf a⟩, hother⟩⟩))
        have hinv : (P.totalRate s)⁻¹ ≤ Real.exp (-β / ((M : ℝ) - 1)) := by
          rw [show -β / ((M : ℝ) - 1) = -(β / ((M : ℝ) - 1)) by ring, Real.exp_neg]
          exact inv_anti₀ (Real.exp_pos _) (unbiased_totalRate_ne_zero_ge hM hβ hcond.2)
        calc w s = (P.totalRate s)⁻¹ * μ.real {s} := rfl
          _ ≤ Real.exp (-β / ((M : ℝ) - 1)) *
              (((N * M : ℝ) ^ (K₀ + 1)) * Real.exp (-β * ((N : ℝ) - 1))) :=
            mul_le_mul hinv (theo2prop1 hN hM hβ_pos hnot_hat) measureReal_nonneg
              (Real.exp_pos _).le
          _ = ((N * M : ℝ) ^ (K₀ + 1)) * E := by
            dsimp [E]; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      · rw [Set.indicator_of_notMem hcond]; positivity
    have hf₃_bd : ∑' s, A₃.indicator w s ≤ E := by
      have hle_term (s : UnbiasedState N M) :
          A₃.indicator w s ≤ Real.exp (-β * (N : ℝ)) * μ.real {s} := by
        by_cases hs : s ∈ A₃
        · rw [Set.indicator_of_mem hs]
          have hmax_ge : (N : ℝ) ≤ maxEntry s.val := by
            by_contra hlt; push Not at hlt; apply hs.1; rw [mem_unbiasedBoundedBox_iff]; intro a o
            have hupper (p : Fin M) : s.val a p < (N : ℝ) := (le_maxEntry s.val a p).trans_lt hlt
            refine ⟨?_, hupper o⟩
            have hsum := (mem_unbiasedStateSpace_iff.mp s.mem).2.2 a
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
            rw [unbiasedProcess_totalRate]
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
        have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
        have h1M : 1 / ((M : ℝ) - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
        nlinarith
      calc ∑' s, A₃.indicator w s ≤ ∑' s, Real.exp (-β * (N : ℝ)) * μ.real {s} :=
            Summable.tsum_le_tsum hle_term (hsumm_term A₃)
              ((summable_measureReal_singleton μ).mul_left _)
        _ = Real.exp (-β * (N : ℝ)) := by
            rw [tsum_mul_left, tsum_measureReal_singleton_univ μ, mul_one]
        _ ≤ E := hE_ge
    have hB_le : W * π.real Lᶜ ≤ C_num * E := by
      have := add_le_add (add_le_add hf₁_bd hf₂_bd) hf₃_bd
      linarith [show ((N * M : ℝ) ^ (K₀ + 2)) * E +
          (boxFin.card : ℝ) * ((N * M : ℝ) ^ (K₀ + 1)) * E + E = C_num * E by dsimp [C_num]; ring]
    have hπ_split : π.real L = 1 - π.real Lᶜ := by
      have h := measureReal_compl (μ := π) (DiscreteMeasurableSpace.forall_measurableSet L)
      rw [probReal_univ] at h; linarith
    have hL_le_W : W * π.real L ≤ W := by
      simpa [probReal_univ] using mul_le_mul_of_nonneg_left
        (measureReal_mono (Set.subset_univ L) (measure_ne_top π Set.univ)) hW_pos.le
    have hratio : π.real Lᶜ ≤ (C_num * C_den) * Real.exp (-β / ((M : ℝ) - 1)) := calc
      π.real Lᶜ = (W * π.real Lᶜ) / W := by field_simp [hW_ne0]
      _ ≤ (W * π.real Lᶜ) / (W * π.real L) :=
        div_le_div_of_nonneg_left (mul_nonneg hW_pos.le measureReal_nonneg)
          (lt_of_lt_of_le (by positivity) hWL_ge) hL_le_W
      _ ≤ (C_num * E) / (C_den * Real.exp (β * ((N : ℝ) - 1)))⁻¹ :=
        div_le_div₀ (by positivity) hB_le (by positivity) hWL_ge
      _ = (C_num * C_den) * Real.exp (-β / ((M : ℝ) - 1)) := by
        rw [div_inv_eq_mul]; dsimp [E]
        rw [mul_assoc C_num, mul_left_comm (Real.exp _), ← Real.exp_add]; ring_nf
    have hratio_C : π.real Lᶜ ≤ C * Real.exp (-β / ((M : ℝ) - 1)) :=
      hratio.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    rw [hπ_split]; linarith

/-- Uniform explicit tail bound for hitting `\mathcal{L}` from any non-zero state (`Theorem 2`
Part 2 and Lemma 13). -/
theorem theorem_2_part2_le {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) {u : UnbiasedState N M} (hu : u ≠ unbiasedZero N M)
    {t : ℝ} (ht : 0 ≤ t) :
    (markJumpClockMeasure (Fin N × Fin M)).real
        {ω | ENNReal.ofReal t < (unbiasedProcess N M hM β).hittingTime
          u (unbiasedSet (totalLadderSet N M)) ω} ≤
      (1 - zetaBeta N M β ^ ((M + 1) * N)) + (((M + 1) * N : ℕ) : ℝ) *
        Real.exp (-Real.exp (β / ((M : ℝ) - 1)) * (t / (((M + 1) * N : ℕ) : ℝ))) := by
  let P := unbiasedProcess N M hM β; let K₀ := (M + 1) * N
  let F := ⋂ j ∈ Finset.range K₀, greedyEvent hM β u j
  have hhit : ∀ ω ∈ F, P.stateAtStep u ω K₀ ∈ unbiasedSet (totalLadderSet N M) := fun ω hω ↦
    mem_unbiasedSet_iff.mpr (prop3 (by omega : 2 ≤ N) hM β u fun j hj ↦
      (Set.mem_iInter.mp ((Set.mem_iInter.mp hω) j)) (Finset.mem_range.mpr hj))
  have hne0 : ∀ ω ∈ F, ∀ j ≤ K₀, P.stateAtStep u ω j ≠ unbiasedZero N M := fun ω hω j hj ↦ by
    induction j with
    | zero => simpa using hu
    | succ j _ =>
      intro heq
      have hgr := mem_greedyEvent_iff.mp ((Set.mem_iInter.mp ((Set.mem_iInter.mp hω) j))
        (Finset.mem_range.mpr (by omega)))
      have hpi0 : piOp (P.markAtStep u ω j).1 (P.markAtStep u ω j).2
          (P.stateAtStep u ω j).val = 0 := by
        rw [← val_unbiasedStep hM, ← unbiasedProcess_step, P.markAtStep_apply,
          ← P.stateAtStep_succ, heq, val_unbiasedZero]
      exact unbiased_piOp_ne_zero_of_isGreedyPair (by omega : 2 ≤ N) hM
        (P.stateAtStep u ω j).mem hgr hpi0
  have hbound := P.markJumpClockMeasure_hittingTime_gt_of_prefix_totalRate_ge u
    (unbiasedSet (totalLadderSet N M)) (Nat.mul_pos (by omega) (by omega)) hhit ht
    fun ω hω j hj ↦ unbiased_totalRate_ne_zero_ge hM hβ (hne0 ω hω j hj.le)
  have hF_meas : MeasurableSet F := by
    rw [show F = ⋂ j ∈ Finset.range K₀,
        {ω | IsGreedyPair (P.stateAtStep u ω j).val (P.markAtStep u ω j)} by ext ω; simp [F, P]]
    exact Finset.measurableSet_biInter _ fun j _ ↦
      (P.isPrefixMeasurableSet_step_mark_pred u j (fun s i ↦ IsGreedyPair s.val i)).measurableSet
  have hF_compl : (markJumpClockMeasure (Fin N × Fin M)).real Fᶜ ≤
      1 - zetaBeta N M β ^ K₀ := by
    rw [measureReal_compl hF_meas, probReal_univ]
    have hF_ge := ENNReal.toReal_mono (measure_ne_top _ _) (prop4 hM hβ u K₀)
    rw [ENNReal.toReal_ofReal (pow_nonneg (zetaBeta_pos N M β).le _)] at hF_ge
    change zetaBeta N M β ^ K₀ ≤ (markJumpClockMeasure (Fin N × Fin M)).real F at hF_ge
    linarith
  have hreal_bd := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hbound
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at hreal_bd
  exact hreal_bd.trans (add_le_add hF_compl le_rfl)

private lemma tendsto_theorem_2_part2_rhs {N M : ℕ} (hN : 3 ≤ N) (hM : 2 ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun β : ℝ ↦
        (1 - zetaBeta N M β ^ ((M + 1) * N)) + (((M + 1) * N : ℕ) : ℝ) *
          Real.exp (-Real.exp (β / ((M : ℝ) - 1)) *
            (Real.exp (-(β / ((M : ℝ) - 1)) * (1 - δ)) / (((M + 1) * N : ℕ) : ℝ))))
      Filter.atTop (nhds 0) :=
  (tendsto_pow_add_double_exp (one_div_sub_pos_uc hM) hδ ((M + 1) * N)
    (Nat.mul_pos (Nat.succ_pos M) (by omega : 0 < N)) (zetaBeta_tendsto_one (N := N) hM)).congr
    fun β ↦ by rw [show β * (1 / ((M : ℝ) - 1)) = β / ((M : ℝ) - 1) by ring,
      show -β * (1 / ((M : ℝ) - 1)) * (1 - δ) = -(β / ((M : ℝ) - 1)) * (1 - δ) by ring]

/-- Part 2 of Theorem 2 (uniform supremum convergence): for any fixed `δ > 0`,
`\sup_{u \neq 0} \mathbb{P}(R^{\beta,u}(\mathcal{L}) > e^{-\beta (1 - \delta)/(M - 1)}) \to 0`
as `\beta \to +\infty`. -/
theorem theorem_2_part2 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun β : ℝ ↦ sSup
      ((fun u : UnbiasedState N M ↦ (markJumpClockMeasure (Fin N × Fin M)).real
        {ω | ENNReal.ofReal (Real.exp (-(β / ((M : ℝ) - 1)) * (1 - δ))) <
          (unbiasedProcess N M hM β).hittingTime u (unbiasedSet (totalLadderSet N M)) ω}) ''
        {u | u ≠ unbiasedZero N M}))
      Filter.atTop (nhds 0) := by
  let S_ne : Set (UnbiasedState N M) := {u | u ≠ unbiasedZero N M}
  rcases mem_ladderSet_iff.mp (mem_unbiasedSet_iff.mp (canonLadder_mem_ladderSet (N := N) hM 0))
    with ⟨_, ⟨f, hf⟩, _⟩
  have hSne : S_ne.Nonempty := ⟨canonLadder hM 0, fun h ↦ by
    have hval := congrFun (congrFun (congrArg UnbiasedState.val h) (f.symm ⟨1, by omega⟩)) 0
    rw [hf, Equiv.apply_symm_apply, val_unbiasedZero, Matrix.zero_apply] at hval; norm_num at hval⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_theorem_2_part2_rhs hN hM hδ) (Filter.Eventually.of_forall fun _ ↦ by
      obtain ⟨u₀, hu₀⟩ := hSne
      exact le_trans measureReal_nonneg
        (le_csSup ⟨1, by rintro _ ⟨u, _, rfl⟩; exact measureReal_le_one⟩ ⟨u₀, hu₀, rfl⟩))
    (Filter.eventually_atTop.mpr ⟨0, fun β hβ ↦ csSup_le (hSne.image _) fun _ ⟨u, hu, hu_eq⟩ ↦
      hu_eq ▸ theorem_2_part2_le hN hM hβ hu (Real.exp_pos _).le⟩)

/-- Uniform `ε`-`β₀` form of Part 2 of Theorem 2. -/
theorem theorem_2_part2_uniform {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ ε > 0, ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ u : UnbiasedState N M, u ≠ unbiasedZero N M →
      (markJumpClockMeasure (Fin N × Fin M)).real
        {ω | ENNReal.ofReal (Real.exp (-(β / ((M : ℝ) - 1)) * (1 - δ))) <
          (unbiasedProcess N M hM β).hittingTime u (unbiasedSet (totalLadderSet N M)) ω} ≤ ε := by
  intro ε hε
  obtain ⟨β₁, hβ₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_theorem_2_part2_rhs (N := N) (M := M) hN hM hδ).eventually (Iic_mem_nhds hε))
  exact ⟨max 0 β₁, fun β hβ u hu ↦ (theorem_2_part2_le hN hM ((le_max_left 0 β₁).trans hβ) hu
    (Real.exp_pos _).le).trans (hβ₁ β ((le_max_right 0 β₁).trans hβ))⟩

/-! ### Corollary 11 (disproof & coupled repair) -/

private lemma unbiasedZero_totalRate_uc {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ) :
    (unbiasedProcess N M hM β).totalRate (unbiasedZero N M) = (M : ℝ) * (N : ℝ) := by
  rw [unbiasedProcess_totalRate]; simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma unbiasedStep_ne_zero_uc {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (β : ℝ) (i : Fin N × Fin M) (hN : 3 ≤ N) :
    (unbiasedProcess N M hM β).step i (unbiasedZero N M) ≠ unbiasedZero N M := fun heq ↦ by
  let b : Fin N := ⟨if i.1.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hb : b ≠ i.1 := fun h ↦ by
    have hv := congrArg Fin.val h; dsimp [b] at hv; split_ifs at hv <;> omega
  have hv := congrFun (congrFun (congrArg UnbiasedState.val heq) b) i.2
  simp [unbiasedProcess_step, val_unbiasedStep, piOp_apply, hb] at hv

private lemma exp_prod_exp_tail_eq {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    ((expMeasure r).prod (expMeasure r)) {q : ℝ × ℝ | 0 < q.2 ∧ q.2 + a < q.1} =
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-r * a)) := by
  have hmeas : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ q.2 + a < q.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (measurable_snd.add measurable_const) measurable_fst)
  have inst_exp : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hswap : ((expMeasure r).prod (expMeasure r)) {q : ℝ × ℝ | 0 < q.2 ∧ q.2 + a < q.1} =
      ∫⁻ y, ((Set.Ioi (0 : ℝ)).indicator
        (fun y ↦ ENNReal.ofReal (Real.exp (-r * (y + a))))) y ∂(expMeasure r) := by
    rw [Measure.prod_apply_symm hmeas]; refine lintegral_congr fun y ↦ ?_
    by_cases hy : 0 < y
    · rw [Set.indicator_of_mem hy, show (fun x : ℝ ↦ (x, y)) ⁻¹'
          {q : ℝ × ℝ | 0 < q.2 ∧ q.2 + a < q.1} = Set.Ioi (y + a) by ext x; simp [hy],
        TauCeti.Probability.measure_Ioi_expMeasure hr,
        ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : 0 ≤ y + a) h, neg_mul]
    · rw [Set.indicator_of_notMem hy, show (fun x : ℝ ↦ (x, y)) ⁻¹'
          {q : ℝ × ℝ | 0 < q.2 ∧ q.2 + a < q.1} = ∅ by ext x; simp [hy], measure_empty]
  have hae : (fun y : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator
        (fun y ↦ ENNReal.ofReal (Real.exp (-r * (y + a)))) y) =ᵐ[expMeasure r]
      fun y ↦ ENNReal.ofReal (Real.exp (-r * a) * Real.exp (-r * y)) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with y hy
    rw [Set.indicator_of_mem hy, ← Real.exp_add]; congr 2; ring
  have hmgf : ∫ y : ℝ, Real.exp (-r * y) ∂(expMeasure r) = (1 / 2 : ℝ) := by
    have h := TauCeti.Probability.mgf_id_expMeasure (r := r) (t := -r) hr (by linarith)
    simp only [ProbabilityTheory.mgf, id_eq] at h; rw [h]; field_simp [hr.ne']; ring
  rw [hswap, lintegral_congr_ae hae]; simp_rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [lintegral_const_mul _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal (by
    simpa [mul_comm] using (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr).mpr
      (by linarith : -r < r)) (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _),
    hmgf, ← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm]

/-- Lower bound for Corollary 11 under an independent `Exp(MN)` variable `τ`:
for all `δ > 0` and `β ≥ 0`, the tail probability is at least
`1/2 * exp(-MN * exp(-β/(M-1) * (1-δ)))`. -/
theorem theo2coro2_independent_lower {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {δ : ℝ} (_hδ : 0 < δ) {β : ℝ} (_hβ : 0 ≤ β) :
    ENNReal.ofReal ((1 / 2 : ℝ) *
        Real.exp (-(M : ℝ) * (N : ℝ) * Real.exp (-β / ((M : ℝ) - 1) * (1 - δ)))) ≤
      ((markJumpClockMeasure (Fin N × Fin M)).prod (expMeasure ((M : ℝ) * (N : ℝ))))
        {p | ENNReal.ofReal (p.2 + Real.exp (-β / ((M : ℝ) - 1) * (1 - δ))) <
          (unbiasedProcess N M hM β).hittingTime
            (unbiasedZero N M) (unbiasedSet (totalLadderSet N M)) p.1} := by
  let P := unbiasedProcess N M hM β; let u₀ := unbiasedZero N M
  let L := unbiasedSet (totalLadderSet N M)
  let r : ℝ := (M : ℝ) * (N : ℝ); let a : ℝ := Real.exp (-β / ((M : ℝ) - 1) * (1 - δ))
  have hr : 0 < r := mul_pos (Nat.cast_pos.mpr (NeZero.pos M)) (Nat.cast_pos.mpr (NeZero.pos N))
  have inst_exp : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let f₀ : JumpClockSpace (Fin N × Fin M) → ℝ := fun ω ↦ P.stepHold u₀ (ω 0)
  have hf₀ : Measurable f₀ := (P.measurable_stepHold u₀).comp (measurable_pi_apply 0)
  have hlaw : HasLaw f₀ (expMeasure r) (markJumpClockMeasure (Fin N × Fin M)) := by
    have h1 := P.hasLaw_stepHold u₀; rw [unbiasedZero_totalRate_uc hM β] at h1
    exact h1.comp (hasLaw_eval_markJumpClockMeasure (ι := Fin N × Fin M) 0)
  let ψ : JumpClockSpace (Fin N × Fin M) × ℝ → ℝ × ℝ := fun p ↦ (f₀ p.1, p.2)
  have hψ_meas : Measurable ψ := (hf₀.comp measurable_fst).prodMk measurable_snd
  have hmap : ((markJumpClockMeasure (Fin N × Fin M)).prod (expMeasure r)).map ψ =
      (expMeasure r).prod (expMeasure r) := by
    have hp := Measure.map_prod_map (markJumpClockMeasure (Fin N × Fin M)) (expMeasure r)
      hf₀ measurable_id
    rw [hlaw.map_eq, Measure.map_id] at hp; exact hp.symm
  let S_pos : Set (JumpClockSpace (Fin N × Fin M)) := {ω | ∀ m : ℕ, 0 < P.holdAtStep u₀ ω m}
  have hsub : (ψ ⁻¹' {q : ℝ × ℝ | 0 < q.2 ∧ q.2 + a < q.1}) ∩ (S_pos ×ˢ Set.univ) ⊆
      {p | ENNReal.ofReal (p.2 + a) < P.hittingTime u₀ L p.1} := by
    rintro ⟨ω, y⟩ ⟨⟨hy, hy_lt⟩, hpos, _⟩
    have hhit_ge : ENNReal.ofReal (P.stepHold u₀ (ω 0)) ≤ P.hittingTime u₀ L ω := by
      rw [P.hittingTime_eq_iInf_of_notMem (unbiasedZero_notMem_totalLadderSet hN) hpos]
      refine le_iInf₂ fun m hm ↦ ENNReal.ofReal_le_ofReal ?_
      rw [← show P.jumpTime u₀ ω 1 = P.stepHold u₀ (ω 0) by
        rw [P.jumpTime_succ, P.jumpTime_zero, zero_add, P.holdAtStep_apply, P.stateAtStep_zero]]
      exact P.jumpTime_mono u₀ ω hm.1
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (add_nonneg hy.le (Real.exp_pos _).le)).mpr hy_lt).trans_le hhit_ge
  have hae : ∀ᵐ p ∂((markJumpClockMeasure (Fin N × Fin M)).prod (expMeasure r)),
      p ∈ S_pos ×ˢ Set.univ := by
    rw [ae_iff, show {a : JumpClockSpace (Fin N × Fin M) × ℝ | a ∉ S_pos ×ˢ Set.univ} =
        S_posᶜ ×ˢ Set.univ by ext ⟨_, _⟩; simp, Measure.prod_prod,
      show S_posᶜ = {ω | ¬ ∀ m : ℕ, 0 < P.holdAtStep u₀ ω m} from rfl,
      ae_iff.mp (P.ae_holdAtStep_pos u₀), zero_mul]
  have hset : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ q.2 + a < q.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (measurable_snd.add measurable_const) measurable_fst)
  rw [show -(M : ℝ) * (N : ℝ) * Real.exp (-β / ((M : ℝ) - 1) * (1 - δ)) = -r * a by
    dsimp [r, a]; ring]
  calc ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-r * a))
      = ((expMeasure r).prod (expMeasure r)) {q : ℝ × ℝ | 0 < q.2 ∧ q.2 + a < q.1} :=
        (exp_prod_exp_tail_eq hr (Real.exp_pos _).le).symm
    _ = ((markJumpClockMeasure (Fin N × Fin M)).prod (expMeasure r))
          (ψ ⁻¹' {q : ℝ × ℝ | 0 < q.2 ∧ q.2 + a < q.1}) := by
        rw [← hmap, Measure.map_apply hψ_meas hset]
    _ = ((markJumpClockMeasure (Fin N × Fin M)).prod (expMeasure r))
          ((ψ ⁻¹' {q : ℝ × ℝ | 0 < q.2 ∧ q.2 + a < q.1}) ∩ (S_pos ×ˢ Set.univ)) :=
        measure_congr (by filter_upwards [hae] with p hp; exact ⟨fun h ↦ ⟨h, hp⟩, And.left⟩)
    _ ≤ ((markJumpClockMeasure (Fin N × Fin M)).prod (expMeasure r))
          {p | ENNReal.ofReal (p.2 + a) < P.hittingTime u₀ L p.1} := measure_mono hsub

/-- Refutation of Corollary 11: for any `0 < δ < 1`, the independent-`τ`
tail probability is bounded below by `1/2 * exp(-MN * exp(-β/(M-1) * (1-δ))) -> 1/2`
and hence does not converge to `0` as `\beta \to +\infty`. -/
theorem theo2coro2_independent_false {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∀ {β : ℝ}, 0 ≤ β →
      ENNReal.ofReal ((1 / 2 : ℝ) *
          Real.exp (-(M : ℝ) * (N : ℝ) * Real.exp (-β / ((M : ℝ) - 1) * (1 - δ)))) ≤
        ((markJumpClockMeasure (Fin N × Fin M)).prod (expMeasure ((M : ℝ) * (N : ℝ))))
          {p | ENNReal.ofReal (p.2 + Real.exp (-β / ((M : ℝ) - 1) * (1 - δ))) <
            (unbiasedProcess N M hM β).hittingTime
              (unbiasedZero N M) (unbiasedSet (totalLadderSet N M)) p.1}) ∧
    ¬ Filter.Tendsto (fun β : ℝ ↦
        ((markJumpClockMeasure (Fin N × Fin M)).prod (expMeasure ((M : ℝ) * (N : ℝ)))).real
          {p | ENNReal.ofReal (p.2 + Real.exp (-β / ((M : ℝ) - 1) * (1 - δ))) <
            (unbiasedProcess N M hM β).hittingTime
              (unbiasedZero N M) (unbiasedSet (totalLadderSet N M)) p.1})
        Filter.atTop (nhds 0) := by
  refine ⟨fun {β} hβ ↦ theo2coro2_independent_lower hN hM hδ0 hβ, fun htend ↦ ?_⟩
  have h1δ : 0 < (1 - δ) / ((M : ℝ) - 1) := div_pos (sub_pos.mpr hδ1) (m_sub_one_pos_uc hM)
  have hexp_lim : Filter.Tendsto (fun β : ℝ ↦
      (1 / 2 : ℝ) * Real.exp (-(M : ℝ) * (N : ℝ) * Real.exp (-β / ((M : ℝ) - 1) * (1 - δ))))
      Filter.atTop (nhds (1 / 2)) := by
    have hinner : Filter.Tendsto (fun β : ℝ ↦ Real.exp (-β / ((M : ℝ) - 1) * (1 - δ)))
        Filter.atTop (nhds 0) :=
      (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.atTop_mul_const h1δ Filter.tendsto_id))).congr
        fun β ↦ by simp only [Function.comp_apply, id_eq]; congr 1; ring
    simpa using ((Real.continuous_exp.tendsto (-(M : ℝ) * (N : ℝ) * 0)).comp
      (tendsto_const_nhds.mul hinner)).const_mul (1 / 2 : ℝ)
  obtain ⟨β₁, hβ₁⟩ := Filter.eventually_atTop.mp
    (hexp_lim.eventually (Ici_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2)))
  obtain ⟨β₂, hβ₂⟩ := Filter.eventually_atTop.mp
    (htend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  let β := max 0 (max β₁ β₂)
  have inst_exp : IsProbabilityMeasure (expMeasure ((M : ℝ) * (N : ℝ))) :=
    isProbabilityMeasure_expMeasure (by positivity)
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _)
    (theo2coro2_independent_lower (N := N) (M := M) hN hM hδ0 (le_max_left 0 (max β₁ β₂)))
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  have h1 := hβ₁ β ((le_max_left β₁ β₂).trans (le_max_right 0 _))
  have h2 := hβ₂ β ((le_max_right β₁ β₂).trans (le_max_right 0 _))
  dsimp only [β, Measure.real] at h1 h2; linarith

/-- Literal universal statement of Corollary 11 is false for independent `τ`. -/
theorem theo2coro2_literal_false {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M) :
    ¬ (∀ δ : ℝ, 0 < δ → Filter.Tendsto (fun β : ℝ ↦
        ((markJumpClockMeasure (Fin N × Fin M)).prod (expMeasure ((M : ℝ) * (N : ℝ)))).real
          {p | ENNReal.ofReal (p.2 + Real.exp (-β / ((M : ℝ) - 1) * (1 - δ))) <
            (unbiasedProcess N M hM β).hittingTime
              (unbiasedZero N M) (unbiasedSet (totalLadderSet N M)) p.1})
        Filter.atTop (nhds 0)) := fun h ↦
  (theo2coro2_independent_false hN hM (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).2 (h (1 / 2) (by norm_num))

/-- The coupled first jump time `\tau(\omega) = T_1^{\beta,0}(\omega)` from `unbiasedZero N M`
follows `Exp(MN)`. -/
theorem hasLaw_unbiasedZero_jumpTime_one {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ) :
    HasLaw (fun ω : JumpClockSpace (Fin N × Fin M) ↦
        (unbiasedProcess N M hM β).jumpTime (unbiasedZero N M) ω 1)
      (expMeasure ((M : ℝ) * (N : ℝ))) (markJumpClockMeasure (Fin N × Fin M)) := by
  let P := unbiasedProcess N M hM β; let u₀ := unbiasedZero N M
  have h1 := P.hasLaw_stepHold u₀; rw [unbiasedZero_totalRate_uc hM β] at h1
  have heq : P.stepHold u₀ ∘ (fun ω : JumpClockSpace (Fin N × Fin M) ↦ ω 0) =
      fun ω ↦ P.jumpTime u₀ ω 1 := funext fun ω ↦ by
    rw [Function.comp_apply, P.jumpTime_succ, P.jumpTime_zero, zero_add, P.holdAtStep_apply,
      P.stateAtStep_zero]
  exact heq ▸ h1.comp (hasLaw_eval_markJumpClockMeasure (ι := Fin N × Fin M) 0)

/-- Coupled step-one exponential domination bound for `unbiasedZero N M` (used in `theo3lemm1`).
-/
theorem theo2coro2_repaired_add_le {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    (β : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {c : ℝ≥0∞}
    (hc : ∀ u : UnbiasedState N M, u ≠ unbiasedZero N M →
      markJumpClockMeasure (Fin N × Fin M)
        {ω | ENNReal.ofReal t < (unbiasedProcess N M hM β).hittingTime
          u (unbiasedSet (totalLadderSet N M)) ω} ≤ c) :
    markJumpClockMeasure (Fin N × Fin M)
        {ω | ENNReal.ofReal (s + t) < (unbiasedProcess N M hM β).hittingTime
          (unbiasedZero N M) (unbiasedSet (totalLadderSet N M)) ω} ≤
      ENNReal.ofReal (Real.exp (-(M : ℝ) * (N : ℝ) * s)) + c := by
  let P := unbiasedProcess N M hM β
  have h := P.markJumpClockMeasure_hittingTime_gt_add_le_stepOne
    (unbiasedZero_notMem_totalLadderSet hN) hs ht
    (fun i ↦ hc (P.step i (unbiasedZero N M)) (unbiasedStep_ne_zero_uc hM β i hN))
  rwa [unbiasedZero_totalRate_uc hM β, neg_mul,
    show -((M : ℝ) * (N : ℝ) * s) = -(M : ℝ) * (N : ℝ) * s by ring] at h

/-- Sharp coupled repair of Corollary 11: with
`\tau(\omega) = T_1^{\beta,0}(\omega) \sim \mathrm{Exp}(MN)`, the coupled tail probability
converges to `0` as `\beta \to +\infty`. -/
theorem theo2coro2_repaired {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun β : ℝ ↦ (markJumpClockMeasure (Fin N × Fin M)).real
      {ω | ENNReal.ofReal ((unbiasedProcess N M hM β).jumpTime (unbiasedZero N M) ω 1 +
          Real.exp (-β / ((M : ℝ) - 1) * (1 - δ))) <
        (unbiasedProcess N M hM β).hittingTime
          (unbiasedZero N M) (unbiasedSet (totalLadderSet N M)) ω})
      Filter.atTop (nhds 0) := by
  classical
  let u₀ := unbiasedZero N M; let L := unbiasedSet (totalLadderSet N M)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_theorem_2_part2_rhs hN hM hδ) (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Filter.eventually_atTop.mpr ⟨0, fun β hβ ↦ ?_⟩)
  let P := unbiasedProcess N M hM β; let t : ℝ := Real.exp (-β / ((M : ℝ) - 1) * (1 - δ))
  let rhs := (1 - zetaBeta N M β ^ ((M + 1) * N)) + (((M + 1) * N : ℕ) : ℝ) *
    Real.exp (-Real.exp (β / ((M : ℝ) - 1)) * (t / (((M + 1) * N : ℕ) : ℝ)))
  have hpre (i : Fin N × Fin M) : IsPrefixMeasurableSet 1
      {ω : JumpClockSpace (Fin N × Fin M) | P.stepMark u₀ (ω 0) = i} :=
    isPrefixMeasurableSet_iff.mpr ⟨(fun p : Fin 1 → Fin N × Fin M → ℝ ↦ p 0) ⁻¹'
      {w | P.stepMark u₀ w = i},
      (P.measurableSet_stepMark_eq u₀ i).preimage (measurable_pi_apply 0), rfl⟩
  let piece (i : Fin N × Fin M) : Set (JumpClockSpace (Fin N × Fin M)) :=
    {ω | P.stepMark u₀ (ω 0) = i} ∩
      shiftJumpClock 1 ⁻¹' {ω' | ENNReal.ofReal t < P.hittingTime (P.step i u₀) L ω'}
  have hsub : {ω : JumpClockSpace (Fin N × Fin M) |
        ENNReal.ofReal (P.jumpTime u₀ ω 1 + t) < P.hittingTime u₀ L ω} ∩
        {ω | ∀ m : ℕ, 0 < P.holdAtStep u₀ ω m} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin N × Fin M)), piece i := by
    intro ω ⟨hhit, hpos⟩; refine Set.mem_biUnion (Finset.mem_univ (P.stepMark u₀ (ω 0))) ⟨rfl, ?_⟩
    have hadd := P.hittingTime_eq_jumpTime_add_of_avoid (k := 1) (θ := L) (fun j hj ↦ by
      obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
      simpa using unbiasedZero_notMem_totalLadderSet hN) hpos
    rw [Set.mem_ofPred_eq, hadd, show P.stateAtStep u₀ ω 1 = P.step (P.stepMark u₀ (ω 0)) u₀ by
      rw [P.stateAtStep_succ, P.stateAtStep_zero],
      ENNReal.ofReal_add (P.jumpTime_nonneg u₀ ω 1) (Real.exp_pos _).le] at hhit
    exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).mp hhit
  have hcongr : markJumpClockMeasure (Fin N × Fin M)
        {ω | ENNReal.ofReal (P.jumpTime u₀ ω 1 + t) < P.hittingTime u₀ L ω} =
      markJumpClockMeasure (Fin N × Fin M)
        ({ω | ENNReal.ofReal (P.jumpTime u₀ ω 1 + t) < P.hittingTime u₀ L ω} ∩
          {ω | ∀ m : ℕ, 0 < P.holdAtStep u₀ ω m}) :=
    measure_congr (by filter_upwards [P.ae_holdAtStep_pos u₀] with ω hp
                      exact ⟨fun h ↦ ⟨h, hp⟩, And.left⟩)
  have hdisj : ((Finset.univ : Finset (Fin N × Fin M)) : Set _).PairwiseDisjoint piece :=
    fun _ _ _ _ hij ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.1.symm.trans h2.1)
  have heval : markJumpClockMeasure (Fin N × Fin M)
      {ω | ENNReal.ofReal (P.jumpTime u₀ ω 1 + t) < P.hittingTime u₀ L ω} ≤
      ENNReal.ofReal rhs := by
    rw [hcongr]; refine (measure_mono hsub).trans ?_
    rw [measure_biUnion_finset hdisj fun i _ ↦ (hpre i).measurableSet.inter
      ((measurableSet_lt measurable_const (P.measurable_hittingTime _ L)).preimage
        (measurable_shiftJumpClock 1))]
    calc ∑ i : Fin N × Fin M, markJumpClockMeasure (Fin N × Fin M) (piece i)
        = ∑ i : Fin N × Fin M, jumpClockStepMeasure (Fin N × Fin M) {w | P.stepMark u₀ w = i} *
            markJumpClockMeasure (Fin N × Fin M)
              {ω' | ENNReal.ofReal t < P.hittingTime (P.step i u₀) L ω'} :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [markJumpClockMeasure_inter_preimage_shiftJumpClock (hpre i)
              (measurableSet_lt measurable_const (P.measurable_hittingTime _ L)),
              show {ω : JumpClockSpace (Fin N × Fin M) | P.stepMark u₀ (ω 0) = i} =
                (fun ω ↦ ω 0) ⁻¹' {w | P.stepMark u₀ w = i} from rfl,
              ← Measure.map_apply (measurable_pi_apply 0) (P.measurableSet_stepMark_eq u₀ i),
              (hasLaw_eval_markJumpClockMeasure (ι := Fin N × Fin M) 0).map_eq]
      _ ≤ ∑ i : Fin N × Fin M,
            jumpClockStepMeasure (Fin N × Fin M) {w | P.stepMark u₀ w = i} * ENNReal.ofReal rhs :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
            have h2 := ENNReal.ofReal_le_ofReal (theorem_2_part2_le hN hM hβ
              (unbiasedStep_ne_zero_uc hM β i hN) (t := t) (Real.exp_pos _).le)
            rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h2) bot_le
      _ = ENNReal.ofReal rhs := by
          have huniv : (⋃ i ∈ (Finset.univ : Finset (Fin N × Fin M)),
              {w : Fin N × Fin M → ℝ | P.stepMark u₀ w = i}) = Set.univ := by ext w; simp
          have hdisj' : ((Finset.univ : Finset (Fin N × Fin M)) : Set _).PairwiseDisjoint
              (fun i ↦ {w : Fin N × Fin M → ℝ | P.stepMark u₀ w = i}) := fun _ _ _ _ hij ↦
            Set.disjoint_left.mpr fun _ h1 h2 ↦
              hij ((Set.mem_ofPred_eq.mp h1).symm.trans (Set.mem_ofPred_eq.mp h2))
          rw [← Finset.sum_mul, ← measure_biUnion_finset hdisj'
            fun i _ ↦ P.measurableSet_stepMark_eq u₀ i, huniv, measure_univ, one_mul]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top heval
  rw [ENNReal.toReal_ofReal (add_nonneg (sub_nonneg.mpr (pow_le_one₀ (zetaBeta_pos N M β).le
    (zetaBeta_le_one N M β))) (by positivity))] at hreal
  change (markJumpClockMeasure (Fin N × Fin M)).real
    {ω | ENNReal.ofReal (P.jumpTime u₀ ω 1 + t) < P.hittingTime u₀ L ω} ≤ rhs at hreal
  have ht_eq : t = Real.exp (-(β / ((M : ℝ) - 1)) * (1 - δ)) := by simp only [t, neg_div]
  rwa [← ht_eq]

end Papers.arxiv_2607_19651
