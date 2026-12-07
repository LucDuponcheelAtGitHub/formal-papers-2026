module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Tan, Zhen Zhang, Qing-Long Zhou, "Metric
   Poissonian Pair Correlation Property Part 1: The Case \(n+\log n\)", arXiv:2610.22836 (v2),
   https://arxiv.org/abs/2610.22836. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22836.MellinKernel

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Mellin Localization and Parseval's Identity for Dyadic Block Sums

This module formalizes Subsection 3.2, Lemma 3.2 of Bo
Tan, Zhen Zhang, and Qing-Long Zhou, *Metric Poissonian Pair Correlation Property Part 1: The Case
$n + \log n$* (`arXiv:2610.22836v2`).

Building on the Mellin kernel `Papers.arxiv_2610_22836.mellinKernel` and its non-stationary phase
bound (`Papers.arxiv_2610_22836.exists_norm_mellinKernel_le_outside`), we show that restricting
the Mellin integral to $\mathcal{T}_X = [\pi a X / 2,\, 64 \pi b X]$ ($X = J H$) incurs an
$O_{a, b, g}(N)$ error uniformly on $[a, b]$. Applying Fubini's theorem and Plancherel's identity in
$\alpha \leftrightarrow x$ and $t \leftrightarrow \log x$ yields the mean-square bound
$$\int_a^b |F_{H,J}(\alpha)|^2\,d\alpha \ll_{a, b, g}
  (J H)^{-1} \int_{\pi a J H / 2}^{64 \pi b J H} |D_J(t) Z_H(t)|^2\,dt + N^2$$
and its $L^2$-norm counterpart.

## Main declarations

- `Papers.arxiv_2610_22836.dyadicBlockSumLoc`,
  `Papers.arxiv_2610_22836.dyadicBlockSumLoc_def`: the frequency-localized dyadic block sum
  $F_{H,J}^{\mathrm{loc}}(\alpha)$ restricted to $\mathcal{T}_{J H} = [\pi a J H / 2,\,
  64 \pi b J H]$.
- `Papers.arxiv_2610_22836.exists_setIntegral_norm_sq_dyadicBlockSum_le`: Lemma 3.2 in squared
  $L^2([a, b])$ form.
- `Papers.arxiv_2610_22836.exists_sqrt_setIntegral_norm_sq_dyadicBlockSum_le`: Lemma 3.2 in
  $L^2([a, b])$ norm form.

## Source correspondence

- Subsection 3.2, localized sum $F_{H,J}^{\mathrm{loc}}(\alpha)$ and approximation
  `\eqref{eq:local-approximation}` (`n+logn.tex`, lines 823--838):
  `Papers.arxiv_2610_22836.dyadicBlockSumLoc`,
  `Papers.arxiv_2610_22836.dyadicBlockSumLoc_def`.
- Subsection 3.2, Lemma 3.2 (`\label{lem:mellin}`, `\eqref{eq:first-parseval}`,
  `\eqref{eq:second-parseval}`, lines 767--774 and 840--871):
  `Papers.arxiv_2610_22836.exists_setIntegral_norm_sq_dyadicBlockSum_le` and
  `Papers.arxiv_2610_22836.exists_sqrt_setIntegral_norm_sq_dyadicBlockSum_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology

namespace Papers.arxiv_2610_22836

/-! ### Frequency-localized dyadic block sum -/

/-- Frequency-localized dyadic block sum
$F_{H,J}^{\mathrm{loc}}(\alpha) = \frac{1}{2\pi} \int_{\pi a J H / 2}^{64 \pi b J H}
K_{JH}(\alpha, t)\, D_J(t)\, Z_H(t)\, dt$. -/
noncomputable def dyadicBlockSumLoc (ψ : ℝ → ℝ) (a b : ℝ) (g : ℝ → ℝ) (N H J : ℕ)
    (α : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) *
    ∫ t in Set.Icc (Real.pi * a * (J : ℝ) * (H : ℝ) / 2)
      (64 * Real.pi * b * (J : ℝ) * (H : ℝ)),
      mellinKernel ψ ((J : ℝ) * (H : ℝ)) α t *
        freqDirichletSum g N J t * gapDirichletSum N H t

/-- Definitional formula for `Papers.arxiv_2610_22836.dyadicBlockSumLoc`. -/
theorem dyadicBlockSumLoc_def (ψ : ℝ → ℝ) (a b : ℝ) (g : ℝ → ℝ) (N H J : ℕ) (α : ℝ) :
    dyadicBlockSumLoc ψ a b g N H J α =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t in Set.Icc (Real.pi * a * (J : ℝ) * (H : ℝ) / 2)
          (64 * Real.pi * b * (J : ℝ) * (H : ℝ)),
          mellinKernel ψ ((J : ℝ) * (H : ℝ)) α t *
            freqDirichletSum g N J t * gapDirichletSum N H t :=
  rfl

/-! ### Localization error and Fubini--Plancherel bounds -/

private lemma norm_fourierReal_le {g : ℝ → ℝ} (hg_int : MeasureTheory.Integrable g) (ξ : ℝ) :
    ‖fourierReal g ξ‖ ≤ ∫ u : ℝ, |g u| := by
  rw [fourierReal_def]
  refine MeasureTheory.norm_integral_le_of_norm_le hg_int.abs
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs]

private lemma norm_freqDirichletSum_le {g : ℝ → ℝ} (hg_int : MeasureTheory.Integrable g)
    (N J : ℕ) (t : ℝ) :
    ‖freqDirichletSum g N J t‖ ≤ (∫ u : ℝ, |g u|) * (J : ℝ) := by
  have hint_nn : 0 ≤ ∫ u : ℝ, |g u| := MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _
  rw [freqDirichletSum_def]
  calc ‖∑ j ∈ (Finset.Ico J (2 * J)).filter (· ≤ N ^ 2),
        fourierReal g ((j : ℝ) / (N : ℝ)) *
          Complex.exp (Complex.I * (t : ℂ) * (Real.log (j : ℝ) : ℂ))‖
      ≤ ∑ j ∈ (Finset.Ico J (2 * J)).filter (· ≤ N ^ 2),
          ‖fourierReal g ((j : ℝ) / (N : ℝ)) *
            Complex.exp (Complex.I * (t : ℂ) * (Real.log (j : ℝ) : ℂ))‖ := norm_sum_le _ _
    _ = ∑ j ∈ (Finset.Ico J (2 * J)).filter (· ≤ N ^ 2),
          ‖fourierReal g ((j : ℝ) / (N : ℝ))‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_mul, show Complex.I * (t : ℂ) * (Real.log (j : ℝ) : ℂ) =
          ((t * Real.log (j : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    _ ≤ ∑ _j ∈ (Finset.Ico J (2 * J)).filter (· ≤ N ^ 2), (∫ u : ℝ, |g u|) :=
        Finset.sum_le_sum fun j _ ↦ norm_fourierReal_le hg_int _
    _ = (((Finset.Ico J (2 * J)).filter (· ≤ N ^ 2)).card : ℝ) * (∫ u : ℝ, |g u|) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (J : ℝ) * (∫ u : ℝ, |g u|) := by
        have hcard : ((Finset.Ico J (2 * J)).filter (· ≤ N ^ 2)).card ≤ J := by
          calc ((Finset.Ico J (2 * J)).filter (· ≤ N ^ 2)).card
              ≤ (Finset.Ico J (2 * J)).card := Finset.card_filter_le _ _
            _ = 2 * J - J := Nat.card_Ico _ _
            _ = J := by omega
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hint_nn
    _ = (∫ u : ℝ, |g u|) * (J : ℝ) := mul_comm _ _

private lemma integrableOn_Ioi_inv_sq_add {X : ℝ} (hX : 0 < X) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ (X + t) ^ (-2 : ℤ)) (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ), (X + t) ^ (-2 : ℤ) = X⁻¹ := by
  let F : ℝ → ℝ := fun t ↦ -(X + t)⁻¹
  have hF_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F ((X + t) ^ (-2 : ℤ)) t := by
    intro t ht
    have ht_pos : 0 < X + t := add_pos_of_pos_of_nonneg hX ht
    have h1 : HasDerivAt (fun y : ℝ ↦ X + y) 1 t := (hasDerivAt_id t).const_add X
    have h2 : HasDerivAt (fun y : ℝ ↦ (X + y)⁻¹) (-1 / (X + t) ^ 2) t := h1.inv ht_pos.ne'
    refine h2.neg.congr_deriv ?_
    rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    ring
  have hF_tend : Filter.Tendsto F Filter.atTop (nhds 0) := by
    have hadd : Filter.Tendsto (fun t : ℝ ↦ X + t) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left Filter.atTop X Filter.tendsto_id
    simpa [F] using hadd.inv_tendsto_atTop.neg
  have hint := MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hF_deriv
    (fun _ _ ↦ by positivity) hF_tend
  have heq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hint hF_tend
  rw [zero_sub] at heq
  simp only [F, add_zero, neg_neg] at heq
  exact ⟨hint, heq⟩

private lemma integrable_inv_sq_abs_add {X : ℝ} (hX : 0 < X) :
    MeasureTheory.Integrable (fun t : ℝ ↦ (X + |t|) ^ (-2 : ℤ)) ∧
      ∫ t : ℝ, (X + |t|) ^ (-2 : ℤ) = 2 / X := by
  obtain ⟨hpos_int, hpos_eq⟩ := integrableOn_Ioi_inv_sq_add hX
  have hIoi_abs_int :
      MeasureTheory.IntegrableOn (fun t : ℝ ↦ (X + |t|) ^ (-2 : ℤ)) (Set.Ioi 0) :=
    hpos_int.congr_fun (fun t ht ↦ by rw [abs_of_pos ht]) measurableSet_Ioi
  have hIoi_abs_eq : ∫ t in Set.Ioi (0 : ℝ), (X + |t|) ^ (-2 : ℤ) = X⁻¹ := by
    rw [← hpos_eq]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [abs_of_pos ht]
  have hpre : (Homeomorph.neg ℝ) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
    ext t; simp [Set.mem_Iio]
  have hIio_abs_int :
      MeasureTheory.IntegrableOn (fun t : ℝ ↦ (X + |t|) ^ (-2 : ℤ)) (Set.Iio 0) := by
    have hcomp : MeasureTheory.IntegrableOn
        ((fun t : ℝ ↦ (X + |t|) ^ (-2 : ℤ)) ∘ (Homeomorph.neg ℝ))
        ((Homeomorph.neg ℝ) ⁻¹' Set.Ioi 0) :=
      ((MeasureTheory.Measure.measurePreserving_neg
        (MeasureTheory.volume : MeasureTheory.Measure ℝ)).integrableOn_comp_preimage
        (f := fun t : ℝ ↦ (X + |t|) ^ (-2 : ℤ))
        (Homeomorph.neg ℝ).measurableEmbedding).mpr hIoi_abs_int
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun t _ ↦ ?_) measurableSet_Iio
    change (X + |-t|) ^ (-2 : ℤ) = (X + |t|) ^ (-2 : ℤ)
    rw [abs_neg]
  have hIic_abs_int :
      MeasureTheory.IntegrableOn (fun t : ℝ ↦ (X + |t|) ^ (-2 : ℤ)) (Set.Iic 0) :=
    hIio_abs_int.congr_set_ae MeasureTheory.Iio_ae_eq_Iic.symm
  have hint_all : MeasureTheory.Integrable (fun t : ℝ ↦ (X + |t|) ^ (-2 : ℤ)) := by
    rw [← MeasureTheory.integrableOn_univ, ← Set.Iic_union_Ioi]
    exact hIic_abs_int.union hIoi_abs_int
  have hIic_abs_eq : ∫ t in Set.Iic (0 : ℝ), (X + |t|) ^ (-2 : ℤ) = X⁻¹ := by
    rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Iio_ae_eq_Iic, ← hpre]
    have hmp := (MeasureTheory.Measure.measurePreserving_neg
      (MeasureTheory.volume : MeasureTheory.Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding (fun t : ℝ ↦ (X + |t|) ^ (-2 : ℤ)) (Set.Ioi 0)
    simp only [abs_neg] at hmp
    exact hmp.trans hIoi_abs_eq
  refine ⟨hint_all, ?_⟩
  rw [← MeasureTheory.integral_add_compl measurableSet_Iic hint_all, Set.compl_Iic,
    hIic_abs_eq, hIoi_abs_eq]
  ring

private lemma exists_norm_dyadicBlockSum_sub_loc_le (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    {ψ : ℝ → ℝ} (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_one : Set.Icc 1 8 ⊆ interior (ψ ⁻¹' {1}))
    (hψ_tsupp : tsupport ψ ⊆ Set.Ioo (1 / 2) 16)
    {g : ℝ → ℝ} (hg_int : MeasureTheory.Integrable g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N H J : ℕ), 1 ≤ H → 1 ≤ J → ∀ α ∈ Set.Icc a b,
      ‖dyadicBlockSum g N H J α - dyadicBlockSumLoc ψ a b g N H J α‖ ≤ C * (N : ℝ) := by
  obtain ⟨C_K, _, hCK⟩ := exists_norm_mellinKernel_le_outside a b ha hab hψ_smooth hψ_tsupp
  let I_g : ℝ := ∫ u : ℝ, |g u|
  have hIg_nn : 0 ≤ I_g := MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _
  refine ⟨(C_K * I_g) / Real.pi + 1, by positivity, fun N H J hH hJ α hα ↦ ?_⟩
  set X : ℝ := (J : ℝ) * (H : ℝ)
  have hX1 : 1 ≤ X := by
    dsimp [X]
    exact_mod_cast Nat.mul_pos hJ hH
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  set T_X : Set ℝ := Set.Icc (Real.pi * a * X / 2) (64 * Real.pi * b * X)
  let F : ℝ → ℂ := fun t ↦
    mellinKernel ψ X α t * freqDirichletSum g N J t * gapDirichletSum N H t
  have hker_int := integrable_mellinKernel hψ_smooth hψ_tsupp hX_pos α
  have hDZ_cont : Continuous (fun t : ℝ ↦ freqDirichletSum g N J t * gapDirichletSum N H t) :=
    (continuous_freqDirichletSum g N J).mul (continuous_gapDirichletSum N H)
  have hDZ_bd : ∀ t : ℝ, ‖freqDirichletSum g N J t * gapDirichletSum N H t‖ ≤
      I_g * (N : ℝ) * X := by
    intro t
    calc ‖freqDirichletSum g N J t * gapDirichletSum N H t‖
        = ‖freqDirichletSum g N J t‖ * ‖gapDirichletSum N H t‖ := norm_mul _ _
      _ ≤ (I_g * (J : ℝ)) * (N * H : ℝ) :=
          mul_le_mul (norm_freqDirichletSum_le hg_int N J t) (norm_gapDirichletSum_le N H t)
            (norm_nonneg _) (by positivity)
      _ = I_g * (N : ℝ) * X := by dsimp [X]; ring
  have hF_int : MeasureTheory.Integrable F := by
    have h1 := hker_int.bdd_mul hDZ_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall hDZ_bd)
    exact h1.congr (Filter.Eventually.of_forall fun t ↦ by dsimp [F]; ring)
  have hsub_eq : dyadicBlockSum g N H J α - dyadicBlockSumLoc ψ a b g N H J α =
      (1 / (2 * Real.pi) : ℂ) * ∫ t in T_Xᶜ, F t := by
    have hTX_eq : Set.Icc (Real.pi * a * (J : ℝ) * (H : ℝ) / 2)
          (64 * Real.pi * b * (J : ℝ) * (H : ℝ)) = T_X := by
      dsimp [T_X, X]
      simp only [mul_assoc]
    rw [dyadicBlockSum_eq_mellin_integral hψ_smooth hψ_one hψ_tsupp g hH hJ α,
      dyadicBlockSumLoc_def, hTX_eq, ← mul_sub]
    congr 1
    exact (MeasureTheory.setIntegral_compl measurableSet_Icc hF_int).symm
  obtain ⟨hw_int, hw_eq⟩ := integrable_inv_sq_abs_add hX_pos
  have h_pt_compl : ∀ᵐ t ∂(MeasureTheory.volume.restrict T_Xᶜ),
      ‖F t‖ ≤ (C_K * I_g * (N : ℝ) * X) * (X + |t|) ^ (-2 : ℤ) := by
    refine (MeasureTheory.ae_restrict_mem measurableSet_Icc.compl).mono fun t ht ↦ ?_
    have ht_not : t ∉ Set.Icc (Real.pi * a * X / 2) (64 * Real.pi * b * X) := ht
    calc ‖F t‖
        = ‖mellinKernel ψ X α t‖ * ‖freqDirichletSum g N J t * gapDirichletSum N H t‖ := by
          dsimp [F]; rw [mul_assoc, norm_mul]
      _ ≤ (C_K * (X + |t|) ^ (-2 : ℤ)) * (I_g * (N : ℝ) * X) :=
          mul_le_mul (hCK hX1 α hα t ht_not) (hDZ_bd t) (norm_nonneg _) (by positivity)
      _ = (C_K * I_g * (N : ℝ) * X) * (X + |t|) ^ (-2 : ℤ) := by ring
  have h_int_compl : ∫ t in T_Xᶜ, ‖F t‖ ≤
      ∫ t in T_Xᶜ, (C_K * I_g * (N : ℝ) * X) * (X + |t|) ^ (-2 : ℤ) :=
    MeasureTheory.integral_mono_ae hF_int.norm.integrableOn
      (hw_int.const_mul _).integrableOn h_pt_compl
  have h_int_full :
      ∫ t in T_Xᶜ, (C_K * I_g * (N : ℝ) * X) * (X + |t|) ^ (-2 : ℤ) ≤
        ∫ t : ℝ, (C_K * I_g * (N : ℝ) * X) * (X + |t|) ^ (-2 : ℤ) :=
    MeasureTheory.setIntegral_le_integral (hw_int.const_mul _)
      (Filter.Eventually.of_forall fun t ↦ by positivity)
  have h_eval : ∫ t : ℝ, (C_K * I_g * (N : ℝ) * X) * (X + |t|) ^ (-2 : ℤ) =
      2 * C_K * I_g * (N : ℝ) := by
    rw [MeasureTheory.integral_const_mul, hw_eq]
    field_simp [hX_pos.ne']
  have h_pi_norm : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hsub_eq, norm_mul, h_pi_norm]
  calc (1 / (2 * Real.pi)) * ‖∫ t in T_Xᶜ, F t‖
      ≤ (1 / (2 * Real.pi)) * ∫ t in T_Xᶜ, ‖F t‖ :=
        mul_le_mul_of_nonneg_left (MeasureTheory.norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * (2 * C_K * I_g * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (h_int_compl.trans (h_int_full.trans_eq h_eval)) (by positivity)
    _ = ((C_K * I_g) / Real.pi) * (N : ℝ) := by
        field_simp [Real.pi_ne_zero]
    _ ≤ ((C_K * I_g) / Real.pi + 1) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N)

private lemma integral_norm_sq_fourier_eq {f : ℝ → ℂ} (hf₁ : MeasureTheory.Integrable f)
    (hf₂ : MeasureTheory.MemLp f 2) :
    ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have hf_four : MeasureTheory.MemLp (𝓕 f) 2 := hf₁.memLp_fourier_two hf₂
  calc ∫ ξ : ℝ, ‖𝓕 f ξ‖ ^ 2
      = ‖hf_four.toLp (𝓕 f)‖ ^ 2 := (hf_four.norm_toLp_sq).symm
    _ = ((MeasureTheory.eLpNorm (𝓕 f) 2 MeasureTheory.volume).toReal) ^ 2 := by
        rw [MeasureTheory.Lp.norm_toLp]
    _ = ((MeasureTheory.eLpNorm f 2 MeasureTheory.volume).toReal) ^ 2 := by
        rw [hf₁.eLpNorm_fourier_two_eq hf₂]
    _ = ‖hf₂.toLp f‖ ^ 2 := by rw [MeasureTheory.Lp.norm_toLp]
    _ = ∫ x : ℝ, ‖f x‖ ^ 2 := hf₂.norm_toLp_sq

private lemma setIntegral_norm_sq_dyadicBlockSumLoc_le {a b : ℝ}
    {ψ : ℝ → ℝ} (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_range : Set.range ψ ⊆ Set.Icc 0 1)
    (hψ_tsupp : tsupport ψ ⊆ Set.Ioo (1 / 2) 16)
    (g : ℝ → ℝ) {N H J : ℕ} (hH : 1 ≤ H) (hJ : 1 ≤ J) :
    MeasureTheory.IntegrableOn (fun α : ℝ ↦ ‖dyadicBlockSumLoc ψ a b g N H J α‖ ^ 2)
      (Set.Icc a b) ∧
    ∫ α in Set.Icc a b, ‖dyadicBlockSumLoc ψ a b g N H J α‖ ^ 2 ≤
      (1 / (Real.pi * ((J : ℝ) * (H : ℝ)))) *
        ∫ t in Set.Icc (Real.pi * a * (J : ℝ) * (H : ℝ) / 2)
            (64 * Real.pi * b * (J : ℝ) * (H : ℝ)),
          ‖freqDirichletSum g N J t * gapDirichletSum N H t‖ ^ 2 := by
  set X : ℝ := (J : ℝ) * (H : ℝ)
  have hX_pos : 0 < X := mul_pos (Nat.cast_pos.mpr hJ) (Nat.cast_pos.mpr hH)
  set T_X : Set ℝ := Set.Icc (Real.pi * a * X / 2) (64 * Real.pi * b * X)
  set I_X : Set ℝ := Set.Icc (X / 2) (16 * X)
  let h0 : ℝ → ℂ := fun t ↦
    (1 / (2 * Real.pi) : ℂ) * (freqDirichletSum g N J t * gapDirichletSum N H t)
  have hh0_cont : Continuous h0 := by
    dsimp [h0]
    exact continuous_const.mul ((continuous_freqDirichletSum g N J).mul
      (continuous_gapDirichletSum N H))
  let h : ℝ → ℂ := T_X.indicator h0
  have hh_int : MeasureTheory.Integrable h :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Icc).mpr
      hh0_cont.continuousOn.integrableOn_Icc
  have hh_mem2 : MeasureTheory.MemLp h 2 := by
    obtain ⟨M_h, hM_h⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := T_X)
      hh0_cont.continuousOn
    have hh_supp : HasCompactSupport h :=
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc Set.support_indicator_subset
    have hh_meas : MeasureTheory.AEStronglyMeasurable h MeasureTheory.volume :=
      hh0_cont.aestronglyMeasurable.indicator measurableSet_Icc
    refine hh_supp.memLp_of_bound hh_meas (max M_h 0) (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp [h]
    by_cases ht : t ∈ T_X
    · rw [Set.indicator_of_mem ht]
      exact (hM_h t ht).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem ht, norm_zero]
      exact le_max_right _ _
  let B : ℝ → ℂ := fun x ↦
    (ψ (x / X) : ℂ) * ((x⁻¹ : ℝ) : ℂ) * 𝓕 h (Real.log x / (2 * Real.pi))
  have hψ_zero : ∀ {y : ℝ}, y ∉ Set.Ioo (1 / 2 : ℝ) 16 → ψ y = 0 := fun hy ↦
    image_eq_zero_of_notMem_tsupport (fun hmem ↦ hy (hψ_tsupp hmem))
  have hB_zero_not : ∀ x ∉ I_X, B x = 0 := by
    intro x hx
    have hnot : x / X ∉ Set.Ioo (1 / 2 : ℝ) 16 := by
      intro hmem
      apply hx
      refine ⟨?_, ?_⟩
      · have := (lt_div_iff₀ hX_pos).mp hmem.1; linarith
      · have := (div_lt_iff₀ hX_pos).mp hmem.2; linarith
    simp [B, hψ_zero hnot]
  have hB_zero_lt : ∀ x ∈ Set.Iio (X / 2), B x = 0 := by
    intro x hx
    exact hB_zero_not x fun hmem ↦ (not_lt_of_ge hmem.1) hx
  have hB_cont : Continuous B := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases lt_or_ge x (X / 2) with hx_lt | hx_ge
    · have h0_cont : ContinuousAt (fun _ : ℝ ↦ (0 : ℂ)) x := continuousAt_const
      refine h0_cont.congr ?_
      filter_upwards [isOpen_Iio.mem_nhds hx_lt] with y hy
      exact (hB_zero_lt y hy).symm
    · have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_ge
      have h1 : ContinuousAt (fun y : ℝ ↦ (ψ (y / X) : ℂ)) x :=
        (Complex.continuous_ofReal.comp
          (hψ_smooth.continuous.comp (continuous_id.div_const X))).continuousAt
      have h2 : ContinuousAt (fun y : ℝ ↦ ((y⁻¹ : ℝ) : ℂ)) x :=
        Complex.continuous_ofReal.continuousAt.comp (continuousAt_inv₀ hx_pos.ne')
      have h3 : ContinuousAt (fun y : ℝ ↦ 𝓕 h (Real.log y / (2 * Real.pi))) x :=
        ((hh_int.continuous_fourier.comp (continuous_id.div_const (2 * Real.pi))).continuousAt).comp
          (Real.continuousAt_log hx_pos.ne')
      exact (h1.mul h2).mul h3
  have hB_supp : HasCompactSupport B := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := X / 2) (b := 16 * X))
      fun x hx ↦ ?_
    by_contra hnot
    exact hx (hB_zero_not x hnot)
  have hB_int : MeasureTheory.Integrable B :=
    hB_cont.integrable_of_hasCompactSupport hB_supp
  have hB_mem2 : MeasureTheory.MemLp B 2 :=
    hB_cont.memLp_of_hasCompactSupport hB_supp
  have hloc_eq : ∀ α : ℝ, dyadicBlockSumLoc ψ a b g N H J α = 𝓕 B (-α) := by
    intro α
    rw [Real.fourier_real_eq_integral_exp_smul]
    have h1 : ∫ x : ℝ, Complex.exp (((-2 * Real.pi * x * (-α) : ℝ) : ℂ) * Complex.I) • B x =
        ∫ x in I_X, CircleMethod.stdExp (α * x) * B x := by
      have h_eq_fn :
          (fun x : ℝ ↦ Complex.exp (((-2 * Real.pi * x * (-α) : ℝ) : ℂ) * Complex.I) • B x) =
          fun x : ℝ ↦ CircleMethod.stdExp (α * x) * B x := by
        ext x
        rw [smul_eq_mul, CircleMethod.stdExp_def]
        congr 2
        push_cast
        ring
      rw [h_eq_fn]
      exact (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hB_zero_not x hx, mul_zero]).symm
    let F : ℝ → ℝ → ℂ := fun x t ↦
      ((ψ (x / X) : ℂ) * CircleMethod.stdExp (α * x) *
        Complex.exp (-Complex.I * (t : ℂ) * (Real.log x : ℂ)) * ((x⁻¹ : ℝ) : ℂ)) * h0 t
    have hF_cont : ContinuousOn (Function.uncurry F) (I_X ×ˢ T_X) := by
      have hne0 : ∀ p ∈ I_X ×ˢ T_X, p.1 ≠ 0 := fun p hp ↦
        (lt_of_lt_of_le (by positivity : 0 < X / 2) hp.1.1).ne'
      have hlog : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log p.1) (I_X ×ˢ T_X) :=
        fun p hp ↦ (Real.continuousAt_log (hne0 p hp)).comp continuousAt_fst |>.continuousWithinAt
      have hinv : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1)⁻¹) (I_X ×ˢ T_X) :=
        fun p hp ↦ (continuousAt_inv₀ (hne0 p hp)).comp continuousAt_fst |>.continuousWithinAt
      have hψc : ContinuousOn (fun p : ℝ × ℝ ↦ (ψ (p.1 / X) : ℂ)) (I_X ×ˢ T_X) :=
        (Complex.continuous_ofReal.comp
          (hψ_smooth.continuous.comp (continuous_fst.div_const X))).continuousOn
      have hstde : ContinuousOn (fun p : ℝ × ℝ ↦ CircleMethod.stdExp (α * p.1)) (I_X ×ˢ T_X) :=
        by fun_prop
      have hexpc : ContinuousOn
          (fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * (p.2 : ℂ) * (Real.log p.1 : ℂ)))
          (I_X ×ˢ T_X) :=
        Complex.continuous_exp.comp_continuousOn
          ((continuousOn_const.mul (Complex.continuous_ofReal.comp continuous_snd).continuousOn).mul
            (Complex.continuous_ofReal.comp_continuousOn hlog))
      have hh0c : ContinuousOn (fun p : ℝ × ℝ ↦ h0 p.2) (I_X ×ˢ T_X) :=
        (hh0_cont.comp continuous_snd).continuousOn
      exact (((hψc.mul hstde).mul hexpc).mul (Complex.continuous_ofReal.comp_continuousOn hinv)).mul
        hh0c
    have hF_int : MeasureTheory.Integrable (Function.uncurry F)
        ((MeasureTheory.volume.restrict I_X).prod (MeasureTheory.volume.restrict T_X)) := by
      rw [MeasureTheory.Measure.prod_restrict, ← MeasureTheory.Measure.volume_eq_prod,
        ← MeasureTheory.IntegrableOn]
      exact hF_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have h_inner_x : ∀ x ∈ I_X, CircleMethod.stdExp (α * x) * B x = ∫ t in T_X, F x t := by
      intro x _
      dsimp [B]
      rw [Real.fourier_real_eq_integral_exp_smul]
      have h_ind_eq :
          (fun t : ℝ ↦
            Complex.exp (((-2 * Real.pi * t * (Real.log x / (2 * Real.pi)) : ℝ) : ℂ) *
              Complex.I) • h t) =
          T_X.indicator fun t : ℝ ↦
            Complex.exp (-Complex.I * (t : ℂ) * (Real.log x : ℂ)) * h0 t := by
        ext t
        by_cases ht : t ∈ T_X
        · simp only [h, Set.indicator_of_mem ht, smul_eq_mul]
          congr 1
          congr 1
          push_cast
          have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
            mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
          field_simp [h2pi]
        · simp [h, ht]
      rw [h_ind_eq, MeasureTheory.integral_indicator measurableSet_Icc,
        ← mul_assoc, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
      dsimp [F]
      ring
    have h2 : ∫ x in I_X, CircleMethod.stdExp (α * x) * B x =
        ∫ x in I_X, ∫ t in T_X, F x t :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Icc h_inner_x
    have h3 : ∫ x in I_X, ∫ t in T_X, F x t = ∫ t in T_X, ∫ x in I_X, F x t :=
      MeasureTheory.integral_integral_swap hF_int
    have h4 : ∀ t : ℝ, (∫ x in I_X, F x t) = mellinKernel ψ X α t * h0 t := by
      intro t
      have h_pull : (∫ x in I_X, F x t) =
          (∫ x in I_X, (ψ (x / X) : ℂ) * CircleMethod.stdExp (α * x) *
            Complex.exp (-Complex.I * (t : ℂ) * (Real.log x : ℂ)) * ((x⁻¹ : ℝ) : ℂ)) * h0 t :=
        MeasureTheory.integral_mul_const (h0 t) _
      rw [h_pull, mellinKernel_def]
      congr 1
      let k : ℝ → ℂ := fun x ↦ (ψ (x / X) : ℂ) * CircleMethod.stdExp (α * x) *
        Complex.exp (-Complex.I * (t : ℂ) * (Real.log x : ℂ)) * ((x⁻¹ : ℝ) : ℂ)
      have h_ind_k : I_X.indicator k = (Set.Ioi 0).indicator k := by
        ext x
        by_cases hxI : x ∈ I_X
        · have hx0 : x ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le (by positivity) hxI.1
          rw [Set.indicator_of_mem hxI, Set.indicator_of_mem hx0]
        · have hk0 : k x = 0 := by
            have hnot : x / X ∉ Set.Ioo (1 / 2 : ℝ) 16 := by
              intro hmem; apply hxI
              refine ⟨by linarith [(lt_div_iff₀ hX_pos).mp hmem.1],
                by linarith [(div_lt_iff₀ hX_pos).mp hmem.2]⟩
            simp [k, hψ_zero hnot]
          rw [Set.indicator_of_notMem hxI]
          by_cases hx0 : x ∈ Set.Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem hx0, hk0]
          · rw [Set.indicator_of_notMem hx0]
      rw [← MeasureTheory.integral_indicator measurableSet_Icc, h_ind_k,
        MeasureTheory.integral_indicator measurableSet_Ioi]
    rw [h1, h2, h3]
    simp_rw [h4]
    have hTX_eq : Set.Icc (Real.pi * a * (J : ℝ) * (H : ℝ) / 2)
          (64 * Real.pi * b * (J : ℝ) * (H : ℝ)) = T_X := by
      dsimp [T_X, X]
      simp only [mul_assoc]
    rw [dyadicBlockSumLoc_def, hTX_eq, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    dsimp [h0, X]
    ring
  have hloc_cont : Continuous (dyadicBlockSumLoc ψ a b g N H J) := by
    rw [show dyadicBlockSumLoc ψ a b g N H J = fun α ↦ 𝓕 B (-α) from funext hloc_eq]
    exact hB_int.continuous_fourier.comp continuous_neg
  have hloc_intOn : MeasureTheory.IntegrableOn
      (fun α : ℝ ↦ ‖dyadicBlockSumLoc ψ a b g N H J α‖ ^ 2) (Set.Icc a b) :=
    (hloc_cont.norm.pow 2).continuousOn.integrableOn_Icc
  have hB_four : MeasureTheory.MemLp (𝓕 B) 2 := hB_int.memLp_fourier_two hB_mem2
  have hB_neg_int : MeasureTheory.Integrable (fun α : ℝ ↦ ‖𝓕 B (-α)‖ ^ 2) :=
    ((MeasureTheory.Measure.measurePreserving_neg MeasureTheory.volume).integrable_comp_emb
      (Homeomorph.neg ℝ).measurableEmbedding).mpr (hB_four.integrable_norm_pow two_ne_zero)
  have hB_neg_eq : ∫ α : ℝ, ‖𝓕 B (-α)‖ ^ 2 = ∫ α : ℝ, ‖𝓕 B α‖ ^ 2 :=
    MeasureTheory.integral_neg_eq_self (fun α : ℝ ↦ ‖𝓕 B α‖ ^ 2) MeasureTheory.volume
  have hB_parseval : ∫ α in Set.Icc a b, ‖dyadicBlockSumLoc ψ a b g N H J α‖ ^ 2 ≤
      ∫ x : ℝ, ‖B x‖ ^ 2 := by
    calc ∫ α in Set.Icc a b, ‖dyadicBlockSumLoc ψ a b g N H J α‖ ^ 2
        = ∫ α in Set.Icc a b, ‖𝓕 B (-α)‖ ^ 2 := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun α _ ↦ ?_
          rw [hloc_eq α]
      _ ≤ ∫ α : ℝ, ‖𝓕 B (-α)‖ ^ 2 :=
          MeasureTheory.setIntegral_le_integral hB_neg_int (Filter.Eventually.of_forall fun _ ↦
            sq_nonneg _)
      _ = ∫ α : ℝ, ‖𝓕 B α‖ ^ 2 := hB_neg_eq
      _ = ∫ x : ℝ, ‖B x‖ ^ 2 := integral_norm_sq_fourier_eq hB_int hB_mem2
  have hh_four_int : MeasureTheory.Integrable (fun u : ℝ ↦ ‖𝓕 h (u / (2 * Real.pi))‖ ^ 2) :=
    ((hh_int.memLp_fourier_two hh_mem2).integrable_norm_pow two_ne_zero).comp_div (by positivity)
  have hIoi_int : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ x⁻¹ * ‖𝓕 h (Real.log x / (2 * Real.pi))‖ ^ 2) (Set.Ioi 0) :=
    (MeasureTheory.integrableOn_comp_log_Ioi_zero
      (fun u : ℝ ↦ ‖𝓕 h (u / (2 * Real.pi))‖ ^ 2)).mpr hh_four_int
  have hB_sq_Ioi : ∫ x : ℝ, ‖B x‖ ^ 2 = ∫ x in Set.Ioi (0 : ℝ), ‖B x‖ ^ 2 := by
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hnot : x ∉ I_X := fun hmem ↦ hx (lt_of_lt_of_le (by positivity) hmem.1)
    rw [hB_zero_not x hnot, norm_zero, sq_eq_zero_iff]
  have hB_sq_le : ∫ x in Set.Ioi (0 : ℝ), ‖B x‖ ^ 2 ≤
      (2 / X) * ∫ x in Set.Ioi (0 : ℝ), x⁻¹ * ‖𝓕 h (Real.log x / (2 * Real.pi))‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on (hB_mem2.integrable_norm_pow two_ne_zero).integrableOn
      (hIoi_int.const_mul _) measurableSet_Ioi fun x hx ↦ ?_
    by_cases hxI : x ∈ I_X
    · have hψ_bd : |ψ (x / X)| ≤ 1 := by
        have hm := hψ_range (Set.mem_range_self (x / X))
        rw [abs_of_nonneg hm.1]
        exact hm.2
      have hψ_sq : |ψ (x / X)| ^ 2 ≤ 1 := by
        nlinarith [abs_nonneg (ψ (x / X))]
      have hx_inv_le : x⁻¹ ≤ 2 / X := by
        rw [inv_eq_one_div, div_le_div_iff₀ hx hX_pos]
        linarith [hxI.1]
      have hnormB : ‖B x‖ ^ 2 =
          |ψ (x / X)| ^ 2 * x⁻¹ * (x⁻¹ * ‖𝓕 h (Real.log x / (2 * Real.pi))‖ ^ 2) := by
        dsimp [B]
        rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx)]
        ring
      rw [hnormB]
      have h_coef : |ψ (x / X)| ^ 2 * x⁻¹ ≤ 2 / X := by
        calc |ψ (x / X)| ^ 2 * x⁻¹ ≤ 1 * x⁻¹ :=
              mul_le_mul_of_nonneg_right hψ_sq (inv_pos.mpr hx).le
          _ = x⁻¹ := one_mul _
          _ ≤ 2 / X := hx_inv_le
      exact mul_le_mul_of_nonneg_right h_coef (mul_nonneg (inv_pos.mpr hx).le (sq_nonneg _))
    · rw [hB_zero_not x hxI, norm_zero, show (0 : ℝ) ^ 2 = 0 by norm_num]
      exact mul_nonneg (by positivity) (mul_nonneg (inv_pos.mpr hx).le (sq_nonneg _))
  have h2_parseval :
      (2 / X) * ∫ x in Set.Ioi (0 : ℝ), x⁻¹ * ‖𝓕 h (Real.log x / (2 * Real.pi))‖ ^ 2 =
        (1 / (Real.pi * ((J : ℝ) * (H : ℝ)))) *
          ∫ t in Set.Icc (Real.pi * a * (J : ℝ) * (H : ℝ) / 2)
              (64 * Real.pi * b * (J : ℝ) * (H : ℝ)),
            ‖freqDirichletSum g N J t * gapDirichletSum N H t‖ ^ 2 := by
    have hlog : ∫ x in Set.Ioi (0 : ℝ), x⁻¹ * ‖𝓕 h (Real.log x / (2 * Real.pi))‖ ^ 2 =
        ∫ u : ℝ, ‖𝓕 h (u / (2 * Real.pi))‖ ^ 2 :=
      MeasureTheory.integral_comp_log_Ioi_zero (fun u : ℝ ↦ ‖𝓕 h (u / (2 * Real.pi))‖ ^ 2)
    have hdiv : ∫ u : ℝ, ‖𝓕 h (u / (2 * Real.pi))‖ ^ 2 =
        (2 * Real.pi) * ∫ y : ℝ, ‖𝓕 h y‖ ^ 2 := by
      have hsub := MeasureTheory.Measure.integral_comp_div
        (fun y : ℝ ↦ ‖𝓕 h y‖ ^ 2) (2 * Real.pi)
      rwa [abs_of_pos (by positivity : 0 < 2 * Real.pi), smul_eq_mul] at hsub
    have hpl : ∫ y : ℝ, ‖𝓕 h y‖ ^ 2 = ∫ t : ℝ, ‖h t‖ ^ 2 :=
      integral_norm_sq_fourier_eq hh_int hh_mem2
    have hind_h : ∫ t : ℝ, ‖h t‖ ^ 2 =
        (1 / (2 * Real.pi)) ^ 2 *
          ∫ t in T_X, ‖freqDirichletSum g N J t * gapDirichletSum N H t‖ ^ 2 := by
      have h_eq : (fun t : ℝ ↦ ‖h t‖ ^ 2) =
          T_X.indicator fun t : ℝ ↦
            (1 / (2 * Real.pi)) ^ 2 * ‖freqDirichletSum g N J t * gapDirichletSum N H t‖ ^ 2 := by
        ext t
        by_cases ht : t ∈ T_X
        · simp only [h, Set.indicator_of_mem ht, h0, norm_mul, mul_pow]
          congr 1
          rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        · simp [h, ht]
      rw [h_eq, MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.integral_const_mul]
    rw [hlog, hdiv, hpl, hind_h]
    dsimp [T_X, X]
    field_simp [Real.pi_ne_zero, hX_pos.ne']
  exact ⟨hloc_intOn, hB_parseval.trans (hB_sq_Ioi ▸ hB_sq_le.trans_eq h2_parseval)⟩

/-- **Mellin localization and Parseval $L^2$ bound (squared form)**: for $0 < a \le b$ and any
integrable test function $g : \mathbb{R} \to \mathbb{R}$, there exists a constant $C > 0$ such that
for all integers $N, H, J \ge 1$,
$$\int_a^b |F_{H,J}(\alpha)|^2\,d\alpha \le
  C \left(\frac{1}{J H} \int_{\pi a J H / 2}^{64 \pi b J H} |D_J(t) Z_H(t)|^2\,dt + N^2\right).$$
-/
theorem exists_setIntegral_norm_sq_dyadicBlockSum_le (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    {g : ℝ → ℝ} (hg_int : MeasureTheory.Integrable g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N H J : ℕ), 1 ≤ N → 1 ≤ H → 1 ≤ J →
      ∫ α in Set.Icc a b, ‖dyadicBlockSum g N H J α‖ ^ 2 ≤
        C * (((J : ℝ) * (H : ℝ))⁻¹ *
          (∫ t in Set.Icc (Real.pi * a * (J : ℝ) * (H : ℝ) / 2)
              (64 * Real.pi * b * (J : ℝ) * (H : ℝ)),
            ‖freqDirichletSum g N J t * gapDirichletSum N H t‖ ^ 2) + (N : ℝ) ^ 2) := by
  obtain ⟨ψ, hψ_smooth, hψ_range, hψ_one, hψ_tsupp⟩ := exists_mellin_cutoff
  obtain ⟨C_err, -, h_err⟩ :=
    exists_norm_dyadicBlockSum_sub_loc_le a b ha hab hψ_smooth hψ_one hψ_tsupp hg_int
  let C : ℝ := max (2 / Real.pi) (2 * (b - a) * C_err ^ 2) + 1
  have hC_pos : 0 < C := by
    have h1 : 0 < 2 / Real.pi := by positivity
    have h2 : 2 / Real.pi ≤ max (2 / Real.pi) (2 * (b - a) * C_err ^ 2) := le_max_left _ _
    linarith
  refine ⟨C, hC_pos, fun N H J _ hH hJ ↦ ?_⟩
  set X : ℝ := (J : ℝ) * (H : ℝ)
  have hX_pos : 0 < X := mul_pos (Nat.cast_pos.mpr hJ) (Nat.cast_pos.mpr hH)
  set T_X : Set ℝ := Set.Icc (Real.pi * a * X / 2) (64 * Real.pi * b * X)
  have h_pt : ∀ α ∈ Set.Icc a b,
      ‖dyadicBlockSum g N H J α‖ ^ 2 ≤
        2 * ‖dyadicBlockSumLoc ψ a b g N H J α‖ ^ 2 + 2 * (C_err * (N : ℝ)) ^ 2 := by
    intro α hα
    have htri := norm_add_le (dyadicBlockSumLoc ψ a b g N H J α)
      (dyadicBlockSum g N H J α - dyadicBlockSumLoc ψ a b g N H J α)
    have hsum : dyadicBlockSumLoc ψ a b g N H J α +
        (dyadicBlockSum g N H J α - dyadicBlockSumLoc ψ a b g N H J α) =
        dyadicBlockSum g N H J α := add_sub_cancel _ _
    rw [hsum] at htri
    have h1 : ‖dyadicBlockSum g N H J α‖ ≤
        ‖dyadicBlockSumLoc ψ a b g N H J α‖ + C_err * (N : ℝ) :=
      htri.trans (add_le_add le_rfl (h_err N H J hH hJ α hα))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hquad : (‖dyadicBlockSumLoc ψ a b g N H J α‖ + C_err * (N : ℝ)) ^ 2 ≤
        2 * ‖dyadicBlockSumLoc ψ a b g N H J α‖ ^ 2 + 2 * (C_err * (N : ℝ)) ^ 2 := by
      have : 0 ≤ (‖dyadicBlockSumLoc ψ a b g N H J α‖ - C_err * (N : ℝ)) ^ 2 := sq_nonneg _
      linarith
    exact hsq.trans hquad
  have h_lhs_int : MeasureTheory.IntegrableOn
      (fun α : ℝ ↦ ‖dyadicBlockSum g N H J α‖ ^ 2) (Set.Icc a b) :=
    ((continuous_dyadicBlockSum g N H J).norm.pow 2).continuousOn.integrableOn_Icc
  obtain ⟨hloc_intOn, hloc_le⟩ :=
    setIntegral_norm_sq_dyadicBlockSumLoc_le (a := a) (b := b) hψ_smooth hψ_range hψ_tsupp g hH hJ
  have h_rhs_int : MeasureTheory.IntegrableOn
      (fun α : ℝ ↦ 2 * ‖dyadicBlockSumLoc ψ a b g N H J α‖ ^ 2 + 2 * (C_err * (N : ℝ)) ^ 2)
      (Set.Icc a b) :=
    (hloc_intOn.const_mul 2).add (MeasureTheory.integrableOn_const (by simp))
  have h_int_mono : ∫ α in Set.Icc a b, ‖dyadicBlockSum g N H J α‖ ^ 2 ≤
      2 * (∫ α in Set.Icc a b, ‖dyadicBlockSumLoc ψ a b g N H J α‖ ^ 2) +
        (b - a) * (2 * (C_err * (N : ℝ)) ^ 2) := by
    calc ∫ α in Set.Icc a b, ‖dyadicBlockSum g N H J α‖ ^ 2
        ≤ ∫ α in Set.Icc a b,
            (2 * ‖dyadicBlockSumLoc ψ a b g N H J α‖ ^ 2 + 2 * (C_err * (N : ℝ)) ^ 2) :=
          MeasureTheory.setIntegral_mono_on h_lhs_int h_rhs_int measurableSet_Icc h_pt
      _ = (∫ α in Set.Icc a b, 2 * ‖dyadicBlockSumLoc ψ a b g N H J α‖ ^ 2) +
            ∫ _α in Set.Icc a b, 2 * (C_err * (N : ℝ)) ^ 2 :=
          MeasureTheory.integral_add (hloc_intOn.const_mul 2)
            (MeasureTheory.integrableOn_const (by simp))
      _ = 2 * (∫ α in Set.Icc a b, ‖dyadicBlockSumLoc ψ a b g N H J α‖ ^ 2) +
            (b - a) * (2 * (C_err * (N : ℝ)) ^ 2) := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_const,
            Real.volume_real_Icc_of_le hab, smul_eq_mul]
  set I_TZ : ℝ := ∫ t in T_X, ‖freqDirichletSum g N J t * gapDirichletSum N H t‖ ^ 2
  have hI_TZ_nn : 0 ≤ I_TZ := MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ ↦
    sq_nonneg _
  have hloc_le' : ∫ α in Set.Icc a b, ‖dyadicBlockSumLoc ψ a b g N H J α‖ ^ 2 ≤
      (1 / (Real.pi * X)) * I_TZ := by
    simpa only [X, T_X, I_TZ, mul_assoc] using hloc_le
  have hC_ge1 : 2 / Real.pi ≤ C := by
    have : 2 / Real.pi ≤ max (2 / Real.pi) (2 * (b - a) * C_err ^ 2) := le_max_left _ _
    linarith
  have hC_ge2 : 2 * (b - a) * C_err ^ 2 ≤ C := by
    have : 2 * (b - a) * C_err ^ 2 ≤ max (2 / Real.pi) (2 * (b - a) * C_err ^ 2) := le_max_right _ _
    linarith
  calc ∫ α in Set.Icc a b, ‖dyadicBlockSum g N H J α‖ ^ 2
      ≤ 2 * ((1 / (Real.pi * X)) * I_TZ) + (b - a) * (2 * (C_err * (N : ℝ)) ^ 2) :=
        h_int_mono.trans
          (add_le_add (mul_le_mul_of_nonneg_left hloc_le' (by norm_num : (0 : ℝ) ≤ 2)) le_rfl)
    _ = (2 / Real.pi) * (X⁻¹ * I_TZ) + (2 * (b - a) * C_err ^ 2) * (N : ℝ) ^ 2 := by
        rw [one_div, mul_inv]; ring
    _ ≤ C * (X⁻¹ * I_TZ) + C * (N : ℝ) ^ 2 := by
        refine add_le_add
          (mul_le_mul_of_nonneg_right hC_ge1 (mul_nonneg (inv_nonneg.mpr hX_pos.le) hI_TZ_nn))
          (mul_le_mul_of_nonneg_right hC_ge2 (sq_nonneg _))
    _ = C * (X⁻¹ * I_TZ + (N : ℝ) ^ 2) := by ring
    _ = C * (((J : ℝ) * (H : ℝ))⁻¹ *
          (∫ t in Set.Icc (Real.pi * a * (J : ℝ) * (H : ℝ) / 2)
              (64 * Real.pi * b * (J : ℝ) * (H : ℝ)),
            ‖freqDirichletSum g N J t * gapDirichletSum N H t‖ ^ 2) + (N : ℝ) ^ 2) := by
        simp only [X, T_X, I_TZ, mul_assoc]

/-- **Mellin localization and Parseval $L^2$ bound (norm form)**: for $0 < a \le b$ and any
integrable test function $g : \mathbb{R} \to \mathbb{R}$, there exists a constant $C > 0$ such that
for all integers $N, H, J \ge 1$,
$$\left(\int_a^b |F_{H,J}(\alpha)|^2\,d\alpha\right)^{1/2} \le
  C \left((J H)^{-1/2} \left(\int_{\pi a J H / 2}^{64 \pi b J H}
    |D_J(t) Z_H(t)|^2\,dt\right)^{1/2} + N\right).$$
-/
theorem exists_sqrt_setIntegral_norm_sq_dyadicBlockSum_le (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    {g : ℝ → ℝ} (hg_int : MeasureTheory.Integrable g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N H J : ℕ), 1 ≤ N → 1 ≤ H → 1 ≤ J →
      Real.sqrt (∫ α in Set.Icc a b, ‖dyadicBlockSum g N H J α‖ ^ 2) ≤
        C * (((J : ℝ) * (H : ℝ)) ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (∫ t in Set.Icc (Real.pi * a * (J : ℝ) * (H : ℝ) / 2)
              (64 * Real.pi * b * (J : ℝ) * (H : ℝ)),
            ‖freqDirichletSum g N J t * gapDirichletSum N H t‖ ^ 2) + (N : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hsq⟩ :=
    exists_setIntegral_norm_sq_dyadicBlockSum_le a b ha hab hg_int
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀_pos, fun N H J hN hH hJ ↦ ?_⟩
  set X : ℝ := (J : ℝ) * (H : ℝ)
  have hX_pos : 0 < X := mul_pos (Nat.cast_pos.mpr hJ) (Nat.cast_pos.mpr hH)
  set I_TZ : ℝ := ∫ t in Set.Icc (Real.pi * a * X / 2) (64 * Real.pi * b * X),
    ‖freqDirichletSum g N J t * gapDirichletSum N H t‖ ^ 2
  have hI_TZ_nn : 0 ≤ I_TZ := MeasureTheory.setIntegral_nonneg measurableSet_Icc fun _ _ ↦
    sq_nonneg _
  set u : ℝ := X ^ (-(1 / 2 : ℝ)) * Real.sqrt I_TZ
  have hu_nn : 0 ≤ u := by positivity
  have hu_sq : u ^ 2 = X⁻¹ * I_TZ := by
    dsimp [u]
    rw [mul_pow, ← Real.rpow_natCast (X ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hX_pos.le,
      Real.sq_sqrt hI_TZ_nn, show (-(1 / 2 : ℝ) * ((2 : ℕ) : ℝ)) = -1 by norm_num,
      Real.rpow_neg_one]
  have h_sum_sq : u ^ 2 + (N : ℝ) ^ 2 ≤ (u + (N : ℝ)) ^ 2 := by
    nlinarith [mul_nonneg hu_nn (Nat.cast_nonneg N)]
  have hsq' : ∫ α in Set.Icc a b, ‖dyadicBlockSum g N H J α‖ ^ 2 ≤
      C₀ * (X⁻¹ * I_TZ + (N : ℝ) ^ 2) := by
    simpa only [X, I_TZ, mul_assoc] using hsq N H J hN hH hJ
  have h_le : ∫ α in Set.Icc a b, ‖dyadicBlockSum g N H J α‖ ^ 2 ≤
      (Real.sqrt C₀ * (u + (N : ℝ))) ^ 2 := by
    calc ∫ α in Set.Icc a b, ‖dyadicBlockSum g N H J α‖ ^ 2
        ≤ C₀ * (X⁻¹ * I_TZ + (N : ℝ) ^ 2) := hsq'
      _ = C₀ * (u ^ 2 + (N : ℝ) ^ 2) := by rw [hu_sq]
      _ ≤ C₀ * (u + (N : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left h_sum_sq hC₀_pos.le
      _ = (Real.sqrt C₀ * (u + (N : ℝ))) ^ 2 := by rw [mul_pow, Real.sq_sqrt hC₀_pos.le]
  calc Real.sqrt (∫ α in Set.Icc a b, ‖dyadicBlockSum g N H J α‖ ^ 2)
      ≤ Real.sqrt ((Real.sqrt C₀ * (u + (N : ℝ))) ^ 2) := Real.sqrt_le_sqrt h_le
    _ = Real.sqrt C₀ * (u + (N : ℝ)) := Real.sqrt_sq (by positivity)
    _ = Real.sqrt C₀ * (((J : ℝ) * (H : ℝ)) ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (∫ t in Set.Icc (Real.pi * a * (J : ℝ) * (H : ℝ) / 2)
              (64 * Real.pi * b * (J : ℝ) * (H : ℝ)),
            ‖freqDirichletSum g N J t * gapDirichletSum N H t‖ ^ 2) + (N : ℝ)) := by
        simp only [u, X, I_TZ, mul_assoc]

end Papers.arxiv_2610_22836
