module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard De la cruz, Rakib Mondal, Wladimir
   Neves, "Wave interactions and stability of Riemann solutions for a nonautonomous
   Chromatography-type system of Langmuir isotherm", arXiv:2607.29029v1,
   https://arxiv.org/abs/2607.29029v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29029.WeakSolution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Separation.Basic

/-!
# Multi-Slab Piecewise Curve-Measure Conservation Calculus

Develops a reusable 1D-sliced multi-slab piecewise curve-measure conservation engine for weak
solutions of the nonautonomous Langmuir chromatography system under standard Lean axioms,
covering:
- fundamental theorems of calculus on `[a, b]` and `(0, ∞)` off finite interaction/exception sets,
  plus single-jump FTC across an interaction time `t₁ > 0`,
- dominated slice-integral continuity and integrability off finite exception sets,
- spatial partition splitting along ordered curves `γ 0 ≤ ... ≤ γ n`,
- moving-boundary Leibniz differentiation rules on left/right rays, bounded intermediate sectors,
  1-rarefaction fan sectors (via spatial integration by parts), and weighted Dirac curve pairings.

## Main declarations

* `Papers.arxiv_2607_29029.intervalIntegral_eq_sub_of_hasDerivAt_off_finset`,
  `Papers.arxiv_2607_29029.setIntegral_Ioi_eq_neg_zero_of_hasDerivAt_off_finset`,
  `Papers.arxiv_2607_29029.setIntegral_Ioi_eq_jump_of_tendsto`: FTC off finite exception sets
  and single-jump FTC across a positive interaction time.
* `Papers.arxiv_2607_29029.continuousOn_sliceIntegral_of_tendsto_off_finite`,
  `Papers.arxiv_2607_29029.integrableOn_Ioi_of_continuousOn_off_finset`: regularity of temporal
  slices off finite spatial/temporal exception sets.
* `Papers.arxiv_2607_29029.integral_eq_leftRay_add_sum_Ioc_add_rightRay`: spatial partition
  splitting along `n + 1` monotone curves.
* `Papers.arxiv_2607_29029.hasDerivAt_leftRay_const`,
  `Papers.arxiv_2607_29029.hasDerivAt_rightRay_const`,
  `Papers.arxiv_2607_29029.hasDerivAt_midSector_const`,
  `Papers.arxiv_2607_29029.hasDerivAt_midSector_rarefaction`,
  `Papers.arxiv_2607_29029.hasDerivAt_curveDirac_pairing`: moving-boundary sector and curve
  Leibniz differentiation rules.

## Source correspondence

* Eq. (1), Eq. (30b) — piecewise smooth and
  delta-shock Rankine–Hugoniot weak conservation calculus on time slabs.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_29029

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology ENNReal

/-! ### 1. Fundamental Theorem of Calculus off Finite Sets and Slice Continuity -/

/-- Fundamental theorem of calculus on `[a, b]` allowing a finite exception set `E : Finset ℝ`. -/
theorem intervalIntegral_eq_sub_of_hasDerivAt_off_finset {S g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn S (Set.Icc a b))
    (hg_int : IntervalIntegrable g volume a b) (E : Finset ℝ)
    (hderiv : ∀ t ∈ Set.Ioo a b \ (E : Set ℝ), HasDerivAt S (g t) t) :
    ∫ t in a..b, g t = S b - S a := by
  induction E using Finset.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont
      (fun t ht ↦ hderiv t ⟨ht, by simp⟩) hg_int
  | @insert c E _ ih =>
    by_cases hc_mem : c ∈ Set.Ioo a b
    · have hac := hc_mem.1.le; have hcb := hc_mem.2.le
      have hint_ac := hg_int.mono_set (uIcc_subset_uIcc_left (mem_uIcc_of_le hac hcb))
      have hint_cb := hg_int.mono_set (uIcc_subset_uIcc_right (mem_uIcc_of_le hac hcb))
      have I1 := ih hac (hcont.mono (Icc_subset_Icc_right hcb)) hint_ac fun t ht ↦
        hderiv t ⟨⟨ht.1.1, ht.1.2.trans_le hcb⟩, by
          simp only [Finset.coe_insert, mem_insert_iff, not_or]; exact ⟨ht.1.2.ne, ht.2⟩⟩
      have I2 := ih hcb (hcont.mono (Icc_subset_Icc_left hac)) hint_cb fun t ht ↦
        hderiv t ⟨⟨hac.trans_lt ht.1.1, ht.1.2⟩, by
          simp only [Finset.coe_insert, mem_insert_iff, not_or]; exact ⟨ht.1.1.ne', ht.2⟩⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_ac hint_cb, I1, I2]; ring
    · exact ih hab hcont hg_int fun t ht ↦ hderiv t ⟨ht.1, by
        simp only [Finset.coe_insert, mem_insert_iff, not_or]
        exact ⟨fun htc ↦ hc_mem (htc ▸ ht.1), ht.2⟩⟩

/-- Half-line fundamental theorem of calculus on `(0, ∞)` off a finite interaction set `E`. -/
theorem setIntegral_Ioi_eq_neg_zero_of_hasDerivAt_off_finset {S g : ℝ → ℝ}
    (hcont : ContinuousOn S (Set.Ici 0))
    (hsupp : ∃ T₀ > 0, ∀ t ≥ T₀, S t = 0 ∧ g t = 0)
    (hg_int : IntegrableOn g (Set.Ioi 0)) (E : Finset ℝ)
    (hderiv : ∀ t ∈ Set.Ioi 0 \ (E : Set ℝ), HasDerivAt S (g t) t) :
    (∫ t in Set.Ioi (0 : ℝ), g t) + S 0 = 0 := by
  obtain ⟨T₀, hT₀, hvan⟩ := hsupp
  have hftc := intervalIntegral_eq_sub_of_hasDerivAt_off_finset hT₀.le
    (hcont.mono Icc_subset_Ici_self) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀.le).mpr
      (hg_int.mono_set Ioc_subset_Ioi_self)) E fun t ht ↦ hderiv t ⟨ht.1.1, ht.2⟩
  have hzero : ∫ t in Set.Ioi T₀, g t = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ (hvan t ht.le).2
  have hIoi_eq : ∫ t in Set.Ioi (0 : ℝ), g t = ∫ t in (0 : ℝ)..T₀, g t := by
    rw [intervalIntegral.integral_of_le hT₀.le, (Ioc_union_Ioi_eq_Ioi hT₀.le).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hg_int.mono_set Ioc_subset_Ioi_self) (hg_int.mono_set (Ioi_subset_Ioi hT₀.le)),
      hzero, add_zero]
  rw [hIoi_eq, hftc, (hvan T₀ le_rfl).1]; ring

/-- Single-jump fundamental theorem of calculus on `(0, ∞)` at an interaction time `t₁ > 0`. -/
theorem setIntegral_Ioi_eq_jump_of_tendsto {S g : ℝ → ℝ} {t₁ LMinus LPlus : ℝ} (ht₁ : 0 < t₁)
    (hcont_left : ContinuousOn S (Set.Ico 0 t₁)) (hcont_right : ContinuousOn S (Set.Ioi t₁))
    (hlim_left : Tendsto S (𝓝[<] t₁) (𝓝 LMinus)) (hlim_right : Tendsto S (𝓝[>] t₁) (𝓝 LPlus))
    (hsupp : ∃ T₀ > t₁, ∀ t ≥ T₀, S t = 0 ∧ g t = 0)
    (hg_int : IntegrableOn g (Set.Ioi 0)) (E : Finset ℝ)
    (hderiv : ∀ t ∈ Set.Ioi 0 \ (({t₁} : Set ℝ) ∪ (E : Set ℝ)), HasDerivAt S (g t) t) :
    (∫ t in Set.Ioi (0 : ℝ), g t) + S 0 = LMinus - LPlus := by
  obtain ⟨T₀, hT₀, hvan⟩ := hsupp
  let S₁ : ℝ → ℝ := Function.update S t₁ LMinus
  let S₂ : ℝ → ℝ := Function.update S t₁ LPlus
  have hS₁_cont : ContinuousOn S₁ (Set.Icc 0 t₁) := by
    rw [continuousOn_update_iff, Icc_sdiff_right]
    exact ⟨hcont_left, fun _ ↦ hlim_left.mono_left (nhdsWithin_mono _ fun _ ht ↦ ht.2)⟩
  have hS₂_cont : ContinuousOn S₂ (Set.Icc t₁ T₀) := by
    rw [continuousOn_update_iff, Icc_sdiff_left]
    exact ⟨hcont_right.mono Ioc_subset_Ioi_self, fun _ ↦ hlim_right.mono_left
      (nhdsWithin_mono _ fun _ ht ↦ ht.1)⟩
  have hint_01 := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁.le).mpr
    (hg_int.mono_set Ioc_subset_Ioi_self)
  have hint_1T := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀.le).mpr
    (hg_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ht₁.le)))
  have I1 := intervalIntegral_eq_sub_of_hasDerivAt_off_finset ht₁.le hS₁_cont hint_01 E
    fun t ht ↦ (hderiv t ⟨ht.1.1, by
      simp only [mem_union, mem_singleton_iff, not_or]
      exact ⟨ht.1.2.ne, ht.2⟩⟩).congr_of_eventuallyEq
      ((eventually_ne_nhds ht.1.2.ne).mono fun s hs ↦ Function.update_of_ne hs LMinus S)
  have I2 := intervalIntegral_eq_sub_of_hasDerivAt_off_finset hT₀.le hS₂_cont hint_1T E
    fun t ht ↦ (hderiv t ⟨ht₁.trans ht.1.1, by
      simp only [mem_union, mem_singleton_iff, not_or]
      exact ⟨ht.1.1.ne', ht.2⟩⟩).congr_of_eventuallyEq
      ((eventually_ne_nhds ht.1.1.ne').mono fun s hs ↦ Function.update_of_ne hs LPlus S)
  have hzero : ∫ t in Set.Ioi T₀, g t = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ (hvan t ht.le).2
  have hIoi_eq : ∫ t in Set.Ioi (0 : ℝ), g t = (∫ t in (0 : ℝ)..t₁, g t) + ∫ t in t₁..T₀, g t := by
    rw [intervalIntegral.integral_add_adjacent_intervals hint_01 hint_1T,
      intervalIntegral.integral_of_le (ht₁.le.trans hT₀.le),
      (Ioc_union_Ioi_eq_Ioi (ht₁.le.trans hT₀.le)).symm,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hg_int.mono_set Ioc_subset_Ioi_self)
        (hg_int.mono_set (Ioi_subset_Ioi (ht₁.le.trans hT₀.le))), hzero, add_zero]
  rw [hIoi_eq, I1, I2]; dsimp only [S₁, S₂]
  rw [Function.update_of_ne ht₁.ne LMinus S, Function.update_self,
    Function.update_self, Function.update_of_ne hT₀.ne' LPlus S, (hvan T₀ le_rfl).1]; ring

/-- Continuity of the spatial slice integral `t ↦ ∫ x : ℝ, u x t * ψ (x, t)` on `[0, ∞)`. -/
theorem continuousOn_sliceIntegral_of_tendsto_off_finite {u : ℝ → ℝ → ℝ}
    (hu : IsLocallyBoundedOnHalfPlane u) {ψ : ℝ × ℝ → ℝ} (hψ_cont : Continuous ψ)
    (hψ_supp : HasCompactSupport ψ)
    (htend : ∀ t₀ ≥ 0, ∃ F : Finset ℝ, ∀ x ∉ F,
      Tendsto (fun t ↦ u x t) (nhdsWithin t₀ (Set.Ici 0)) (𝓝 (u x t₀))) :
    ContinuousOn (fun t : ℝ ↦ ∫ x : ℝ, u x t * ψ (x, t)) (Set.Ici 0) := by
  intro t₀ (ht₀ : 0 ≤ t₀)
  obtain ⟨R, T, hR, hT, hnot⟩ := exists_box_of_hasCompactSupport_fst_snd hψ_supp
  obtain ⟨M, hM0, hM⟩ := hu.2 R (max T (t₀ + 1)) hR.le (le_trans hT.le (le_max_left _ _))
  obtain ⟨B, hB⟩ := hψ_cont.bounded_above_of_compact_support hψ_supp
  let bound : ℝ → ℝ := (Icc (-R) R).indicator (fun _ ↦ M * max 0 B)
  have hbound_int : Integrable bound := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  obtain ⟨F, hF⟩ := htend t₀ ht₀
  refine continuousWithinAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
  · exact Filter.Eventually.of_forall fun t ↦
      ((hu.1.comp (measurable_id.prodMk measurable_const)).mul
        (hψ_cont.measurable.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : t₀ < t₀ + 1)),
      self_mem_nhdsWithin] with t ht_lt (ht_ge : 0 ≤ t)
    refine Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ Icc (-R) R
    · rw [Real.norm_eq_abs, abs_mul]; dsimp [bound]; rw [indicator_of_mem hx]
      exact mul_le_mul (hM x hx t ⟨ht_ge, ht_lt.le.trans (le_max_right _ _)⟩)
        ((Real.norm_eq_abs _ ▸ hB (x, t)).trans (le_max_right 0 B)) (abs_nonneg _) hM0
    · simp [bound, indicator_of_notMem hx,
        image_eq_zero_of_notMem_tsupport (hnot x t (Or.inl hx))]
  · have hF_null : (volume : Measure ℝ) (F : Set ℝ) = 0 := F.measure_zero volume
    rw [← compl_mem_ae_iff] at hF_null
    filter_upwards [hF_null] with x hx_not_mem
    exact (hF x hx_not_mem).mul
      ((hψ_cont.comp (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt)

/-- Integrability on `Ioi 0` of any function continuous off a finite set `E`, locally bounded on
bounded intervals `(0, T] \ E`, and vanishing for `t ≥ T₀`. -/
theorem integrableOn_Ioi_of_continuousOn_off_finset {f : ℝ → ℝ} (E : Finset ℝ)
    (hf_cont : ContinuousOn f (Set.Ioi 0 \ (E : Set ℝ)))
    (hf_bdd : ∀ T > 0, ∃ M : ℝ, ∀ t ∈ Set.Ioc 0 T \ (E : Set ℝ), |f t| ≤ M)
    (hf_supp : ∃ T₀ > 0, ∀ t ≥ T₀, f t = 0) :
    IntegrableOn f (Set.Ioi 0) := by
  obtain ⟨T₀, hT₀, hvan⟩ := hf_supp; obtain ⟨M, hM⟩ := hf_bdd T₀ hT₀
  have hE_null : (volume : Measure ℝ) (E : Set ℝ) = 0 := E.measure_zero volume
  rw [← compl_mem_ae_iff] at hE_null
  have haesm : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) := by
    have heq : (Set.Ioi (0 : ℝ) \ (E : Set ℝ)) =ᵐ[volume] Set.Ioi (0 : ℝ) := by
      rw [Filter.eventuallyEqSet_iff]
      filter_upwards [hE_null] with t ht; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ht⟩⟩
    exact (Measure.restrict_congr_set heq).symm ▸
      (hf_cont.aestronglyMeasurable (measurableSet_Ioi.diff E.measurableSet))
  have hind : (Set.Ioc 0 T₀).indicator f =ᵐ[volume.restrict (Set.Ioi 0)] f := by
    refine (ae_restrict_iff' (p := fun t ↦ (Set.Ioc 0 T₀).indicator f t = f t)
      measurableSet_Ioi).2 (Eventually.of_forall fun t (ht : 0 < t) ↦ ?_)
    by_cases htT : t ≤ T₀
    · exact indicator_of_mem (s := Set.Ioc 0 T₀) ⟨ht, htT⟩ _
    · rw [indicator_of_notMem (s := Set.Ioc 0 T₀) (fun h ↦ htT h.2), hvan t (le_of_not_ge htT)]
  rw [IntegrableOn, integrable_congr hind.symm, integrable_indicator_iff measurableSet_Ioc]
  have hfin : (volume.restrict (Set.Ioi 0)) (Set.Ioc 0 T₀) ≠ ⊤ :=
    ((Measure.restrict_apply_le _ _).trans_lt measure_Ioc_lt_top).ne
  refine (integrableOn_const (C := max M 0) hfin).mono' haesm.restrict ?_
  rw [Measure.restrict_restrict measurableSet_Ioc,
    ae_restrict_iff' (measurableSet_Ioc.inter measurableSet_Ioi)]
  filter_upwards [hE_null] with t htE htI
  rw [Real.norm_eq_abs]; exact (hM t ⟨htI.1, htE⟩).trans (le_max_left M 0)

/-! ### 2. Spatial Sector Leibniz Rules and Partition Integral Splitting -/

theorem setIntegral_congr_off_finite {S : Set ℝ} (hS : MeasurableSet S) (F : Finset ℝ)
    {H₁ H₂ : ℝ → ℝ} (h : ∀ x ∈ S \ (F : Set ℝ), H₁ x = H₂ x) :
    ∫ x in S, H₁ x = ∫ x in S, H₂ x := by
  refine setIntegral_congr_ae hS ?_
  filter_upwards [F.countable_toSet.ae_notMem volume] with x hx hxS; exact h x ⟨hxS, hx⟩

theorem integral_congr_off_finite (F : Finset ℝ) {H₁ H₂ : ℝ → ℝ}
    (h : ∀ x ∉ (F : Set ℝ), H₁ x = H₂ x) :
    ∫ x : ℝ, H₁ x = ∫ x : ℝ, H₂ x := by
  refine integral_congr_ae ?_
  filter_upwards [F.countable_toSet.ae_notMem volume] with x hx; exact h x hx

/-- Partition splitting of a real-line integral along `n + 1` monotone curves `γ 0 ≤ ... ≤ γ n`. -/
theorem integral_eq_leftRay_add_sum_Ioc_add_rightRay {n : ℕ} (γ : Fin (n + 1) → ℝ)
    (hγ : Monotone γ) {H : ℝ → ℝ} (hH : Integrable H) :
    ∫ x : ℝ, H x = (∫ x in Set.Iic (γ 0), H x) +
        (∑ k : Fin n, ∫ x in Set.Ioc (γ k.castSucc) (γ k.succ), H x) +
        ∫ x in Set.Ioi (γ (Fin.last n)), H x := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.last_zero]
    exact (intervalIntegral.integral_Iic_add_Ioi hH.integrableOn hH.integrableOn).symm
  | succ n ih =>
    have ih' := ih (γ ∘ Fin.castSucc) (hγ.comp fun _ _ h ↦ h)
    rw [Fin.sum_univ_castSucc]
    have hsplit : ∫ x in Set.Ioi (γ (Fin.last n).castSucc), H x =
        (∫ x in Set.Ioc (γ (Fin.last n).castSucc) (γ (Fin.last (n + 1))), H x) +
          ∫ x in Set.Ioi (γ (Fin.last (n + 1))), H x := by
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        hH.integrableOn hH.integrableOn, Ioc_union_Ioi_eq_Ioi (hγ (by simp [Fin.le_def]))]
    have h0 : (γ ∘ Fin.castSucc) 0 = γ 0 := rfl
    have hlast : (γ ∘ Fin.castSucc) (Fin.last n) = γ (Fin.last n).castSucc := rfl
    rw [ih', h0, hlast, hsplit, Fin.succ_last]
    simp only [Function.comp_apply, Fin.castSucc_succ]; ring

/-- Spatial slice integrability of `x ↦ ψ (x, t)`, `x ↦ partialX ψ x t`, and
`x ↦ partialT ψ x t`. -/
theorem integrability_psi_and_partials_slices {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : HasCompactSupport ψ) (t : ℝ) :
    Integrable (fun x : ℝ ↦ ψ (x, t)) ∧ Integrable (fun x : ℝ ↦ partialX ψ x t) ∧
      Integrable (fun x : ℝ ↦ partialT ψ x t) := by
  obtain ⟨R, _, _, _, hbox⟩ := exists_box_of_hasCompactSupport_prod hsupp
  obtain ⟨B, _, hB⟩ := exists_bound_psi_and_partials hψ hsupp
  have h_from_bound : ∀ {g : ℝ → ℝ}, Measurable g →
      (∀ x : ℝ, x ∉ Icc (-R) R → g x = 0) → (∀ x : ℝ, |g x| ≤ B) → Integrable g := by
    intro g hg_m hg_van hg_b
    have hind : (Icc (-R) R).indicator g = g := by
      ext x; by_cases hx : x ∈ Icc (-R) R
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, hg_van x hx]
    rw [← hind, integrable_indicator_iff measurableSet_Icc]
    refine (integrableOn_const (C := B) isCompact_Icc.measure_lt_top.ne).mono'
      hg_m.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun x _ ↦ by rw [Real.norm_eq_abs]; exact hg_b x
  refine ⟨h_from_bound (hψ.continuous.comp (continuous_id.prodMk continuous_const)).measurable
      (fun x hx ↦ (hbox x t (Or.inl hx)).1) (fun x ↦ (hB x t).1),
    h_from_bound ((measurable_uncurry_partialX hψ).comp (measurable_id.prodMk measurable_const))
      (fun x hx ↦ (hbox x t (Or.inl hx)).2.1) (fun x ↦ (hB x t).2.1),
    h_from_bound ((measurable_uncurry_partialT hψ).comp (measurable_id.prodMk measurable_const))
      (fun x hx ↦ (hbox x t (Or.inl hx)).2.2) (fun x ↦ (hB x t).2.2)⟩

private lemma setIntegral_Iic_eq_intervalIntegral_of_vanish {g : ℝ → ℝ} {A b : ℝ}
    (hAb : A ≤ b) (hg_int : Integrable g) (hvan : ∀ x ≤ A, g x = 0) :
    ∫ x in Set.Iic b, g x = ∫ x in A..b, g x := by
  have hzero : ∫ x in Set.Iic A, g x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hvan x hx
  rw [intervalIntegral.integral_of_le hAb, (Iic_union_Ioc_eq_Iic hAb).symm,
    setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hg_int.integrableOn hg_int.integrableOn, hzero, zero_add]

private lemma setIntegral_Ioi_eq_intervalIntegral_of_vanish {g : ℝ → ℝ} {a B : ℝ}
    (haB : a ≤ B) (hg_int : Integrable g) (hvan : ∀ x ≥ B, g x = 0) :
    ∫ x in Set.Ioi a, g x = ∫ x in a..B, g x := by
  have hzero : ∫ x in Set.Ioi B, g x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x (hx : B < x) ↦ hvan x hx.le
  rw [intervalIntegral.integral_of_le haB, (Ioc_union_Ioi_eq_Ioi haB).symm,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hg_int.integrableOn hg_int.integrableOn, hzero, add_zero]

private lemma hasDerivAt_intervalIntegral_right_moving {G G' : ℝ → ℝ → ℝ}
    {A B γ₀ γ' t δ : ℝ} (hδ : 0 < δ) (hA : A < γ₀) (hB : γ₀ < B)
    {γ : ℝ → ℝ} (hγ : HasDerivAt γ γ' t) (hγ_eq : γ t = γ₀)
    (hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Icc A B ×ˢ Icc (t - δ) (t + δ)))
    (hG'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G' p.1 p.2) (Icc A B ×ˢ Icc (t - δ) (t + δ)))
    (hG_deriv : ∀ x ∈ Icc A B, ∀ s ∈ Ioo (t - δ) (t + δ),
      HasDerivAt (fun r ↦ G x r) (G' x s) s) :
    HasDerivAt (fun s ↦ ∫ x in A..γ s, G x s) ((∫ x in A..γ t, G' x t) + G (γ t) t * γ') t := by
  have hAB : A ≤ B := (hA.trans hB).le
  have ht_cc : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have ht_oo : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hIoo_γ₀ : Ioo A B ∈ 𝓝 (γ t) := Ioo_mem_nhds (hγ_eq ▸ hA) (hγ_eq ▸ hB)
  have hev_γ : ∀ᶠ s in 𝓝 t, γ s ∈ Ioo A B := hγ.continuousAt.preimage_mem_nhds hIoo_γ₀
  have hev_s : ∀ᶠ s in 𝓝 t, s ∈ Ioo (t - δ) (t + δ) := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_Icc (a := t - δ) (b := t + δ)))
    |>.exists_bound_of_continuousOn hG'_cont
  let M₀ := max M 0; have hM₀ : 0 ≤ M₀ := le_max_right M 0
  have hlip : ∀ x ∈ Icc A B, ∀ s ∈ Ioo (t - δ) (t + δ), |G x s - G x t| ≤ M₀ * |s - t| := by
    intro x hx s hs; simpa [Real.norm_eq_abs] using
      (convex_Ioo (t - δ) (t + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr ↦ (hG_deriv x hx r hr).hasDerivWithinAt)
        (fun r hr ↦ (hM (x, r) ⟨hx, Ioo_subset_Icc_self hr⟩).trans (le_max_left M 0)) ht_oo hs
  have h_fixed : HasDerivAt (fun s ↦ ∫ x in A..γ t, G x s) (∫ x in A..γ t, G' x t) t := by
    have hAγt : A ≤ γ t := hγ_eq ▸ hA.le
    have hsub : Ioc A (γ t) ⊆ Icc A B :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (hγ_eq ▸ hB.le))
    have hd_loc := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioc A (γ t)))
      (s := Ioo (t - δ) (t + δ)) (Ioo_mem_nhds (by linarith) (by linarith))
      (F := fun s x ↦ G x s) (F' := fun s x ↦ G' x s) (bound := fun _ ↦ M₀)
      (hev_s.mono fun s hs ↦ (hG_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hsub hx, Ioo_subset_Icc_self hs⟩).aestronglyMeasurable measurableSet_Ioc)
      ((hG_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x (hx : x ∈ Icc A B) ↦ ⟨hx, ht_cc⟩).integrableOn_Icc.mono_set hsub)
      ((hG'_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hsub hx, ht_cc⟩).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).2 <| Eventually.of_forall fun x hx s hs ↦
        (hM (x, s) ⟨hsub hx, Ioo_subset_Icc_self hs⟩).trans (le_max_left M 0))
      (integrableOn_const measure_Ioc_lt_top.ne)
      ((ae_restrict_iff' measurableSet_Ioc).2 <| Eventually.of_forall fun x hx s hs ↦
        hG_deriv x (hsub hx) s hs)
    have heq1 : (fun s ↦ ∫ x in A..γ t, G x s) = fun s ↦ ∫ x in Ioc A (γ t), G x s :=
      funext fun s ↦ intervalIntegral.integral_of_le hAγt
    rw [heq1]; simpa [← intervalIntegral.integral_of_le hAγt] using hd_loc.2
  have h_endpoint : HasDerivAt (fun s ↦ ∫ x in γ t..γ s, G x t) (G (γ t) t * γ') t := by
    have hcont_t : ContinuousOn (fun x ↦ G x t) (Icc A B) :=
      hG_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht_cc⟩
    have hsm : StronglyMeasurableAtFilter (fun x ↦ G x t) (𝓝 (γ t)) :=
      ⟨Ioo A B, hIoo_γ₀,
        (hcont_t.mono Ioo_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioo⟩
    exact ((intervalIntegral.integral_hasDerivAt_right IntervalIntegrable.refl hsm
      (hcont_t.continuousAt (Icc_mem_nhds (hγ_eq ▸ hA) (hγ_eq ▸ hB)))).comp t hγ).congr_deriv
      (by ring)
  have h_rem : HasDerivAt (fun s ↦ ∫ x in γ t..γ s, (G x s - G x t)) 0 t := by
    rw [hasDerivAt_iff_tendsto]
    have h_le : ∀ᶠ s in 𝓝 t, ‖s - t‖⁻¹ * ‖(∫ x in γ t..γ s, (G x s - G x t)) -
        (∫ x in γ t..γ t, (G x t - G x t)) - (s - t) • (0 : ℝ)‖ ≤ M₀ * |γ s - γ t| := by
      filter_upwards [hev_γ, hev_s] with s hs_γ hs_s
      simp only [intervalIntegral.integral_same, sub_zero, smul_zero, Real.norm_eq_abs]
      by_cases hst : s = t
      · subst hst; simp
      · have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := γ t) (b := γ s)
          (f := fun x ↦ G x s - G x t) (C := M₀ * |s - t|) fun x hx ↦ by
            have hx_Icc : x ∈ Icc A B := uIcc_subset_Icc ⟨hγ_eq ▸ hA.le, hγ_eq ▸ hB.le⟩
              ⟨hs_γ.1.le, hs_γ.2.le⟩ (uIoc_subset_uIcc hx)
            simpa [Real.norm_eq_abs] using hlip x hx_Icc s hs_s
        rw [Real.norm_eq_abs] at hnorm; have hpos : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
        calc |s - t|⁻¹ * |∫ x in γ t..γ s, (G x s - G x t)|
            ≤ |s - t|⁻¹ * ((M₀ * |s - t|) * |γ s - γ t|) :=
              mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hpos.le)
          _ = M₀ * |γ s - γ t| := by field_simp [hpos.ne']
    have h_zero : Tendsto (fun s ↦ M₀ * |γ s - γ t|) (𝓝 t) (𝓝 0) := by
      have h0 : M₀ * |γ t - γ t| = 0 := by simp
      rw [← h0]; exact tendsto_const_nhds.mul ((hγ.continuousAt.sub tendsto_const_nhds).abs)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_zero
      (Eventually.of_forall fun _ ↦ by positivity) h_le
  have hev_eq : (fun s ↦ ∫ x in A..γ s, G x s) =ᶠ[𝓝 t] fun s ↦ (∫ x in A..γ t, G x s) +
      (∫ x in γ t..γ s, G x t) + ∫ x in γ t..γ s, (G x s - G x t) := by
    filter_upwards [hev_γ, hev_s] with s hs_γ hs_s
    have hcont_Gs : ContinuousOn (fun x ↦ G x s) (Icc A B) :=
      hG_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, Ioo_subset_Icc_self hs_s⟩
    have hcont_Gt : ContinuousOn (fun x ↦ G x t) (Icc A B) :=
      hG_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht_cc⟩
    have hγt_Icc : γ t ∈ Icc A B := ⟨hγ_eq ▸ hA.le, hγ_eq ▸ hB.le⟩
    have hγs_Icc : γ s ∈ Icc A B := ⟨hs_γ.1.le, hs_γ.2.le⟩
    have hint_1 : IntervalIntegrable (fun x ↦ G x s) volume A (γ t) :=
      (hcont_Gs.mono (uIcc_subset_Icc ⟨le_rfl, hAB⟩ hγt_Icc)).intervalIntegrable
    have hint_2 : IntervalIntegrable (fun x ↦ G x s) volume (γ t) (γ s) :=
      (hcont_Gs.mono (uIcc_subset_Icc hγt_Icc hγs_Icc)).intervalIntegrable
    have hint_t2 : IntervalIntegrable (fun x ↦ G x t) volume (γ t) (γ s) :=
      (hcont_Gt.mono (uIcc_subset_Icc hγt_Icc hγs_Icc)).intervalIntegrable
    have h_split : (∫ x in γ t..γ s, G x t) + ∫ x in γ t..γ s, (G x s - G x t) =
        ∫ x in γ t..γ s, G x s := by
      rw [← intervalIntegral.integral_add hint_t2 (hint_2.sub hint_t2)]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [add_assoc, h_split, intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2]
  exact (((h_fixed.add h_endpoint).add h_rem).congr_of_eventuallyEq hev_eq).congr_deriv (by ring)

private lemma hasDerivAt_constState_ray_aux {σ : ℝ → ℝ} (hσ : Continuous σ)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {γ : ℝ → ℝ} {γ' t : ℝ} (U₀ : ℝ) {A B : ℝ}
    (hγ : HasDerivAt γ γ' t) (hA : A < γ t) (hB : γ t < B) :
    HasDerivAt (fun s ↦ ∫ x in A..γ s, (dampingFactor σ s * U₀) * ψ (x, s))
      ((∫ x in A..γ t, ((dampingFactor σ t * U₀) * partialT ψ x t -
          σ t * (dampingFactor σ t * U₀) * ψ (x, t))) +
        (dampingFactor σ t * U₀) * ψ (γ t, t) * γ') t := by
  let U : ℝ → ℝ := fun s ↦ dampingFactor σ s * U₀
  have hU_cont : Continuous U := (continuous_dampingFactor hσ).mul continuous_const
  let G : ℝ → ℝ → ℝ := fun x s ↦ U s * ψ (x, s)
  let G' : ℝ → ℝ → ℝ := fun x s ↦ U s * partialT ψ x s - σ s * U s * ψ (x, s)
  have hG_deriv : ∀ x ∈ Icc A B, ∀ s ∈ Ioo (t - 1) (t + 1),
      HasDerivAt (fun r ↦ G x r) (G' x s) s := fun x _ s _ ↦ by
    have hU_s : HasDerivAt U (-σ s * U s) s :=
      ((hasDerivAt_dampingFactor hσ s).mul_const U₀).congr_deriv (by simp [U]; ring)
    exact (hU_s.mul (hasDerivAt_partialT (hψ.differentiable (by simp) (x, s)))).congr_deriv
      (by simp [G', U]; ring)
  exact hasDerivAt_intervalIntegral_right_moving (G := G) (G' := G') (δ := 1) (γ₀ := γ t)
    zero_lt_one hA hB hγ rfl ((hU_cont.comp continuous_snd).mul hψ.continuous).continuousOn
    (((hU_cont.comp continuous_snd).mul (continuous_uncurry_partialT hψ)).sub
      (((hσ.comp continuous_snd).mul (hU_cont.comp continuous_snd)).mul
        hψ.continuous)).continuousOn hG_deriv

/-- Spatial sector Leibniz differentiation rule on a bounded intermediate sector
`(γ₁(s), γ₂(s)]`. -/
theorem hasDerivAt_midSector_const {σ : ℝ → ℝ} (hσ : Continuous σ) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) {γ₁ γ₂ : ℝ → ℝ} {γ₁' γ₂' t U₀ Φ₀ : ℝ}
    (hγ₁ : HasDerivAt γ₁ γ₁' t) (hγ₂ : HasDerivAt γ₂ γ₂' t)
    (hγ_le : ∀ᶠ s in 𝓝 t, γ₁ s ≤ γ₂ s) :
    HasDerivAt (fun s ↦ ∫ x in Set.Ioc (γ₁ s) (γ₂ s), (dampingFactor σ s * U₀) * ψ (x, s))
      ((∫ x in Set.Ioc (γ₁ t) (γ₂ t),
          ((dampingFactor σ t * U₀) * partialT ψ x t + Φ₀ * partialX ψ x t -
            σ t * (dampingFactor σ t * U₀) * ψ (x, t))) -
        (Φ₀ - dampingFactor σ t * U₀ * γ₂') * ψ (γ₂ t, t) +
        (Φ₀ - dampingFactor σ t * U₀ * γ₁') * ψ (γ₁ t, t)) t := by
  let A := min (γ₁ t - 1) (γ₂ t - 1); let B := max (γ₁ t + 1) (γ₂ t + 1)
  have hA₁ : A < γ₁ t := by dsimp [A]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hA₂ : A < γ₂ t := by dsimp [A]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hB₁ : γ₁ t < B := by dsimp [B]; exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hB₂ : γ₂ t < B := by dsimp [B]; exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hd_sub := (hasDerivAt_constState_ray_aux hσ hψ U₀ hγ₂ hA₂ hB₂).sub
    (hasDerivAt_constState_ray_aux hσ hψ U₀ hγ₁ hA₁ hB₁)
  have hev : (fun s ↦ ∫ x in Set.Ioc (γ₁ s) (γ₂ s), (dampingFactor σ s * U₀) * ψ (x, s)) =ᶠ[𝓝 t]
      fun s ↦ (∫ x in A..γ₂ s, (dampingFactor σ s * U₀) * ψ (x, s)) -
        ∫ x in A..γ₁ s, (dampingFactor σ s * U₀) * ψ (x, s) := by
    filter_upwards [hγ_le] with s hs_le
    have hint_s := (integrability_psi_and_partials_slices hψ hsupp s).1.const_mul
      (dampingFactor σ s * U₀)
    rw [← intervalIntegral.integral_of_le hs_le,
      intervalIntegral.integral_interval_sub_left hint_s.intervalIntegrable
        hint_s.intervalIntegrable]
  have hγt_le : γ₁ t ≤ γ₂ t := hγ_le.self_of_nhds
  have hint_t := integrability_psi_and_partials_slices hψ hsupp t
  have hint_f : Integrable (fun x ↦ (dampingFactor σ t * U₀) * partialT ψ x t -
      σ t * (dampingFactor σ t * U₀) * ψ (x, t)) :=
    (hint_t.2.2.const_mul _).sub (hint_t.1.const_mul _)
  have h_sub_Ioc : (∫ x in A..γ₂ t, ((dampingFactor σ t * U₀) * partialT ψ x t -
          σ t * (dampingFactor σ t * U₀) * ψ (x, t))) -
        ∫ x in A..γ₁ t, ((dampingFactor σ t * U₀) * partialT ψ x t -
          σ t * (dampingFactor σ t * U₀) * ψ (x, t)) =
      ∫ x in Set.Ioc (γ₁ t) (γ₂ t), ((dampingFactor σ t * U₀) * partialT ψ x t -
        σ t * (dampingFactor σ t * U₀) * ψ (x, t)) := by
    rw [intervalIntegral.integral_interval_sub_left hint_f.intervalIntegrable
      hint_f.intervalIntegrable, intervalIntegral.integral_of_le hγt_le]
  have h_px : ∫ x in Set.Ioc (γ₁ t) (γ₂ t), partialX ψ x t = ψ (γ₂ t, t) - ψ (γ₁ t, t) := by
    rw [← intervalIntegral.integral_of_le hγt_le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_partialX (hψ.differentiable (by simp) (x, t)))
      hint_t.2.1.intervalIntegrable
  have h_add_x : ∫ x in Set.Ioc (γ₁ t) (γ₂ t), ((dampingFactor σ t * U₀) * partialT ψ x t +
        Φ₀ * partialX ψ x t - σ t * (dampingFactor σ t * U₀) * ψ (x, t)) =
      (∫ x in Set.Ioc (γ₁ t) (γ₂ t), ((dampingFactor σ t * U₀) * partialT ψ x t -
          σ t * (dampingFactor σ t * U₀) * ψ (x, t))) + Φ₀ * (ψ (γ₂ t, t) - ψ (γ₁ t, t)) := by
    have hsplit : (fun x ↦ (dampingFactor σ t * U₀) * partialT ψ x t + Φ₀ * partialX ψ x t -
        σ t * (dampingFactor σ t * U₀) * ψ (x, t)) =
        fun x ↦ ((dampingFactor σ t * U₀) * partialT ψ x t -
          σ t * (dampingFactor σ t * U₀) * ψ (x, t)) + Φ₀ * partialX ψ x t := by ext x; ring
    rw [hsplit, integral_add hint_f.integrableOn (hint_t.2.1.const_mul _).integrableOn,
      integral_const_mul, h_px]
  refine (hd_sub.congr_of_eventuallyEq hev).congr_deriv ?_
  have h1 : (∫ x in A..γ₂ t, (dampingFactor σ t * U₀) * partialT ψ x t -
        σ t * (dampingFactor σ t * U₀) * ψ (x, t)) + dampingFactor σ t * U₀ * ψ (γ₂ t, t) * γ₂' -
      ((∫ x in A..γ₁ t, (dampingFactor σ t * U₀) * partialT ψ x t -
        σ t * (dampingFactor σ t * U₀) * ψ (x, t)) +
        dampingFactor σ t * U₀ * ψ (γ₁ t, t) * γ₁') =
      ((∫ x in A..γ₂ t, (dampingFactor σ t * U₀) * partialT ψ x t -
          σ t * (dampingFactor σ t * U₀) * ψ (x, t)) -
        ∫ x in A..γ₁ t, (dampingFactor σ t * U₀) * partialT ψ x t -
          σ t * (dampingFactor σ t * U₀) * ψ (x, t)) +
      dampingFactor σ t * U₀ * ψ (γ₂ t, t) * γ₂' -
      dampingFactor σ t * U₀ * ψ (γ₁ t, t) * γ₁' := by ring
  rw [h1, h_sub_Ioc, h_add_x]; ring

/-- Spatial sector Leibniz differentiation rule on the left ray `(-∞, γ(s)]`. -/
theorem hasDerivAt_leftRay_const {σ : ℝ → ℝ} (hσ : Continuous σ) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) {γ : ℝ → ℝ} {γ' t U₀ Φ₀ : ℝ}
    (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s ↦ ∫ x in Set.Iic (γ s), (dampingFactor σ s * U₀) * ψ (x, s))
      ((∫ x in Set.Iic (γ t), ((dampingFactor σ t * U₀) * partialT ψ x t + Φ₀ * partialX ψ x t -
          σ t * (dampingFactor σ t * U₀) * ψ (x, t))) -
        (Φ₀ - dampingFactor σ t * U₀ * γ') * ψ (γ t, t)) t := by
  obtain ⟨R, _, _, _, hbox⟩ := exists_box_of_hasCompactSupport_prod hsupp
  let A := min (-R - 1) (γ t - 1)
  have hA : A < γ t := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hAR : ∀ x ≤ A, ∀ s, ψ (x, s) = 0 ∧ partialX ψ x s = 0 ∧ partialT ψ x s = 0 := fun x hx s ↦
    hbox x s (Or.inl fun h ↦ by have : x ≤ -R - 1 := hx.trans (min_le_left _ _); linarith [h.1])
  have hev_le : ∀ᶠ s in 𝓝 t, A ≤ γ s :=
    eventually_of_mem (hγ.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hA)) fun _ hs ↦ hs.le
  have hev_eq : (fun s ↦ ∫ x in Set.Iic (γ s), (dampingFactor σ s * U₀) * ψ (x, s)) =ᶠ[𝓝 t]
      fun s ↦ ∫ x in Set.Ioc A (γ s), (dampingFactor σ s * U₀) * ψ (x, s) := by
    filter_upwards [hev_le] with s hs_le
    rw [setIntegral_Iic_eq_intervalIntegral_of_vanish hs_le
        ((integrability_psi_and_partials_slices hψ hsupp s).1.const_mul _)
        (fun x hx ↦ by rw [(hAR x hx s).1, mul_zero]), intervalIntegral.integral_of_le hs_le]
  have hint_t := integrability_psi_and_partials_slices hψ hsupp t
  have hint_full : Integrable (fun x ↦ (dampingFactor σ t * U₀) * partialT ψ x t +
      Φ₀ * partialX ψ x t - σ t * (dampingFactor σ t * U₀) * ψ (x, t)) :=
    ((hint_t.2.2.const_mul _).add (hint_t.2.1.const_mul _)).sub (hint_t.1.const_mul _)
  have hIic_Ioc : ∫ x in Set.Ioc A (γ t), ((dampingFactor σ t * U₀) * partialT ψ x t +
        Φ₀ * partialX ψ x t - σ t * (dampingFactor σ t * U₀) * ψ (x, t)) =
      ∫ x in Set.Iic (γ t), ((dampingFactor σ t * U₀) * partialT ψ x t +
        Φ₀ * partialX ψ x t - σ t * (dampingFactor σ t * U₀) * ψ (x, t)) := by
    rw [← intervalIntegral.integral_of_le hA.le,
      ← setIntegral_Iic_eq_intervalIntegral_of_vanish hA.le hint_full fun x hx ↦ by
        obtain ⟨h1, h2, h3⟩ := hAR x hx t; simp [h1, h2, h3]]
  refine ((hasDerivAt_midSector_const hσ hψ hsupp (hasDerivAt_const t A) hγ (U₀ := U₀)
    (Φ₀ := Φ₀) hev_le).congr_of_eventuallyEq hev_eq).congr_deriv ?_
  rw [hIic_Ioc, (hAR A le_rfl t).1]; ring

/-- Spatial sector Leibniz differentiation rule on the right ray `(γ(s), ∞)`. -/
theorem hasDerivAt_rightRay_const {σ : ℝ → ℝ} (hσ : Continuous σ) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) {γ : ℝ → ℝ} {γ' t U₀ Φ₀ : ℝ}
    (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s ↦ ∫ x in Set.Ioi (γ s), (dampingFactor σ s * U₀) * ψ (x, s))
      ((∫ x in Set.Ioi (γ t), ((dampingFactor σ t * U₀) * partialT ψ x t + Φ₀ * partialX ψ x t -
          σ t * (dampingFactor σ t * U₀) * ψ (x, t))) +
        (Φ₀ - dampingFactor σ t * U₀ * γ') * ψ (γ t, t)) t := by
  obtain ⟨R, _, _, _, hbox⟩ := exists_box_of_hasCompactSupport_prod hsupp
  let B := max (R + 1) (γ t + 1)
  have hB : γ t < B := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hBR : ∀ x ≥ B, ∀ s, ψ (x, s) = 0 ∧ partialX ψ x s = 0 ∧ partialT ψ x s = 0 := fun x hx s ↦
    hbox x s (Or.inl fun h ↦ by have : R + 1 ≤ x := (le_max_left _ _).trans hx; linarith [h.2])
  have hev_le : ∀ᶠ s in 𝓝 t, γ s ≤ B :=
    eventually_of_mem (hγ.continuousAt.preimage_mem_nhds (Iio_mem_nhds hB)) fun _ hs ↦ hs.le
  have hev_eq : (fun s ↦ ∫ x in Set.Ioi (γ s), (dampingFactor σ s * U₀) * ψ (x, s)) =ᶠ[𝓝 t]
      fun s ↦ ∫ x in Set.Ioc (γ s) B, (dampingFactor σ s * U₀) * ψ (x, s) := by
    filter_upwards [hev_le] with s hs_le
    rw [setIntegral_Ioi_eq_intervalIntegral_of_vanish hs_le
        ((integrability_psi_and_partials_slices hψ hsupp s).1.const_mul _)
        (fun x hx ↦ by rw [(hBR x hx s).1, mul_zero]), intervalIntegral.integral_of_le hs_le]
  have hint_t := integrability_psi_and_partials_slices hψ hsupp t
  have hint_full : Integrable (fun x ↦ (dampingFactor σ t * U₀) * partialT ψ x t +
      Φ₀ * partialX ψ x t - σ t * (dampingFactor σ t * U₀) * ψ (x, t)) :=
    ((hint_t.2.2.const_mul _).add (hint_t.2.1.const_mul _)).sub (hint_t.1.const_mul _)
  have hIoi_Ioc : ∫ x in Set.Ioc (γ t) B, ((dampingFactor σ t * U₀) * partialT ψ x t +
        Φ₀ * partialX ψ x t - σ t * (dampingFactor σ t * U₀) * ψ (x, t)) =
      ∫ x in Set.Ioi (γ t), ((dampingFactor σ t * U₀) * partialT ψ x t +
        Φ₀ * partialX ψ x t - σ t * (dampingFactor σ t * U₀) * ψ (x, t)) := by
    rw [← intervalIntegral.integral_of_le hB.le,
      ← setIntegral_Ioi_eq_intervalIntegral_of_vanish hB.le hint_full fun x hx ↦ by
        obtain ⟨h1, h2, h3⟩ := hBR x hx t; simp [h1, h2, h3]]
  refine ((hasDerivAt_midSector_const hσ hψ hsupp hγ (hasDerivAt_const t B) (U₀ := U₀)
    (Φ₀ := Φ₀) hev_le).congr_of_eventuallyEq hev_eq).congr_deriv ?_
  rw [hIoi_Ioc, (hBR B le_rfl t).1]; ring

/-- Spatial sector Leibniz differentiation rule on a 1-rarefaction fan sector `(γ₁(s), γ₂(s)]`. -/
theorem hasDerivAt_midSector_rarefaction {σ : ℝ → ℝ} (hσ : Continuous σ) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) {x₀ r t : ℝ} (ht : 0 < t)
    {γ₁ γ₂ : ℝ → ℝ} {γ₁' γ₂' : ℝ} (hx₀ : x₀ < γ₁ t)
    (hγ₁ : HasDerivAt γ₁ γ₁' t) (hγ₂ : HasDerivAt γ₂ γ₂' t)
    (hγ_le : ∀ᶠ s in 𝓝 t, γ₁ s ≤ γ₂ s) :
    let uRare : ℝ → ℝ → ℝ := fun x s ↦
      dampingFactor σ s * (r * rarefactionStateV x₀ x (rescaledTime σ s))
    let fRare : ℝ → ℝ → ℝ := fun x s ↦ r * auxFluxV (rarefactionStateV x₀ x (rescaledTime σ s))
    HasDerivAt (fun s ↦ ∫ x in Set.Ioc (γ₁ s) (γ₂ s), uRare x s * ψ (x, s))
      ((∫ x in Set.Ioc (γ₁ t) (γ₂ t),
          (uRare x t * partialT ψ x t + fRare x t * partialX ψ x t -
            σ t * uRare x t * ψ (x, t))) -
        (fRare (γ₂ t) t - uRare (γ₂ t) t * γ₂') * ψ (γ₂ t, t) +
        (fRare (γ₁ t) t - uRare (γ₁ t) t * γ₁') * ψ (γ₁ t, t)) t := by
  intro uRare fRare; have hγt_le : γ₁ t ≤ γ₂ t := hγ_le.self_of_nhds
  let A := (x₀ + γ₁ t) / 2; let B := γ₂ t + 1; let δ := t / 2
  have hδ : 0 < δ := by positivity
  have hA₁ : A < γ₁ t := by dsimp [A]; linarith
  have hA₂ : A < γ₂ t := hA₁.trans_le hγt_le
  have hB₁ : γ₁ t < B := hγt_le.trans_lt (by dsimp [B]; linarith)
  have hB₂ : γ₂ t < B := by dsimp [B]; linarith
  have hτ_pos : ∀ s ∈ Icc (t - δ) (t + δ), 0 < rescaledTime σ s := fun s hs ↦
    (rescaledTime_pos_iff hσ).mpr (by dsimp [δ] at hs; linarith [hs.1])
  have hx_pos : ∀ x ∈ Icc A B, x₀ < x := fun x hx ↦ by dsimp [A] at hx; linarith [hx.1]
  let V : ℝ → ℝ → ℝ := fun x s ↦ rarefactionStateV x₀ x (rescaledTime σ s)
  have hV_cont : ContinuousOn (fun p : ℝ × ℝ ↦ V p.1 p.2) (Icc A B ×ˢ Icc (t - δ) (t + δ)) := by
    have hdiv : ContinuousOn (fun p : ℝ × ℝ ↦ rescaledTime σ p.2 / (p.1 - x₀))
        (Icc A B ×ˢ Icc (t - δ) (t + δ)) :=
      ((continuous_rescaledTime hσ).comp continuous_snd).continuousOn.div
        (continuous_fst.sub continuous_const).continuousOn
        fun p hp ↦ (sub_pos.mpr (hx_pos p.1 hp.1)).ne'
    exact ((Real.continuous_sqrt.comp_continuousOn hdiv).sub
      (continuousOn_const (c := (1 : ℝ)))).congr fun p _ ↦ by simp [V, rarefactionStateV_def]
  let fRare_x : ℝ → ℝ → ℝ := fun x s ↦ r * (-(1 + V x s) / (2 * rescaledTime σ s))
  let G : ℝ → ℝ → ℝ := fun x s ↦ uRare x s * ψ (x, s)
  let G' : ℝ → ℝ → ℝ := fun x s ↦
    uRare x s * partialT ψ x s - σ s * uRare x s * ψ (x, s) - fRare_x x s * ψ (x, s)
  have hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ uRare p.1 p.2) (Icc A B ×ˢ Icc (t - δ) (t + δ)) :=
    ((continuous_dampingFactor hσ).comp continuous_snd).continuousOn.mul
      (continuousOn_const.mul hV_cont)
  have hfRare_x_cont : ContinuousOn (fun p : ℝ × ℝ ↦ fRare_x p.1 p.2)
      (Icc A B ×ˢ Icc (t - δ) (t + δ)) :=
    continuousOn_const.mul ((continuousOn_const.add hV_cont).neg.div
      (continuousOn_const.mul ((continuous_rescaledTime hσ).comp continuous_snd).continuousOn)
      fun p hp ↦ mul_ne_zero two_ne_zero (hτ_pos p.2 hp.2).ne')
  have hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Icc A B ×ˢ Icc (t - δ) (t + δ)) :=
    hu_cont.mul hψ.continuous.continuousOn
  have hG'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G' p.1 p.2) (Icc A B ×ˢ Icc (t - δ) (t + δ)) :=
    ((hu_cont.mul (continuous_uncurry_partialT hψ).continuousOn).sub
      (((hσ.comp continuous_snd).continuousOn.mul hu_cont).mul hψ.continuous.continuousOn)).sub
      (hfRare_x_cont.mul hψ.continuous.continuousOn)
  have hG_deriv : ∀ x ∈ Icc A B, ∀ s ∈ Ioo (t - δ) (t + δ),
      HasDerivAt (fun q ↦ G x q) (G' x s) s := fun x hx s hs ↦ by
    have hd_V := (hasDerivAt_rarefactionStateV_tau (hx_pos x hx)
      (hτ_pos s (Ioo_subset_Icc_self hs))).comp s (hasDerivAt_rescaledTime hσ s)
    have hd_u := (hasDerivAt_dampingFactor hσ s).mul (hd_V.const_mul r)
    have hh_ne := dampingFactor_ne_zero σ s
    refine (hd_u.mul (hasDerivAt_partialT (hψ.differentiable (by simp) (x, s)))).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, G', fRare_x, uRare, V]; field_simp [hh_ne]; ring
  have hd_sub := (hasDerivAt_intervalIntegral_right_moving hδ hA₂ hB₂ hγ₂ rfl hG_cont hG'_cont
    hG_deriv).sub (hasDerivAt_intervalIntegral_right_moving hδ hA₁ hB₁ hγ₁ rfl hG_cont hG'_cont
    hG_deriv)
  have hev : (fun s ↦ ∫ x in Set.Ioc (γ₁ s) (γ₂ s), uRare x s * ψ (x, s)) =ᶠ[𝓝 t]
      fun s ↦ (∫ x in A..γ₂ s, G x s) - ∫ x in A..γ₁ s, G x s := by
    filter_upwards [Ioo_mem_nhds (by linarith : t - δ < t) (by linarith : t < t + δ),
      hγ₁.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hA₁ hB₁),
      hγ₂.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hA₂ hB₂), hγ_le] with
      s hs_s hs₁ hs₂ hs_le
    have hcont_Gs : ContinuousOn (fun x ↦ G x s) (Icc A B) :=
      hG_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, Ioo_subset_Icc_self hs_s⟩
    have hA_Icc : A ∈ Icc A B := ⟨le_rfl, (hA₁.trans hB₁).le⟩
    rw [← intervalIntegral.integral_of_le hs_le, intervalIntegral.integral_interval_sub_left
      (hcont_Gs.mono (uIcc_subset_Icc hA_Icc ⟨hs₂.1.le, hs₂.2.le⟩)).intervalIntegrable
      (hcont_Gs.mono (uIcc_subset_Icc hA_Icc ⟨hs₁.1.le, hs₁.2.le⟩)).intervalIntegrable]
  have ht_cc : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have h12_sub : uIcc (γ₁ t) (γ₂ t) ⊆ Icc A B := uIcc_subset_Icc ⟨hA₁.le, hB₁.le⟩ ⟨hA₂.le, hB₂.le⟩
  have h_sub_Ioc : (∫ x in A..γ₂ t, G' x t) - ∫ x in A..γ₁ t, G' x t =
      ∫ x in Set.Ioc (γ₁ t) (γ₂ t), G' x t := by
    have hcont_G't : ContinuousOn (fun x ↦ G' x t) (Icc A B) :=
      hG'_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht_cc⟩
    have hA_Icc : A ∈ Icc A B := ⟨le_rfl, (hA₁.trans hB₁).le⟩
    rw [intervalIntegral.integral_interval_sub_left
      (hcont_G't.mono (uIcc_subset_Icc hA_Icc ⟨hA₂.le, hB₂.le⟩)).intervalIntegrable
      (hcont_G't.mono (uIcc_subset_Icc hA_Icc ⟨hA₁.le, hB₁.le⟩)).intervalIntegrable,
      intervalIntegral.integral_of_le hγt_le]
  have hfRare_xt : ContinuousOn (fun x ↦ fRare_x x t) (Icc A B) :=
    hfRare_x_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht_cc⟩
  have h_ibp : ∫ x in Set.Ioc (γ₁ t) (γ₂ t), fRare_x x t * ψ (x, t) =
      fRare (γ₂ t) t * ψ (γ₂ t, t) - fRare (γ₁ t) t * ψ (γ₁ t, t) -
        ∫ x in Set.Ioc (γ₁ t) (γ₂ t), fRare x t * partialX ψ x t := by
    have h_mul := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun x hx ↦ (hasDerivAt_auxFluxV_rarefactionStateV_x (x₀ := x₀) (x := x)
        (hx_pos x (h12_sub hx)) (hτ_pos t ht_cc)).const_mul r)
      (fun x _ ↦ hasDerivAt_partialX (hψ.differentiable (by simp) (x, t)))
      (hfRare_xt.mono h12_sub).intervalIntegrable
      (((continuous_uncurry_partialX hψ).comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    rw [← intervalIntegral.integral_of_le hγt_le, ← intervalIntegral.integral_of_le hγt_le]
    linarith [h_mul]
  have hU_t : ContinuousOn (fun x ↦ uRare x t) (Icc A B) :=
    hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht_cc⟩
  have hint_part : IntervalIntegrable
      (fun x ↦ uRare x t * partialT ψ x t - σ t * uRare x t * ψ (x, t)) volume (γ₁ t) (γ₂ t) :=
    (((hU_t.mul ((continuous_uncurry_partialT hψ).comp
        (continuous_id.prodMk continuous_const)).continuousOn).sub
      ((continuousOn_const.mul hU_t).mul (hψ.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn)).mono h12_sub).intervalIntegrable
  have hint_fx : IntervalIntegrable (fun x ↦ fRare_x x t * ψ (x, t)) volume (γ₁ t) (γ₂ t) :=
    ((hfRare_xt.mul (hψ.continuous.comp
      (continuous_id.prodMk continuous_const)).continuousOn).mono h12_sub).intervalIntegrable
  have hint_flux : IntervalIntegrable (fun x ↦ fRare x t * partialX ψ x t)
      volume (γ₁ t) (γ₂ t) := by
    have hnum : ContinuousOn (fun x ↦ V x t) (Icc A B) :=
      hV_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht_cc⟩
    have haux : ContinuousOn (fun x ↦ auxFluxV (V x t)) (Icc A B) := by
      have heq : (fun x ↦ auxFluxV (V x t)) = fun x ↦ V x t / (1 + V x t) := by
        ext x; rw [auxFluxV_def]
      rw [heq]; exact hnum.div (continuousOn_const.add hnum) fun x hx ↦
        (one_add_rarefactionStateV x₀ x (rescaledTime σ t) ▸
          Real.sqrt_pos.mpr (div_pos (hτ_pos t ht_cc) (sub_pos.mpr (hx_pos x hx)))).ne'
    exact (((continuousOn_const.mul haux).mul ((continuous_uncurry_partialX hψ).comp
      (continuous_id.prodMk continuous_const)).continuousOn).mono h12_sub).intervalIntegrable
  have h_eq_rhs : ∫ x in Set.Ioc (γ₁ t) (γ₂ t), G' x t =
      (∫ x in Set.Ioc (γ₁ t) (γ₂ t), (uRare x t * partialT ψ x t +
        fRare x t * partialX ψ x t - σ t * uRare x t * ψ (x, t))) -
        (fRare (γ₂ t) t * ψ (γ₂ t, t) - fRare (γ₁ t) t * ψ (γ₁ t, t)) := by
    have h1 : ∫ x in Set.Ioc (γ₁ t) (γ₂ t), G' x t = (∫ x in Set.Ioc (γ₁ t) (γ₂ t),
          (uRare x t * partialT ψ x t - σ t * uRare x t * ψ (x, t))) -
        ∫ x in Set.Ioc (γ₁ t) (γ₂ t), fRare_x x t * ψ (x, t) := by
      simp only [← intervalIntegral.integral_of_le hγt_le,
        ← intervalIntegral.integral_sub hint_part hint_fx]
      rfl
    have h2 : ∫ x in Set.Ioc (γ₁ t) (γ₂ t), (uRare x t * partialT ψ x t +
          fRare x t * partialX ψ x t - σ t * uRare x t * ψ (x, t)) =
        (∫ x in Set.Ioc (γ₁ t) (γ₂ t),
            (uRare x t * partialT ψ x t - σ t * uRare x t * ψ (x, t))) +
          ∫ x in Set.Ioc (γ₁ t) (γ₂ t), fRare x t * partialX ψ x t := by
      simp only [← intervalIntegral.integral_of_le hγt_le]
      rw [← intervalIntegral.integral_add hint_part hint_flux]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    linarith [h_ibp]
  refine (hd_sub.congr_of_eventuallyEq hev).congr_deriv ?_
  have hrearr : (∫ x in A..γ₂ t, G' x t) + G (γ₂ t) t * γ₂' -
      ((∫ x in A..γ₁ t, G' x t) + G (γ₁ t) t * γ₁') =
      ((∫ x in A..γ₂ t, G' x t) - ∫ x in A..γ₁ t, G' x t) +
        G (γ₂ t) t * γ₂' - G (γ₁ t) t * γ₁' := by ring
  rw [hrearr, h_sub_Ioc, h_eq_rhs]; dsimp only [G]; ring

/-- Weighted curve Dirac pairing Leibniz derivative rule. -/
theorem hasDerivAt_curveDirac_pairing (σ : ℝ → ℝ) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {γ α : ℝ → ℝ} {γ' α' t : ℝ} (hγ : HasDerivAt γ γ' t) (hα : HasDerivAt α α' t) :
    HasDerivAt (fun s ↦ α s * ψ (γ s, s))
      (α t * (partialT ψ (γ t) t + γ' * partialX ψ (γ t) t - σ t * ψ (γ t, t)) +
        (α' + σ t * α t) * ψ (γ t, t)) t :=
  (hα.mul (hasDerivAt_comp_curve hψ hγ)).congr_deriv (by ring)

end Papers.arxiv_2607_29029
