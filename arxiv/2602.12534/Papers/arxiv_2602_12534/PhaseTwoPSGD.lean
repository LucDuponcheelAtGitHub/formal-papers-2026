module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandros Kouridakis, Anay Mehrotra, Alkis
   Kalavasis, Constantine Caramanis, "Linear Regression with Unknown Truncation Beyond Gaussian
   Features", arXiv:2602.12534 (v1), https://arxiv.org/abs/2602.12534. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12534.PhaseTwoBounds

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Shared Phase II PSGD Convergence and Runtime Core

Formalizes the shared boosted-PSGD driver (`psgd_given_warmStart_and_set`) combining
`cor:psgdHighProbability` and `cor:gradientSamplerRuntime` from Appendix E of
*Linear Regression with Unknown Truncation Beyond Gaussian Features* (`arXiv:2602.12534v2`), proved
under standard Lean axioms:

1. **Joint second-moment and bias bounds** under the scale-free cutoff
   $R_S^2 \varepsilon^{1/4} \le 1$ (`psgdSecondMomentBound_joint`, `psgdBiasBound_joint`),
   eliminating $R^4$ and $C_R$ blowup.
2. **Measurability of truncated-Gaussian survival probabilities and DGT19 step counts** for finite
   unions of closed intervals (`measurable_gaussianReal_iUnion_Icc`, `measurable_dgtSamplerSteps`).
3. **Shared Phase II PSGD core (`psgd_given_warmStart_and_set`)**: consumed uniformly by
   `thm:reduction`, `thm:main`, and `cor:knownSurvivalSet`.

## Main declarations

- `Papers.«arxiv-2602.12534».psgd_given_warmStart_and_set`

## Source correspondence

- `cor:psgdHighProbability`, `cor:gradientSamplerRuntime`, `thm:reduction`, `alg:wStar`
  (`main.tex` L483--509, L1550--1615, L2624--2802).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real Filter TauCeti.Probability
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2602_12534

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

section SharedPSGDCore

private lemma measurable_gaussianReal_iUnion_Icc (kS : ℕ) :
    Measurable (fun q : (Fin kS → ℝ) × (Fin kS → ℝ) × ℝ ↦
      (gaussianReal q.2.2 1).real (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2.1 i))) := by
  let A : Set (((Fin kS → ℝ) × (Fin kS → ℝ) × ℝ) × ℝ) :=
    ⋃ i : Fin kS, {p | p.1.1 i ≤ p.2} ∩ {p | p.2 ≤ p.1.2.1 i}
  have hm_l (i : Fin kS) :
      Measurable (fun p : ((Fin kS → ℝ) × (Fin kS → ℝ) × ℝ) × ℝ ↦ p.1.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have hm_r (i : Fin kS) :
      Measurable (fun p : ((Fin kS → ℝ) × (Fin kS → ℝ) × ℝ) × ℝ ↦ p.1.2.1 i) :=
    (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hA : MeasurableSet A := MeasurableSet.iUnion fun i ↦
    (measurableSet_le (hm_l i) measurable_snd).inter (measurableSet_le measurable_snd (hm_r i))
  have heq : (fun q : (Fin kS → ℝ) × (Fin kS → ℝ) × ℝ ↦
      (gaussianReal q.2.2 1) (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2.1 i))) =
      fun q ↦ ∫⁻ z, A.indicator (fun p ↦ ENNReal.ofReal (gaussianPDFReal p.1.2.2 1 p.2))
        (q, z) := by
    ext q
    have hS : MeasurableSet (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2.1 i)) :=
      MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply' _ _,
      ← lintegral_indicator hS]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ ⋃ i : Fin kS, Set.Icc (q.1 i) (q.2.1 i)
    · have hzA : (q, z) ∈ A := by
        obtain ⟨i, hi1, hi2⟩ := by simpa [Set.mem_iUnion] using hz
        exact Set.mem_iUnion.mpr ⟨i, hi1, hi2⟩
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hzA, gaussianPDF_def]
    · have hzA : (q, z) ∉ A := fun h ↦ hz (by
        obtain ⟨i, hi1, hi2⟩ := Set.mem_iUnion.mp h
        exact Set.mem_iUnion.mpr ⟨i, hi1, hi2⟩)
      rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hzA]
  have hpdf : Continuous (fun p : ((Fin kS → ℝ) × (Fin kS → ℝ) × ℝ) × ℝ ↦
      gaussianPDFReal p.1.2.2 1 p.2) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]; fun_prop
  have hm_meas : Measurable (fun q : (Fin kS → ℝ) × (Fin kS → ℝ) × ℝ ↦
      (gaussianReal q.2.2 1) (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2.1 i))) := by
    rw [heq]; exact (hpdf.measurable.ennreal_ofReal.indicator hA).lintegral_prod_right'
  exact hm_meas.ennreal_toReal

private lemma measurable_survivalProb_iUnion_Icc {α : Type*} [MeasurableSpace α] {d kS : ℕ}
    {x w : α → Euc d} {l r : α → Fin kS → ℝ}
    (hx : Measurable x) (hw : Measurable w) (hl : Measurable l) (hr : Measurable r) :
    Measurable (fun a ↦ survivalProb (x a) (w a) (⋃ i : Fin kS, Set.Icc (l a i) (r a i))) := by
  simp_rw [survivalProb_def]
  have hcomp : Measurable (fun a ↦ (l a, r a, ⟪w a, x a⟫_ℝ)) :=
    hl.prodMk (hr.prodMk (continuous_inner.measurable.comp (hw.prodMk hx)))
  have hres := (measurable_gaussianReal_iUnion_Icc kS).comp hcomp
  dsimp only [Function.comp_def] at hres
  exact hres

private lemma measurable_dgtSamplerSteps (kS : ℕ) (ζ : ℝ) :
    Measurable (fun a : ℝ ↦ dgtSamplerSteps kS a ζ) := by
  have hm_R : Measurable (fun a : ℝ ↦ dgtWindowRadius a ζ) := by
    simp_rw [dgtWindowRadius_def]
    exact (((measurable_const.div (measurable_id.mul_const _)).log).sqrt).const_mul 2
  have hm_sub : Measurable (fun a : ℝ ↦ dgtSubdivisions a ζ) := by
    simp_rw [dgtSubdivisions_def]
    exact (Nat.ceil_mono.measurable.comp
      ((hm_R.const_mul 2).mul (hm_R.add measurable_const))).add measurable_const
  simp_rw [dgtSamplerSteps_def]
  exact ((hm_sub.const_mul kS).add measurable_const).add measurable_const

private lemma measurable_responseMarginalMass_iUnion_Icc {d kS : ℕ}
    {D : Measure (Euc d)} [IsProbabilityMeasure D]
    {wStar : Euc d} {SStar : Set ℝ} {α : ℝ}
    (hSStar : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α) :
    Measurable (fun q : (Fin kS → ℝ) × (Fin kS → ℝ) ↦
      responseMarginalMass D wStar wStar SStar
        (symmDiff SStar (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i)))) := by
  let D_obs := obsFeatureMeasure D wStar SStar
  have _ := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hmass.expectedSurvivalProb_pos
  let μy := responseMarginalMeasure D wStar wStar SStar
  have hμy_prob : IsProbabilityMeasure μy :=
    isProbabilityMeasure_responseMarginalMeasure D wStar wStar hSStar hmass.expectedSurvivalProb_pos
  have hm_S : Measurable (fun q : (Fin kS → ℝ) × (Fin kS → ℝ) ↦
      μy (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i))) := by
    have heq_μy : ∀ q : (Fin kS → ℝ) × (Fin kS → ℝ),
        μy (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i)) =
          ∫⁻ x, ENNReal.ofReal
            ((gaussianReal ⟪wStar, x⟫_ℝ 1).real (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i)))
            ∂D_obs := by
      intro q
      have hS_m : MeasurableSet (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i)) :=
        MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
      have hr := responseMarginalMeasure_real_eq_responseMarginalMass D wStar wStar hSStar hS_m
      rw [responseMarginalMass_def] at hr
      have hlhs : ENNReal.ofReal (μy.real (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i))) =
          μy (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i)) := by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [← hlhs, hr, ofReal_integral_eq_lintegral_ofReal
        (integrable_survivalProb D_obs wStar hS_m) (ae_of_all _ fun _ ↦ survivalProb_nonneg _ _ _)]
      refine lintegral_congr fun x ↦ ?_
      rw [survivalProb_def]
    have hproj : Measurable (fun p : ((Fin kS → ℝ) × (Fin kS → ℝ)) × Euc d ↦
        (p.1.1, p.1.2, ⟪wStar, p.2⟫_ℝ)) :=
      (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk
          ((innerSL ℝ wStar).continuous.measurable.comp measurable_snd))
    have hprod_m : Measurable (fun p : ((Fin kS → ℝ) × (Fin kS → ℝ)) × Euc d ↦
        ENNReal.ofReal
          ((gaussianReal ⟪wStar, p.2⟫_ℝ 1).real (⋃ i : Fin kS, Set.Icc (p.1.1 i) (p.1.2 i)))) :=
      ((measurable_gaussianReal_iUnion_Icc kS).comp hproj).ennreal_ofReal
    simp_rw [heq_μy]
    exact hprod_m.lintegral_prod_right'
  have hm_inter : Measurable (fun q : (Fin kS → ℝ) × (Fin kS → ℝ) ↦
      μy (SStar ∩ ⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i))) := by
    let A : Set (((Fin kS → ℝ) × (Fin kS → ℝ)) × Euc d × ℝ) :=
      {p | p.2.2 ∈ SStar} ∩
        ⋃ i : Fin kS, {p | p.1.1 i ≤ p.2.2} ∩ {p | p.2.2 ≤ p.1.2 i}
    have hm_l (i : Fin kS) :
        Measurable (fun p : ((Fin kS → ℝ) × (Fin kS → ℝ)) × Euc d × ℝ ↦ p.1.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
    have hm_r (i : Fin kS) :
        Measurable (fun p : ((Fin kS → ℝ) × (Fin kS → ℝ)) × Euc d × ℝ ↦ p.1.2 i) :=
      (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
    have hm_z : Measurable (fun p : ((Fin kS → ℝ) × (Fin kS → ℝ)) × Euc d × ℝ ↦ p.2.2) :=
      measurable_snd.comp measurable_snd
    have hA : MeasurableSet A :=
      (hSStar.preimage hm_z).inter (MeasurableSet.iUnion fun i ↦
        (measurableSet_le (hm_l i) hm_z).inter (measurableSet_le hm_z (hm_r i)))
    have hpdf : Continuous (fun p : ((Fin kS → ℝ) × (Fin kS → ℝ)) × Euc d × ℝ ↦
        gaussianPDFReal ⟪wStar, p.2.1⟫_ℝ 1 p.2.2) := by
      simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one]; fun_prop
    have heq_i : (fun q : (Fin kS → ℝ) × (Fin kS → ℝ) ↦
        μy (SStar ∩ ⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i))) =
        fun q ↦ ∫⁻ xz : Euc d × ℝ,
          A.indicator (fun p ↦ ENNReal.ofReal (gaussianPDFReal ⟪wStar, p.2.1⟫_ℝ 1 p.2.2))
            (q, xz) ∂(D_obs.prod volume) := by
      ext q
      have hSm : MeasurableSet (SStar ∩ ⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i)) :=
        hSStar.inter (MeasurableSet.iUnion fun _ ↦ measurableSet_Icc)
      have hr := responseMarginalMeasure_real_eq_responseMarginalMass D wStar wStar hSStar hSm
      rw [responseMarginalMass_def] at hr
      have hlhs : ENNReal.ofReal (μy.real (SStar ∩ ⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i))) =
          μy (SStar ∩ ⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i)) := by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [← hlhs, hr, ofReal_integral_eq_lintegral_ofReal
        (integrable_survivalProb D_obs wStar hSm) (ae_of_all _ fun _ ↦ survivalProb_nonneg _ _ _)]
      have hf_m : Measurable (fun xz : Euc d × ℝ ↦
          A.indicator (fun p ↦ ENNReal.ofReal (gaussianPDFReal ⟪wStar, p.2.1⟫_ℝ 1 p.2.2))
            (q, xz)) := by
        simpa only [Function.comp_def, id_eq] using
          (hpdf.measurable.ennreal_ofReal.indicator hA).comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hf_m.aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      rw [survivalProb_def, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _),
        gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply' _ _,
        ← lintegral_indicator hSm]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ SStar ∩ ⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i)
      · have hzA : (q, (x, z)) ∈ A := by
          obtain ⟨hz1, hz2⟩ := hz; obtain ⟨i, hi1, hi2⟩ := Set.mem_iUnion.mp hz2
          exact ⟨hz1, Set.mem_iUnion.mpr ⟨i, hi1, hi2⟩⟩
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem hzA, gaussianPDF_def]
      · have hzA : (q, (x, z)) ∉ A := fun h ↦ hz (by
          obtain ⟨hz1, hz2⟩ := h; obtain ⟨i, hi1, hi2⟩ := Set.mem_iUnion.mp hz2
          exact ⟨hz1, Set.mem_iUnion.mpr ⟨i, hi1, hi2⟩⟩)
        rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hzA]
    rw [heq_i]
    exact (hpdf.measurable.ennreal_ofReal.indicator hA).lintegral_prod_right'
  have heq_sd : (fun q : (Fin kS → ℝ) × (Fin kS → ℝ) ↦
      responseMarginalMass D wStar wStar SStar
        (symmDiff SStar (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i)))) =
      fun q ↦ μy.real SStar + (μy (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i))).toReal -
        2 * (μy (SStar ∩ ⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i))).toReal := by
    ext q
    have hSq_m : MeasurableSet (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i)) :=
      MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
    rw [← responseMarginalMeasure_real_eq_responseMarginalMass D wStar wStar hSStar
      (hSStar.symmDiff hSq_m)]
    have h1 : μy.real (symmDiff SStar (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i))) +
        μy.real (SStar ∩ ⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i)) =
        μy.real (SStar ∪ ⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i)) := by
      have hdisj : Disjoint (symmDiff SStar (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i)))
          (SStar ∩ ⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i)) :=
        Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
          rcases hz1 with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h hz2.2; exact h hz2.1]
      have hun : symmDiff SStar (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i)) ∪
          (SStar ∩ ⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i)) =
          SStar ∪ ⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i) := by
        ext z; simp only [Set.mem_union, Set.mem_symmDiff, Set.mem_inter_iff]; tauto
      rw [← hun]
      exact (measureReal_union hdisj (hSStar.inter hSq_m) (measure_ne_top _ _)
        (measure_ne_top _ _)).symm
    have h2 := measureReal_union_add_inter (μ := μy) (s := SStar) hSq_m
    dsimp only [μy] at h1 h2
    simp only [Measure.real_def] at h1 h2 ⊢
    linarith only [h1, h2]
  rw [heq_sd]
  exact (measurable_const.add hm_S.ennreal_toReal).sub (hm_inter.ennreal_toReal.const_mul 2)

private lemma psgdSecondMomentBound_joint {d kS : ℕ}
    {D : Measure (Euc d)} [IsProbabilityMeasure D]
    {wStar wHat : Euc d} {SStar : Set ℝ} {l r : Fin kS → ℝ}
    {α Λ M ρ σ μ_bd W_bd ε R_S : ℝ} (hSStar : MeasurableSet SStar)
    (hmass : HasSurvivalMass D wStar SStar α) (hmom : HasFeatureMomentBounds D Λ M)
    (hΛ : 1 ≤ Λ) (hM : 1 ≤ M) (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ)
    (hρ1 : ρ ≤ 1) (hsg : IsSubGaussianFeature D σ)
    (hμ_bd : ‖∫ x, x ∂D‖ ≤ μ_bd) (hW_bd : ‖wStar‖ ≤ W_bd)
    (hε_pos : 0 < ε) (hε_lt : ε < α)
    (hS_close : responseMarginalMass D wStar wStar SStar
      (symmDiff SStar (⋃ i : Fin kS, Set.Icc (l i) (r i))) ≤ ε)
    (hS_sub : (⋃ i : Fin kS, Set.Icc (l i) (r i)) ⊆ Set.Icc (-R_S) R_S)
    (hR_S_eps : R_S ^ 2 * ε ^ (1 / 4 : ℝ) ≤ 1)
    (hwStar : wStar ∈ projectionBall wHat Λ ρ α)
    {w : Euc d} (hw : w ∈ projectionBall wHat Λ ρ α) :
    ∫ ξ, ‖gradientSamplerVec l r (Real.sqrt ε) w ξ‖ ^ 2
        ∂(gradientSamplerSeedMeasure D wStar SStar) ≤
      (psgdMuG d α Λ M ρ σ μ_bd W_bd) ^ 2 := by
  have hα0 := hmass.1; have hα1 := hmass.2.1; have hρ0 := hcons.1; have hσ1 := hsg.1
  have hε1 : ε ≤ 1 := hε_lt.le.trans hα1
  have hμ0 : 0 ≤ μ_bd := (norm_nonneg _).trans hμ_bd
  have hW0 : 0 ≤ W_bd := (norm_nonneg _).trans hW_bd
  have hmaxΛ : max Λ 1 = Λ := max_eq_left hΛ
  have hmaxM : max M 1 = M := max_eq_left hM
  have hminρ : min ρ 1 = ρ := min_eq_left hρ1
  have hsec0 : 0 ≤ psgdSecondMomentSq d α Λ M ρ σ μ_bd W_bd := by
    have := Real.log_nonneg ((one_le_div hα0).mpr hα1)
    rw [psgdSecondMomentSq_def, hmaxΛ, hmaxM, hminρ]; positivity
  rw [psgdMuG_def, Real.sq_sqrt hsec0, psgdSecondMomentSq_def, hmaxΛ, hmaxM, hminρ]
  have hbase := gradientSecondMomentBound_of_radius hSStar hmass hmom hcons hsg hε_pos hε_lt
    hS_close hS_sub (Real.sqrt_pos.mpr hε_pos) hwStar hw
  set μ := ∫ x, x ∂D
  set S_sm := σ + μ_bd; set W := 1 + W_bd; set Lα := 1 + Real.log (1 / α)
  set D1 := (d : ℝ) + 1
  have hS_sm1 : 1 ≤ S_sm := by dsimp [S_sm]; linarith only [hσ1, hμ0]
  have hW1 : 1 ≤ W := by dsimp [W]; linarith only [hW0]
  have hLα1 : 1 ≤ Lα := by
    dsimp [Lα]; linarith only [Real.log_nonneg ((one_le_div hα0).mpr hα1)]
  have hD1 : 1 ≤ D1 := by dsimp [D1]; linarith only [Nat.cast_nonneg (α := ℝ) d]
  have h1α : 1 ≤ 1 / α := (one_le_div hα0).mpr hα1
  have h1ρ : 1 ≤ 1 / ρ := (one_le_div hρ0).mpr hρ1
  have hnw : ‖wStar‖ ≤ W := hW_bd.trans (by dsimp [W]; linarith only [hW0])
  have h1w : 1 + ‖wStar‖ ≤ W := by dsimp [W]; linarith only [hW_bd]
  have hK : 48 * (1 + ‖wStar‖) * (σ ^ 2 * Lα + ‖μ‖ ^ 2) ≤ 48 * W * Lα * S_sm ^ 2 := by
    have hsm : σ ^ 2 * Lα + ‖μ‖ ^ 2 ≤ Lα * S_sm ^ 2 := by
      have hμ2 : ‖μ‖ ^ 2 ≤ μ_bd ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hμ_bd 2
      have hσμ : σ ^ 2 + μ_bd ^ 2 ≤ S_sm ^ 2 := by
        dsimp [S_sm]; nlinarith only [mul_nonneg (zero_le_one.trans hσ1) hμ0]
      nlinarith only [sq_nonneg ‖μ‖, hLα1, hμ2, hσμ]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h1w (by norm_num)) hsm (by positivity)
      (by positivity)).trans_eq (by ring)
  set P := D1 * W ^ 2 * Lα ^ 2 * S_sm ^ 4 * Λ ^ 4 * M ^ 4 / (ρ ^ 4 * α ^ 3)
  have hP0 : 0 ≤ P := by positivity
  have hα2_3 : 1 / α ^ 2 ≤ 1 / α ^ 3 :=
    div_le_div_of_nonneg_left zero_le_one (pow_pos hα0 3)
      (by nlinarith only [sq_nonneg α, hα1, hα0])
  have hα1_3 : 1 / α ≤ 1 / α ^ 3 :=
    div_le_div_of_nonneg_left zero_le_one (pow_pos hα0 3)
      (by nlinarith only [sq_nonneg α, hα1, hα0])
  have hρ4 : 1 ≤ 1 / ρ ^ 4 := (one_le_div (pow_pos hρ0 4)).mpr (pow_le_one₀ hρ0.le hρ1)
  have hΛ2_4 : Λ ^ 2 ≤ Λ ^ 4 := pow_le_pow_right₀ hΛ (by norm_num : 2 ≤ 4)
  have hM2_4 : M ^ 2 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num : 2 ≤ 4)
  have hd_le : (d : ℝ) ≤ D1 := by dsimp [D1]; linarith only []
  have h1S4 : 1 ≤ S_sm ^ 4 := one_le_pow₀ hS_sm1
  have h1L4 : 1 ≤ Λ ^ 4 := one_le_pow₀ hΛ
  have h1M4 : 1 ≤ M ^ 4 := one_le_pow₀ hM
  have h1W2 : 1 ≤ W ^ 2 := one_le_pow₀ hW1
  have h1Lα2 : 1 ≤ Lα ^ 2 := one_le_pow₀ hLα1
  have h1α3 : 1 ≤ 1 / α ^ 3 := (one_le_div (pow_pos hα0 3)).mpr (pow_le_one₀ hα0.le hα1)
  have hterm1 : 16 * (d : ℝ) * (48 * (1 + ‖wStar‖) * (σ ^ 2 * Lα + ‖μ‖ ^ 2)) ^ 2 ≤
      36864 * P := by
    have hK2 := pow_le_pow_left₀ (by positivity) hK 2
    calc 16 * (d : ℝ) * (48 * (1 + ‖wStar‖) * (σ ^ 2 * Lα + ‖μ‖ ^ 2)) ^ 2
        ≤ 16 * D1 * (48 * W * Lα * S_sm ^ 2) ^ 2 := by gcongr
      _ = 36864 * ((D1 * W ^ 2 * Lα ^ 2 * S_sm ^ 4 * 1 * 1) * (1 * 1)) := by ring
      _ ≤ 36864 * ((D1 * W ^ 2 * Lα ^ 2 * S_sm ^ 4 * Λ ^ 4 * M ^ 4) *
            (1 / ρ ^ 4 * (1 / α ^ 3))) := by gcongr
      _ = 36864 * P := by dsimp [P]; ring
  have hterm2 : 2 * (3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖) ^ 2 ≤ 5 * P := by
    have h1 : 3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖ ≤ (3 / 2 : ℝ) * (Λ ^ 2 * W / α) := by
      have hΛsq : Λ ≤ Λ ^ 2 := by nlinarith only [hΛ]
      calc 3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖
          = (3 / 2 : ℝ) * (Λ / α) + 1 * ((Λ ^ 2 / α) * ‖wStar‖) := by ring
        _ ≤ (3 / 2 : ℝ) * (Λ ^ 2 / α) + (3 / 2 : ℝ) * ((Λ ^ 2 / α) * ‖wStar‖) := by
            gcongr; norm_num
        _ = (3 / 2 : ℝ) * (Λ ^ 2 / α) * (1 + ‖wStar‖) := by ring
        _ ≤ (3 / 2 : ℝ) * (Λ ^ 2 / α) * W := by gcongr
        _ = (3 / 2 : ℝ) * (Λ ^ 2 * W / α) := by ring
    calc 2 * (3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖) ^ 2
        ≤ 2 * ((3 / 2 : ℝ) * (Λ ^ 2 * W / α)) ^ 2 := by gcongr
      _ = (9 / 2 : ℝ) * (1 * W ^ 2 * 1 * 1 * Λ ^ 4 * 1) * (1 * (1 / α ^ 2)) := by ring
      _ ≤ 5 * ((1 * W ^ 2 * 1 * 1 * Λ ^ 4 * 1) * (1 * (1 / α ^ 3))) := by
          rw [← mul_assoc 5]; gcongr; norm_num
      _ ≤ 5 * ((D1 * W ^ 2 * Lα ^ 2 * S_sm ^ 4 * Λ ^ 4 * M ^ 4) *
            (1 / ρ ^ 4 * (1 / α ^ 3))) := by gcongr
      _ = 5 * P := by dsimp [P]; ring
  have hterm3 : 144 * (d : ℝ) * Λ ^ 2 / α ≤ 144 * P := by
    calc 144 * (d : ℝ) * Λ ^ 2 / α
        = 144 * ((d : ℝ) * Λ ^ 2) * (1 / α) := by ring
      _ ≤ 144 * (D1 * Λ ^ 4) * (1 / α ^ 3) := by gcongr
      _ = 144 * ((D1 * 1 * 1 * 1 * Λ ^ 4 * 1) * (1 * (1 / α ^ 3))) := by ring
      _ ≤ 144 * ((D1 * W ^ 2 * Lα ^ 2 * S_sm ^ 4 * Λ ^ 4 * M ^ 4) *
            (1 / ρ ^ 4 * (1 / α ^ 3))) := by gcongr
      _ = 144 * P := by dsimp [P]; ring
  have hterm4 : 8 * (d : ℝ) * M ^ 4 * ‖wStar‖ ^ 2 / α ≤ 8 * P := by
    calc 8 * (d : ℝ) * M ^ 4 * ‖wStar‖ ^ 2 / α
        = 8 * ((d : ℝ) * M ^ 4 * ‖wStar‖ ^ 2) * (1 / α) := by ring
      _ ≤ 8 * (D1 * M ^ 4 * W ^ 2) * (1 / α ^ 3) := by gcongr
      _ = 8 * ((D1 * W ^ 2 * 1 * 1 * 1 * M ^ 4) * (1 * (1 / α ^ 3))) := by ring
      _ ≤ 8 * ((D1 * W ^ 2 * Lα ^ 2 * S_sm ^ 4 * Λ ^ 4 * M ^ 4) *
            (1 / ρ ^ 4 * (1 / α ^ 3))) := by gcongr
      _ = 8 * P := by dsimp [P]; ring
  have hterm5 : 5760 * (d : ℝ) * M ^ 4 * Λ ^ 2 / (ρ ^ 4 * α ^ 3) ≤ 5760 * P := by
    calc 5760 * (d : ℝ) * M ^ 4 * Λ ^ 2 / (ρ ^ 4 * α ^ 3)
        = 5760 * ((d : ℝ) * Λ ^ 2 * M ^ 4) * (1 / ρ ^ 4 * (1 / α ^ 3)) := by ring
      _ ≤ 5760 * (D1 * Λ ^ 4 * M ^ 4) * (1 / ρ ^ 4 * (1 / α ^ 3)) := by gcongr
      _ = 5760 * ((D1 * 1 * 1 * 1 * Λ ^ 4 * M ^ 4) * (1 / ρ ^ 4 * (1 / α ^ 3))) := by ring
      _ ≤ 5760 * ((D1 * W ^ 2 * Lα ^ 2 * S_sm ^ 4 * Λ ^ 4 * M ^ 4) *
            (1 / ρ ^ 4 * (1 / α ^ 3))) := by gcongr
      _ = 5760 * P := by dsimp [P]; ring
  have hterm6 : 4 * R_S ^ 2 * M ^ 2 * (d : ℝ) * ε ^ (1 / 4 : ℝ) / α ≤ 4 * P := by
    calc 4 * R_S ^ 2 * M ^ 2 * (d : ℝ) * ε ^ (1 / 4 : ℝ) / α
        = 4 * (R_S ^ 2 * ε ^ (1 / 4 : ℝ)) * (M ^ 2 * (d : ℝ)) * (1 / α) := by ring
      _ ≤ 4 * 1 * (M ^ 4 * D1) * (1 / α ^ 3) := by gcongr
      _ = 4 * ((D1 * 1 * 1 * 1 * 1 * M ^ 4) * (1 * (1 / α ^ 3))) := by ring
      _ ≤ 4 * ((D1 * W ^ 2 * Lα ^ 2 * S_sm ^ 4 * Λ ^ 4 * M ^ 4) *
            (1 / ρ ^ 4 * (1 / α ^ 3))) := by gcongr
      _ = 4 * P := by dsimp [P]; ring
  have hterm7 : 2 * R_S ^ 2 * Real.sqrt ε * ((d : ℝ) * Λ ^ 2 / α) ≤ 2 * P := by
    have hsqε : Real.sqrt ε ≤ ε ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε1 (by norm_num)
    have hRS_sq_sqrt : R_S ^ 2 * Real.sqrt ε ≤ 1 :=
      (mul_le_mul_of_nonneg_left hsqε (sq_nonneg R_S)).trans hR_S_eps
    calc 2 * R_S ^ 2 * Real.sqrt ε * ((d : ℝ) * Λ ^ 2 / α)
        = 2 * (R_S ^ 2 * Real.sqrt ε) * ((d : ℝ) * Λ ^ 2) * (1 / α) := by ring
      _ ≤ 2 * 1 * (D1 * Λ ^ 4) * (1 / α ^ 3) := by gcongr
      _ = 2 * ((D1 * 1 * 1 * 1 * Λ ^ 4 * 1) * (1 * (1 / α ^ 3))) := by ring
      _ ≤ 2 * ((D1 * W ^ 2 * Lα ^ 2 * S_sm ^ 4 * Λ ^ 4 * M ^ 4) *
            (1 / ρ ^ 4 * (1 / α ^ 3))) := by gcongr
      _ = 2 * P := by dsimp [P]; ring
  have hsum : 36864 * P + 5 * P + 144 * P + 8 * P + 5760 * P + 4 * P + 2 * P ≤ 45000 * P := by
    linarith only [hP0]
  have hP_eq : 45000 * P = (let Λ' := Λ; let M' := M; let ρ' := ρ;
      45000 * ((d : ℝ) + 1) * (1 + W_bd) ^ 2 * (1 + Real.log (1 / α)) ^ 2 * (σ + μ_bd) ^ 4 *
        Λ' ^ 4 * M' ^ 4 / (ρ' ^ 4 * α ^ 3)) := by
    dsimp only [P, D1, W, Lα, S_sm]; ring
  exact hbase.trans (by
    linarith only [hterm1, hterm2, hterm3, hterm4, hterm5, hterm6, hterm7, hsum, hP_eq])

private lemma psgdBiasBound_joint {d kS : ℕ}
    {D : Measure (Euc d)} [IsProbabilityMeasure D]
    {wStar : Euc d} {SStar : Set ℝ} {l r : Fin kS → ℝ}
    {α Λ M σ μ_bd W_bd ε R_S : ℝ} (hSStar : MeasurableSet SStar)
    (hmass : HasSurvivalMass D wStar SStar α) (hmom : HasFeatureMomentBounds D Λ M)
    (hΛ : 1 ≤ Λ) (hsg : IsSubGaussianFeature D σ)
    (hμ_bd : ‖∫ x, x ∂D‖ ≤ μ_bd) (hW_bd : ‖wStar‖ ≤ W_bd)
    (hε_pos : 0 < ε) (hε_lt : ε < α)
    (hS_close : responseMarginalMass D wStar wStar SStar
      (symmDiff SStar (⋃ i : Fin kS, Set.Icc (l i) (r i))) ≤ ε)
    (hS_sub : (⋃ i : Fin kS, Set.Icc (l i) (r i)) ⊆ Set.Icc (-R_S) R_S)
    (hR_S_eps : R_S ^ 2 * ε ^ (1 / 4 : ℝ) ≤ 1) (w : Euc d) :
    ‖(∫ ξ, gradientSamplerVec l r (Real.sqrt ε) w ξ
          ∂(gradientSamplerSeedMeasure D wStar SStar)) -
        gradPerturbedNLL D wStar SStar (⋃ i : Fin kS, Set.Icc (l i) (r i)) w‖ ≤
      psgdBetaGCoeff d α Λ σ μ_bd W_bd * ε ^ (1 / 8 : ℝ) := by
  have hα0 := hmass.1; have hα1 := hmass.2.1; have hσ1 := hsg.1
  have hε1 : ε ≤ 1 := hε_lt.le.trans hα1
  have hμ0 : 0 ≤ μ_bd := (norm_nonneg _).trans hμ_bd
  have hW0 : 0 ≤ W_bd := (norm_nonneg _).trans hW_bd
  have hbase := gradientSamplerBiasBound_of_radius hSStar hmass hmom hsg hε_pos hε_lt hS_close
    hS_sub (Real.sqrt_pos.mpr hε_pos) w
  have hRS0 : 0 ≤ R_S := by
    have hS_meas : MeasurableSet (⋃ i : Fin kS, Set.Icc (l i) (r i)) :=
      MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
    have hSS := gaussianReal_zero_one_inter_pos_of_symmDiff_le hS_meas hSStar hmass hε_lt hS_close
    have hS0 : 0 < (gaussianReal 0 1).real (⋃ i : Fin kS, Set.Icc (l i) (r i)) :=
      hSS.trans_le (measureReal_mono inter_subset_left (measure_ne_top _ _))
    have hS_ne : (⋃ i : Fin kS, Set.Icc (l i) (r i)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ by
        rw [h, measureReal_empty] at hS0; exact lt_irrefl 0 hS0
    obtain ⟨z0, hz0⟩ := hS_ne; linarith [(hS_sub hz0).1, (hS_sub hz0).2]
  have hRS_18 : R_S * ε ^ (1 / 8 : ℝ) ≤ 1 := by
    have hsq : (R_S * ε ^ (1 / 8 : ℝ)) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (ε ^ (1 / 8 : ℝ)), ← Real.rpow_mul hε_pos.le]
      norm_num at *; exact hR_S_eps
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le_one hsq
  set μ := ∫ x, x ∂D
  set S_sm := σ + μ_bd; set W := 1 + W_bd; set Lα := 1 + Real.log (1 / α)
  have hS_sm1 : 1 ≤ S_sm := by dsimp [S_sm]; linarith
  have hW1 : 1 ≤ W := by dsimp [W]; linarith
  have hLα1 : 1 ≤ Lα := by
    dsimp [Lα]; linarith [Real.log_nonneg ((one_le_div hα0).mpr hα1)]
  have h1α : 1 ≤ 1 / α := (one_le_div hα0).mpr hα1
  have hinv_sqrt_α : 1 / Real.sqrt α ≤ 1 / α :=
    one_div_le_one_div_of_le hα0 (Real.le_sqrt_of_sq_le (by nlinarith only [hα0, hα1]))
  have hrt_eq : Real.sqrt (2 * Real.sqrt (ε / α)) =
      Real.sqrt 2 * (ε ^ (1 / 4 : ℝ) / α ^ (1 / 4 : ℝ)) := by
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_div hε_pos.le, Real.sqrt_eq_rpow ε,
      Real.sqrt_eq_rpow α, Real.sqrt_eq_rpow (ε ^ (1 / 2 : ℝ) / α ^ (1 / 2 : ℝ)),
      Real.div_rpow (Real.rpow_nonneg hε_pos.le _) (Real.rpow_nonneg hα0.le _),
      ← Real.rpow_mul hε_pos.le, ← Real.rpow_mul hα0.le]; norm_num
  have hrt2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h34 : α ^ (1 / 4 : ℝ) * Real.sqrt α = α ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hα0]; norm_num
  have h34_le : 1 / α ^ (3 / 4 : ℝ) ≤ 1 / α := by
    have hle : α ^ (1 : ℝ) ≤ α ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hα0 hα1 (by norm_num)
    rw [Real.rpow_one] at hle
    exact one_div_le_one_div_of_le hα0 hle
  have h14_le : 1 / α ^ (1 / 4 : ℝ) ≤ 1 / α := by
    have hle : α ^ (1 : ℝ) ≤ α ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hα0 hα1 (by norm_num)
    rw [Real.rpow_one] at hle
    exact one_div_le_one_div_of_le hα0 hle
  have h12_18 : Real.sqrt ε ≤ ε ^ (1 / 8 : ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε1 (by norm_num)
  have h14_18 : ε ^ (1 / 4 : ℝ) ≤ ε ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hε_pos hε1 (by norm_num)
  have hΛ_sq : Λ ≤ Λ ^ 2 := by nlinarith only [hΛ]
  have h1α2 : 1 / α ≤ 1 / α ^ 2 :=
    div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hα0) (by nlinarith only [hα0, hα1])
  set P := W * Lα * S_sm ^ 2 * (Λ ^ 2 / α ^ 2) * Real.sqrt d * ε ^ (1 / 8 : ℝ)
  have hP0 : 0 ≤ P := by positivity
  have ht1 : 2 * R_S * Real.sqrt ε * (Λ * Real.sqrt d / Real.sqrt α) ≤ 2 * P := by
    have hsplit : Real.sqrt ε ≤ ε ^ (1 / 8 : ℝ) * ε ^ (1 / 8 : ℝ) := by
      have heq : ε ^ (1 / 8 : ℝ) * ε ^ (1 / 8 : ℝ) = ε ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hε_pos]; norm_num
      rw [heq, Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge hε_pos hε1 (by norm_num)
    have h1 : 2 * R_S * Real.sqrt ε ≤ 2 * ε ^ (1 / 8 : ℝ) := by
      calc 2 * R_S * Real.sqrt ε
          ≤ (2 * R_S) * (ε ^ (1 / 8 : ℝ) * ε ^ (1 / 8 : ℝ)) := by gcongr
        _ = 2 * ((R_S * ε ^ (1 / 8 : ℝ)) * ε ^ (1 / 8 : ℝ)) := by ring
        _ ≤ 2 * (1 * ε ^ (1 / 8 : ℝ)) := by gcongr
        _ = 2 * ε ^ (1 / 8 : ℝ) := by ring
    have h2 : Λ * Real.sqrt d / Real.sqrt α ≤ 1 * 1 * 1 * (Λ ^ 2 / α ^ 2) * Real.sqrt d := by
      calc Λ * Real.sqrt d / Real.sqrt α = Λ * (1 / Real.sqrt α) * Real.sqrt d := by ring
        _ ≤ Λ ^ 2 * (1 / α) * Real.sqrt d := by gcongr
        _ ≤ Λ ^ 2 * (1 / α ^ 2) * Real.sqrt d := by gcongr
        _ = 1 * 1 * 1 * (Λ ^ 2 / α ^ 2) * Real.sqrt d := by ring
    calc 2 * R_S * Real.sqrt ε * (Λ * Real.sqrt d / Real.sqrt α)
        ≤ (2 * ε ^ (1 / 8 : ℝ)) * (1 * 1 * 1 * (Λ ^ 2 / α ^ 2) * Real.sqrt d) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ 2 * (W * Lα * S_sm ^ 2 * (Λ ^ 2 / α ^ 2) * Real.sqrt d * ε ^ (1 / 8 : ℝ)) := by
          rw [show (2 * ε ^ (1 / 8 : ℝ)) * (1 * 1 * 1 * (Λ ^ 2 / α ^ 2) * Real.sqrt d) =
            2 * (1 * 1 * 1 * (Λ ^ 2 / α ^ 2) * Real.sqrt d * ε ^ (1 / 8 : ℝ)) by ring]
          have hS2 : 1 ≤ S_sm ^ 2 := one_le_pow₀ hS_sm1
          gcongr
  have ht2 : R_S * Real.sqrt (2 * Real.sqrt (ε / α)) * (Λ * Real.sqrt d / Real.sqrt α) ≤ 2 * P := by
    have hsplit : ε ^ (1 / 4 : ℝ) = ε ^ (1 / 8 : ℝ) * ε ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hε_pos]; norm_num
    have h1 : R_S * Real.sqrt (2 * Real.sqrt (ε / α)) * (Λ * Real.sqrt d / Real.sqrt α) =
        Real.sqrt 2 * (R_S * ε ^ (1 / 8 : ℝ)) * ε ^ (1 / 8 : ℝ) *
          (Λ * Real.sqrt d * (1 / α ^ (3 / 4 : ℝ))) := by
      rw [hrt_eq, show (1 / α ^ (3 / 4 : ℝ)) = 1 / (α ^ (1 / 4 : ℝ) * Real.sqrt α) by rw [h34],
        hsplit]
      ring
    rw [h1]
    have h2 : Real.sqrt 2 * (R_S * ε ^ (1 / 8 : ℝ)) * ε ^ (1 / 8 : ℝ) *
          (Λ * Real.sqrt d * (1 / α ^ (3 / 4 : ℝ))) ≤
        (3 / 2 : ℝ) * 1 * ε ^ (1 / 8 : ℝ) * (Λ ^ 2 * Real.sqrt d * (1 / α ^ 2)) := by
      have hRS_nn : 0 ≤ R_S * ε ^ (1 / 8 : ℝ) := mul_nonneg hRS0 (Real.rpow_nonneg hε_pos.le _)
      have h34_2 : 1 / α ^ (3 / 4 : ℝ) ≤ 1 / α ^ 2 := h34_le.trans h1α2
      gcongr
    have h3 : (3 / 2 : ℝ) * 1 * ε ^ (1 / 8 : ℝ) * (Λ ^ 2 * Real.sqrt d * (1 / α ^ 2)) ≤
        2 * (W * Lα * S_sm ^ 2 * (Λ ^ 2 / α ^ 2) * Real.sqrt d * ε ^ (1 / 8 : ℝ)) := by
      have hS2 : 1 ≤ S_sm ^ 2 := one_le_pow₀ hS_sm1
      calc (3 / 2 : ℝ) * 1 * ε ^ (1 / 8 : ℝ) * (Λ ^ 2 * Real.sqrt d * (1 / α ^ 2))
          = (3 / 2 : ℝ) * (1 * 1 * 1 * (Λ ^ 2 / α ^ 2) * Real.sqrt d * ε ^ (1 / 8 : ℝ)) := by ring
        _ ≤ 2 * (W * Lα * S_sm ^ 2 * (Λ ^ 2 / α ^ 2) * Real.sqrt d * ε ^ (1 / 8 : ℝ)) := by
            gcongr; norm_num
    exact h2.trans h3
  have ht3 : Real.sqrt (2 * Real.sqrt (ε / α)) * (Real.sqrt d *
      (Real.sqrt 8 * (48 * (1 + ‖wStar‖) * (σ ^ 2 * Lα + ‖μ‖ ^ 2)) + 3 * Λ / (2 * α) +
        (Λ ^ 2 / α) * ‖wStar‖)) ≤ 225 * P := by
    have hrt8 : Real.sqrt 8 ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hnw : ‖wStar‖ ≤ W := hW_bd.trans (by dsimp [W]; linarith only [hW0])
    have h1w : 1 + ‖wStar‖ ≤ W := by dsimp [W]; linarith only [hW_bd]
    have hsm : σ ^ 2 * Lα + ‖μ‖ ^ 2 ≤ Lα * S_sm ^ 2 := by
      have hμ2 : ‖μ‖ ^ 2 ≤ μ_bd ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hμ_bd 2
      have hσμ : σ ^ 2 + μ_bd ^ 2 ≤ S_sm ^ 2 := by
        dsimp [S_sm]; nlinarith only [mul_nonneg (zero_le_one.trans hσ1) hμ0]
      nlinarith only [sq_nonneg ‖μ‖, hLα1, hμ2, hσμ]
    have hK_bd : Real.sqrt 8 * (48 * (1 + ‖wStar‖) * (σ ^ 2 * Lα + ‖μ‖ ^ 2)) ≤
        144 * W * Lα * S_sm ^ 2 * (Λ ^ 2 / α) := by
      have h1 : Real.sqrt 8 * (48 * (1 + ‖wStar‖) * (σ ^ 2 * Lα + ‖μ‖ ^ 2)) ≤
          144 * W * Lα * S_sm ^ 2 := by
        calc Real.sqrt 8 * (48 * (1 + ‖wStar‖) * (σ ^ 2 * Lα + ‖μ‖ ^ 2))
            ≤ 3 * (48 * W * (Lα * S_sm ^ 2)) := by gcongr
          _ = 144 * W * Lα * S_sm ^ 2 := by ring
      have hL2α : 1 ≤ Λ ^ 2 / α :=
        (one_le_div hα0).mpr (hα1.trans (one_le_pow₀ hΛ))
      exact h1.trans (le_mul_of_one_le_right (by positivity) hL2α)
    have h3Λ_bd : 3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖ ≤
        (5 / 2 : ℝ) * W * Lα * S_sm ^ 2 * (Λ ^ 2 / α) := by
      have hS2 : 1 ≤ S_sm ^ 2 := one_le_pow₀ hS_sm1
      have h32 : 3 * Λ / (2 * α) ≤ (3 / 2 : ℝ) * (Λ ^ 2 / α) := by
        rw [show 3 * Λ / (2 * α) = (3 / 2) * (Λ / α) by ring]
        gcongr
      have h3 : 3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖ ≤ (5 / 2 : ℝ) * W * (Λ ^ 2 / α) := by
        nlinarith only [div_nonneg (sq_nonneg Λ) hα0.le, hW1, h32, h1w, hW0,
          show ‖wStar‖ ≤ W by exact hnw]
      calc 3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖ ≤ (5 / 2 : ℝ) * W * (Λ ^ 2 / α) := h3
        _ = (5 / 2 : ℝ) * W * 1 * 1 * (Λ ^ 2 / α) := by ring
        _ ≤ (5 / 2 : ℝ) * W * Lα * S_sm ^ 2 * (Λ ^ 2 / α) := by gcongr
    have hsum_bd : Real.sqrt 8 * (48 * (1 + ‖wStar‖) * (σ ^ 2 * Lα + ‖μ‖ ^ 2)) +
          3 * Λ / (2 * α) + (Λ ^ 2 / α) * ‖wStar‖ ≤
        147 * W * Lα * S_sm ^ 2 * (Λ ^ 2 / α) := by
      have hpos_t : 0 ≤ W * Lα * S_sm ^ 2 * (Λ ^ 2 / α) := by positivity
      linarith only [hK_bd, h3Λ_bd, hpos_t]
    have hrt_bd : Real.sqrt (2 * Real.sqrt (ε / α)) ≤ (3 / 2 : ℝ) * (ε ^ (1 / 8 : ℝ) / α) := by
      rw [hrt_eq]
      calc Real.sqrt 2 * (ε ^ (1 / 4 : ℝ) / α ^ (1 / 4 : ℝ))
          = Real.sqrt 2 * (ε ^ (1 / 4 : ℝ) * (1 / α ^ (1 / 4 : ℝ))) := by ring
        _ ≤ (3 / 2 : ℝ) * (ε ^ (1 / 8 : ℝ) * (1 / α)) := by gcongr
        _ = (3 / 2 : ℝ) * (ε ^ (1 / 8 : ℝ) / α) := by ring
    calc Real.sqrt (2 * Real.sqrt (ε / α)) * (Real.sqrt d *
          (Real.sqrt 8 * (48 * (1 + ‖wStar‖) * (σ ^ 2 * Lα + ‖μ‖ ^ 2)) + 3 * Λ / (2 * α) +
            (Λ ^ 2 / α) * ‖wStar‖))
        ≤ ((3 / 2 : ℝ) * (ε ^ (1 / 8 : ℝ) / α)) *
            (Real.sqrt d * (147 * W * Lα * S_sm ^ 2 * (Λ ^ 2 / α))) := by gcongr
      _ = (441 / 2 : ℝ) * P := by dsimp [P]; ring
      _ ≤ 225 * P := by linarith only [hP0]
  have hmax : max Λ 1 = Λ := max_eq_left hΛ
  rw [psgdBetaGCoeff_def, hmax]
  exact hbase.trans ((add_le_add (add_le_add ht1 ht2) ht3).trans <| by
    change 2 * P + 2 * P + 225 * P ≤ _; dsimp only [P]; linarith only [hP0])

private lemma one_le_measureReal_add_of_union_univ {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (s A : Set Ω) (hcov : ∀ ω, ω ∈ s ∨ ω ∈ A) :
    1 ≤ P.real s + P.real A := by
  have h1 : (Set.univ : Set Ω) ⊆ s ∪ A := fun ω _ ↦ hcov ω
  have h2 : (1 : ℝ) ≤ P.real (s ∪ A) := by
    have hu : P.real (Set.univ : Set Ω) = 1 := by
      rw [Measure.real, measure_univ, ENNReal.toReal_one]
    exact hu.symm.trans_le (measureReal_mono h1 (measure_ne_top P _))
  exact h2.trans (measureReal_union_le s A)

private lemma measureReal_le_one_sub_of_disjoint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s A : Set Ω}
    (hs : MeasurableSet s) (hdisj : ∀ ω, ω ∈ s → ω ∉ A) :
    P.real A ≤ 1 - P.real s := by
  have hsub : A ⊆ sᶜ := fun ω hA hsω ↦ hdisj ω hsω hA
  have hc := measureReal_mono hsub (measure_ne_top P _)
  rwa [measureReal_compl hs, probReal_univ] at hc

/-- **Shared Phase II PSGD core (`cor:psgdHighProbability` + `cor:gradientSamplerRuntime`)**:
Given any measurable warm-start `wHat` and measurable closed-interval endpoints `(l, r)` that
jointly satisfy `wStar ∈ projectionBall wHat (max Λ 1) (min ρ 1) α`, set-learning closeness
`responseMarginalMass ... ≤ ε`, and support bound `S ⊆ [-R_S, R_S]` with `R_S^2 * ε^(1/4) ≤ 1`
on a measurable event `E_init` with `P.real E_init ≥ 1 - δ_init`, running
`K = psgdBoosterReps δ_psgd` independent PSGD trajectories of length `T = psgdHorizon ...` with
independent gradient-sampler seeds returns `wBar ∈ projectionBall wHat (max Λ 1) (min ρ 1) α`
satisfying both `‖wBar - wStar‖ ≤ ζ` and the per-step constructive DGT19 step bound across all
`(k, t)` with probability at least `1 - (δ_init + δ_psgd)`. -/
theorem psgd_given_warmStart_and_set {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d kS : ℕ} {D : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure D] {wStar : EuclideanSpace ℝ (Fin d)} {SStar : Set ℝ}
    {α Λ M ρ σ μ_bd W_bd ε R_S ζ δ_init δ_psgd : ℝ}
    (hSStar : MeasurableSet SStar) (hmass : HasSurvivalMass D wStar SStar α)
    (hmom : HasFeatureMomentBounds D Λ M) (hcons : HasIdentifiableObsSecondMoment D wStar SStar ρ)
    (hsg : IsSubGaussianFeature D σ) (hμ_bd : ‖∫ x, x ∂D‖ ≤ μ_bd) (hW_bd : ‖wStar‖ ≤ W_bd)
    (hε_pos : 0 < ε) (hε_le : ε ≤ psgdBaseEpsReq d α Λ M ρ σ μ_bd W_bd ζ)
    (hR_S : 0 ≤ R_S) (hR_S_eps : R_S ^ 2 * ε ^ (1 / 4 : ℝ) ≤ 1)
    (hζ_pos : 0 < ζ) (hδ_init0 : 0 ≤ δ_init) (hδ_psgd0 : 0 < δ_psgd) (hδ_psgd1 : δ_psgd < 1)
    {wHat : Ω → EuclideanSpace ℝ (Fin d)} {l r : Ω → Fin kS → ℝ}
    (hwHat_m : Measurable wHat) (hl_m : Measurable l) (hr_m : Measurable r)
    {E_init : Set Ω} (hE_init_prob : 1 - δ_init ≤ P.real E_init)
    (hE_init_good : ∀ ω ∈ E_init,
      let Λ' := max Λ 1
      let ρ' := min ρ 1
      let S := ⋃ i : Fin kS, Set.Icc (l ω i) (r ω i)
      wStar ∈ projectionBall (wHat ω) Λ' ρ' α ∧
        responseMarginalMass D wStar wStar SStar (symmDiff SStar S) ≤ ε ∧
        S ⊆ Set.Icc (-R_S) R_S)
    {K T : ℕ} (hK_eq : K = psgdBoosterReps δ_psgd)
    (hT_eq : T = psgdHorizon d α Λ M ρ σ μ_bd W_bd ζ)
    {seeds : Fin K → Fin T → Ω → GradientSamplerSeed d}
    (hseeds_m : ∀ k t, Measurable (seeds k t))
    (hseeds_indep : iIndepFun (fun (idx : Fin K × Fin T) ω ↦ seeds idx.1 idx.2 ω) P)
    (hseeds_law : ∀ k t, HasLaw (seeds k t) (gradientSamplerSeedMeasure D wStar SStar) P)
    (h_indep_init_seeds : IndepFun (fun ω ↦ (wHat ω, l ω, r ω))
      (fun ω k t ↦ seeds k t ω) P) :
    let Λ' := max Λ 1
    let M' := max M 1
    let ρ' := min ρ 1
    let κ := psgdLocalSCModulus α Λ' M' ρ'
    let ζ_grad := Real.sqrt ε
    let η := (δ_psgd / 2) / ((K : ℝ) * (T : ℝ))
    let stepCap := psgdStepCap d kS α Λ ρ σ W_bd ε ζ_grad η
    let wBar : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      majorityBallSelect (ζ / 2) (fun k ↦
        psgdOraclePostAvg (projectionBall (wHat ω) Λ' ρ' α) κ (wHat ω)
          (gradientSamplerVec (l ω) (r ω) ζ_grad) (fun t ↦ seeds k t ω))
    (∀ ω, wBar ω ∈ projectionBall (wHat ω) Λ' ρ' α) ∧
      1 - (δ_init + δ_psgd) ≤ P.real {ω |
        ‖wBar ω - wStar‖ ≤ ζ ∧
        ∀ (k : Fin K) (t : Fin T),
          let w := psgdOracleIterates (projectionBall (wHat ω) Λ' ρ' α) κ (wHat ω)
            (gradientSamplerVec (l ω) (r ω) ζ_grad) (fun s ↦ seeds k s ω) t.1
          let S := ⋃ i : Fin kS, Set.Icc (l ω i) (r ω i)
          0 < survivalProb (seeds k t ω).2.1 w S ∧
            (dgtSamplerSteps kS (survivalProb (seeds k t ω).2.1 w S) ζ_grad : ℝ) ≤ stepCap} := by
  intro Λ' M' ρ' κ ζ_grad η stepCap wBar
  have hα0 := hmass.1; have hα1 := hmass.2.1; have hσ1 := hsg.1
  have hΛ1 : 1 ≤ Λ' := le_max_right Λ 1; have hM1 : 1 ≤ M' := le_max_right M 1
  have hρ'0 : 0 < ρ' := lt_min hcons.1 zero_lt_one; have hρ'1 : ρ' ≤ 1 := min_le_right ρ 1
  have hΛ0 : 0 < Λ' := zero_lt_one.trans_le hΛ1; have hM0 : 0 < M' := zero_lt_one.trans_le hM1
  have hmom' : HasFeatureMomentBounds D Λ' M' := hmom.mono (le_max_left Λ 1) (le_max_left M 1)
  have hcons' : HasIdentifiableObsSecondMoment D wStar SStar ρ' :=
    hcons.mono hρ'0 (min_le_left ρ 1)
  have hκ_pos : 0 < κ := psgdLocalSCModulus_pos M' hα0 hΛ0 hρ'0
  have hK1 : 1 ≤ K := hK_eq ▸ psgdBoosterReps_pos δ_psgd
  have hT1 : 1 ≤ T := hT_eq ▸ psgdHorizon_pos d α Λ M ρ σ μ_bd W_bd ζ
  have hrad_nn : 0 ≤ 6 * Λ' / (ρ' ^ 2 * α) := by positivity
  refine ⟨fun ω ↦ majorityBallSelect_mem hK1 (ζ / 2) fun k ↦
      psgdOraclePostAvg_mem Metric.isClosed_closedBall (convex_closedBall _ _) κ
        (Metric.mem_closedBall_self hrad_nn) _ _ hT1, ?_⟩
  rw [psgdBaseEpsReq_def] at hε_le
  have hε_sc : ε ≤ (1 / 3456 : ℝ) * (α ^ 17 * ρ' ^ 30 / (Λ' ^ 26 * M' ^ 4)) *
      Real.exp (-(4320 * M' ^ 4 * Λ' ^ 2 / (ρ' ^ 6 * α ^ 3))) :=
    hε_le.trans (min_le_left _ _)
  have hε_grad_sub : ε ≤ α ^ 3 / 16 := hε_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_grad : ε < α ^ 3 / 8 :=
    hε_grad_sub.trans_lt (by have : 0 < α ^ 3 := pow_pos hα0 3; linarith)
  have hε_lt_half : ε < α / 2 := by
    have ha3 : α ^ 3 ≤ α := by nlinarith [hα0.le, hα1, sq_nonneg α]
    linarith [hε_grad_sub]
  have hε_lt_α : ε < α := hε_lt_half.trans (half_lt_self hα0)
  have hε_min : ε ≤ (ζ * κ * α / (288 * Λ' * Real.sqrt (max (d : ℝ) 1))) ^ 24 :=
    hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε_bias : ε ≤ (κ * ζ ^ 2 / (6000 * max (psgdBetaGCoeff d α Λ σ μ_bd W_bd *
      (12 * Λ' / (ρ' ^ 2 * α))) 1)) ^ 8 :=
    hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hε_bm : ε ≤
      (psgdMuG d α Λ M ρ σ μ_bd W_bd / max (psgdBetaGCoeff d α Λ σ μ_bd W_bd) 1) ^ 8 :=
    hε_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  set μ_g := psgdMuG d α Λ M ρ σ μ_bd W_bd
  set c_β := psgdBetaGCoeff d α Λ σ μ_bd W_bd
  set β_g := c_β * ε ^ (1 / 8 : ℝ)
  set D_diam := 12 * Λ' / (ρ' ^ 2 * α)
  have hμ_g0 : 0 ≤ μ_g := Real.sqrt_nonneg _
  have hc_β0 : 0 ≤ c_β := by
    have hW0 : 0 ≤ W_bd := (norm_nonneg _).trans hW_bd
    have hμ0 : 0 ≤ μ_bd := (norm_nonneg _).trans hμ_bd
    have h1L : 0 ≤ 1 + Real.log (1 / α) := by
      have := Real.log_nonneg ((one_le_div hα0).mpr hα1)
      linarith only [this]
    dsimp only [c_β]; rw [psgdBetaGCoeff_def]; dsimp only; positivity
  have hβ_g_le_μ_g : β_g ≤ μ_g := by
    have h18_le : ε ^ (1 / 8 : ℝ) ≤ μ_g / max c_β 1 := by
      have h := Real.rpow_le_rpow hε_pos.le hε_bm (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rwa [← Real.rpow_natCast (_ / _), ← Real.rpow_mul (by positivity),
        show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    have h2 : β_g ≤ max c_β 1 * (μ_g / max c_β 1) :=
      mul_le_mul (le_max_left _ _) h18_le (Real.rpow_nonneg hε_pos.le _) (by positivity)
    rwa [mul_div_cancel₀ _ (by positivity : max c_β 1 ≠ 0)] at h2
  have hβ_g_diam : β_g * D_diam ≤ κ * ζ ^ 2 / 6000 := by
    have h18_le : ε ^ (1 / 8 : ℝ) ≤ κ * ζ ^ 2 / (6000 * max (c_β * D_diam) 1) := by
      have h := Real.rpow_le_rpow hε_pos.le hε_bias (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rwa [← Real.rpow_natCast (_ / _), ← Real.rpow_mul (by positivity),
        show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at h
    have hden : max (c_β * D_diam) 1 ≠ 0 := by positivity
    calc β_g * D_diam = (c_β * D_diam) * ε ^ (1 / 8 : ℝ) := by ring
      _ ≤ max (c_β * D_diam) 1 * (κ * ζ ^ 2 / (6000 * max (c_β * D_diam) 1)) :=
          mul_le_mul (le_max_left _ _) h18_le (Real.rpow_nonneg hε_pos.le _) (by positivity)
      _ = κ * ζ ^ 2 / 6000 := by field_simp [hden]
  have hT_lin : (2 * μ_g) * D_diam / (T : ℝ) ≤ κ * ζ ^ 2 / 6000 := by
    set B := max (3000 * μ_g ^ 2 / (κ ^ 2 * ζ ^ 2)) 1
    have hT_ge : 12000 * (2 * μ_g) * D_diam / (κ * ζ ^ 2) ≤ (T : ℝ) := by
      have h1 : 12000 * (2 * μ_g) * D_diam / (κ * ζ ^ 2) ≤
          (Nat.ceil (max (12000 * (2 * μ_g) * D_diam / (κ * ζ ^ 2))
            (4 * B * (1 + Real.log (4 * B)))) : ℝ) + 1 :=
        (le_max_left _ _).trans ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))
      simpa only [hT_eq, psgdHorizon_def, Nat.cast_add, Nat.cast_one] using h1
    rw [div_le_iff₀ (Nat.cast_pos.mpr hT1)]
    have hden : 0 < κ * ζ ^ 2 := by positivity
    calc (2 * μ_g) * D_diam =
          (κ * ζ ^ 2 / 6000) * (12000 * (2 * μ_g) * D_diam / (κ * ζ ^ 2)) / 2 := by
            field_simp [hden.ne']; ring
      _ ≤ (κ * ζ ^ 2 / 6000) * (T : ℝ) / 2 := by gcongr
      _ ≤ (κ * ζ ^ 2 / 6000) * (T : ℝ) := half_le_self (by positivity)
  have hT_log : (μ_g ^ 2 / (2 * κ * (T : ℝ))) * (1 + Real.log (T : ℝ)) ≤ κ * ζ ^ 2 / 6000 := by
    set B := max (3000 * μ_g ^ 2 / (κ ^ 2 * ζ ^ 2)) 1
    have hT_ge : 4 * B * (1 + Real.log (4 * B)) ≤ (T : ℝ) := by
      have h1 : 4 * B * (1 + Real.log (4 * B)) ≤
          (Nat.ceil (max (12000 * (2 * μ_g) * D_diam / (κ * ζ ^ 2))
            (4 * B * (1 + Real.log (4 * B)))) : ℝ) + 1 :=
        (le_max_right _ _).trans
          ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))
      simpa only [hT_eq, psgdHorizon_def, Nat.cast_add, Nat.cast_one] using h1
    have hB_log := one_add_log_mul_le_of_four_mul (le_max_right _ 1) hT_ge
    have hB1 : 3000 * μ_g ^ 2 / (κ ^ 2 * ζ ^ 2) * (1 + Real.log (T : ℝ)) ≤ (T : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (add_nonneg zero_le_one (Real.log_natCast_nonneg T))).trans hB_log
    have hden : 0 < 2 * κ * (T : ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    calc μ_g ^ 2 * (1 + Real.log (T : ℝ))
        = (κ ^ 2 * ζ ^ 2 / 3000) * (3000 * μ_g ^ 2 / (κ ^ 2 * ζ ^ 2) *
            (1 + Real.log (T : ℝ))) := by field_simp [hκ_pos.ne', hζ_pos.ne']
      _ ≤ (κ ^ 2 * ζ ^ 2 / 3000) * (T : ℝ) := by gcongr
      _ = (κ * ζ ^ 2 / 6000) * (2 * κ * (T : ℝ)) := by ring
  have hbudget : (μ_g ^ 2 / (2 * κ * (T : ℝ))) * (1 + Real.log (T : ℝ)) +
      ((μ_g + β_g) * D_diam) / (T : ℝ) + β_g * D_diam ≤
      (1 / 3 : ℝ) * ((κ / 2) * ((ζ / 2) / 9) ^ 2) := by
    have hmid : ((μ_g + β_g) * D_diam) / (T : ℝ) ≤ ((2 * μ_g) * D_diam) / (T : ℝ) := by
      have hsum : μ_g + β_g ≤ 2 * μ_g := by linarith only [hβ_g_le_μ_g]
      gcongr
    have hkz0 : 0 ≤ κ * ζ ^ 2 := by positivity
    linarith only [hT_log, hmid, hT_lin, hβ_g_diam,
      show (1 / 3 : ℝ) * ((κ / 2) * ((ζ / 2) / 9) ^ 2) = κ * ζ ^ 2 / 1944 by ring,
      show 3 * (κ * ζ ^ 2 / 6000) ≤ κ * ζ ^ 2 / 1944 by linarith only [hkz0]]
  have hK_log : 300 * Real.log (2 / δ_psgd) ≤ (K : ℝ) := by
    have h1 : 300 * Real.log (2 / δ_psgd) ≤ (Nat.ceil (300 * Real.log (2 / δ_psgd)) : ℝ) + 1 := by
      linarith only [Nat.le_ceil (300 * Real.log (2 / δ_psgd))]
    simpa only [hK_eq, psgdBoosterReps_def, Nat.cast_add, Nat.cast_one] using h1
  let α_t := Euc d × (Fin kS → ℝ) × (Fin kS → ℝ)
  let β_t := Fin K → Fin T → GradientSamplerSeed d
  let X : Ω → α_t := fun ω ↦ (wHat ω, l ω, r ω)
  let Y : Ω → β_t := fun ω k t ↦ seeds k t ω
  have hX_m : Measurable X := hwHat_m.prodMk (hl_m.prodMk hr_m)
  have hY_m : Measurable Y :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun t ↦ hseeds_m k t
  let GA : Set α_t := {a : α_t |
    wStar ∈ projectionBall a.1 Λ' ρ' α ∧
      responseMarginalMass D wStar wStar SStar
        (symmDiff SStar (⋃ i : Fin kS, Set.Icc (a.2.1 i) (a.2.2 i))) ≤ ε ∧
      (⋃ i : Fin kS, Set.Icc (a.2.1 i) (a.2.2 i)) ⊆ Set.Icc (-R_S) R_S}
  have hGA_prob : 1 - δ_init ≤ P.real (X ⁻¹' GA) :=
    hE_init_prob.trans (measureReal_mono (fun ω hω ↦ hE_init_good ω hω) (measure_ne_top P _))
  have hsub_iff : ∀ (l0 r0 : Fin kS → ℝ),
      ((⋃ i : Fin kS, Set.Icc (l0 i) (r0 i)) ⊆ Set.Icc (-R_S) R_S) ↔
        ∀ i : Fin kS, r0 i < l0 i ∨ (-R_S ≤ l0 i ∧ r0 i ≤ R_S) := fun l0 r0 ↦ by
    constructor
    · intro h i
      by_cases hli : l0 i ≤ r0 i
      · exact Or.inr ⟨(h (Set.mem_iUnion.mpr ⟨i, le_rfl, hli⟩)).1,
          (h (Set.mem_iUnion.mpr ⟨i, hli, le_rfl⟩)).2⟩
      · exact Or.inl (lt_of_not_ge hli)
    · intro h z hz
      obtain ⟨i, h1, h2⟩ := Set.mem_iUnion.mp hz
      rcases h i with hlt | ⟨hl, hr⟩
      · linarith only [hlt, h1, h2]
      · exact ⟨hl.trans h1, h2.trans hr⟩
  have hm_rm : Measurable (fun q : (Fin kS → ℝ) × (Fin kS → ℝ) ↦
      responseMarginalMass D wStar wStar SStar
        (symmDiff SStar (⋃ i : Fin kS, Set.Icc (q.1 i) (q.2 i)))) :=
    measurable_responseMarginalMass_iUnion_Icc hSStar hmass
  have hGA_m : MeasurableSet GA := by
    have h1 : MeasurableSet {a : α_t | wStar ∈ projectionBall a.1 Λ' ρ' α} := by
      have : {a : α_t | wStar ∈ projectionBall a.1 Λ' ρ' α} =
          {a : α_t | dist wStar a.1 ≤ 6 * Λ' / (ρ' ^ 2 * α)} := by
        ext a; simp only [mem_projectionBall_iff]
      rw [this]
      exact (isClosed_le (continuous_const.dist continuous_fst) continuous_const).measurableSet
    have h2 : MeasurableSet {a : α_t | responseMarginalMass D wStar wStar SStar
        (symmDiff SStar (⋃ i : Fin kS, Set.Icc (a.2.1 i) (a.2.2 i))) ≤ ε} :=
      measurableSet_le (hm_rm.comp measurable_snd) measurable_const
    have h3 : MeasurableSet {a : α_t | (⋃ i : Fin kS, Set.Icc (a.2.1 i) (a.2.2 i)) ⊆
        Set.Icc (-R_S) R_S} := by
      rw [show {a : α_t | (⋃ i : Fin kS, Set.Icc (a.2.1 i) (a.2.2 i)) ⊆ Set.Icc (-R_S) R_S} =
          ⋂ i : Fin kS, ({a : α_t | a.2.2 i < a.2.1 i} ∪
            ({a : α_t | -R_S ≤ a.2.1 i} ∩ {a : α_t | a.2.2 i ≤ R_S})) by
        ext a; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff]
        exact hsub_iff a.2.1 a.2.2]
      refine MeasurableSet.iInter fun i ↦ ?_
      have hl : Measurable (fun a : α_t ↦ a.2.1 i) :=
        (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
      have hr : Measurable (fun a : α_t ↦ a.2.2 i) :=
        (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
      exact (measurableSet_lt hr hl).union
        ((measurableSet_le measurable_const hl).inter (measurableSet_le hr measurable_const))
    exact h1.inter (h2.inter h3)
  let Good : Set (α_t × β_t) := {p : α_t × β_t |
    ‖majorityBallSelect (ζ / 2) (fun k ↦
      psgdOraclePostAvg (projectionBall p.1.1 Λ' ρ' α) κ p.1.1
        (gradientSamplerVec p.1.2.1 p.1.2.2 ζ_grad) (p.2 k)) - wStar‖ ≤ ζ ∧
    ∀ (k : Fin K) (t : Fin T),
      let w := psgdOracleIterates (projectionBall p.1.1 Λ' ρ' α) κ p.1.1
        (gradientSamplerVec p.1.2.1 p.1.2.2 ζ_grad) (p.2 k) t.1
      let S := ⋃ i : Fin kS, Set.Icc (p.1.2.1 i) (p.1.2.2 i)
      0 < survivalProb (p.2 k t).2.1 w S ∧
        (dgtSamplerSteps kS (survivalProb (p.2 k t).2.1 w S) ζ_grad : ℝ) ≤ stepCap}
  have hGood_m : MeasurableSet Good := by
    have hm_maj : Measurable (fun p : α_t × β_t ↦ majorityBallSelect (ζ / 2) (fun k ↦
        psgdOraclePostAvg (projectionBall p.1.1 Λ' ρ' α) κ p.1.1
          (gradientSamplerVec p.1.2.1 p.1.2.2 ζ_grad) (p.2 k))) := by
      let q_fn : α_t × β_t → Euc d × (Fin kS → ℝ) × (Fin kS → ℝ) ×
          (Fin K → Fin T → GradientSamplerSeed d) := fun p ↦ (p.1.1, p.1.2.1, p.1.2.2, p.2)
      have hq : Measurable q_fn :=
        (measurable_fst.comp measurable_fst).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
            ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
      have hbase := measurable_boostedPSGD_joint d kS K T hrad_nn κ ζ_grad (ζ / 2)
      simpa only [q_fn, Function.comp_def, ← projectionBall_def] using hbase.comp hq
    have hm_1 : MeasurableSet {p : α_t × β_t | ‖majorityBallSelect (ζ / 2) (fun k ↦
        psgdOraclePostAvg (projectionBall p.1.1 Λ' ρ' α) κ p.1.1
          (gradientSamplerVec p.1.2.1 p.1.2.2 ζ_grad) (p.2 k)) - wStar‖ ≤ ζ} :=
      measurableSet_le (hm_maj.sub measurable_const).norm measurable_const
    have hm_2 : MeasurableSet {p : α_t × β_t | ∀ (k : Fin K) (t : Fin T),
        let w := psgdOracleIterates (projectionBall p.1.1 Λ' ρ' α) κ p.1.1
          (gradientSamplerVec p.1.2.1 p.1.2.2 ζ_grad) (p.2 k) t.1
        let S := ⋃ i : Fin kS, Set.Icc (p.1.2.1 i) (p.1.2.2 i)
        0 < survivalProb (p.2 k t).2.1 w S ∧
          (dgtSamplerSteps kS (survivalProb (p.2 k t).2.1 w S) ζ_grad : ℝ) ≤ stepCap} := by
      rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun k ↦ ?_
      rw [Set.ofPred_forall]; refine MeasurableSet.iInter fun t ↦ ?_
      have hm_w : Measurable (fun p : α_t × β_t ↦
          psgdOracleIterates (projectionBall p.1.1 Λ' ρ' α) κ p.1.1
            (gradientSamplerVec p.1.2.1 p.1.2.2 ζ_grad) (p.2 k) t.1) := by
        let q_fn : α_t × β_t → Euc d × (Fin kS → ℝ) × (Fin kS → ℝ) ×
            (Fin T → GradientSamplerSeed d) := fun p ↦ (p.1.1, p.1.2.1, p.1.2.2, p.2 k)
        have hq : Measurable q_fn :=
          (measurable_fst.comp measurable_fst).prodMk
            ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
              ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
                ((measurable_pi_apply k).comp measurable_snd)))
        have hbase := measurable_psgdOracleIterates_joint d kS T hrad_nn κ ζ_grad t.1
        simpa only [q_fn, Function.comp_def, ← projectionBall_def] using hbase.comp hq
      have hm_x : Measurable (fun p : α_t × β_t ↦ (p.2 k t).2.1) :=
        measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply t).comp
          ((measurable_pi_apply k).comp measurable_snd)))
      have hm_l : Measurable (fun p : α_t × β_t ↦ p.1.2.1) :=
        measurable_fst.comp (measurable_snd.comp measurable_fst)
      have hm_r : Measurable (fun p : α_t × β_t ↦ p.1.2.2) :=
        measurable_snd.comp (measurable_snd.comp measurable_fst)
      have hm_surv := measurable_survivalProb_iUnion_Icc hm_x hm_w hm_l hm_r
      have hm_steps :=
        (measurable_from_top (f := (Nat.cast : ℕ → ℝ))).comp
          ((measurable_dgtSamplerSteps kS ζ_grad).comp hm_surv)
      dsimp only [Function.comp_def] at hm_steps
      exact (measurableSet_lt measurable_const hm_surv).inter
        (measurableSet_le hm_steps measurable_const)
    exact hm_1.inter hm_2
  have hprobB : ∀ a ∈ GA, 1 - δ_psgd ≤ (P.map Y).real {b | (a, b) ∈ Good} := by
    intro ⟨w0, l0, r0⟩ ⟨hwStar_ball, hS_close_a, hS_sub_a⟩
    set S0 : Set ℝ := ⋃ i : Fin kS, Set.Icc (l0 i) (r0 i)
    have hS0_m : MeasurableSet S0 := MeasurableSet.iUnion fun _ ↦ measurableSet_Icc
    have hSS0 : 0 < (gaussianReal 0 1).real (S0 ∩ SStar) :=
      gaussianReal_zero_one_inter_pos_of_symmDiff_le hS0_m hSStar hmass hε_lt_α hS_close_a
    obtain ⟨wMin, ⟨hwMin_mem, hwMin_min⟩, _⟩ := existsUnique_isMinOn_perturbedNLL_closedBall
      hS0_m hSStar hSS0 hmass hmom' hΛ0 hM0 hcons' hwStar_ball hε_pos hS_close_a hε_sc
    have hwMin_dist : ‖wStar - wMin‖ ≤ ζ / 2 := by
      have h1 := norm_wStar_sub_isMinOn_le_of_radius_rpow hS0_m hSStar hSS0 hmass hmom' hΛ0 hM0
        hcons' hR_S hS_sub_a hwStar_ball hwMin_mem hwMin_min hε_pos hε_grad hR_S_eps hS_close_a
        hε_sc
      have h24 : ε ^ (1 / 24 : ℝ) ≤ ζ * κ * α / (288 * Λ' * Real.sqrt (max (d : ℝ) 1)) := by
        have h := Real.rpow_le_rpow hε_pos.le hε_min (by norm_num : (0 : ℝ) ≤ 1 / 24)
        rwa [← Real.rpow_natCast (_ / _), ← Real.rpow_mul (by positivity),
          show ((24 : ℕ) : ℝ) * (1 / 24 : ℝ) = 1 by norm_num, Real.rpow_one] at h
      have hden_d : Real.sqrt d ≤ Real.sqrt (max (d : ℝ) 1) :=
        Real.sqrt_le_sqrt (le_max_left _ 1)
      have hpos_d : 0 < Real.sqrt (max (d : ℝ) 1) := Real.sqrt_pos.mpr (by positivity)
      calc ‖wStar - wMin‖
          ≤ 144 * (Λ' / α) * Real.sqrt (max (d : ℝ) 1) * ε ^ (1 / 24 : ℝ) / κ := by
            refine h1.trans ?_; gcongr
        _ ≤ 144 * (Λ' / α) * Real.sqrt (max (d : ℝ) 1) *
              (ζ * κ * α / (288 * Λ' * Real.sqrt (max (d : ℝ) 1))) / κ := by gcongr
        _ = ζ / 2 := by field_simp [hα0.ne', hΛ0.ne', hκ_pos.ne', hpos_d.ne']; ring
    have hindep_runs : iIndepFun (fun (k : Fin K) ω t ↦ seeds k t ω) P := by
      refine iIndepFun_of_disjoint_slices hseeds_indep (fun p ↦ hseeds_m p.1 p.2)
        (S := fun k : Fin K ↦ {p : Fin K × Fin T | p.1 = k}) ?_
        (φ := fun k v t ↦ v ⟨(k, t), rfl⟩) ?_
      · intro k₁ k₂ hne
        rw [Set.disjoint_left]
        rintro ⟨k, t⟩ (rfl : k = k₁) (rfl : k = k₂); exact hne rfl
      · intro k; exact measurable_pi_iff.mpr fun t ↦ measurable_pi_apply _
    have hindep_steps : ∀ k : Fin K, iIndepFun (seeds k) P := fun k ↦
      hseeds_indep.precomp (g := fun t : Fin T ↦ (k, t)) (fun _ _ h ↦ (Prod.mk.inj h).2)
    have hL2 : ∀ (k : Fin K) (t : Fin T), ∀ w ∈ projectionBall w0 Λ' ρ' α,
        MemLp (gradientSamplerVec l0 r0 ζ_grad w) 2 (gradientSamplerSeedMeasure D wStar SStar) :=
      fun _ _ w _ ↦ memLp_two_gradientSamplerVec hSStar hmass hmom' hsg l0 r0 ζ_grad w
    have hsec : ∀ (k : Fin K) (t : Fin T), ∀ w ∈ projectionBall w0 Λ' ρ' α,
        ∫ ξ, ‖gradientSamplerVec l0 r0 ζ_grad w ξ‖ ^ 2
          ∂(gradientSamplerSeedMeasure D wStar SStar) ≤ μ_g ^ 2 := by
      have hμg_eq : psgdMuG d α Λ' M' ρ' σ μ_bd W_bd = μ_g := by
        simp only [μ_g, psgdMuG_def, psgdSecondMomentSq_def, max_eq_left hΛ1, max_eq_left hM1,
          min_eq_left hρ'1]
        rfl
      intro _ _ w hw
      rw [← hμg_eq]
      exact psgdSecondMomentBound_joint hSStar hmass hmom' hΛ1 hM1 hcons' hρ'1 hsg hμ_bd hW_bd
        hε_pos hε_lt_α hS_close_a hS_sub_a hR_S_eps hwStar_ball hw
    have hbias : ∀ (k : Fin K) (t : Fin T), ∀ w ∈ projectionBall w0 Λ' ρ' α,
        ‖(∫ ξ, gradientSamplerVec l0 r0 ζ_grad w ξ ∂(gradientSamplerSeedMeasure D wStar SStar)) -
          gradPerturbedNLL D wStar SStar S0 w‖ ≤ β_g := by
      have hcβ_eq : psgdBetaGCoeff d α Λ' σ μ_bd W_bd = c_β := by
        simp only [c_β, psgdBetaGCoeff_def, max_eq_left hΛ1]
        rfl
      intro _ _ w _
      dsimp only [β_g]
      rw [← hcβ_eq]
      exact psgdBiasBound_joint hSStar hmass hmom' hΛ1 hsg hμ_bd hW_bd hε_pos hε_lt_α hS_close_a
        hS_sub_a hR_S_eps w
    have _ : IsProbabilityMeasure (gradientSamplerSeedMeasure D wStar SStar) :=
      isProbabilityMeasure_gradientSamplerSeedMeasure D wStar hSStar hmass.expectedSurvivalProb_pos
    have hG_m := measurable_gradientSamplerVec (d := d) l0 r0 ζ_grad
    have hpsgd_acc := (cor_psgdHighProbability_postAvg hS0_m hSStar hSS0 hmass hmom' hΛ0 hM0 hcons'
      hwStar_ball hε_pos hS_close_a hε_sc (Metric.mem_closedBall_self hrad_nn) hwMin_mem
      hwMin_min hK1 hT1 hμ_g0 (half_pos hζ_pos) hδ_psgd0 hK_log hG_m hseeds_m hindep_runs
      hindep_steps hseeds_law hL2 hsec hbias hbudget).2
    let goodStep : Set (Euc d × GradientSamplerSeed d) := {q |
      0 < survivalProb q.2.2.1 q.1 S0 ∧
        (dgtSamplerSteps kS (survivalProb q.2.2.1 q.1 S0) ζ_grad : ℝ) ≤ stepCap}
    have hgoodStep_m : MeasurableSet goodStep := by
      have hm_in : Measurable (fun q : Euc d × GradientSamplerSeed d ↦ ⟪q.1, q.2.2.1⟫_ℝ) :=
        continuous_inner.measurable.comp
          (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      have hm_surv : Measurable (fun q : Euc d × GradientSamplerSeed d ↦
          survivalProb q.2.2.1 q.1 S0) := by
        simp_rw [survivalProb_def]
        exact ((Measure.measurable_coe hS0_m).comp (measurable_gaussianReal.comp
          (hm_in.prodMk measurable_const))).ennreal_toReal
      have hm_st : Measurable (fun q : Euc d × GradientSamplerSeed d ↦
          (dgtSamplerSteps kS (survivalProb q.2.2.1 q.1 S0) ζ_grad : ℝ)) :=
        measurable_from_top.comp ((measurable_dgtSamplerSteps kS ζ_grad).comp hm_surv)
      exact (measurableSet_lt measurable_const hm_surv).inter
        (measurableSet_le hm_st measurable_const)
    have hη_pos : 0 < η := by positivity
    have hη_lt1 : η < 1 := by
      have hKT1 : (1 : ℝ) ≤ (K : ℝ) * (T : ℝ) := by
        have hK1' : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        have hT1' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
        nlinarith only [hK1', hT1']
      dsimp [η]; rw [div_lt_one (by positivity)]; linarith only [hKT1, hδ_psgd1, hδ_psgd0]
    have hstep_prob : ∀ t : Fin T, ∀ w ∈ projectionBall w0 Λ' ρ' α,
        (gradientSamplerSeedMeasure D wStar SStar).real {z | (w, z) ∉ goodStep} ≤ η := by
      intro _ w hw
      have hrt := gradientSampler_steps_poly_bound_obsFeatureMeasure hSStar hmass hmom' hcons' hsg
        hε_lt_half hS_close_a hwStar_ball hw (Real.sqrt_pos.mpr hε_pos) hη_pos hη_lt1
      have _ := isProbabilityMeasure_obsFeatureMeasure D wStar hSStar hmass.expectedSurvivalProb_pos
      have _ :=
        isProbabilityMeasure_truncatedModelMeasure D wStar hSStar hmass.expectedSurvivalProb_pos
      let B_x : Set (Euc d) := {x | ¬ (0 < survivalProb x w S0 ∧
        (dgtSamplerSteps kS (survivalProb x w S0) ζ_grad : ℝ) ≤ stepCap)}
      have hBx_m : MeasurableSet B_x := by
        have hm_surv : Measurable (fun x : Euc d ↦ survivalProb x w S0) :=
          measurable_survivalProb w hS0_m
        have hm_st : Measurable (fun x : Euc d ↦
            (dgtSamplerSteps kS (survivalProb x w S0) ζ_grad : ℝ)) :=
          measurable_from_top.comp ((measurable_dgtSamplerSteps kS ζ_grad).comp hm_surv)
        exact ((measurableSet_lt measurable_const hm_surv).inter
          (measurableSet_le hm_st measurable_const)).compl
      have hset_eq : {z : GradientSamplerSeed d | (w, z) ∉ goodStep} =
          Set.univ ×ˢ (B_x ×ˢ Set.univ) := by
        ext ⟨z1, x, u⟩; simp [goodStep, B_x]
      have hcap_le : (let q := 2 + 2 * Real.log (2 / α) + 576 * Λ' ^ 4 / (ρ' ^ 4 * α ^ 5)
          let K_sg := (5 / 4 : ℝ) * (σ * Real.sqrt (1 + Real.log (1 / α)) + Λ' / α)
          let E := 4 + 2 * q + 32 * (‖wStar‖ ^ 2 + 144 * Λ' ^ 2 / (ρ' ^ 4 * α ^ 2)) * K_sg ^ 2 *
            (2 * (d : ℝ) + q + Real.log (4 / η))
          80 * ((kS : ℝ) ^ 2 + 1) * (1 + E + max 0 (Real.log (1 / ζ_grad)))) ≤ stepCap := by
        have hWsq : ‖wStar‖ ^ 2 ≤ W_bd ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hW_bd 2
        have h2α : 0 ≤ Real.log (2 / α) :=
          Real.log_nonneg ((one_le_div hα0).mpr (by linarith only [hα1]))
        have h4η : 0 ≤ Real.log (4 / η) :=
          Real.log_nonneg ((one_le_div hη_pos).mpr (by linarith only [hη_lt1]))
        dsimp only [stepCap]; rw [psgdStepCap_def]; dsimp only
        gcongr
      have hBx_compl : (obsFeatureMeasure D wStar SStar).real B_x ≤ η := by
        have h1 : {x : Euc d | 0 < survivalProb x w S0 ∧
            (dgtSamplerSteps kS (survivalProb x w S0) ζ_grad : ℝ) ≤
              (let q := 2 + 2 * Real.log (2 / α) + 576 * Λ' ^ 4 / (ρ' ^ 4 * α ^ 5)
               let K_sg := (5 / 4 : ℝ) * (σ * Real.sqrt (1 + Real.log (1 / α)) + Λ' / α)
               let E := 4 + 2 * q + 32 * (‖wStar‖ ^ 2 + 144 * Λ' ^ 2 / (ρ' ^ 4 * α ^ 2)) *
                 K_sg ^ 2 * (2 * (d : ℝ) + q + Real.log (4 / η))
               80 * ((kS : ℝ) ^ 2 + 1) * (1 + E + max 0 (Real.log (1 / ζ_grad))))} ⊆ B_xᶜ :=
          fun x ⟨hp, hst⟩ hn ↦ hn ⟨hp, hst.trans hcap_le⟩
        have hge := hrt.trans (measureReal_mono h1 (measure_ne_top _ _))
        linarith only [hge, probReal_compl_eq_one_sub (μ := obsFeatureMeasure D wStar SStar) hBx_m]
      rw [hset_eq, gradientSamplerSeedMeasure_def, Measure.real, Measure.prod_prod,
        Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one]
      exact hBx_compl
    have hstep_run : ∀ k : Fin K, 1 - (T : ℝ) * η ≤ P.real {ω | ∀ t : Fin T,
        (psgdOracleIterates (projectionBall w0 Λ' ρ' α) κ w0
          (gradientSamplerVec l0 r0 ζ_grad) (fun s ↦ seeds k s ω) t.1, seeds k t ω) ∈
          goodStep} := fun k ↦
      measureReal_psgdOracle_stepTime_union_bound Metric.isClosed_closedBall (convex_closedBall _ _)
        κ η (Metric.mem_closedBall_self hrad_nn) hG_m (hindep_steps k) (hseeds_m k) (hseeds_law k)
        hgoodStep_m hstep_prob
    have hbad_step_all : P.real {ω | ∃ (k : Fin K) (t : Fin T),
        (psgdOracleIterates (projectionBall w0 Λ' ρ' α) κ w0
          (gradientSamplerVec l0 r0 ζ_grad) (fun s ↦ seeds k s ω) t.1, seeds k t ω) ∉
          goodStep} ≤ δ_psgd / 2 := by
      have hun : {ω | ∃ (k : Fin K) (t : Fin T),
          (psgdOracleIterates (projectionBall w0 Λ' ρ' α) κ w0
            (gradientSamplerVec l0 r0 ζ_grad) (fun s ↦ seeds k s ω) t.1, seeds k t ω) ∉
            goodStep} =
          ⋃ k ∈ (Finset.univ : Finset (Fin K)),
            {ω | ∃ t : Fin T, (psgdOracleIterates (projectionBall w0 Λ' ρ' α) κ w0
              (gradientSamplerVec l0 r0 ζ_grad) (fun s ↦ seeds k s ω) t.1, seeds k t ω) ∉
              goodStep} := by ext ω; simp
      rw [hun]
      have hbad_k : ∀ k : Fin K, P.real {ω | ∃ t : Fin T,
          (psgdOracleIterates (projectionBall w0 Λ' ρ' α) κ w0
            (gradientSamplerVec l0 r0 ζ_grad) (fun s ↦ seeds k s ω) t.1, seeds k t ω) ∉
            goodStep} ≤ (T : ℝ) * η := fun k ↦ by
        have hsk_m : MeasurableSet {ω | ∀ t : Fin T,
            (psgdOracleIterates (projectionBall w0 Λ' ρ' α) κ w0
              (gradientSamplerVec l0 r0 ζ_grad) (fun s ↦ seeds k s ω) t.1, seeds k t ω) ∈
              goodStep} := by
          rw [Set.ofPred_forall]
          refine MeasurableSet.iInter fun t ↦ hgoodStep_m.preimage (Measurable.prodMk ?_
            (hseeds_m k t))
          let q_fn : Ω → Euc d × (Fin kS → ℝ) × (Fin kS → ℝ) ×
              (Fin T → GradientSamplerSeed d) := fun ω ↦ (w0, l0, r0, fun s ↦ seeds k s ω)
          have hq_m : Measurable q_fn := measurable_const.prodMk (measurable_const.prodMk
            (measurable_const.prodMk (measurable_pi_iff.mpr fun s ↦ hseeds_m k s)))
          have hbase := measurable_psgdOracleIterates_joint d kS T hrad_nn κ ζ_grad t.1
          simpa only [q_fn, Function.comp_def, ← projectionBall_def] using hbase.comp hq_m
        have hcomp := measureReal_le_one_sub_of_disjoint (P := P) hsk_m
          (A := {ω | ∃ t : Fin T, (psgdOracleIterates (projectionBall w0 Λ' ρ' α) κ w0
            (gradientSamplerVec l0 r0 ζ_grad) (fun s ↦ seeds k s ω) t.1, seeds k t ω) ∉
            goodStep})
          fun ω h1 ⟨t, ht⟩ ↦ ht (h1 t)
        linarith only [hcomp, hstep_run k]
      have hsum_eq : (K : ℝ) * ((T : ℝ) * η) = δ_psgd / 2 := by
        dsimp [η]; field_simp [show (K : ℝ) ≠ 0 by positivity, show (T : ℝ) ≠ 0 by positivity]
      exact (measureReal_biUnion_finset_le _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ hbad_k k).trans (by simp [hsum_eq]))
    let est : Ω → Euc d := fun ω ↦ majorityBallSelect (ζ / 2) fun k ↦
      psgdOraclePostAvg (projectionBall w0 Λ' ρ' α) κ w0
        (gradientSamplerVec l0 r0 ζ_grad) (fun t ↦ seeds k t ω)
    have hbad_acc : P.real {ω | ζ < ‖est ω - wStar‖} ≤ δ_psgd / 2 := by
      have hsub_acc : {ω | ‖est ω - wMin‖ ≤ ζ / 2} ⊆ {ω | ‖est ω - wStar‖ ≤ ζ} :=
        fun ω hω ↦ by
          have htri := norm_sub_le_norm_sub_add_norm_sub (est ω) wMin wStar
          rw [norm_sub_rev wMin wStar] at htri
          change ‖est ω - wMin‖ ≤ ζ / 2 at hω
          change ‖est ω - wStar‖ ≤ ζ
          linarith only [hω, htri, hwMin_dist]
      have hgood_acc : 1 - δ_psgd / 2 ≤ P.real {ω | ‖est ω - wStar‖ ≤ ζ} :=
        hpsgd_acc.trans (measureReal_mono hsub_acc (measure_ne_top _ _))
      have hm_est : Measurable est := by
        let q_fn : Ω → Euc d × (Fin kS → ℝ) × (Fin kS → ℝ) ×
            (Fin K → Fin T → GradientSamplerSeed d) :=
          fun ω ↦ (w0, l0, r0, fun k t ↦ seeds k t ω)
        have hq_m : Measurable q_fn := measurable_const.prodMk (measurable_const.prodMk
          (measurable_const.prodMk
            (measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun t ↦ hseeds_m k t)))
        have hbase := measurable_boostedPSGD_joint d kS K T hrad_nn κ ζ_grad (ζ / 2)
        simpa only [q_fn, Function.comp_def, ← projectionBall_def] using hbase.comp hq_m
      have hgood_acc_m : MeasurableSet {ω | ‖est ω - wStar‖ ≤ ζ} :=
        measurableSet_le (hm_est.sub measurable_const).norm measurable_const
      have hcomp := measureReal_le_one_sub_of_disjoint (P := P) hgood_acc_m
        (A := {ω | ζ < ‖est ω - wStar‖}) (fun ω h1 h2 ↦ lt_irrefl ζ (lt_of_lt_of_le h2 h1))
      linarith only [hcomp, hgood_acc]
    have hmap_eq : (P.map Y).real {b | ((w0, l0, r0), b) ∈ Good} =
        P.real {ω | ((w0, l0, r0), Y ω) ∈ Good} := by
      have hsec_m : MeasurableSet {b : β_t | ((w0, l0, r0), b) ∈ Good} :=
        hGood_m.preimage (measurable_const.prodMk measurable_id)
      rw [Measure.real, Measure.real, Measure.map_apply hY_m hsec_m]; rfl
    rw [hmap_eq]
    have hcomp_all := one_le_measureReal_add_of_union_univ (P := P)
      {ω | ((w0, l0, r0), Y ω) ∈ Good}
      ({ω | ζ < ‖est ω - wStar‖} ∪
        {ω | ∃ (k : Fin K) (t : Fin T),
          (psgdOracleIterates (projectionBall w0 Λ' ρ' α) κ w0
            (gradientSamplerVec l0 r0 ζ_grad) (fun s ↦ seeds k s ω) t.1, seeds k t ω) ∉
            goodStep})
      fun ω ↦ by
        by_cases h1 : ‖est ω - wStar‖ ≤ ζ
        · by_cases h2 : ∀ (k : Fin K) (t : Fin T), (psgdOracleIterates (projectionBall w0 Λ' ρ' α)
              κ w0 (gradientSamplerVec l0 r0 ζ_grad) (fun s ↦ seeds k s ω) t.1, seeds k t ω) ∈
              goodStep
          · exact Or.inl ⟨h1, fun k t ↦ h2 k t⟩
          · exact Or.inr (Or.inr (by push Not at h2; exact h2))
        · exact Or.inr (Or.inl (lt_of_not_ge h1))
    have hun_bad : P.real ({ω | ζ < ‖est ω - wStar‖} ∪
        {ω | ∃ (k : Fin K) (t : Fin T),
          (psgdOracleIterates (projectionBall w0 Λ' ρ' α) κ w0
            (gradientSamplerVec l0 r0 ζ_grad) (fun s ↦ seeds k s ω) t.1, seeds k t ω) ∉
            goodStep}) ≤ δ_psgd :=
      (measureReal_union_le _ _).trans (by linarith only [hbad_acc, hbad_step_all])
    linarith only [hcomp_all, hun_bad]
  exact measureReal_indepFun_good_ge hX_m hY_m h_indep_init_seeds hGood_m hGA_m
    hδ_init0 hδ_psgd0.le hδ_psgd1.le hGA_prob hprobB

end SharedPSGDCore

end Papers.arxiv_2602_12534

end
