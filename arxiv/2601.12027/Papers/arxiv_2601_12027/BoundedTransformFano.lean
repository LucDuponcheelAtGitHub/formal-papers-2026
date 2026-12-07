module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Tobias J. Oechtering,
   Mikael Skoglund, "Generalizing the Fano inequality further", arXiv:2601.12027 (v1),
   https://arxiv.org/abs/2601.12027. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_12027.Defs

import Papers.arxiv_2601_12027.InteractiveFano

/-!
# Generalized Interactive Fano Inequality for Bounded Loss Transforms

This module formalizes the generalized interactive Fano inequality for arbitrary `[0, 1]`-valued
measurable transforms of the loss via randomized one-bit statistics under the Polyanskiy–Wu Csiszár
$f$-divergence `csiszarFDiv`, together with its two-sided sublevel interval characterization,
randomized indicator recovery almost-everywhere identity, one-sided calibrated threshold infimum
corollaries, and recovery of the quantile Fano bound.

## Main declarations

* `Papers.arxiv_2601_12027.generalized_interactive_fano_binaryFDiv`,
  `Papers.arxiv_2601_12027.generalized_interactive_fano_binaryFDiv_kernel`: Bernoulli
  $f$-divergence upper bound
  `csiszarBinaryFDiv f (transformProb ...) (benchmarkTransformProb ...) ≤ B`.
* `Papers.arxiv_2601_12027.generalized_interactive_fano`,
  `Papers.arxiv_2601_12027.generalized_interactive_fano_kernel`,
  `Papers.arxiv_2601_12027.generalized_interactive_fano_Icc`: two-sided sublevel interval
  containment in `[csiszarBinaryFDivSublevelInf f B b, csiszarBinaryFDivSublevelSup f B b]` and
  affine rescaling for `[a, b]`-valued transforms.
* `Papers.arxiv_2601_12027.randomized_indicator_ae_eq`: almost-sure equivalence of the
  randomized one-bit statistic `1{U ≤ 1{L < Δ}}` with the hard indicator `1{L < Δ}` for
  `U ~ Unif[0, 1]`.
* `Papers.arxiv_2601_12027.boundedTransform_fano_calibrated_pointwise`,
  `Papers.arxiv_2601_12027.boundedTransform_fano_calibrated`,
  `Papers.arxiv_2601_12027.boundedTransform_fano_calibrated_kernel`,
  `Papers.arxiv_2601_12027.boundedTransform_fano_calibrated_nonneg`,
  `Papers.arxiv_2601_12027.boundedTransform_fano_calibrated_nonneg_kernel`,
  `Papers.arxiv_2601_12027.boundedTransform_fano_calibrated_of_nonempty`,
  `Papers.arxiv_2601_12027.boundedTransform_fano_calibrated_kernel_of_nonempty`:
  one-sided calibrated threshold bounds and infimum corollaries.
* `Papers.arxiv_2601_12027.interactive_quantile_fano_of_boundedTransform`,
  `Papers.arxiv_2601_12027.interactive_quantile_fano_sSup_of_boundedTransform`: direct recovery
  of the pointwise and supremum interactive quantile Fano inequalities from the bounded-transform
  corollary.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2601.12027v1`, Section 6,
  Theorem 2, Corollary 1, and Remarks 3–5 on indicator recovery and quantile recovery).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2601_12027/Errata.lean` for a proof-step
note on endpoint continuity of `a ↦ D_f(Bern(a) ‖ Bern(b))`.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2601_12027

section GeneralizedInteractiveFano

private lemma isProbabilityMeasure_unitUniform :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

private lemma integral_ite_le_unitUniform {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (∫ u : ℝ, (if u ≤ z then (1 : ℝ) else 0) ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) = z := by
  have hind : (fun u : ℝ ↦ if u ≤ z then (1 : ℝ) else 0) =
      (Set.Iic z).indicator (fun _ ↦ (1 : ℝ)) := by
    ext u
    simp [Set.indicator_apply]
  rw [hind, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real_def, Measure.restrict_apply measurableSet_Iic]
  have hinter : Set.Iic z ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) z := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨huz, h0u, _⟩ ↦ ⟨h0u, huz⟩, fun ⟨h0u, huz⟩ ↦ ⟨huz, h0u, huz.trans hz.2⟩⟩
  rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hz.1]

private lemma map_randomizedBit_eq_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {g : Ω → ℝ} (hgm : Measurable g) (hgb : ∀ ω, g ω ∈ Set.Icc (0 : ℝ) 1) :
    let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let Φ : Ω × ℝ → Bool := fun x ↦ if x.2 ≤ g x.1 then true else false
    (P.prod ν).map Φ =
      bernoulliMeasure true false
        ⟨∫ ω, g ω ∂P, integral_mem_Icc_of_mem_Icc P hgm.aestronglyMeasurable hgb⟩ := by
  intro ν Φ
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_unitUniform
  have hs : MeasurableSet {x : Ω × ℝ | x.2 ≤ g x.1} :=
    measurableSet_le measurable_snd (hgm.comp measurable_fst)
  have hΦ : Measurable Φ := Measurable.ite hs measurable_const measurable_const
  have hmap_prob : IsProbabilityMeasure ((P.prod ν).map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance
  let q : unitInterval :=
    ⟨∫ ω, g ω ∂P, integral_mem_Icc_of_mem_Icc P hgm.aestronglyMeasurable hgb⟩
  have htrue : ((P.prod ν).map Φ) {true} = bernoulliMeasure true false q {true} := by
    have hpre : Φ ⁻¹' {true} = {x : Ω × ℝ | x.2 ≤ g x.1} := by
      ext x
      simp [Φ]
    have hreal : ((P.prod ν).map Φ).real {true} = (q : ℝ) := by
      rw [Measure.real_def, Measure.map_apply hΦ (measurableSet_singleton true), hpre,
        ← Measure.real_def, ← integral_indicator_one hs]
      have hcongr : (fun x : Ω × ℝ ↦
          ({y : Ω × ℝ | y.2 ≤ g y.1}).indicator (1 : Ω × ℝ → ℝ) x) =
          fun x : Ω × ℝ ↦ if x.2 ≤ g x.1 then (1 : ℝ) else 0 := by
        ext x
        simp [Set.indicator_apply]
      rw [hcongr]
      have hint : Integrable (fun x : Ω × ℝ ↦ if x.2 ≤ g x.1 then (1 : ℝ) else 0)
          (P.prod ν) := by
        refine Integrable.of_bound
          (Measurable.ite hs measurable_const measurable_const).aestronglyMeasurable 1
          (ae_of_all _ fun x ↦ ?_)
        split_ifs <;> norm_num
      rw [integral_prod _ hint]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      exact integral_ite_le_unitUniform (hgb ω)
    rw [← ofReal_measureReal, hreal,
      bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp),
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  cases b
  · have hfalse : ({false} : Set Bool) = ({true} : Set Bool)ᶜ := by
      ext x
      cases x <;> simp
    rw [hfalse, prob_compl_eq_one_sub (measurableSet_singleton true),
      prob_compl_eq_one_sub (measurableSet_singleton true), htrue]
  · exact htrue

/-- **Generalized interactive Fano inequality (Bernoulli divergence form)**: for any convex
`f : ℝ → ℝ` on `(0, ∞)` with `f 1 = 0` and any measurable `[0, 1]`-valued transform `φ`, the
binary $f$-divergence between `transformProb μ κ L φ hφb` and `benchmarkTransformProb μ Q L φ hφb`
is at most `csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q)`. -/
theorem generalized_interactive_fano_binaryFDiv {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφb : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1) :
    csiszarBinaryFDiv f (transformProb μ κ L hL φ hφm hφb)
        (benchmarkTransformProb μ Q L hL φ hφm hφb) ≤
      csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν : IsProbabilityMeasure ν := isProbabilityMeasure_unitUniform
  let Φ : (ℳ × 𝒳) × ℝ → Bool := fun x ↦ if x.2 ≤ φ (L x.1) then true else false
  have hΦ : Measurable Φ :=
    Measurable.ite (measurableSet_le measurable_snd (hφm.comp (hL.comp measurable_fst)))
      measurable_const measurable_const
  have hmapP : ((μ ⊗ₘ κ).prod ν).map Φ =
      bernoulliMeasure true false (transformProb μ κ L hL φ hφm hφb) := by
    simpa [transformProb_def, transformExpectation_def, ν, Φ] using
      map_randomizedBit_eq_bernoulli (μ ⊗ₘ κ) (hφm.comp hL) (fun p ↦ hφb (L p))
  have hmapQ : ((μ.prod Q).prod ν).map Φ =
      bernoulliMeasure true false (benchmarkTransformProb μ Q L hL φ hφm hφb) := by
    simpa [benchmarkTransformProb_def, benchmarkTransformExpectation_def, ν, Φ] using
      map_randomizedBit_eq_bernoulli (μ.prod Q) (hφm.comp hL) (fun p ↦ hφb (L p))
  rw [csiszarBinaryFDiv_def, ← hmapP, ← hmapQ]
  exact randomized_map_fDiv_le hf hf1 (μ ⊗ₘ κ) (μ.prod Q) ν hΦ

/-- **Generalized interactive Fano inequality (Bernoulli divergence, kernel-integral form)**:
on arbitrary measurable spaces, the binary $f$-divergence between
`transformProb μ κ L hL φ hφm hφb` and `benchmarkTransformProb μ Q L hL φ hφm hφb` is at most
`∫⁻ m, csiszarFDiv f (κ m) Q ∂μ`. -/
theorem generalized_interactive_fano_binaryFDiv_kernel {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφb : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1) :
    csiszarBinaryFDiv f (transformProb μ κ L hL φ hφm hφb)
        (benchmarkTransformProb μ Q L hL φ hφm hφb) ≤
      ∫⁻ m, csiszarFDiv f (κ m) Q ∂μ :=
  (generalized_interactive_fano_binaryFDiv hf hf1 μ κ Q L hL φ hφm hφb).trans
    (csiszarFDiv_compProd_prod_le hf hf1 μ κ Q)

/-- **Generalized interactive Fano inequality (two-sided sublevel interval)**: for any convex
`f : ℝ → ℝ` on `(0, ∞)` with `f 1 = 0` and any measurable `[0, 1]`-valued transform `φ`, the
prior-predictive transformed expectation `transformProb μ κ L hL φ hφm hφb` lies in the closed
sublevel interval `[csiszarBinaryFDivSublevelInf f B b, csiszarBinaryFDivSublevelSup f B b]`
where `B = csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q)` and
`b = benchmarkTransformProb μ Q L hL φ hφm hφb`. -/
theorem generalized_interactive_fano {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφb : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1) :
    (transformProb μ κ L hL φ hφm hφb : ℝ) ∈
      Set.Icc
        (csiszarBinaryFDivSublevelInf f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q))
          (benchmarkTransformProb μ Q L hL φ hφm hφb))
        (csiszarBinaryFDivSublevelSup f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q))
          (benchmarkTransformProb μ Q L hL φ hφm hφb)) :=
  (mem_Icc_csiszarBinaryFDivSublevel_iff hf hf1 _ _ _).mpr
    (generalized_interactive_fano_binaryFDiv hf hf1 μ κ Q L hL φ hφm hφb)

/-- **Generalized interactive Fano inequality (two-sided sublevel interval, kernel-integral form)**:
on arbitrary measurable spaces, `transformProb μ κ L hL φ hφm hφb` lies in
`[csiszarBinaryFDivSublevelInf f B b, csiszarBinaryFDivSublevelSup f B b]` where
`B = ∫⁻ m, csiszarFDiv f (κ m) Q ∂μ` and `b = benchmarkTransformProb μ Q L hL φ hφm hφb`. -/
theorem generalized_interactive_fano_kernel {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφb : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1) :
    (transformProb μ κ L hL φ hφm hφb : ℝ) ∈
      Set.Icc
        (csiszarBinaryFDivSublevelInf f (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ)
          (benchmarkTransformProb μ Q L hL φ hφm hφb))
        (csiszarBinaryFDivSublevelSup f (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ)
          (benchmarkTransformProb μ Q L hL φ hφm hφb)) :=
  (mem_Icc_csiszarBinaryFDivSublevel_iff hf hf1 _ _ _).mpr
    (generalized_interactive_fano_binaryFDiv_kernel hf hf1 μ κ Q L hL φ hφm hφb)

/-- **Generalized interactive Fano inequality for `[a, b]`-valued transforms**: for `a < b` and any
measurable `φ : ℝ → ℝ` taking values in `Set.Icc a b`, affine rescaling to `[0, 1]` bounds
`transformExpectation μ κ L φ` within the rescaled `csiszarFDiv` sublevel interval. -/
theorem generalized_interactive_fano_Icc {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    {a b : ℝ} (hab : a < b)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφb : ∀ r, φ r ∈ Set.Icc a b) :
    transformExpectation μ κ L φ ∈
      Set.Icc
        (a + (b - a) * csiszarBinaryFDivSublevelInf f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q))
          (benchmarkTransformProb μ Q L hL (fun r ↦ (φ r - a) / (b - a))
            ((hφm.sub measurable_const).div_const (b - a))
            (affineRescale_mem_Icc hab hφb)))
        (a + (b - a) * csiszarBinaryFDivSublevelSup f (csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q))
          (benchmarkTransformProb μ Q L hL (fun r ↦ (φ r - a) / (b - a))
            ((hφm.sub measurable_const).div_const (b - a))
            (affineRescale_mem_Icc hab hφb))) := by
  let ψ : ℝ → ℝ := fun r ↦ (φ r - a) / (b - a)
  have hψm : Measurable ψ := (hφm.sub measurable_const).div_const (b - a)
  have hψb : ∀ r, ψ r ∈ Set.Icc (0 : ℝ) 1 := affineRescale_mem_Icc hab hφb
  have hba : 0 < b - a := sub_pos.mpr hab
  have hφ_int : Integrable (fun p ↦ φ (L p)) (μ ⊗ₘ κ) := by
    refine Integrable.of_bound (hφm.comp hL).aestronglyMeasurable (|a| + |b|)
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le a, (hφb (L p)).1, abs_nonneg b],
      by linarith [le_abs_self b, (hφb (L p)).2, abs_nonneg a]⟩
  have hexp : (transformProb μ κ L hL ψ hψm hψb : ℝ) =
      (transformExpectation μ κ L φ - a) / (b - a) := by
    rw [coe_transformProb, transformExpectation_def, transformExpectation_def]
    dsimp [ψ]
    rw [integral_div, integral_sub hφ_int (integrable_const a), integral_const,
      probReal_univ, one_smul]
  obtain ⟨hlo, hhi⟩ := generalized_interactive_fano hf hf1 μ κ Q L hL ψ hψm hψb
  rw [hexp, le_div_iff₀ hba] at hlo
  rw [hexp, div_le_iff₀ hba] at hhi
  exact ⟨by linarith, by linarith⟩

end GeneralizedInteractiveFano

section IndicatorRecoveryAndCalibratedCorollaries

/-- **Indicator recovery**: when `φ l = if l < Δ then 1 else 0` and `U ~ Unif[0, 1]` is
independent of `(M, X) ~ P`, the randomized bit `if U ≤ φ (L (M, X)) then true else false`
agrees `(P.prod Unif[0, 1])`-almost surely with the hard indicator `L (M, X) < Δ`. -/
theorem randomized_indicator_ae_eq {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    (P : Measure (ℳ × 𝒳))
    (L : ℳ × 𝒳 → ℝ) (Δ : ℝ) :
    (fun x : (ℳ × 𝒳) × ℝ ↦
        if x.2 ≤ (if L x.1 < Δ then (1 : ℝ) else 0) then true else false) =ᵐ[
      P.prod (volume.restrict (Set.Icc (0 : ℝ) 1))]
      fun x : (ℳ × 𝒳) × ℝ ↦ if L x.1 < Δ then true else false := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hmem : ∀ᵐ u ∂ν, u ∈ Set.Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hne0 : ∀ᵐ u ∂ν, u ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, Decidable.not_not]
    exact le_antisymm
      ((Measure.restrict_le_self (s := Set.Icc (0 : ℝ) 1) {0}).trans_eq Real.volume_singleton)
      bot_le
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (hmem.and hne0)] with x ⟨⟨hu0, hu1⟩, hne⟩
  have hu_pos : 0 < x.2 := lt_of_le_of_ne hu0 hne.symm
  by_cases hL : L x.1 < Δ
  · simp [hL, hu1]
  · simp [hL, hu_pos]

/-- **Pointwise calibrated bounded-transform Fano bound**: if
`csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) <
  csiszarThresholdFDiv f θ (benchmarkTransformProb μ Q L hL φ hφm hφb)`, then
`(transformProb μ κ L hL φ hφm hφb : ℝ) ≤ (θ : ℝ)`. -/
theorem boundedTransform_fano_calibrated_pointwise {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφb : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1)
    (θ : unitInterval)
    (hlt : csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) <
      csiszarThresholdFDiv f θ (benchmarkTransformProb μ Q L hL φ hφm hφb)) :
    (transformProb μ κ L hL φ hφm hφb : ℝ) ≤ (θ : ℝ) :=
  le_of_csiszarBinaryFDiv_le_of_lt_csiszarThresholdFDiv hf hf1
    (generalized_interactive_fano_binaryFDiv hf hf1 μ κ Q L hL φ hφm hφb) hlt

/-- **Pointwise calibrated bounded-transform Fano bound (kernel-integral form)**: on arbitrary
measurable spaces, if
`(∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) <
  csiszarThresholdFDiv f θ (benchmarkTransformProb μ Q L hL φ hφm hφb)`, then
`(transformProb μ κ L hL φ hφm hφb : ℝ) ≤ (θ : ℝ)`. -/
theorem boundedTransform_fano_calibrated_kernel_pointwise {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφb : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1)
    (θ : unitInterval)
    (hlt : (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) <
      csiszarThresholdFDiv f θ (benchmarkTransformProb μ Q L hL φ hφm hφb)) :
    (transformProb μ κ L hL φ hφm hφb : ℝ) ≤ (θ : ℝ) :=
  boundedTransform_fano_calibrated_pointwise hf hf1 μ κ Q L hL φ hφm hφb θ
    (lt_of_le_of_lt (csiszarFDiv_compProd_prod_le hf hf1 μ κ Q) hlt)

/-- **One-sided calibrated bounded-transform Fano bound**: `(transformProb μ κ L hL φ hφm hφb : ℝ)`
is bounded above by the `[0, 1]`-infimum of all `θ ∈ [0, 1]` for which some reference `Q` satisfies
`csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) <
  csiszarThresholdFDiv f θ (benchmarkTransformProb μ Q L hL φ hφm hφb)`. -/
theorem boundedTransform_fano_calibrated {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφb : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1) :
    (transformProb μ κ L hL φ hφm hφb : ℝ) ≤
      sInf (insert (1 : ℝ) {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1,
        ∃ (Q : Measure 𝒳) (_ : IsProbabilityMeasure Q),
          csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) <
            csiszarThresholdFDiv f ⟨x, hx⟩ (benchmarkTransformProb μ Q L hL φ hφm hφb)}) := by
  refine le_csInf ⟨1, Set.mem_insert _ _⟩ ?_
  rintro x (rfl | ⟨hx, Q, _, hlt⟩)
  · exact (transformProb μ κ L hL φ hφm hφb).2.2
  · exact boundedTransform_fano_calibrated_pointwise hf hf1 μ κ Q L hL φ hφm hφb ⟨x, hx⟩ hlt

/-- **One-sided calibrated bounded-transform Fano bound (kernel-integral form)**: on arbitrary
measurable spaces, `(transformProb μ κ L hL φ hφm hφb : ℝ)` is bounded above by the `[0, 1]`-infimum
of all `θ ∈ [0, 1]` for which some reference `Q` satisfies
`(∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) <
  csiszarThresholdFDiv f θ (benchmarkTransformProb μ Q L hL φ hφm hφb)`. -/
theorem boundedTransform_fano_calibrated_kernel {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφb : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1) :
    (transformProb μ κ L hL φ hφm hφb : ℝ) ≤
      sInf (insert (1 : ℝ) {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1,
        ∃ (Q : Measure 𝒳) (_ : IsProbabilityMeasure Q),
          (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) <
            csiszarThresholdFDiv f ⟨x, hx⟩ (benchmarkTransformProb μ Q L hL φ hφm hφb)}) := by
  refine le_csInf ⟨1, Set.mem_insert _ _⟩ ?_
  rintro x (rfl | ⟨hx, Q, _, hlt⟩)
  · exact (transformProb μ κ L hL φ hφm hφb).2.2
  · exact boundedTransform_fano_calibrated_kernel_pointwise
      hf hf1 μ κ Q L hL φ hφm hφb ⟨x, hx⟩ hlt

/-- **One-sided calibrated bounded-transform Fano bound on nonempty threshold sets**: whenever the
admissible threshold set is nonempty, `(transformProb μ κ L hL φ hφm hφb : ℝ)` is bounded above by
its direct `sInf`. -/
theorem boundedTransform_fano_calibrated_of_nonempty {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφb : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1)
    (hne : {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1,
        ∃ (Q : Measure 𝒳) (_ : IsProbabilityMeasure Q),
          csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) <
            csiszarThresholdFDiv f ⟨x, hx⟩
              (benchmarkTransformProb μ Q L hL φ hφm hφb)}.Nonempty) :
    (transformProb μ κ L hL φ hφm hφb : ℝ) ≤
      sInf {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1,
        ∃ (Q : Measure 𝒳) (_ : IsProbabilityMeasure Q),
          csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) <
            csiszarThresholdFDiv f ⟨x, hx⟩ (benchmarkTransformProb μ Q L hL φ hφm hφb)} := by
  refine le_csInf hne ?_
  rintro x ⟨hx, Q, _, hlt⟩
  exact boundedTransform_fano_calibrated_pointwise hf hf1 μ κ Q L hL φ hφm hφb ⟨x, hx⟩ hlt

/-- **One-sided calibrated bounded-transform Fano bound on nonempty threshold sets (kernel-integral
form)**: on arbitrary measurable spaces, whenever the admissible threshold set is nonempty,
`(transformProb μ κ L hL φ hφm hφb : ℝ)` is bounded above by its direct `sInf`. -/
theorem boundedTransform_fano_calibrated_kernel_of_nonempty {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφb : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1)
    (hne : {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1,
        ∃ (Q : Measure 𝒳) (_ : IsProbabilityMeasure Q),
          (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) <
            csiszarThresholdFDiv f ⟨x, hx⟩
              (benchmarkTransformProb μ Q L hL φ hφm hφb)}.Nonempty) :
    (transformProb μ κ L hL φ hφm hφb : ℝ) ≤
      sInf {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1,
        ∃ (Q : Measure 𝒳) (_ : IsProbabilityMeasure Q),
          (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) <
            csiszarThresholdFDiv f ⟨x, hx⟩ (benchmarkTransformProb μ Q L hL φ hφm hφb)} := by
  refine le_csInf hne ?_
  rintro x ⟨hx, Q, _, hlt⟩
  exact boundedTransform_fano_calibrated_kernel_pointwise
    hf hf1 μ κ Q L hL φ hφm hφb ⟨x, hx⟩ hlt

/-- **One-sided calibrated bounded-transform Fano bound for nonnegative losses**: for any
measurable nonnegative loss `L` and measurable `φ` mapping `[0, ∞)` into `[0, 1]`,
`transformExpectation μ κ L φ` is bounded above by the `[0, 1]`-infimum over all `θ ∈ [0, 1]` and
`Q` with `csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) < csiszarThresholdFDiv f θ ρ_{φ, Q}`. -/
theorem boundedTransform_fano_calibrated_nonneg {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L) (hL_nn : ∀ p, 0 ≤ L p)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφb : ∀ r ≥ 0, φ r ∈ Set.Icc (0 : ℝ) 1) :
    transformExpectation μ κ L φ ≤
      sInf (insert (1 : ℝ) {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1,
        ∃ (Q : Measure 𝒳) (_ : IsProbabilityMeasure Q),
          csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) <
            csiszarThresholdFDiv f ⟨x, hx⟩
              ⟨benchmarkTransformExpectation μ Q L φ,
                benchmarkTransformExpectation_mem_Icc_of_mem μ Q L hL hφm
                  fun p ↦ hφb (L p) (hL_nn p)⟩}) := by
  let φ₀ : ℝ → ℝ := fun r ↦ φ (max r 0)
  have hφ₀m : Measurable φ₀ := hφm.comp (measurable_id.max measurable_const)
  have hφ₀b : ∀ r, φ₀ r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦ hφb (max r 0) (le_max_right r 0)
  have hpt : ∀ p, φ₀ (L p) = φ (L p) := fun p ↦ by
    dsimp [φ₀]
    rw [max_eq_left (hL_nn p)]
  have hexp : transformExpectation μ κ L φ = (transformProb μ κ L hL φ₀ hφ₀m hφ₀b : ℝ) := by
    rw [coe_transformProb, transformExpectation_def, transformExpectation_def]
    simp_rw [hpt]
  have hbench : ∀ (Q : Measure 𝒳) [IsProbabilityMeasure Q],
      benchmarkTransformProb μ Q L hL φ₀ hφ₀m hφ₀b =
        ⟨benchmarkTransformExpectation μ Q L φ,
          benchmarkTransformExpectation_mem_Icc_of_mem μ Q L hL hφm
            fun p ↦ hφb (L p) (hL_nn p)⟩ := fun Q _ ↦ by
    ext
    simp only [coe_benchmarkTransformProb, benchmarkTransformExpectation_def]
    simp_rw [hpt]
  rw [hexp]
  refine (boundedTransform_fano_calibrated hf hf1 μ κ L hL φ₀ hφ₀m hφ₀b).trans_eq ?_
  congr 2
  ext x
  refine exists_congr fun hx ↦ exists_congr fun Q ↦ exists_congr fun hQ ↦ ?_
  rw [hbench Q]

/-- **One-sided calibrated bounded-transform Fano bound for nonnegative losses (kernel-integral
form)**: on arbitrary measurable spaces, for any measurable nonnegative loss `L` and measurable `φ`
mapping `[0, ∞)` into `[0, 1]`, `transformExpectation μ κ L φ` is bounded above by the
`[0, 1]`-infimum over all `θ ∈ [0, 1]` and `Q` with
`(∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) < csiszarThresholdFDiv f θ ρ_{φ, Q}`. -/
theorem boundedTransform_fano_calibrated_nonneg_kernel {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L) (hL_nn : ∀ p, 0 ≤ L p)
    (φ : ℝ → ℝ) (hφm : Measurable φ) (hφb : ∀ r ≥ 0, φ r ∈ Set.Icc (0 : ℝ) 1) :
    transformExpectation μ κ L φ ≤
      sInf (insert (1 : ℝ) {x : ℝ | ∃ hx : x ∈ Set.Icc (0 : ℝ) 1,
        ∃ (Q : Measure 𝒳) (_ : IsProbabilityMeasure Q),
          (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) <
            csiszarThresholdFDiv f ⟨x, hx⟩
              ⟨benchmarkTransformExpectation μ Q L φ,
                benchmarkTransformExpectation_mem_Icc_of_mem μ Q L hL hφm
                  fun p ↦ hφb (L p) (hL_nn p)⟩}) := by
  let φ₀ : ℝ → ℝ := fun r ↦ φ (max r 0)
  have hφ₀m : Measurable φ₀ := hφm.comp (measurable_id.max measurable_const)
  have hφ₀b : ∀ r, φ₀ r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦ hφb (max r 0) (le_max_right r 0)
  have hpt : ∀ p, φ₀ (L p) = φ (L p) := fun p ↦ by
    dsimp [φ₀]
    rw [max_eq_left (hL_nn p)]
  have hexp : transformExpectation μ κ L φ = (transformProb μ κ L hL φ₀ hφ₀m hφ₀b : ℝ) := by
    rw [coe_transformProb, transformExpectation_def, transformExpectation_def]
    simp_rw [hpt]
  have hbench : ∀ (Q : Measure 𝒳) [IsProbabilityMeasure Q],
      benchmarkTransformProb μ Q L hL φ₀ hφ₀m hφ₀b =
        ⟨benchmarkTransformExpectation μ Q L φ,
          benchmarkTransformExpectation_mem_Icc_of_mem μ Q L hL hφm
            fun p ↦ hφb (L p) (hL_nn p)⟩ := fun Q _ ↦ by
    ext
    simp only [coe_benchmarkTransformProb, benchmarkTransformExpectation_def]
    simp_rw [hpt]
  rw [hexp]
  refine le_csInf ⟨1, Set.mem_insert _ _⟩ ?_
  rintro x (rfl | ⟨hx, Q, _, hlt⟩)
  · exact (transformProb μ κ L hL φ₀ hφ₀m hφ₀b).2.2
  · rw [← hbench Q] at hlt
    exact boundedTransform_fano_calibrated_kernel_pointwise
      hf hf1 μ κ Q L hL φ₀ hφ₀m hφ₀b ⟨x, hx⟩ hlt

/-- **Recovery of the interactive quantile Fano inequality**: specializing the calibrated
bounded-transform bound to the sub-threshold indicator `l ↦ if l < Δ then 1 else 0` and
`θ = 1 - δ` recovers the non-strict interactive quantile Fano tail lower bound. -/
theorem interactive_quantile_fano_of_boundedTransform {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L) (Δ : ℝ) (δ : unitInterval)
    (hlt : csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) <
      csiszarThresholdFDiv f (unitInterval.symm δ) (quantileSuccessProb μ Q L Δ)) :
    (δ : ℝ) ≤ (μ ⊗ₘ κ).real {p | Δ ≤ L p} := by
  let φ : ℝ → ℝ := fun l ↦ if l < Δ then 1 else 0
  have hφm : Measurable φ := Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hφb : ∀ r, φ r ∈ Set.Icc (0 : ℝ) 1 := fun r ↦ by
    dsimp [φ]
    split_ifs <;> norm_num
  have hs : MeasurableSet {p : ℳ × 𝒳 | L p < Δ} := measurableSet_lt hL measurable_const
  have hint_eq (P : Measure (ℳ × 𝒳)) : ∫ p, φ (L p) ∂P = P.real {p | L p < Δ} := by
    have hcongr : (fun p : ℳ × 𝒳 ↦ φ (L p)) =
        ({p : ℳ × 𝒳 | L p < Δ}).indicator (1 : ℳ × 𝒳 → ℝ) := by
      ext p
      simp [φ, Set.indicator_apply]
    rw [hcongr, integral_indicator_one hs]
  have hb_eq : benchmarkTransformProb μ Q L hL φ hφm hφb = quantileSuccessProb μ Q L Δ := by
    ext
    rw [coe_benchmarkTransformProb, benchmarkTransformExpectation_def, hint_eq,
      coe_quantileSuccessProb]
  rw [← hb_eq] at hlt
  have hle := boundedTransform_fano_calibrated_pointwise
    hf hf1 μ κ Q L hL φ hφm hφb (unitInterval.symm δ) hlt
  rw [coe_transformProb, transformExpectation_def, hint_eq, unitInterval.coe_symm_eq] at hle
  have hcompl : {p : ℳ × 𝒳 | Δ ≤ L p} = {p : ℳ × 𝒳 | L p < Δ}ᶜ := by
    ext p
    simp [not_lt]
  rw [hcompl, measureReal_compl hs, probReal_univ]
  linarith

/-- **Recovery of the supremum interactive quantile Fano inequality**: taking `sSup` over all
admissible pairs `(Q, δ)` in `interactive_quantile_fano_of_boundedTransform` recovers the supremum
interactive quantile Fano tail lower bound. -/
theorem interactive_quantile_fano_sSup_of_boundedTransform {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L) (Δ : ℝ) :
    sSup {d : ℝ | ∃ hd : d ∈ Set.Icc (0 : ℝ) 1,
        ∃ (Q : Measure 𝒳) (_ : IsProbabilityMeasure Q),
          csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) <
            csiszarThresholdFDiv f (unitInterval.symm ⟨d, hd⟩)
              (quantileSuccessProb μ Q L Δ)} ≤
      (μ ⊗ₘ κ).real {p | Δ ≤ L p} := by
  set S : Set ℝ := {d : ℝ | ∃ hd : d ∈ Set.Icc (0 : ℝ) 1,
    ∃ (Q : Measure 𝒳) (_ : IsProbabilityMeasure Q),
      csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) <
        csiszarThresholdFDiv f (unitInterval.symm ⟨d, hd⟩) (quantileSuccessProb μ Q L Δ)}
  rcases S.eq_empty_or_nonempty with hS | hSne
  · rw [hS, Real.sSup_empty]
    exact measureReal_nonneg
  · refine csSup_le hSne ?_
    rintro d ⟨hd, Q, _, hlt⟩
    exact interactive_quantile_fano_of_boundedTransform hf hf1 μ κ Q L hL Δ ⟨d, hd⟩ hlt

end IndicatorRecoveryAndCalibratedCorollaries

end Papers.arxiv_2601_12027
