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

/-!
# Interactive Quantile Fano Inequality and Expected-Risk Corollary

This module formalizes the foundational data-processing, Bernoulli monotonicity, and interactive
quantile Fano results under the Polyanskiy–Wu Csiszár $f$-divergence `csiszarFDiv`:
randomized-kernel and randomized-pushforward $f$-divergence data processing
(`randomized_kernel_fDiv_le`, `randomized_map_fDiv_le`), Bernoulli $f$-divergence monotonicity and
antitonicity (`bernoulli_fDiv_monotoneOn`, `bernoulli_fDiv_antitoneOn`), the pointwise and
supremum interactive quantile Fano lower bounds (`interactive_quantile_fano`,
`interactive_quantile_fano_kernel`), and the Markov-inequality expected-risk lower bound
(`expected_risk_lower_of_interactive_quantile_fano`).

## Main declarations

* `Papers.arxiv_2601_12027.randomized_kernel_fDiv_le`,
  `Papers.arxiv_2601_12027.randomized_map_fDiv_le`: data-processing inequalities for randomized
  kernels and randomized pushforwards.
* `Papers.arxiv_2601_12027.bernoulli_fDiv_monotoneOn`,
  `Papers.arxiv_2601_12027.bernoulli_fDiv_antitoneOn`: monotonicity of
  `x ↦ csiszarBinaryFDiv f x y` on `[y, 1]` and antitonicity on `[0, y]`.
* `Papers.arxiv_2601_12027.interactive_quantile_fano_pointwise`,
  `Papers.arxiv_2601_12027.interactive_quantile_fano_kernel_pointwise`,
  `Papers.arxiv_2601_12027.interactive_quantile_fano`,
  `Papers.arxiv_2601_12027.interactive_quantile_fano_kernel`: pointwise and supremum interactive
  quantile Fano tail lower bounds.
* `Papers.arxiv_2601_12027.expected_risk_lower_of_interactive_quantile_fano`,
  `Papers.arxiv_2601_12027.expected_risk_lower_of_interactive_quantile_fano_kernel`:
  expected-risk lower bounds via Markov's inequality.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2601.12027v1`, Section 5,
  Lemma 1, Lemma 2, Theorem 1, and Remark 2 "From tail to expectation").

## Formalization Notes

None for Section 5.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2601_12027

section DataProcessingAndBernoulli

/-- **Data-processing inequality for randomized kernels**: pushing probability measures `P, Q`
through the Markov kernel `Kernel.randomized ν Φ hΦ` induced by an independent auxiliary
probability measure `ν` and measurable map `Φ : 𝒳 × 𝒰 → 𝒴` cannot increase `csiszarFDiv f`. -/
theorem randomized_kernel_fDiv_le {𝒳 𝒰 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace 𝒴]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (P Q : Measure 𝒳) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {Φ : 𝒳 × 𝒰 → 𝒴} (hΦ : Measurable Φ) :
    csiszarFDiv f (Kernel.randomized ν Φ hΦ ∘ₘ P) (Kernel.randomized ν Φ hΦ ∘ₘ Q) ≤
      csiszarFDiv f P Q :=
  csiszarFDiv_comp_right_le hf hf1 P Q (Kernel.randomized ν Φ hΦ)

/-- **Data-processing inequality for randomized maps**: pushing product probability measures
`P.prod ν` and `Q.prod ν` forward along a measurable map `Φ : 𝒳 × 𝒰 → 𝒴` cannot increase
`csiszarFDiv f`. -/
theorem randomized_map_fDiv_le {𝒳 𝒰 𝒴 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒰] [MeasurableSpace 𝒴]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (P Q : Measure 𝒳) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ν : Measure 𝒰) [IsProbabilityMeasure ν]
    {Φ : 𝒳 × 𝒰 → 𝒴} (hΦ : Measurable Φ) :
    csiszarFDiv f ((P.prod ν).map Φ) ((Q.prod ν).map Φ) ≤ csiszarFDiv f P Q :=
  (csiszarFDiv_map_le hf hf1 _ _ hΦ).trans_eq (csiszarFDiv_prod_right hf P Q ν)

/-- **Bernoulli monotonicity**: for fixed `y : unitInterval`, `x ↦ csiszarBinaryFDiv f x y` is
nondecreasing on `[y, 1]` whenever `f` is convex on `(0, ∞)` with `f 1 = 0`. -/
theorem bernoulli_fDiv_monotoneOn {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (y : unitInterval) :
    MonotoneOn (fun x ↦ csiszarBinaryFDiv f x y) (Set.Ici y) :=
  monotoneOn_csiszarBinaryFDiv_Ici hf hf1 y

/-- **Bernoulli antitonicity**: for fixed `y : unitInterval`, `x ↦ csiszarBinaryFDiv f x y` is
nonincreasing on `[0, y]` whenever `f` is convex on `(0, ∞)` with `f 1 = 0`. -/
theorem bernoulli_fDiv_antitoneOn {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0) (y : unitInterval) :
    AntitoneOn (fun x ↦ csiszarBinaryFDiv f x y) (Set.Iic y) :=
  antitoneOn_csiszarBinaryFDiv_Iic hf hf1 y

end DataProcessingAndBernoulli

section InteractiveQuantileFano

private lemma map_eventIndicator_eq_bernoulli {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {s : Set Ω} (hs : MeasurableSet s) :
    P.map (fun ω ↦ by classical exact if ω ∈ s then true else false) =
      bernoulliMeasure true false ⟨P.real s, ⟨measureReal_nonneg,
        (measureReal_mono (Set.subset_univ _) (measure_ne_top P Set.univ)).trans_eq
          probReal_univ⟩⟩ := by
  classical
  let S : Ω → Bool := fun ω ↦ if ω ∈ s then true else false
  let q : unitInterval := ⟨P.real s, ⟨measureReal_nonneg,
    (measureReal_mono (Set.subset_univ _) (measure_ne_top P Set.univ)).trans_eq
      probReal_univ⟩⟩
  have hS : Measurable S := Measurable.ite hs measurable_const measurable_const
  refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
  cases b
  · have hpre : S ⁻¹' {false} = sᶜ := by
      ext ω; simp [S]
    have hcompl_real : P.real sᶜ = 1 - P.real s := by
      rw [measureReal_compl hs, probReal_univ]
    rw [Measure.map_apply hS (measurableSet_singleton false), hpre, ← ofReal_measureReal,
      hcompl_real,
      bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl,
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  · have hpre : S ⁻¹' {true} = s := by
      ext ω; simp [S]
    rw [Measure.map_apply hS (measurableSet_singleton true), hpre, ← ofReal_measureReal,
      bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp),
      ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]

private lemma mul_meas_ge_le_integral_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → ℝ}
    (hg : Measurable g) (hg_nn : ∀ ω, 0 ≤ g ω) (hg_int : Integrable g P) (c : ℝ) :
    c * P.real {ω | c ≤ g ω} ≤ ∫ ω, g ω ∂P := by
  classical
  have hs : MeasurableSet {ω : Ω | c ≤ g ω} := measurableSet_le measurable_const hg
  have hle : ∀ ω, ({ω' : Ω | c ≤ g ω'}).indicator (fun _ ↦ c) ω ≤ g ω := fun ω ↦ by
    by_cases hω : ω ∈ {ω' : Ω | c ≤ g ω'}
    · simp only [Set.indicator_of_mem hω]; exact hω
    · simp only [Set.indicator_of_notMem hω]; exact hg_nn ω
  calc c * P.real {ω | c ≤ g ω}
      = ∫ ω, ({ω' : Ω | c ≤ g ω'}).indicator (fun _ ↦ c) ω ∂P := by
        rw [integral_indicator_const c hs, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω, g ω ∂P :=
        integral_mono ((integrable_const c).indicator hs) hg_int hle

/-- **Pointwise interactive quantile Fano inequality**: if the joint divergence
`csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q)` is strictly below
`csiszarThresholdFDiv f (1 - δ) (quantileSuccessProb μ Q L Δ)`, then the prior-predictive tail
probability `(μ ⊗ₘ κ).real {p | Δ ≤ L p}` strictly exceeds `δ`. -/
theorem interactive_quantile_fano_pointwise {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L) (Δ : ℝ) (δ : unitInterval)
    (hlt : csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) <
      csiszarThresholdFDiv f (unitInterval.symm δ) (quantileSuccessProb μ Q L Δ)) :
    (δ : ℝ) < (μ ⊗ₘ κ).real {p | Δ ≤ L p} := by
  classical
  let s : Set (ℳ × 𝒳) := {p | L p < Δ}
  have hs : MeasurableSet s := measurableSet_lt hL measurable_const
  let S : ℳ × 𝒳 → Bool := fun p ↦ if p ∈ s then true else false
  have hS : Measurable S := Measurable.ite hs measurable_const measurable_const
  let p₀ : unitInterval := ⟨(μ ⊗ₘ κ).real s, ⟨measureReal_nonneg,
    (measureReal_mono (Set.subset_univ _) (measure_ne_top (μ ⊗ₘ κ) Set.univ)).trans_eq
      probReal_univ⟩⟩
  let q₀ : unitInterval := quantileSuccessProb μ Q L Δ
  have hdp : csiszarBinaryFDiv f p₀ q₀ ≤ csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) := by
    rw [csiszarBinaryFDiv_def, ← map_eventIndicator_eq_bernoulli (μ ⊗ₘ κ) hs]
    have hmapQ : (μ.prod Q).map S = bernoulliMeasure true false q₀ := by
      rw [map_eventIndicator_eq_bernoulli (μ.prod Q) hs]
      congr 1
      ext
      simp [q₀, s]
    rw [← hmapQ]
    exact csiszarFDiv_map_le hf hf1 (μ ⊗ₘ κ) (μ.prod Q) hS
  have hpos : 0 < csiszarThresholdFDiv f (unitInterval.symm δ) q₀ := bot_le.trans_lt hlt
  have hqδ : q₀ ≤ unitInterval.symm δ := by
    by_contra hnot
    rw [csiszarThresholdFDiv_of_gt f (lt_of_not_ge hnot)] at hpos
    exact lt_irrefl 0 hpos
  have hlt_bin :
      csiszarBinaryFDiv f p₀ q₀ < csiszarBinaryFDiv f (unitInterval.symm δ) q₀ := by
    rw [csiszarThresholdFDiv_of_le f hqδ] at hlt
    exact hdp.trans_lt hlt
  have hp₀_lt : p₀ < unitInterval.symm δ := by
    by_contra hnot
    have hle_p₀ : unitInterval.symm δ ≤ p₀ := le_of_not_gt hnot
    exact (hlt_bin.trans_le
      (bernoulli_fDiv_monotoneOn hf hf1 q₀ hqδ (hqδ.trans hle_p₀) hle_p₀)).false
  have hcompl : {p : ℳ × 𝒳 | Δ ≤ L p} = sᶜ := by
    ext p; simp [s, not_lt]
  rw [hcompl, measureReal_compl hs, probReal_univ]
  have hp₀_real : (p₀ : ℝ) = (μ ⊗ₘ κ).real s := rfl
  have hsymm_real : (unitInterval.symm δ : ℝ) = 1 - (δ : ℝ) := unitInterval.coe_symm_eq δ
  have hlt_real : (p₀ : ℝ) < (unitInterval.symm δ : ℝ) := hp₀_lt
  linarith

/-- **Pointwise interactive quantile Fano inequality (kernel-integral form)**: on arbitrary
measurable spaces, if
`(∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) <
  csiszarThresholdFDiv f (1 - δ) (quantileSuccessProb μ Q L Δ)`, then
`(δ : ℝ) < (μ ⊗ₘ κ).real {p | Δ ≤ L p}`. -/
theorem interactive_quantile_fano_kernel_pointwise {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L) (Δ : ℝ) (δ : unitInterval)
    (hlt : (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) <
      csiszarThresholdFDiv f (unitInterval.symm δ) (quantileSuccessProb μ Q L Δ)) :
    (δ : ℝ) < (μ ⊗ₘ κ).real {p | Δ ≤ L p} :=
  interactive_quantile_fano_pointwise hf hf1 μ κ Q L hL Δ δ
    (lt_of_le_of_lt (csiszarFDiv_compProd_prod_le hf hf1 μ κ Q) hlt)

/-- **Interactive quantile Fano inequality**: the prior-predictive tail probability
`(μ ⊗ₘ κ).real {p | Δ ≤ L p}` bounds from above the supremum of all `δ ∈ [0, 1]` for which
some reference probability measure `Q` satisfies
`csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) < csiszarThresholdFDiv f (1 - δ) (quantileSuccessProb ...)`.
-/
theorem interactive_quantile_fano {ℳ 𝒳 : Type*}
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
    exact (interactive_quantile_fano_pointwise hf hf1 μ κ Q L hL Δ ⟨d, hd⟩ hlt).le

/-- **Interactive quantile Fano inequality (kernel-integral form)**: on arbitrary measurable
spaces, the prior-predictive tail probability `(μ ⊗ₘ κ).real {p | Δ ≤ L p}` bounds from above
the supremum of all `δ ∈ [0, 1]` for which some reference probability measure `Q` satisfies
`(∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) <
  csiszarThresholdFDiv f (1 - δ) (quantileSuccessProb μ Q L Δ)`. -/
theorem interactive_quantile_fano_kernel {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L) (Δ : ℝ) :
    sSup {d : ℝ | ∃ hd : d ∈ Set.Icc (0 : ℝ) 1,
        ∃ (Q : Measure 𝒳) (_ : IsProbabilityMeasure Q),
          (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) <
            csiszarThresholdFDiv f (unitInterval.symm ⟨d, hd⟩)
              (quantileSuccessProb μ Q L Δ)} ≤
      (μ ⊗ₘ κ).real {p | Δ ≤ L p} := by
  set S : Set ℝ := {d : ℝ | ∃ hd : d ∈ Set.Icc (0 : ℝ) 1,
    ∃ (Q : Measure 𝒳) (_ : IsProbabilityMeasure Q),
      (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) <
        csiszarThresholdFDiv f (unitInterval.symm ⟨d, hd⟩) (quantileSuccessProb μ Q L Δ)}
  rcases S.eq_empty_or_nonempty with hS | hSne
  · rw [hS, Real.sSup_empty]
    exact measureReal_nonneg
  · refine csSup_le hSne ?_
    rintro d ⟨hd, Q, _, hlt⟩
    exact (interactive_quantile_fano_kernel_pointwise hf hf1 μ κ Q L hL Δ ⟨d, hd⟩ hlt).le

/-- **From tail to expectation**: for any nonnegative integrable loss `L : ℳ × 𝒳 → ℝ` and risk
level `Δ ≥ 0`, Markov's inequality and `interactive_quantile_fano` yield an expected-risk lower
bound. -/
theorem expected_risk_lower_of_interactive_quantile_fano {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L) (hL_nn : ∀ p, 0 ≤ L p)
    (hL_int : Integrable L (μ ⊗ₘ κ)) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Δ * sSup {d : ℝ | ∃ hd : d ∈ Set.Icc (0 : ℝ) 1,
        ∃ (Q : Measure 𝒳) (_ : IsProbabilityMeasure Q),
          csiszarFDiv f (μ ⊗ₘ κ) (μ.prod Q) <
            csiszarThresholdFDiv f (unitInterval.symm ⟨d, hd⟩)
              (quantileSuccessProb μ Q L Δ)} ≤
      ∫ p, L p ∂(μ ⊗ₘ κ) := by
  calc Δ * sSup _
      ≤ Δ * (μ ⊗ₘ κ).real {p | Δ ≤ L p} :=
        mul_le_mul_of_nonneg_left (interactive_quantile_fano hf hf1 μ κ L hL Δ) hΔ
    _ ≤ ∫ p, L p ∂(μ ⊗ₘ κ) :=
        mul_meas_ge_le_integral_nonneg (μ ⊗ₘ κ) hL hL_nn hL_int Δ

/-- **From tail to expectation (kernel-integral form)**: on arbitrary measurable spaces, for any
nonnegative integrable loss `L : ℳ × 𝒳 → ℝ` and `Δ ≥ 0`, Markov's inequality and
`interactive_quantile_fano_kernel` yield an expected-risk lower bound. -/
theorem expected_risk_lower_of_interactive_quantile_fano_kernel {ℳ 𝒳 : Type*}
    [MeasurableSpace ℳ] [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (μ : Measure ℳ) [IsProbabilityMeasure μ]
    (κ : Kernel ℳ 𝒳) [IsMarkovKernel κ]
    (L : ℳ × 𝒳 → ℝ) (hL : Measurable L) (hL_nn : ∀ p, 0 ≤ L p)
    (hL_int : Integrable L (μ ⊗ₘ κ)) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Δ * sSup {d : ℝ | ∃ hd : d ∈ Set.Icc (0 : ℝ) 1,
        ∃ (Q : Measure 𝒳) (_ : IsProbabilityMeasure Q),
          (∫⁻ m, csiszarFDiv f (κ m) Q ∂μ) <
            csiszarThresholdFDiv f (unitInterval.symm ⟨d, hd⟩)
              (quantileSuccessProb μ Q L Δ)} ≤
      ∫ p, L p ∂(μ ⊗ₘ κ) := by
  calc Δ * sSup _
      ≤ Δ * (μ ⊗ₘ κ).real {p | Δ ≤ L p} :=
        mul_le_mul_of_nonneg_left (interactive_quantile_fano_kernel hf hf1 μ κ L hL Δ) hΔ
    _ ≤ ∫ p, L p ∂(μ ⊗ₘ κ) :=
        mul_meas_ge_le_integral_nonneg (μ ⊗ₘ κ) hL hL_nn hL_int Δ

end InteractiveQuantileFano

end Papers.arxiv_2601_12027
