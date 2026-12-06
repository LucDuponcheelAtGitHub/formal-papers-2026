module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You-Gan Wang, Jinran Wu, Geoffrey J.
   McLachlan, "Learning from Uncertainty-dependent Missing Labels for Semi-supervised
   Classification", arXiv:2608.23960v1, https://arxiv.org/abs/2608.23960. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Papers.arxiv_2608_23960.GaussianMixture
public import Papers.arxiv_2608_23960.InformationDecomp

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Gaussian Mixture Markov-Kernel Bridge, Numerical Check, and Labeling Budget

Completes Sections 4.1 and 4.3 of Wang, Wu, and McLachlan, "Learning from
Uncertainty-dependent Missing Labels for Semi-supervised Classification" (`arXiv:2608.23960v1`),
under standard Lean axioms.

1. **Markov-kernel instantiation of the Ahfock–McLachlan decomposition**: defines the conditional
   label kernel `symGaussLabelKernel`, conditional missingness kernel `symGaussMissingKernel` (with
   `Real.binEntropy` for binary posterior Shannon entropy), and joint probability measure
   `symGaussJointLaw` on `ℝ × Fin 2 × Bool`. Proves MAR conditional independence
   `symGaussJointLaw_mar`, conditional missingness `symGaussJointLaw_condExp_mInd`, marginal
   missingness expectation `symGaussJointLaw_integral_mInd = symGaussExpectedMissingRate`, and the
   end-to-end decomposition bridge `symGauss_ahfockMcLachlan_decomp_sigmoid` whose `((), ())` entry
   equals `symGaussIObs` (`scoreOuterMatrix_obsScore_symGaussJointLaw_eq_symGaussIObs`).
2. **Section 4.1 numerical check (`μ = 0.6`, `σ² = 1`, `δ = 1.2`)**: proves
   `symGaussICC 1.2 1 = 1 / 4`, `symGaussICCMiss 1.2 1 ≤ 1 / 4 < 41 / 100` (and `≤ 0.34`), and
   `1 / 8 ≤ symGaussIMCAR 1.2 1 (1 / 2)`.
3. **Section 4.3 cost–benefit budget allocation**: defines `budgetTotalSample`,
   `budgetLabeledSample`, and `budgetSupervisedSample`, proving the budget constraint identity,
   labeled-fraction identity, comparisons against full supervision, and monotonicity/antitonicity
   in the missingness proportion `γ`.

## Main declarations

- Markov-kernel bridge: `symGaussLabelKernel`, `symGaussMissingKernel`, `symGaussJointLaw`,
  `symGaussJointLaw_condExp_mInd`, `symGaussJointLaw_integral_mInd`, `symGaussJointLaw_mar`,
  `symGauss_ahfockMcLachlan_decomp_sigmoid`,
  `scoreOuterMatrix_obsScore_symGaussJointLaw_eq_symGaussIObs`.
- Section 4.1 numerical check: `symGaussICC_sectionFourExample`,
  `symGaussICCMiss_sectionFourExample_le_quarter`,
  `symGaussICCMiss_sectionFourExample_le_var_bound`,
  `symGaussICCMiss_sectionFourExample_lt_reported`,
  `symGaussIMCAR_sectionFourExample_ge_eighth`.
- Cost–benefit budget allocation: `budgetTotalSample`, `budgetLabeledSample`,
  `budgetSupervisedSample`, `budget_constraint_eq`, `budgetLabeledSample_eq_mul`,
  `budgetSupervisedSample_le_budgetTotalSample`, `budgetLabeledSample_le_budgetSupervisedSample`,
  `budgetTotalSample_mono_gamma`, `budgetLabeledSample_anti_gamma`.

## Source correspondence

In `AoS_2026-07_.tex`:
- Section 4.1: joint Gaussian mixture + logistic entropy missingness law realizing Theorem 3.1
  (`AoS_2026-07_.tex:900–1087`) and the numerical illustration at `μ = 0.6`, `σ² = 1`, `γ = 0.5`
  (`AoS_2026-07_.tex:1090–1116`).
- Section 4.3 (cost–benefit example, `AoS_2026-07_.tex:1224–1241`): `n = C / (1 + c(1 - γ))`,
  `n_ℓ = (1 - γ) C / (1 + c(1 - γ))`, and `n_0 = C / (1 + c)`.

## Formalization notes

In `AoS_2026-07_.tex`, Section 4.1, for the symmetric two-class Gaussian mixture with `μ = 0.6`,
`σ² = 1` (`δ = 2 μ = 1.2`), `γ = 0.5`, and `α₁ = 3`, the numerical illustration reports
`I_CC^(δ) = 0.25` alongside `I_CC^(miss),(δ) = 0.41` (and
`I_MCAR^(δ) = 0.25 - 0.5 * 0.41 = 0.04`). By the law of total covariance
`I_CC^(δ) = I_UC^(δ) + I_CC^(miss),(δ)` with `I_UC^(δ) ≥ 0`, one always has
`I_CC^(miss),(δ) ≤ I_CC^(δ) = 1 / 4 = 0.25 < 0.41` (`symGaussICCMiss_sectionFourExample_le_quarter`,
`symGaussICCMiss_sectionFourExample_lt_reported`), and the variance bound `τ₁(1 - τ₁) ≤ 1 / 4`
gives `I_CC^(miss),(δ) ≤ (1 + 0.6²) / 4 = 0.34 < 0.41`
(`symGaussICCMiss_sectionFourExample_le_var_bound`), forcing `I_MCAR^(δ) ≥ 0.125`
(`symGaussIMCAR_sectionFourExample_ge_eighth`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators unitInterval Topology

namespace Papers.arxiv_2608_23960

/-! ### Instantiation of the Ahfock–McLachlan Decomposition on `ℝ × Fin 2 × Bool` -/

section DecompositionBridge

private lemma measurable_bernoulliMeasure_comp {X : Type*} [MeasurableSpace X] (x y : X)
    (p : ℝ → I) (hp : Measurable p) : Measurable (fun a ↦ bernoulliMeasure x y (p a)) := by
  refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
  have hp1 : Measurable (fun a : ℝ ↦ (unitInterval.toNNReal (p a) : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp (unitInterval.toNNReal_continuous.measurable.comp hp)
  have hp2 : Measurable (fun a : ℝ ↦ (unitInterval.toNNReal (σ (p a)) : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp
      (unitInterval.toNNReal_continuous.measurable.comp
        (unitInterval.continuous_symm.measurable.comp hp))
  have hfn : (fun a ↦ bernoulliMeasure x y (p a) s) =
      fun a ↦ (unitInterval.toNNReal (p a) : ℝ≥0∞) * Measure.dirac x s +
        (unitInterval.toNNReal (σ (p a)) : ℝ≥0∞) * Measure.dirac y s := by
    ext a; simp [bernoulliMeasure_def]
  rw [hfn]
  exact (hp1.mul measurable_const).add (hp2.mul measurable_const)

private lemma measurable_symGaussEntropy' (δ : ℝ) (σSq : ℝ≥0) :
    Measurable (fun y : ℝ ↦ Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ)))) :=
  Real.binEntropy_continuous.measurable.comp
    (continuous_sigmoid.measurable.comp ((measurable_const.mul measurable_id).div_const _))

private lemma measurable_symGaussScore' (σSq δ : ℝ) (z : Fin 2) :
    Measurable (fun y : ℝ ↦ symGaussScore σSq δ y z) := by
  by_cases hz : z = 0
  · simp only [hz, symGaussScore_zero]; fun_prop
  · have hz1 : z = 1 := Fin.ext (by omega)
    simp only [hz1, symGaussScore_one]; fun_prop

private lemma symGaussScore_abs_le' (σSq δ y : ℝ) (z : Fin 2) :
    |symGaussScore σSq δ y z| ≤ |(2 * σSq)⁻¹| * |y| + |δ / 2| * |(2 * σSq)⁻¹| := by
  by_cases hz : z = 0
  · rw [hz, symGaussScore_zero, div_eq_mul_inv, abs_mul]
    exact (mul_le_mul_of_nonneg_right (abs_sub y (δ / 2)) (abs_nonneg _)).trans_eq (by ring)
  · have hz1 : z = 1 := Fin.ext (by omega)
    rw [hz1, symGaussScore_one, div_eq_mul_inv, abs_mul, abs_neg]
    exact (mul_le_mul_of_nonneg_right (abs_add_le y (δ / 2)) (abs_nonneg _)).trans_eq (by ring)

/-- Conditional posterior label Markov kernel `y ↦ Ber(0, 1; sigmoid(δ y / σ²))`. -/
def symGaussLabelKernel (δ : ℝ) (σSq : ℝ≥0) : Kernel ℝ (Fin 2) where
  toFun y := bernoulliMeasure (0 : Fin 2) 1 (unitInterval.sigmoid (δ * y / (σSq : ℝ)))
  measurable' := by
    exact measurable_bernoulliMeasure_comp (0 : Fin 2) 1 _
      (unitInterval.continuous_sigmoid.measurable.comp
        ((measurable_const.mul measurable_id).div_const _))

/-- Definitional evaluation of `symGaussLabelKernel` at `y`. -/
lemma symGaussLabelKernel_apply (δ : ℝ) (σSq : ℝ≥0) (y : ℝ) :
    symGaussLabelKernel δ σSq y =
      bernoulliMeasure (0 : Fin 2) 1 (unitInterval.sigmoid (δ * y / (σSq : ℝ))) := by rfl

/-- Conditional label-missingness Markov kernel
`y ↦ Ber(true, false; sigmoid(α₀ + α₁ * Real.binEntropy(sigmoid(δ y / σ²))))`. -/
def symGaussMissingKernel (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) : Kernel ℝ Bool where
  toFun y := bernoulliMeasure true false
    (unitInterval.sigmoid (α₀ + α₁ * Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ)))))
  measurable' := by
    exact measurable_bernoulliMeasure_comp true false _
      (unitInterval.continuous_sigmoid.measurable.comp
        (measurable_const.add (measurable_const.mul (measurable_symGaussEntropy' δ σSq))))

/-- Definitional evaluation of `symGaussMissingKernel` at `y`. -/
lemma symGaussMissingKernel_apply (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ y : ℝ) :
    symGaussMissingKernel δ σSq α₀ α₁ y = bernoulliMeasure true false
      (unitInterval.sigmoid (α₀ + α₁ * Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ))))) := by
  rfl

private instance instIsMarkovKernelSymGaussLabelKernel (δ : ℝ) (σSq : ℝ≥0) :
    IsMarkovKernel (symGaussLabelKernel δ σSq) :=
  ⟨fun _ ↦ by change IsProbabilityMeasure (bernoulliMeasure (0 : Fin 2) 1 _); infer_instance⟩

private instance instIsMarkovKernelSymGaussMissingKernel (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) :
    IsMarkovKernel (symGaussMissingKernel δ σSq α₀ α₁) :=
  ⟨fun _ ↦ by change IsProbabilityMeasure (bernoulliMeasure true false _); infer_instance⟩

/-- Joint probability measure on `ℝ × Fin 2 × Bool` realizing the symmetric Gaussian mixture
`(Y, Z)` together with the conditionally independent logistic entropy missingness indicator `M`. -/
def symGaussJointLaw (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) : Measure (ℝ × Fin 2 × Bool) :=
  (symGaussMixLaw δ σSq) ⊗ₘ (symGaussLabelKernel δ σSq ×ₖ symGaussMissingKernel δ σSq α₀ α₁)

/-- Definitional unfolding of `symGaussJointLaw`. -/
lemma symGaussJointLaw_def (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) :
    symGaussJointLaw δ σSq α₀ α₁ =
      (symGaussMixLaw δ σSq) ⊗ₘ
        (symGaussLabelKernel δ σSq ×ₖ symGaussMissingKernel δ σSq α₀ α₁) := by rfl

/-- `symGaussJointLaw δ σSq α₀ α₁` is a probability measure on `ℝ × Fin 2 × Bool`. -/
instance instIsProbabilityMeasureSymGaussJointLaw (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) :
    IsProbabilityMeasure (symGaussJointLaw δ σSq α₀ α₁) := by
  rw [symGaussJointLaw_def]; infer_instance

/-- The first coordinate marginal of `symGaussJointLaw` is `symGaussMixLaw δ σSq`. -/
lemma symGaussJointLaw_fst (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) :
    (symGaussJointLaw δ σSq α₀ α₁).fst = symGaussMixLaw δ σSq := by
  rw [symGaussJointLaw_def, Measure.fst_compProd]

private lemma condExp_compProd_fst {γ : Type*} [MeasurableSpace γ]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (κ : Kernel ℝ γ) [IsMarkovKernel κ]
    {f : ℝ × γ → ℝ} (hf : Integrable f (μ ⊗ₘ κ)) :
    (μ ⊗ₘ κ)[f | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[μ ⊗ₘ κ]
      fun ω ↦ ∫ c, f (ω.1, c) ∂(κ ω.1) := by
  let g : ℝ → ℝ := fun y ↦ ∫ c, f (y, c) ∂(κ y)
  have hg_int_μ : Integrable g μ := hf.integral_compProd
  have hfst : ((μ ⊗ₘ κ).map Prod.fst) = μ := by rw [← Measure.fst, Measure.fst_compProd]
  have hqmp : QuasiMeasurePreserving (Prod.fst : ℝ × γ → ℝ) (μ ⊗ₘ κ) μ :=
    ⟨measurable_fst.aemeasurable, by rw [hfst]⟩
  have hg_int : Integrable (fun ω : ℝ × γ ↦ g ω.1) (μ ⊗ₘ κ) :=
    (integrable_map_measure (hg_int_μ.aestronglyMeasurable.mono_ac (by rw [hfst]))
      measurable_fst.aemeasurable).mp (by rwa [hfst])
  have hg_sm : AEStronglyMeasurable[MeasurableSpace.comap (Prod.fst : ℝ × γ → ℝ) inferInstance]
      (fun ω : ℝ × γ ↦ g ω.1) (μ ⊗ₘ κ) :=
    (hg_int_μ.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
      (comap_measurable Prod.fst)).aestronglyMeasurable.congr
      (QuasiMeasurePreserving.ae_eq_comp hqmp hg_int_μ.aestronglyMeasurable.ae_eq_mk).symm
  refine (ae_eq_condExp_of_forall_setIntegral_eq
    (Measurable.comap_le (measurable_fst : Measurable (Prod.fst : ℝ × γ → ℝ)))
    hf (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_sm).symm
  obtain ⟨t, ht, rfl⟩ := hs
  have hpre : (Prod.fst ⁻¹' t : Set (ℝ × γ)) = t ×ˢ Set.univ := by ext ⟨y, c⟩; simp
  rw [hpre, Measure.setIntegral_compProd ht MeasurableSet.univ hf.integrableOn,
    Measure.setIntegral_compProd ht MeasurableSet.univ hg_int.integrableOn]
  simp only [Measure.restrict_univ]
  congr 1 with y
  simp [g, measureReal_def, measure_univ]

private lemma integral_symGaussKernelProd (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ y : ℝ)
    (f : Fin 2 × Bool → ℝ) :
    ∫ zm, f zm ∂((symGaussLabelKernel δ σSq ×ₖ symGaussMissingKernel δ σSq α₀ α₁) y) =
      Real.sigmoid (δ * y / (σSq : ℝ)) *
        (symGaussMissingProb δ σSq α₀ α₁ y * f (0, true) +
          (1 - symGaussMissingProb δ σSq α₀ α₁ y) * f (0, false)) +
      (1 - Real.sigmoid (δ * y / (σSq : ℝ))) *
        (symGaussMissingProb δ σSq α₀ α₁ y * f (1, true) +
          (1 - symGaussMissingProb δ σSq α₀ α₁ y) * f (1, false)) := by
  rw [Kernel.prod_apply, integral_prod _ Integrable.of_finite]
  change ∫ z, (∫ m, f (z, m) ∂(symGaussMissingKernel δ σSq α₀ α₁ y))
      ∂(symGaussLabelKernel δ σSq y) = _
  simp only [symGaussLabelKernel, symGaussMissingKernel, Kernel.coe_mk,
    integral_bernoulliMeasure, smul_eq_mul, symGaussMissingProb_def]
  rfl

/-- Conditional expectation of `mInd M` given `Y` under `symGaussJointLaw` equals
`symGaussMissingProb δ σSq α₀ α₁ (Y ω)` a.e. -/
lemma symGaussJointLaw_condExp_mInd (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) :
    (symGaussJointLaw δ σSq α₀ α₁)[fun ω ↦ mInd ω.2.2 |
        MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[symGaussJointLaw δ σSq α₀ α₁]
      fun ω ↦ Real.sigmoid (α₀ + α₁ * Real.binEntropy (Real.sigmoid (δ * ω.1 / (σSq : ℝ)))) := by
  have hint : Integrable (fun ω : ℝ × Fin 2 × Bool ↦ mInd ω.2.2) (symGaussJointLaw δ σSq α₀ α₁) :=
    Integrable.of_bound
      ((measurable_of_countable mInd).comp
        (measurable_snd.comp measurable_snd)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (mInd_nonneg _)]; exact mInd_le_one _)
  rw [symGaussJointLaw_def] at hint ⊢
  filter_upwards [condExp_compProd_fst (symGaussMixLaw δ σSq)
    (symGaussLabelKernel δ σSq ×ₖ symGaussMissingKernel δ σSq α₀ α₁) hint] with ω hω
  rw [hω, integral_symGaussKernelProd]
  simp only [mInd_true, mInd_false, mul_one, mul_zero, add_zero, symGaussMissingProb_def]
  ring

/-- The marginal expectation of `mInd M` under `symGaussJointLaw δ σSq α₀ α₁` equals
`symGaussExpectedMissingRate δ σSq α₀ α₁`. -/
theorem symGaussJointLaw_integral_mInd (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) :
    ∫ ω, mInd ω.2.2 ∂(symGaussJointLaw δ σSq α₀ α₁) =
      symGaussExpectedMissingRate δ σSq α₀ α₁ := by
  let P := symGaussJointLaw δ σSq α₀ α₁
  have hY : Measurable (Prod.fst : ℝ × Fin 2 × Bool → ℝ) := measurable_fst
  have hfst : P.map Prod.fst = symGaussMixLaw δ σSq := by
    rw [← Measure.fst, symGaussJointLaw_fst]
  have hle : MeasurableSpace.comap (Prod.fst : ℝ × Fin 2 × Bool → ℝ) inferInstance ≤
      (inferInstance : MeasurableSpace (ℝ × Fin 2 × Bool)) := Measurable.comap_le hY
  rw [← integral_condExp hle, integral_congr_ae (symGaussJointLaw_condExp_mInd δ σSq α₀ α₁)]
  simp_rw [← symGaussMissingProb_def]
  rw [symGaussExpectedMissingRate_def, ← hfst,
    integral_map hY.aemeasurable (measurable_symGaussMissingProb δ σSq α₀ α₁).aestronglyMeasurable]

/-- MAR conditional independence `M ⟂ᵢ[Y; P] Z` under `symGaussJointLaw`. -/
lemma symGaussJointLaw_mar (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) :
    (fun ω : ℝ × Fin 2 × Bool ↦ ω.2.2) ⟂ᵢ[Prod.fst, measurable_fst;
      symGaussJointLaw δ σSq α₀ α₁] (fun ω : ℝ × Fin 2 × Bool ↦ ω.2.1) := by
  have hZ : Measurable (fun ω : ℝ × Fin 2 × Bool ↦ ω.2.1) := measurable_fst.comp measurable_snd
  have hM : Measurable (fun ω : ℝ × Fin 2 × Bool ↦ ω.2.2) := measurable_snd.comp measurable_snd
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hM hZ]
  intro s t hs ht
  let κ := symGaussLabelKernel δ σSq ×ₖ symGaussMissingKernel δ σSq α₀ α₁
  have hind : ∀ {A : Set (ℝ × Fin 2 × Bool)}, MeasurableSet A →
      Integrable (A.indicator (fun _ ↦ (1 : ℝ))) (symGaussMixLaw δ σSq ⊗ₘ κ) := fun hA ↦
    Integrable.of_bound (measurable_const.indicator hA).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by dsimp only [Set.indicator]; split_ifs <;> norm_num)
  rw [symGaussJointLaw_def]
  filter_upwards [condExp_compProd_fst (symGaussMixLaw δ σSq) κ (hind ((hM hs).inter (hZ ht))),
    condExp_compProd_fst (symGaussMixLaw δ σSq) κ (hind (hM hs)),
    condExp_compProd_fst (symGaussMixLaw δ σSq) κ (hind (hZ ht))] with ω h1 h2 h3
  rw [h1, h2, h3]
  have hf_inter : (fun c : Fin 2 × Bool ↦
      ((fun ω : ℝ × Fin 2 × Bool ↦ ω.2.2) ⁻¹' s ∩
        (fun ω : ℝ × Fin 2 × Bool ↦ ω.2.1) ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) (ω.1, c)) =
      fun c ↦ t.indicator (fun _ ↦ (1 : ℝ)) c.1 * s.indicator (fun _ ↦ (1 : ℝ)) c.2 := by
    ext ⟨z, m⟩; by_cases hm : m ∈ s <;> by_cases hz : z ∈ t <;> simp [hm, hz]
  have hf_M : (fun c : Fin 2 × Bool ↦
      ((fun ω : ℝ × Fin 2 × Bool ↦ ω.2.2) ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) (ω.1, c)) =
      fun c ↦ s.indicator (fun _ ↦ (1 : ℝ)) c.2 := by
    ext ⟨z, m⟩; by_cases hm : m ∈ s <;> simp [hm]
  have hf_Z : (fun c : Fin 2 × Bool ↦
      ((fun ω : ℝ × Fin 2 × Bool ↦ ω.2.1) ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) (ω.1, c)) =
      fun c ↦ t.indicator (fun _ ↦ (1 : ℝ)) c.1 := by
    ext ⟨z, m⟩; by_cases hz : z ∈ t <;> simp [hz]
  rw [hf_inter, hf_M, hf_Z]
  dsimp only [κ]
  have hM_eq := integral_prod_mul (μ := (symGaussLabelKernel δ σSq) ω.1)
    (ν := (symGaussMissingKernel δ σSq α₀ α₁) ω.1) (fun _ ↦ (1 : ℝ)) (s.indicator (fun _ ↦ 1))
  have hZ_eq := integral_prod_mul (μ := (symGaussLabelKernel δ σSq) ω.1)
    (ν := (symGaussMissingKernel δ σSq α₀ α₁) ω.1) (t.indicator (fun _ ↦ 1)) (fun _ ↦ (1 : ℝ))
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
    one_mul, mul_one] at hM_eq hZ_eq
  rw [Kernel.prod_apply, integral_prod_mul, hM_eq, hZ_eq, mul_comm]

private lemma measurable_symGaussScore_joint (σSq δ : ℝ) :
    Measurable (fun ω : ℝ × Fin 2 × Bool ↦ symGaussScore σSq δ ω.1 ω.2.1) := by
  classical
  let s : Set (ℝ × Fin 2 × Bool) := (fun ω : ℝ × Fin 2 × Bool ↦ ω.2.1) ⁻¹' {0}
  have hs : MeasurableSet s := (measurable_fst.comp measurable_snd) (measurableSet_singleton 0)
  have h01 : (fun ω : ℝ × Fin 2 × Bool ↦ symGaussScore σSq δ ω.1 ω.2.1) =
      fun ω ↦ if ω ∈ s then symGaussScore σSq δ ω.1 0 else symGaussScore σSq δ ω.1 1 := by
    ext ω; by_cases hz : ω.2.1 = 0
    · simp [s, hz]
    · have hz1 : ω.2.1 = 1 := Fin.ext (by omega); simp [s, hz1]
  rw [h01]
  exact Measurable.ite hs ((measurable_symGaussScore' σSq δ 0).comp measurable_fst)
    ((measurable_symGaussScore' σSq δ 1).comp measurable_fst)

private lemma memLp_fst_symGaussJointLaw (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) :
    MemLp (fun ω : ℝ × Fin 2 × Bool ↦ ω.1) 2 (symGaussJointLaw δ σSq α₀ α₁) := by
  have hf : MemLp (fun y : ℝ ↦ y) 2 (symGaussMixLaw δ σSq) := memLp_id_symGaussMixLaw δ σSq 2
  have hfst : (symGaussJointLaw δ σSq α₀ α₁).map Prod.fst = symGaussMixLaw δ σSq := by
    rw [← Measure.fst, symGaussJointLaw_fst]
  exact (memLp_map_measure_iff (hf.aestronglyMeasurable.mono_ac (by rw [hfst]))
    measurable_fst.aemeasurable).mp (by rwa [hfst])

private lemma memLp_symGaussScore_joint (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) :
    MemLp (fun ω : ℝ × Fin 2 × Bool ↦ symGaussScore (σSq : ℝ) δ ω.1 ω.2.1) 2
      (symGaussJointLaw δ σSq α₀ α₁) := by
  have h_id2 := memLp_fst_symGaussJointLaw δ σSq α₀ α₁
  let a : ℝ := |(2 * (σSq : ℝ))⁻¹|
  let b : ℝ := |δ / 2| * a
  refine ((h_id2.const_mul a).abs.add (memLp_const b)).mono
    (measurable_symGaussScore_joint (σSq : ℝ) δ).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hb0 : 0 ≤ b := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  simp only [Pi.add_apply, Pi.abs_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg (add_nonneg (abs_nonneg _) hb0), abs_mul,
    abs_of_nonneg (abs_nonneg ((2 * (σSq : ℝ))⁻¹))]
  exact symGaussScore_abs_le' (σSq : ℝ) δ ω.1 ω.2.1

private lemma integrable_symGaussJointLaw_of_bound (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ)
    {f : ℝ × Fin 2 × Bool → ℝ} (hf : Measurable f) (C₀ C₂ : ℝ)
    (hb : ∀ ω, |f ω| ≤ C₀ + C₂ * ω.1 ^ 2) :
    Integrable f (symGaussJointLaw δ σSq α₀ α₁) := by
  have h_id2 := memLp_fst_symGaussJointLaw δ σSq α₀ α₁
  have hsq : Integrable (fun ω : ℝ × Fin 2 × Bool ↦ ω.1 ^ 2) (symGaussJointLaw δ σSq α₀ α₁) :=
    (h_id2.integrable_mul h_id2).congr (ae_of_all _ fun ω ↦ by simp only [Pi.mul_apply]; ring)
  exact ((integrable_const C₀).add (hsq.const_mul C₂)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hb ω)

private lemma measurable_symGaussEntropySens (σSq δ : ℝ) :
    Measurable (fun y : ℝ ↦ symGaussEntropySens σSq δ y) := by
  have hτ : Measurable (fun y : ℝ ↦ Real.sigmoid (δ * y / σSq)) :=
    continuous_sigmoid.measurable.comp (by fun_prop)
  simp only [symGaussEntropySens_eq]
  exact ((hτ.mul (measurable_const.sub hτ)).mul
    ((measurable_const.mul measurable_id).div_const _)).neg

/-- Instantiation of `ahfockMcLachlan_decomp_sigmoid` on `symGaussJointLaw δ σSq α₀ α₁` for the
discriminant parameter `δ` (`ι = Unit`). -/
theorem symGauss_ahfockMcLachlan_decomp_sigmoid (δ : ℝ) (σSq : ℝ≥0) (α₀ α₁ : ℝ) :
    let P := symGaussJointLaw δ σSq α₀ α₁
    let Y : ℝ × Fin 2 × Bool → ℝ := Prod.fst
    let M : ℝ × Fin 2 × Bool → Bool := fun ω ↦ ω.2.2
    let S_c : (ℝ × Fin 2 × Bool) → Unit → ℝ := fun ω _ ↦ symGaussScore (σSq : ℝ) δ ω.1 ω.2.1
    let η : ℝ → ℝ := fun y ↦ α₀ + α₁ * Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ)))
    let η_dot : (ℝ × Fin 2 × Bool) → Unit → ℝ :=
      fun ω _ ↦ α₁ * symGaussEntropySens (σSq : ℝ) δ ω.1 * (ω.1 / (σSq : ℝ))
    scoreOuterMatrix P
        (obsScore S_c (condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c) M
          (fun ω ↦ mInd (M ω) - Real.sigmoid (η (Y ω))) η_dot) =
      scoreOuterMatrix P S_c -
        weightedCondVarMatrix P (MeasurableSpace.comap Y inferInstance)
          (fun ω ↦ Real.sigmoid (η (Y ω))) S_c +
        mechCurvatureMatrix P
          (fun ω ↦ Real.sigmoid (η (Y ω)) * (1 - Real.sigmoid (η (Y ω)))) η_dot := by
  dsimp only
  have hY : Measurable (Prod.fst : ℝ × Fin 2 × Bool → ℝ) := measurable_fst
  have hZ : Measurable (fun ω : ℝ × Fin 2 × Bool ↦ ω.2.1) := measurable_fst.comp measurable_snd
  have hM : Measurable (fun ω : ℝ × Fin 2 × Bool ↦ ω.2.2) := measurable_snd.comp measurable_snd
  have hη : Measurable (fun y : ℝ ↦
      α₀ + α₁ * Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ)))) :=
    measurable_const.add (measurable_const.mul (measurable_symGaussEntropy' δ σSq))
  have h_id2 := memLp_fst_symGaussJointLaw δ σSq α₀ α₁
  have hη_d : ∀ _ : Unit,
      Measurable (fun y : ℝ ↦ α₁ * symGaussEntropySens (σSq : ℝ) δ y * (y / (σSq : ℝ))) :=
    fun _ ↦ (measurable_const.mul (measurable_symGaussEntropySens _ δ)).mul
      (measurable_id.div_const _)
  have hη_dot_L2 : ∀ _ : Unit,
      MemLp (fun ω : ℝ × Fin 2 × Bool ↦
        α₁ * symGaussEntropySens (σSq : ℝ) δ ω.1 * (ω.1 / (σSq : ℝ))) 2
        (symGaussJointLaw δ σSq α₀ α₁) := fun _ ↦ by
    refine (h_id2.const_mul (|α₁| / |(σSq : ℝ)|)).mono ((hη_d ()).comp hY).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_mul,
      abs_of_nonneg (div_nonneg (abs_nonneg α₁) (abs_nonneg (σSq : ℝ)))]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (abs_symGaussEntropySens_le_one (σSq : ℝ) δ ω.1) (abs_nonneg α₁))
      (div_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by ring)
  exact ahfockMcLachlan_decomp_sigmoid hY hZ hM (symGaussJointLaw_mar δ σSq α₀ α₁) hη
    (symGaussJointLaw_condExp_mInd δ σSq α₀ α₁) (fun z _ ↦ measurable_symGaussScore' _ δ z)
    (fun _ _ ↦ rfl) (fun _ ↦ memLp_symGaussScore_joint δ σSq α₀ α₁) hη_d
    (fun _ _ ↦ rfl) hη_dot_L2

/-- The `((), ())` entry of `scoreOuterMatrix` of the observed score on `symGaussJointLaw` equals
`symGaussIObs δ σSq α₀ α₁`. -/
theorem scoreOuterMatrix_obsScore_symGaussJointLaw_eq_symGaussIObs (δ : ℝ) (σSq : ℝ≥0)
    (α₀ α₁ : ℝ) :
    let P := symGaussJointLaw δ σSq α₀ α₁
    let Y : ℝ × Fin 2 × Bool → ℝ := Prod.fst
    let M : ℝ × Fin 2 × Bool → Bool := fun ω ↦ ω.2.2
    let S_c : (ℝ × Fin 2 × Bool) → Unit → ℝ := fun ω _ ↦ symGaussScore (σSq : ℝ) δ ω.1 ω.2.1
    let η : ℝ → ℝ := fun y ↦ α₀ + α₁ * Real.binEntropy (Real.sigmoid (δ * y / (σSq : ℝ)))
    let η_dot : (ℝ × Fin 2 × Bool) → Unit → ℝ :=
      fun ω _ ↦ α₁ * symGaussEntropySens (σSq : ℝ) δ ω.1 * (ω.1 / (σSq : ℝ))
    scoreOuterMatrix P
        (obsScore S_c (condMeanScore P (MeasurableSpace.comap Y inferInstance) S_c) M
          (fun ω ↦ mInd (M ω) - Real.sigmoid (η (Y ω))) η_dot) () () =
      symGaussIObs δ σSq α₀ α₁ := by
  dsimp only
  have hdecomp := congrFun (congrFun (symGauss_ahfockMcLachlan_decomp_sigmoid δ σSq α₀ α₁) ()) ()
  dsimp only at hdecomp; simp only [Matrix.add_apply, Matrix.sub_apply] at hdecomp
  rw [hdecomp, symGaussIObs_def]
  let P := symGaussJointLaw δ σSq α₀ α₁
  let κ := symGaussLabelKernel δ σSq ×ₖ symGaussMissingKernel δ σSq α₀ α₁
  let S_c : (ℝ × Fin 2 × Bool) → Unit → ℝ := fun ω _ ↦ symGaussScore (σSq : ℝ) δ ω.1 ω.2.1
  let r : ℝ → ℝ := symGaussMissingProb δ σSq α₀ α₁
  have hY : Measurable (Prod.fst : ℝ × Fin 2 × Bool → ℝ) := measurable_fst
  have hS_memLp := memLp_symGaussScore_joint δ σSq α₀ α₁
  have hS_int : Integrable (fun ω : ℝ × Fin 2 × Bool ↦ symGaussScore (σSq : ℝ) δ ω.1 ω.2.1)
      (symGaussMixLaw δ σSq ⊗ₘ κ) := by
    rw [← symGaussJointLaw_def]; exact hS_memLp.integrable one_le_two
  have hsy_ae : (fun ω ↦ condMeanScore P (MeasurableSpace.comap Prod.fst inferInstance) S_c ω ())
      =ᵐ[P] fun ω ↦ Real.sigmoid (δ * ω.1 / (σSq : ℝ)) * symGaussScore (σSq : ℝ) δ ω.1 0 +
        (1 - Real.sigmoid (δ * ω.1 / (σSq : ℝ))) * symGaussScore (σSq : ℝ) δ ω.1 1 := by
    have hce := condExp_compProd_fst (symGaussMixLaw δ σSq) κ hS_int
    rw [← symGaussJointLaw_def] at hce
    filter_upwards [hce] with ω hω; rw [condMeanScore_def, hω, integral_symGaussKernelProd]; ring
  have hICC_eq : scoreOuterMatrix P S_c () () = symGaussICC δ σSq := by
    rw [scoreOuterMatrix_apply]; dsimp only [P]
    rw [symGaussJointLaw_def, Measure.integral_compProd (by
        simpa only [sq, ← symGaussJointLaw_def] using hS_memLp.integrable_sq), symGaussICC_def]
    congr 1 with y; rw [integral_symGaussKernelProd]; ring
  have hMiss_eq :
      weightedCondVarMatrix P (MeasurableSpace.comap Prod.fst inferInstance)
          (fun ω ↦ Real.sigmoid (α₀ + α₁ * Real.binEntropy (Real.sigmoid (δ * ω.1 / (σSq : ℝ)))))
          S_c () () =
        symGaussICCMissWeighted δ σSq r := by
    rw [weightedCondVarMatrix_apply]
    let sy : ℝ → ℝ := fun y ↦
      Real.sigmoid (δ * y / (σSq : ℝ)) * symGaussScore (σSq : ℝ) δ y 0 +
        (1 - Real.sigmoid (δ * y / (σSq : ℝ))) * symGaussScore (σSq : ℝ) δ y 1
    have hcongr : (fun ω : ℝ × Fin 2 × Bool ↦
          Real.sigmoid (α₀ + α₁ * Real.binEntropy (Real.sigmoid (δ * ω.1 / (σSq : ℝ)))) *
            (S_c ω () -
              condMeanScore P (MeasurableSpace.comap Prod.fst inferInstance) S_c ω ()) *
            (S_c ω () -
              condMeanScore P (MeasurableSpace.comap Prod.fst inferInstance) S_c ω ())) =ᵐ[P]
        fun ω ↦ r ω.1 * (symGaussScore (σSq : ℝ) δ ω.1 ω.2.1 - sy ω.1) ^ 2 := by
      filter_upwards [hsy_ae] with ω hω
      simp only [S_c, r, sy, symGaussMissingProb_def]; rw [hω]; ring
    have h_meas_diff : Measurable (fun ω : ℝ × Fin 2 × Bool ↦
        r ω.1 * (symGaussScore (σSq : ℝ) δ ω.1 ω.2.1 - sy ω.1) ^ 2) := by
      have hτ : Measurable (fun y : ℝ ↦ Real.sigmoid (δ * y / (σSq : ℝ))) :=
        continuous_sigmoid.measurable.comp (by fun_prop)
      have hsy_m : Measurable sy := (hτ.mul (measurable_symGaussScore' _ δ 0)).add
        ((measurable_const.sub hτ).mul (measurable_symGaussScore' _ δ 1))
      exact ((measurable_symGaussMissingProb δ σSq α₀ α₁).comp hY).mul
        (((measurable_symGaussScore_joint _ δ).sub (hsy_m.comp hY)).pow_const 2)
    have hint_diff : Integrable (fun ω : ℝ × Fin 2 × Bool ↦
        r ω.1 * (symGaussScore (σSq : ℝ) δ ω.1 ω.2.1 - sy ω.1) ^ 2)
        (symGaussMixLaw δ σSq ⊗ₘ κ) := by
      rw [← symGaussJointLaw_def]
      refine integrable_symGaussJointLaw_of_bound δ σSq α₀ α₁ h_meas_diff 0 (1 / (σSq : ℝ) ^ 2)
        fun ω ↦ ?_
      rw [abs_of_nonneg (mul_nonneg (symGaussMissingProb_pos _ _ _ _ _).le (sq_nonneg _)), zero_add]
      set τ := Real.sigmoid (δ * ω.1 / (σSq : ℝ))
      have hgap : |symGaussScore (σSq : ℝ) δ ω.1 ω.2.1 - sy ω.1| ≤ |ω.1 / (σSq : ℝ)| := by
        by_cases hz : ω.2.1 = 0
        · rw [hz, show symGaussScore (σSq : ℝ) δ ω.1 0 - sy ω.1 = (1 - τ) * (ω.1 / (σSq : ℝ)) by
              simp only [sy, τ]; rw [← symGaussScore_diff (σSq : ℝ) δ ω.1]; ring,
            abs_mul, abs_of_nonneg (sub_nonneg.2 (Real.sigmoid_le_one _))]
          exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self 1 (Real.sigmoid_nonneg _))
        · have hz1 : ω.2.1 = 1 := Fin.ext (by omega)
          rw [hz1,
            show symGaussScore (σSq : ℝ) δ ω.1 1 - sy ω.1 = -(τ * (ω.1 / (σSq : ℝ))) by
              simp only [sy, τ]; rw [← symGaussScore_diff (σSq : ℝ) δ ω.1]; ring,
            abs_neg, abs_mul, abs_of_nonneg (Real.sigmoid_nonneg _)]
          exact mul_le_of_le_one_left (abs_nonneg _) (Real.sigmoid_le_one _)
      have hsq_le : (symGaussScore (σSq : ℝ) δ ω.1 ω.2.1 - sy ω.1) ^ 2 ≤
          ω.1 ^ 2 / (σSq : ℝ) ^ 2 := by
        rw [← sq_abs, ← div_pow, ← sq_abs (ω.1 / (σSq : ℝ))]
        exact pow_le_pow_left₀ (abs_nonneg _) hgap 2
      exact (mul_le_mul (symGaussMissingProb_lt_one _ _ _ _ _).le hsq_le (sq_nonneg _)
        zero_le_one).trans_eq (by ring)
    rw [integral_congr_ae hcongr]; dsimp only [P]
    rw [symGaussJointLaw_def, Measure.integral_compProd hint_diff, symGaussICCMissWeighted_def]
    congr 1 with y; rw [integral_symGaussKernelProd]
    have hexp := symGaussCondVar_expand (σSq : ℝ) δ y; dsimp only at hexp
    set τ := Real.sigmoid (δ * y / (σSq : ℝ))
    have hexp' : r y * (τ * (symGaussScore (σSq : ℝ) δ y 0 - sy y) ^ 2 +
        (1 - τ) * (symGaussScore (σSq : ℝ) δ y 1 - sy y) ^ 2) =
        r y * (τ * (1 - τ) * y ^ 2 / (σSq : ℝ) ^ 2) := by
      simpa only [sy, τ] using congrArg (r y * ·) hexp
    have h1 : τ * (r y * (r y * (symGaussScore (σSq : ℝ) δ y 0 - sy y) ^ 2) +
        (1 - r y) * (r y * (symGaussScore (σSq : ℝ) δ y 0 - sy y) ^ 2)) +
        (1 - τ) * (r y * (r y * (symGaussScore (σSq : ℝ) δ y 1 - sy y) ^ 2) +
          (1 - r y) * (r y * (symGaussScore (σSq : ℝ) δ y 1 - sy y) ^ 2)) =
        r y * (τ * (symGaussScore (σSq : ℝ) δ y 0 - sy y) ^ 2 +
          (1 - τ) * (symGaussScore (σSq : ℝ) δ y 1 - sy y) ^ 2) := by ring
    rw [h1, hexp']; ring
  have hMech_eq :
      mechCurvatureMatrix P
          (fun ω ↦
            Real.sigmoid (α₀ + α₁ * Real.binEntropy (Real.sigmoid (δ * ω.1 / (σSq : ℝ)))) *
              (1 - Real.sigmoid (α₀ + α₁ * Real.binEntropy (Real.sigmoid (δ * ω.1 / (σSq : ℝ))))))
          (fun ω _ ↦ α₁ * symGaussEntropySens (σSq : ℝ) δ ω.1 * (ω.1 / (σSq : ℝ))) () () =
        symGaussIMech δ σSq α₀ α₁ := by
    rw [mechCurvatureMatrix_apply, symGaussIMech_def]
    have hfst : P.map Prod.fst = symGaussMixLaw δ σSq := by rw [← Measure.fst, symGaussJointLaw_fst]
    let g : ℝ → ℝ := fun y ↦ r y * (1 - r y) *
      (α₁ * symGaussEntropySens (σSq : ℝ) δ y * (y / (σSq : ℝ))) *
      (α₁ * symGaussEntropySens (σSq : ℝ) δ y * (y / (σSq : ℝ)))
    have hg_meas : Measurable g := by
      have hr : Measurable r := measurable_symGaussMissingProb δ σSq α₀ α₁
      have hη :
          Measurable (fun y : ℝ ↦ α₁ * symGaussEntropySens (σSq : ℝ) δ y * (y / (σSq : ℝ))) :=
        (measurable_const.mul (measurable_symGaussEntropySens _ δ)).mul (measurable_id.div_const _)
      exact ((hr.mul (measurable_const.sub hr)).mul hη).mul hη
    have hmap : ∫ ω, g ω.1 ∂P = ∫ y, g y ∂(symGaussMixLaw δ σSq) := by
      rw [← hfst, integral_map hY.aemeasurable hg_meas.aestronglyMeasurable]
    simp_rw [← symGaussMissingProb_def]
    rw [show (∫ ω, r ω.1 * (1 - r ω.1) *
        (α₁ * symGaussEntropySens (σSq : ℝ) δ ω.1 * (ω.1 / (σSq : ℝ))) *
        (α₁ * symGaussEntropySens (σSq : ℝ) δ ω.1 * (ω.1 / (σSq : ℝ))) ∂P) = ∫ ω, g ω.1 ∂P
        from rfl, hmap, ← integral_const_mul]
    congr 1 with y; simp only [g]; ring
  rw [hICC_eq, hMiss_eq, hMech_eq]

end DecompositionBridge

/-! ### Numerical Check in Section 4.1 (`μ = 0.6`, `σ² = 1`, `δ = 1.2`) -/

section NumericalErratum

/-- Exact complete-data Fisher information at `μ = 0.6`, `σ² = 1` (`δ = 1.2`): `1 / 4 = 0.25`. -/
theorem symGaussICC_sectionFourExample : symGaussICC 1.2 1 = 1 / 4 := by
  simpa using symGaussICC_eq (1.2 : ℝ) (σSq := 1) one_pos

/-- Total-covariance bound at `μ = 0.6`, `σ² = 1` (`δ = 1.2`): `I_CC^(miss),(δ) ≤ 1 / 4`. -/
theorem symGaussICCMiss_sectionFourExample_le_quarter : symGaussICCMiss 1.2 1 ≤ 1 / 4 := by
  simpa using symGaussICCMiss_le_inv_four_mul (1.2 : ℝ) (σSq := 1) one_pos

/-- Elementary variance upper bound at `μ = 0.6`, `σ² = 1` (`δ = 1.2`):
`I_CC^(miss),(δ) ≤ (1 + 0.6²) / 4 = 0.34`. -/
theorem symGaussICCMiss_sectionFourExample_le_var_bound :
    symGaussICCMiss 1.2 1 ≤ (1 + 0.6 ^ 2) / 4 := by
  have h := symGaussICCMiss_le_var_bound (1.2 : ℝ) (σSq := 1) one_pos; norm_num at h ⊢; exact h

/-- Disproof of the reported Monte Carlo value `I_CC^(miss),(δ) = 0.41` at `μ = 0.6`, `σ² = 1`:
`symGaussICCMiss 1.2 1 < 41 / 100`. -/
theorem symGaussICCMiss_sectionFourExample_lt_reported : symGaussICCMiss 1.2 1 < 41 / 100 :=
  symGaussICCMiss_sectionFourExample_le_quarter.trans_lt (by norm_num)

/-- Lower bound on the non-informative baseline at `μ = 0.6`, `σ² = 1`, `γ = 0.5`:
`1 / 8 ≤ symGaussIMCAR 1.2 1 (1 / 2)`. -/
theorem symGaussIMCAR_sectionFourExample_ge_eighth : 1 / 8 ≤ symGaussIMCAR 1.2 1 (1 / 2) := by
  rw [symGaussIMCAR_def, symGaussICC_sectionFourExample]
  linarith [symGaussICCMiss_sectionFourExample_le_quarter]

end NumericalErratum

/-! ### Cost–Benefit Budget Allocation -/

section CostBenefitBudget

/-- Total sample size `n = C / (1 + c(1 - γ))` achievable under budget `C`, unit feature cost `1`,
additional labeling cost `c`, and missingness rate `γ`. -/
def budgetTotalSample (C c γ : ℝ) : ℝ := C / (1 + c * (1 - γ))

/-- Definitional unfolding of `budgetTotalSample`. -/
lemma budgetTotalSample_def (C c γ : ℝ) :
    budgetTotalSample C c γ = C / (1 + c * (1 - γ)) := by rfl

/-- Number of labeled observations `n_ℓ = (1 - γ) C / (1 + c(1 - γ))` under budget `C`. -/
def budgetLabeledSample (C c γ : ℝ) : ℝ := (1 - γ) * C / (1 + c * (1 - γ))

/-- Definitional unfolding of `budgetLabeledSample`. -/
lemma budgetLabeledSample_def (C c γ : ℝ) :
    budgetLabeledSample C c γ = (1 - γ) * C / (1 + c * (1 - γ)) := by rfl

/-- Fully supervised sample size `n_0 = C / (1 + c)` when all observations are labeled (`γ = 0`). -/
def budgetSupervisedSample (C c : ℝ) : ℝ := C / (1 + c)

/-- Definitional unfolding of `budgetSupervisedSample`. -/
lemma budgetSupervisedSample_def (C c : ℝ) : budgetSupervisedSample C c = C / (1 + c) := by rfl

/-- At `γ = 0`, `budgetTotalSample` reduces to `budgetSupervisedSample`. -/
@[simp, grind =] lemma budgetTotalSample_zero_gamma (C c : ℝ) :
    budgetTotalSample C c 0 = budgetSupervisedSample C c := by
  simp [budgetTotalSample_def, budgetSupervisedSample_def]

/-- At `γ = 0`, `budgetLabeledSample` reduces to `budgetSupervisedSample`. -/
@[simp, grind =] lemma budgetLabeledSample_zero_gamma (C c : ℝ) :
    budgetLabeledSample C c 0 = budgetSupervisedSample C c := by
  simp [budgetLabeledSample_def, budgetSupervisedSample_def]

/-- At `γ = 1`, `budgetLabeledSample` vanishes. -/
@[simp, grind =] lemma budgetLabeledSample_one_gamma (C c : ℝ) :
    budgetLabeledSample C c 1 = 0 := by simp [budgetLabeledSample_def]

/-- When labeling is free (`c = 0`), `budgetSupervisedSample` equals the total budget `C`. -/
@[simp, grind =] lemma budgetSupervisedSample_zero_cost (C : ℝ) :
    budgetSupervisedSample C 0 = C := by simp [budgetSupervisedSample_def]

/-- Budget constraint identity `n + c * n_ℓ = C` whenever `1 + c * (1 - γ) ≠ 0`. -/
theorem budget_constraint_eq (C c γ : ℝ) (hden : 1 + c * (1 - γ) ≠ 0) :
    budgetTotalSample C c γ + c * budgetLabeledSample C c γ = C := by
  rw [budgetTotalSample_def, budgetLabeledSample_def]; field_simp

/-- Labeled-fraction identity `n_ℓ = (1 - γ) * n`. -/
theorem budgetLabeledSample_eq_mul (C c γ : ℝ) :
    budgetLabeledSample C c γ = (1 - γ) * budgetTotalSample C c γ := by
  rw [budgetLabeledSample_def, budgetTotalSample_def, mul_div_assoc']

/-- Under `0 ≤ C`, `0 ≤ c`, and `γ ∈ [0, 1]`, semi-supervision collects at least as many feature
vectors as full supervision: `n_0 ≤ n`. -/
theorem budgetSupervisedSample_le_budgetTotalSample {C c γ : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : budgetSupervisedSample C c ≤ budgetTotalSample C c γ := by
  rw [budgetSupervisedSample_def, budgetTotalSample_def]
  exact div_le_div_of_nonneg_left hC (by nlinarith) (by nlinarith)

/-- Under `0 ≤ C`, `0 ≤ c`, and `γ ∈ [0, 1]`, semi-supervision labels at most as many observations
as full supervision: `n_ℓ ≤ n_0`. -/
theorem budgetLabeledSample_le_budgetSupervisedSample {C c γ : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : budgetLabeledSample C c γ ≤ budgetSupervisedSample C c := by
  rw [budgetLabeledSample_def, budgetSupervisedSample_def,
    div_le_div_iff₀ (by nlinarith) (by linarith)]; nlinarith

/-- Total feature sample size `n(γ)` is monotone nondecreasing in `γ ≤ 1` when `0 ≤ C` and
`0 ≤ c`. -/
theorem budgetTotalSample_mono_gamma {C c γ₁ γ₂ : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hγ : γ₁ ≤ γ₂) (hγ₂ : γ₂ ≤ 1) : budgetTotalSample C c γ₁ ≤ budgetTotalSample C c γ₂ := by
  rw [budgetTotalSample_def, budgetTotalSample_def]
  exact div_le_div_of_nonneg_left hC (by nlinarith) (by nlinarith)

/-- Labeled sample size `n_ℓ(γ)` is monotone nonincreasing in `γ ≤ 1` when `0 ≤ C` and `0 ≤ c`. -/
theorem budgetLabeledSample_anti_gamma {C c γ₁ γ₂ : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hγ : γ₁ ≤ γ₂) (hγ₂ : γ₂ ≤ 1) : budgetLabeledSample C c γ₂ ≤ budgetLabeledSample C c γ₁ := by
  rw [budgetLabeledSample_def, budgetLabeledSample_def,
    div_le_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith

end CostBenefitBudget

end Papers.arxiv_2608_23960
