module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Lvov, "A dynamic point of view on
   universality for random matrices over finite local rings", arXiv:2609.10894v1,
   https://arxiv.org/abs/2609.10894v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Disintegration.Basic

/-!
# Finite Uniform Measures, Abelian Fourier-TV Bounds, and Total-Variation Helpers

Foundational measure-theoretic, Fourier-analytic, and combinatorial inequalities for finite
probability spaces and finite abelian groups, supporting the universality and Markov-chain
total-variation bounds in `arXiv:2609.10894v1`.

## Main declarations

* Finite uniform probability measure:
  `uniformFinMeasure`, `uniformFinMeasure_def`, `uniformFinMeasure_apply`,
  `isProbabilityMeasure_uniformFinMeasure`, `uniformFinMeasure_singleton`,
  `uniformFinMeasure_real_singleton`, `uniformFinMeasure_map_equiv`,
  `uniformFinMeasure_map_measurableEquiv`, `uniformFinMeasure_map_add_const`,
  `integral_uniformFinMeasure`.
* Finite abelian group character orthogonality and Fourier-TV bound:
  `sum_addChar_eq_card_ite`, `sum_apply_eq_card_ite`,
  `four_mul_probTvDist_sq_le_sum_sq_fourier`.
* Total-variation data-processing and disintegration inequalities:
  `probTvDist_map_le`, `probTvDist_comp_le`, `probTvDist_compProd_eq_sum`,
  `probTvDist_bind_le`, `probTvDist_compProd_le`, `condSlice`,
  `isProbabilityMeasure_condSlice`, `condSlice_real_singleton`,
  `condSliceKernel`, `compProd_condSliceKernel`, `probTvDist_eq_sum_condSlice`,
  `probTvDist_prod_le_condSlice`.
* Elementary binomial union-bound inequalities:
  `choose_mul_pow_le_one_add_pow`, `sum_choose_mul_pow_le_sub_one`,
  `sum_choose_mul_pow_le`, `sum_range_choose_mul_pow_le`, `one_add_pow_le_exp`,
  `sum_choose_mul_pow_le_exp`.

## Source correspondence

* Supports the total-variation, finite abelian Fourier, and conditioning steps underlying
  `arXiv:2609.10894v1` (Section 2).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Complex Finset
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2609_10894

/-! ### 1. Finite uniform probability measure -/

section UniformFinMeasure

/-- The uniform probability measure on a finite measurable space, defined as
`(Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count`. -/
@[expose]
noncomputable def uniformFinMeasure (α : Type*) [Fintype α] [MeasurableSpace α] : Measure α :=
  (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional unfolding of `uniformFinMeasure`. -/
theorem uniformFinMeasure_def (α : Type*) [Fintype α] [MeasurableSpace α] :
    uniformFinMeasure α = (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count := rfl

/-- On any measurable set `s`, `uniformFinMeasure α s = (Fintype.card α : ℝ≥0∞)⁻¹ * s.encard`. -/
theorem uniformFinMeasure_apply {α : Type*} [Fintype α] [MeasurableSpace α]
    {s : Set α} (hs : MeasurableSet s) :
    uniformFinMeasure α s = (Fintype.card α : ℝ≥0∞)⁻¹ * s.encard := by
  rw [uniformFinMeasure_def, smul_apply, smul_eq_mul, Measure.count_apply hs]

instance isFiniteMeasure_uniformFinMeasure (α : Type*) [Fintype α] [MeasurableSpace α] :
    IsFiniteMeasure (uniformFinMeasure α) where
  measure_univ_lt_top := by
    rw [uniformFinMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ]
    have hcard : (ENat.card α : ℝ≥0∞) = (Fintype.card α : ℝ≥0∞) := by
      simp
    rw [hcard]
    rcases eq_or_ne (Fintype.card α) 0 with h0 | hpos
    · simp [h0]
    · have hne : (Fintype.card α : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos
      rw [ENNReal.inv_mul_cancel hne (ENNReal.natCast_ne_top _)]
      exact ENNReal.one_lt_top

instance isProbabilityMeasure_uniformFinMeasure (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] : IsProbabilityMeasure (uniformFinMeasure α) where
  measure_univ := by
    rw [uniformFinMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
      ← Nat.card_eq_fintype_card]
    have hpos : (Nat.card α : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast Nat.card_pos.ne'
    have htop : (Nat.card α : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    simpa [Nat.card_eq_fintype_card] using ENNReal.inv_mul_cancel hpos htop

@[simp]
theorem uniformFinMeasure_singleton {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (x : α) :
    uniformFinMeasure α {x} = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  rw [uniformFinMeasure_def, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

@[simp]
theorem uniformFinMeasure_real_singleton {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (x : α) :
    (uniformFinMeasure α).real {x} = (Fintype.card α : ℝ)⁻¹ := by
  rw [measureReal_def, uniformFinMeasure_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma measurable_of_finite_singleton {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

/-- Pushing `uniformFinMeasure α` forward along an equivalence `e : α ≃ β` yields
`uniformFinMeasure β`. -/
theorem uniformFinMeasure_map_equiv {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (e : α ≃ β) :
    (uniformFinMeasure α).map e = uniformFinMeasure β := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  have he : Measurable e := measurable_of_finite_singleton e
  rw [Measure.map_apply he (measurableSet_singleton y),
    show e ⁻¹' {y} = {e.symm y} by ext x; simp [Equiv.eq_symm_apply],
    uniformFinMeasure_singleton, uniformFinMeasure_singleton, Fintype.card_congr e]

/-- Pushing `uniformFinMeasure α` forward along a measurable equivalence `e : α ≃ᵐ β` yields
`uniformFinMeasure β`. -/
theorem uniformFinMeasure_map_measurableEquiv {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β) :
    (uniformFinMeasure α).map e = uniformFinMeasure β := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, uniformFinMeasure_apply (e.measurable hs),
    uniformFinMeasure_apply hs, Fintype.card_congr e.toEquiv]
  congr 1
  have himg : e ⁻¹' s = e.symm '' s := by
    ext x
    exact ⟨fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa using hy⟩
  rw [himg, e.symm.injective.encard_image]

/-- Translation invariance of `uniformFinMeasure` on a finite additive group. -/
theorem uniformFinMeasure_map_add_const {G : Type*} [AddGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (c : G) :
    (uniformFinMeasure G).map (fun x ↦ x + c) = uniformFinMeasure G :=
  uniformFinMeasure_map_equiv (Equiv.addRight c)

/-- Expectation with respect to `uniformFinMeasure α` is the uniform average over `α`. -/
theorem integral_uniformFinMeasure {α E : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : α → E) :
    ∫ x, f x ∂(uniformFinMeasure α) = (Fintype.card α : ℝ)⁻¹ • ∑ x : α, f x := by
  rw [integral_fintype Integrable.of_finite]
  simp_rw [uniformFinMeasure_real_singleton, ← Finset.smul_sum]

end UniformFinMeasure

/-! ### 2. Finite abelian group character orthogonality and Fourier-TV bound -/

section FiniteAbelianFourier

/-- Character orthogonality over the dual group `AddChar G ℂ`:
`∑ χ : AddChar G ℂ, χ g = if g = 0 then |G| else 0`. -/
theorem sum_addChar_eq_card_ite {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (g : G) :
    (∑ χ : AddChar G ℂ, (χ g : ℂ)) = if g = 0 then (Fintype.card G : ℂ) else 0 :=
  AddChar.sum_apply_eq_ite g

/-- Character orthogonality over the group `G`:
`∑ g : G, χ g = if χ = 1 then |G| else 0`. -/
theorem sum_apply_eq_card_ite {G : Type*} [AddCommGroup G] [Fintype G] (χ : AddChar G ℂ) :
    (∑ g : G, (χ g : ℂ)) = if χ = 1 then (Fintype.card G : ℂ) else 0 := by
  classical
  simpa only [AddChar.one_eq_zero] using AddChar.sum_eq_ite χ

private lemma char_sum_mul_conj_char {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (x y : G) :
    (∑ χ : AddChar G ℂ, (χ x : ℂ) * starRingEnd ℂ (χ y : ℂ)) =
      if x = y then (Fintype.card G : ℂ) else 0 := by
  have hterm (χ : AddChar G ℂ) : (χ x : ℂ) * starRingEnd ℂ (χ y : ℂ) = (χ (x - y) : ℂ) := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, sub_eq_add_neg]
  simp_rw [hterm, sum_addChar_eq_card_ite]
  by_cases hxy : x = y
  · simp [hxy]
  · simp [hxy, sub_eq_zero]

private lemma plancherel_centered {G : Type*} [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    (Fintype.card G : ℝ) * ∑ x : G, (f x) ^ 2 =
      ∑ χ : AddChar G ℂ, ‖∑ x : G, (f x : ℂ) * (χ x : ℂ)‖ ^ 2 := by
  classical
  refine Complex.ofReal_injective ?_
  have hnorm (χ : AddChar G ℂ) :
      (‖∑ x : G, (f x : ℂ) * (χ x : ℂ)‖ : ℂ) ^ 2 =
        ∑ x : G, ∑ y : G, (f x : ℂ) * (f y : ℂ) * ((χ x : ℂ) * starRingEnd ℂ (χ y : ℂ)) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      map_sum]
    simp_rw [map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  have hsum :
      ((∑ χ : AddChar G ℂ, ‖∑ x : G, (f x : ℂ) * (χ x : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ((Fintype.card G : ℝ) * ∑ x : G, (f x) ^ 2 : ℝ) := by
    push_cast
    simp_rw [hnorm]
    rw [Finset.sum_comm]
    have hswap :
        (∑ x : G, ∑ χ : AddChar G ℂ, ∑ y : G,
          (f x : ℂ) * (f y : ℂ) * ((χ x : ℂ) * starRingEnd ℂ (χ y : ℂ))) =
        ∑ x : G, ∑ y : G, ∑ χ : AddChar G ℂ,
          (f x : ℂ) * (f y : ℂ) * ((χ x : ℂ) * starRingEnd ℂ (χ y : ℂ)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap]
    have hinner (x y : G) :
        (∑ χ : AddChar G ℂ, (f x : ℂ) * (f y : ℂ) * ((χ x : ℂ) * starRingEnd ℂ (χ y : ℂ))) =
          (f x : ℂ) * (f y : ℂ) * ∑ χ : AddChar G ℂ, (χ x : ℂ) * starRingEnd ℂ (χ y : ℂ) := by
      rw [← Finset.mul_sum]
    simp_rw [hinner, char_sum_mul_conj_char, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, ← Finset.sum_mul]
    rw [mul_comm (Fintype.card G : ℂ)]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  exact hsum.symm

/-- **Upper bound lemma (Plancherel + Cauchy-Schwarz)** on a finite abelian group `G`:
`4 * d_TV(μ, Unif(G)) ^ 2 ≤ ∑_{χ ≠ 1} |∫ χ dμ| ^ 2`. -/
theorem four_mul_probTvDist_sq_le_sum_sq_fourier {G : Type*} [AddCommGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (μ : Measure G) [IsProbabilityMeasure μ] :
    4 * (probTvDist μ (uniformFinMeasure G)) ^ 2 ≤
      ∑ χ : AddChar G ℂ, if χ = 1 then 0 else ‖∫ x, (χ x : ℂ) ∂μ‖ ^ 2 := by
  classical
  let f : G → ℝ := fun x ↦ μ.real {x} - (uniformFinMeasure G).real {x}
  have htv : 2 * probTvDist μ (uniformFinMeasure G) = ∑ x : G, |f x| := by
    rw [InformationTheory.probTvDist_eq_half_sum_abs]
    ring
  have hcs : (∑ x : G, |f x|) ^ 2 ≤ (Fintype.card G : ℝ) * ∑ x : G, (f x) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G) (fun _ ↦ (1 : ℝ))
      (fun x ↦ |f x|)
    simpa [sq_abs] using h
  have hplan := plancherel_centered f
  have hfourier (χ : AddChar G ℂ) :
      ‖∑ x : G, (f x : ℂ) * (χ x : ℂ)‖ ^ 2 =
        if χ = 1 then 0 else ‖∫ x, (χ x : ℂ) ∂μ‖ ^ 2 := by
    have hint_eq : ∫ x, (χ x : ℂ) ∂μ = ∑ x : G, (μ.real {x} : ℂ) * (χ x : ℂ) := by
      rw [integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Complex.real_smul]
    have hsub : ∑ x : G, (f x : ℂ) * (χ x : ℂ) =
        ∫ x, (χ x : ℂ) ∂μ - (Fintype.card G : ℂ)⁻¹ * ∑ x : G, (χ x : ℂ) := by
      have hterm (x : G) :
          (f x : ℂ) * (χ x : ℂ) =
            (μ.real {x} : ℂ) * (χ x : ℂ) - (Fintype.card G : ℂ)⁻¹ * (χ x : ℂ) := by
        simp only [f, uniformFinMeasure_real_singleton, Complex.ofReal_sub, Complex.ofReal_inv,
          Complex.ofReal_natCast, sub_mul]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hint_eq]
    rw [hsub, sum_apply_eq_card_ite]
    split_ifs with hχ
    · have h1 : ∫ x, (χ x : ℂ) ∂μ = 1 := by
        simp [hχ, integral_const]
      have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [h1, inv_mul_cancel₀ hG, sub_self, norm_zero, sq, mul_zero]
    · rw [mul_zero, sub_zero]
  have h4 : 4 * (probTvDist μ (uniformFinMeasure G)) ^ 2 = (∑ x : G, |f x|) ^ 2 := by
    rw [← htv]; ring
  rw [h4]
  calc (∑ x : G, |f x|) ^ 2
      ≤ (Fintype.card G : ℝ) * ∑ x : G, (f x) ^ 2 := hcs
    _ = ∑ χ : AddChar G ℂ, ‖∑ x : G, (f x : ℂ) * (χ x : ℂ)‖ ^ 2 := hplan
    _ = ∑ χ : AddChar G ℂ, if χ = 1 then 0 else ‖∫ x, (χ x : ℂ) ∂μ‖ ^ 2 :=
        Finset.sum_congr rfl fun χ _ ↦ hfourier χ

end FiniteAbelianFourier

/-! ### 3. Total-variation helper inequalities -/

section TotalVariationHelpers

/-- Data-processing inequality for deterministic measurable maps:
`probTvDist (μ.map f) (ν.map f) ≤ probTvDist μ ν`. -/
theorem probTvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → β} (hf : Measurable f) :
    probTvDist (μ.map f) (ν.map f) ≤ probTvDist μ ν := by
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB, measureReal_def, measureReal_def, Measure.map_apply hf hB,
      Measure.map_apply hf hB]
    exact abs_measureReal_sub_le_probTvDist μ ν (hf hB)
  · simp [hB, probTvDist_nonneg]

/-- Data-processing inequality for Markov kernels:
`probTvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ probTvDist μ ν`. -/
theorem probTvDist_comp_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (κ : Kernel α β) [IsMarkovKernel κ] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ probTvDist μ ν := by
  rw [probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · rw [ciSup_pos hB]
    let h : α → ℝ := fun a ↦ (κ a B).toReal - 1 / 2
    have hh_meas : Measurable h := ((κ.measurable_coe hB).ennreal_toReal).sub_const (1 / 2)
    have hh_bound (ρ : Measure α) : ∀ᵐ a ∂ρ, |h a| ≤ 1 / 2 := Filter.Eventually.of_forall fun a ↦ by
      have h0 : 0 ≤ (κ a B).toReal := ENNReal.toReal_nonneg
      have h1 : (κ a B).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
      dsimp only [h]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hint (ρ : Measure α) [IsProbabilityMeasure ρ] :
        (κ ∘ₘ ρ).real B - 1 / 2 = ∫ a, h a ∂ρ := by
      have hint0 : Integrable (fun a ↦ (κ a B).toReal) ρ :=
        Integrable.of_bound ((κ.measurable_coe hB).ennreal_toReal).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun a ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
      have hsub : ∫ a, h a ∂ρ = (∫ a, (κ a B).toReal ∂ρ) - ∫ _, (1 / 2 : ℝ) ∂ρ :=
        integral_sub hint0 (integrable_const _)
      have hhalf : ∫ _, (1 / 2 : ℝ) ∂ρ = 1 / 2 := by simp [integral_const]
      rw [measureReal_def, Measure.bind_apply hB κ.aemeasurable,
        ← integral_toReal (κ.measurable_coe hB).aemeasurable
          (Filter.Eventually.of_forall fun a ↦ measure_lt_top (κ a) B),
        hsub, hhalf]
    have heq_diff : (κ ∘ₘ μ).real B - (κ ∘ₘ ν).real B = ∫ a, h a ∂μ - ∫ a, h a ∂ν := by
      linarith [hint μ, hint ν]
    rw [heq_diff]
    have hdiff := abs_integral_sub_integral_le_two_mul_probTvDist μ ν hh_meas (by norm_num)
      (hh_bound μ) (hh_bound ν)
    linarith
  · simp [hB, probTvDist_nonneg]

/-- Exact disintegration formula for the total-variation distance of two composition-products
sharing the same first marginal on a finite measurable space `α` and finite space `β`:
`probTvDist (π ⊗ₘ κ₁) (π ⊗ₘ κ₂) = ∑ a : α, π.real {a} * probTvDist (κ₁ a) (κ₂ a)`. -/
theorem probTvDist_compProd_eq_sum {α β : Type*} [Fintype α] [Finite β] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (π : Measure α) [IsProbabilityMeasure π] (κ₁ κ₂ : Kernel α β)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    probTvDist (π ⊗ₘ κ₁) (π ⊗ₘ κ₂) = ∑ a : α, π.real {a} * probTvDist (κ₁ a) (κ₂ a) := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  have hpt (κ : Kernel α β) [IsMarkovKernel κ] (a : α) (b : β) :
      (π ⊗ₘ κ).real {(a, b)} = π.real {a} * (κ a).real {b} := by
    rw [measureReal_def, ← Set.singleton_prod_singleton,
      Measure.compProd_apply_prod (measurableSet_singleton a) (measurableSet_singleton b),
      Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul, ENNReal.toReal_mul]
    simp [measureReal_def]
  rw [InformationTheory.probTvDist_eq_half_sum_abs, Fintype.sum_prod_type]
  simp_rw [hpt κ₁, hpt κ₂, ← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg,
    ← Finset.mul_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [InformationTheory.probTvDist_eq_half_sum_abs]
  ring

/-- Composition-product total-variation triangle bound on a finite measurable space `α` and finite
space `β`:
`probTvDist (μ ⊗ₘ κ₁) (ν ⊗ₘ κ₂) ≤ probTvDist μ ν + ∑ a, μ.real {a} * probTvDist (κ₁ a) (κ₂ a)`. -/
theorem probTvDist_compProd_le {α β : Type*} [Fintype α] [Finite β] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ₁ κ₂ : Kernel α β) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    probTvDist (μ ⊗ₘ κ₁) (ν ⊗ₘ κ₂) ≤
      probTvDist μ ν + ∑ a : α, μ.real {a} * probTvDist (κ₁ a) (κ₂ a) := by
  have h1 : probTvDist (μ ⊗ₘ κ₁) (μ ⊗ₘ κ₂) = ∑ a : α, μ.real {a} * probTvDist (κ₁ a) (κ₂ a) :=
    probTvDist_compProd_eq_sum μ κ₁ κ₂
  have h2 : probTvDist (μ ⊗ₘ κ₂) (ν ⊗ₘ κ₂) ≤ probTvDist μ ν := by
    have hcomp (π : Measure α) [IsProbabilityMeasure π] :
        π ⊗ₘ κ₂ = (Kernel.id ×ₖ κ₂) ∘ₘ π := Measure.compProd_eq_comp_prod π κ₂
    rw [hcomp μ, hcomp ν]
    exact probTvDist_comp_le (Kernel.id ×ₖ κ₂) μ ν
  have htri := probTvDist_triangle (μ ⊗ₘ κ₁) (μ ⊗ₘ κ₂) (ν ⊗ₘ κ₂)
  linarith

/-- General finite-space bind total-variation bound:
`probTvDist (μ.bind κ₁) (ν.bind κ₂)` is at most
`probTvDist μ ν + ∑ a, μ.real {a} * probTvDist (κ₁ a) (κ₂ a)`. -/
theorem probTvDist_bind_le {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ₁ κ₂ : α → Measure β) [∀ a, IsProbabilityMeasure (κ₁ a)]
    [∀ a, IsProbabilityMeasure (κ₂ a)] :
    probTvDist (μ.bind κ₁) (ν.bind κ₂) ≤
      probTvDist μ ν + ∑ a : α, μ.real {a} * probTvDist (κ₁ a) (κ₂ a) := by
  let K₁ : Kernel α β := ⟨κ₁, measurable_of_finite_singleton κ₁⟩
  let K₂ : Kernel α β := ⟨κ₂, measurable_of_finite_singleton κ₂⟩
  have hK₁ : IsMarkovKernel K₁ := ⟨fun a ↦ inferInstance⟩
  have hK₂ : IsMarkovKernel K₂ := ⟨fun a ↦ inferInstance⟩
  have h1 : probTvDist (K₁ ∘ₘ μ) (K₂ ∘ₘ μ) ≤ ∑ a : α, μ.real {a} * probTvDist (κ₁ a) (κ₂ a) := by
    rw [probTvDist_eq_iSup_abs_measureReal_sub]
    refine ciSup_le fun B ↦ ?_
    by_cases hB : MeasurableSet B
    · rw [ciSup_pos hB]
      have heval (K : Kernel α β) [IsMarkovKernel K] :
          (K ∘ₘ μ).real B = ∑ a : α, μ.real {a} * (K a).real B := by
        rw [measureReal_def, Measure.bind_apply hB K.aemeasurable, lintegral_fintype]
        simp_rw [measureReal_def, ENNReal.toReal_sum fun a _ ↦
          ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_mul,
          mul_comm]
      rw [heval K₁, heval K₂, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg measureReal_nonneg]
      exact mul_le_mul_of_nonneg_left (abs_measureReal_sub_le_probTvDist (κ₁ a) (κ₂ a) hB)
        measureReal_nonneg
    · simp [hB, probTvDist_nonneg, Finset.sum_nonneg, mul_nonneg, measureReal_nonneg]
  have h2 : probTvDist (K₂ ∘ₘ μ) (K₂ ∘ₘ ν) ≤ probTvDist μ ν :=
    probTvDist_comp_le K₂ μ ν
  have htri : probTvDist (K₁ ∘ₘ μ) (K₂ ∘ₘ ν) ≤
      probTvDist (K₁ ∘ₘ μ) (K₂ ∘ₘ μ) + probTvDist (K₂ ∘ₘ μ) (K₂ ∘ₘ ν) :=
    probTvDist_triangle (K₁ ∘ₘ μ) (K₂ ∘ₘ μ) (K₂ ∘ₘ ν)
  change probTvDist (K₁ ∘ₘ μ) (K₂ ∘ₘ ν) ≤ _
  linarith

/-- Conditional slice probability measure on `β` given first coordinate `a : α`, defaulting to
`ρ.snd` when `ρ.fst {a} = 0`. -/
@[expose]
noncomputable def condSlice {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (ρ : Measure (α × β)) (a : α) : Measure β :=
  @ite _ (ρ.fst {a} = 0) (Classical.propDecidable _) ρ.snd
    ((ρ.fst {a})⁻¹ • ρ.comap (Prod.mk a))

/-- Definitional unfolding of `condSlice`. -/
theorem condSlice_def {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (ρ : Measure (α × β)) (a : α) :
    condSlice ρ a = @ite _ (ρ.fst {a} = 0) (Classical.propDecidable _) ρ.snd
      ((ρ.fst {a})⁻¹ • ρ.comap (Prod.mk a)) := rfl

instance isProbabilityMeasure_condSlice {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (ρ : Measure (α × β))
    [IsProbabilityMeasure ρ] (a : α) : IsProbabilityMeasure (condSlice ρ a) := by
  classical
  rw [condSlice_def]
  split_ifs with ha
  · infer_instance
  · constructor
    have hemb := measurableEmbedding_prodMk_left (α := α) (β := β) a
    have hpre : (Prod.fst ⁻¹' {a} : Set (α × β)) = {a} ×ˢ Set.univ := by ext ⟨x, y⟩; simp
    rw [smul_apply, smul_eq_mul, hemb.comap_apply, Set.image_univ,
      show Set.range (Prod.mk a) = {a} ×ˢ (Set.univ : Set β) by ext ⟨x, y⟩; simp [eq_comm],
      ← hpre, ← Measure.fst_apply (measurableSet_singleton a),
      ENNReal.inv_mul_cancel ha (measure_ne_top _ _)]

@[simp]
theorem condSlice_real_singleton {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] (ρ : Measure (α × β)) {a : α} (ha : ρ.fst {a} ≠ 0) (b : β) :
    (condSlice ρ a).real {b} = ρ.real {(a, b)} / ρ.fst.real {a} := by
  classical
  have hemb := measurableEmbedding_prodMk_left (α := α) (β := β) a
  rw [condSlice_def, ite_eq_right ha, measureReal_def, smul_apply, smul_eq_mul,
    hemb.comap_apply, Set.image_singleton, ENNReal.toReal_mul, ENNReal.toReal_inv,
    inv_mul_eq_div]
  rfl

/-- Conditional slice kernel packaged as a `Kernel α β` when `α` is finite. -/
@[expose]
noncomputable def condSliceKernel {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (ρ : Measure (α × β)) : Kernel α β :=
  ⟨condSlice ρ, fun s _ ↦ (Set.toFinite (condSlice ρ ⁻¹' s)).measurableSet⟩

/-- Definitional application of `condSliceKernel`. -/
@[simp]
theorem condSliceKernel_apply {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (ρ : Measure (α × β)) (a : α) :
    condSliceKernel ρ a = condSlice ρ a := rfl

instance isMarkovKernel_condSliceKernel {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (ρ : Measure (α × β))
    [IsProbabilityMeasure ρ] : IsMarkovKernel (condSliceKernel ρ) :=
  ⟨fun a ↦ inferInstanceAs (IsProbabilityMeasure (condSlice ρ a))⟩

/-- Every probability measure on `α × β` with finite `α` disintegrates as
`ρ.fst ⊗ₘ condSliceKernel ρ = ρ`. -/
theorem compProd_condSliceKernel {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (ρ : Measure (α × β))
    [IsProbabilityMeasure ρ] :
    ρ.fst ⊗ₘ condSliceKernel ρ = ρ := by
  classical
  ext s hs
  rw [Measure.compProd_apply hs, lintegral_fintype]
  have hunion : s = ⋃ a : α, ({a} ×ˢ Set.univ) ∩ s := by ext ⟨x, y⟩; simp
  have hsum : ρ s = ∑ a : α, ρ (({a} ×ˢ Set.univ) ∩ s) := by
    have hs_eq : ρ s = ρ (⋃ a : α, ({a} ×ˢ Set.univ) ∩ s) := by
      congr 1
    rw [hs_eq, measure_iUnion]
    · simp [tsum_fintype]
    · intro i j hij
      exact Set.disjoint_left.mpr fun ⟨x, y⟩ ⟨hx1, _⟩ ⟨hx2, _⟩ ↦
        hij (by simpa using hx1.1.symm.trans hx2.1)
    · intro a
      exact ((measurableSet_singleton a).prod MeasurableSet.univ).inter hs
  rw [hsum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [condSliceKernel_apply]
  have hpre : (Prod.fst ⁻¹' {a} : Set (α × β)) = {a} ×ˢ Set.univ := by ext ⟨x, y⟩; simp
  by_cases ha : ρ.fst {a} = 0
  · have hleft : condSlice ρ a (Prod.mk a ⁻¹' s) * ρ.fst {a} = 0 := by
      rw [ha, mul_zero]
    have hzero_fst : ρ ({a} ×ˢ Set.univ) = 0 := by
      rwa [← hpre, ← Measure.fst_apply (measurableSet_singleton a)]
    have hright : ρ (({a} ×ˢ Set.univ) ∩ s) = 0 :=
      measure_mono_null Set.inter_subset_left hzero_fst
    change condSlice ρ a (Prod.mk a ⁻¹' s) * ρ.fst {a} = _
    rw [hleft, hright]
  · have hemb := measurableEmbedding_prodMk_left (α := α) (β := β) a
    change condSlice ρ a (Prod.mk a ⁻¹' s) * ρ.fst {a} = _
    rw [condSlice_def, ite_eq_right ha, smul_apply, smul_eq_mul, hemb.comap_apply,
      mul_comm ((ρ.fst {a})⁻¹), mul_assoc, ENNReal.inv_mul_cancel ha (measure_ne_top _ _), mul_one]
    congr 1
    ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_preimage, Prod.mk.injEq, Set.mem_inter_iff,
      Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
    exact ⟨fun ⟨y', hy', hy1, hy2⟩ ↦ ⟨hy1.symm, hy1 ▸ hy2 ▸ hy'⟩,
      fun ⟨hx, hs⟩ ↦ ⟨y, hx ▸ hs, hx.symm, rfl⟩⟩

/-- Finite conditioning formula for two probability measures on `α × β` sharing the same first
marginal `π`:
`probTvDist μ ν = ∑ a : α, π.real {a} * probTvDist (condSlice μ a) (condSlice ν a)`. -/
theorem probTvDist_eq_sum_condSlice {α β : Type*} [Fintype α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ ν : Measure (α × β)) (π : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    (hμ : μ.map Prod.fst = π) (hν : ν.map Prod.fst = π) :
    probTvDist μ ν = ∑ a : α, π.real {a} * probTvDist (condSlice μ a) (condSlice ν a) := by
  have hμ' : μ.fst = π := hμ
  have hν' : ν.fst = π := hν
  have hdis_μ : μ = π ⊗ₘ condSliceKernel μ := by
    rw [← hμ', compProd_condSliceKernel μ]
  have hdis_ν : ν = π ⊗ₘ condSliceKernel ν := by
    rw [← hν', compProd_condSliceKernel ν]
  conv_lhs => rw [hdis_μ, hdis_ν]
  exact probTvDist_compProd_eq_sum π (condSliceKernel μ) (condSliceKernel ν)

/-- Conditioning inequality on a finite product space `α × β`:
`probTvDist μ ν ≤ probTvDist (μ.map Prod.fst) (ν.map Prod.fst) +
  ∑ a : α, (μ.map Prod.fst).real {a} * probTvDist (condSlice μ a) (condSlice ν a)`. -/
theorem probTvDist_prod_le_condSlice {α β : Type*} [Fintype α] [Finite β]
    [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ ν : Measure (α × β))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist μ ν ≤
      probTvDist (μ.map Prod.fst) (ν.map Prod.fst) +
        ∑ a : α, (μ.map Prod.fst).real {a} * probTvDist (condSlice μ a) (condSlice ν a) := by
  have h := probTvDist_compProd_le μ.fst ν.fst (condSliceKernel μ) (condSliceKernel ν)
  rw [compProd_condSliceKernel μ, compProd_condSliceKernel ν] at h
  exact h

end TotalVariationHelpers

/-! ### 4. Elementary binomial union-bound inequalities -/

section BinomialBounds

/-- Pointwise binomial upper bound: for `x ≥ 0`, `(m.choose k : ℝ) * x ^ k ≤ (1 + x) ^ m`. -/
theorem choose_mul_pow_le_one_add_pow (m k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (Nat.choose m k : ℝ) * x ^ k ≤ (1 + x) ^ m := by
  by_cases hkm : k ≤ m
  · have hbin : (1 + x) ^ m = ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℝ) * x ^ j := by
      rw [add_comm 1 x, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_comm]
    rw [hbin]
    exact Finset.single_le_sum (f := fun j ↦ (Nat.choose m j : ℝ) * x ^ j)
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkm))
  · have hk : Nat.choose m k = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkm)
    rw [hk, Nat.cast_zero, zero_mul]
    positivity

/-- Binomial tail bound excluding `k = 0`: for any `x > 0` and `B ≥ 0`,
`∑ k ∈ Finset.Icc 1 K, choose m k * B^k ≤ (max 1 (B / x)) ^ K * ((1 + x) ^ m - 1)`. -/
theorem sum_choose_mul_pow_le_sub_one (m K : ℕ) {B x : ℝ} (hB : 0 ≤ B) (hx : 0 < x) :
    ∑ k ∈ Finset.Icc 1 K, (Nat.choose m k : ℝ) * B ^ k ≤
      (max 1 (B / x)) ^ K * ((1 + x) ^ m - 1) := by
  have hM1 : 1 ≤ max 1 (B / x) := le_max_left 1 (B / x)
  have hMB : B / x ≤ max 1 (B / x) := le_max_right 1 (B / x)
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 K) :
      (Nat.choose m k : ℝ) * B ^ k ≤ (max 1 (B / x)) ^ K * ((Nat.choose m k : ℝ) * x ^ k) := by
    have hkK : k ≤ K := (Finset.mem_Icc.mp hk).2
    have hpow1 : B ^ k = x ^ k * (B / x) ^ k := by
      rw [← mul_pow, mul_div_cancel₀ _ hx.ne']
    have hpow2 : (B / x) ^ k ≤ (max 1 (B / x)) ^ K := by
      calc (B / x) ^ k ≤ (max 1 (B / x)) ^ k :=
            pow_le_pow_left₀ (div_nonneg hB hx.le) hMB k
        _ ≤ (max 1 (B / x)) ^ K := pow_le_pow_right₀ hM1 hkK
    calc (Nat.choose m k : ℝ) * B ^ k
        = ((Nat.choose m k : ℝ) * x ^ k) * (B / x) ^ k := by rw [hpow1]; ring
      _ ≤ ((Nat.choose m k : ℝ) * x ^ k) * (max 1 (B / x)) ^ K := by gcongr
      _ = (max 1 (B / x)) ^ K * ((Nat.choose m k : ℝ) * x ^ k) := by ring
  calc ∑ k ∈ Finset.Icc 1 K, (Nat.choose m k : ℝ) * B ^ k
      ≤ ∑ k ∈ Finset.Icc 1 K, (max 1 (B / x)) ^ K * ((Nat.choose m k : ℝ) * x ^ k) :=
        Finset.sum_le_sum hterm
    _ = (max 1 (B / x)) ^ K * ∑ k ∈ Finset.Icc 1 K, (Nat.choose m k : ℝ) * x ^ k := by
        rw [← Finset.mul_sum]
    _ ≤ (max 1 (B / x)) ^ K * ((1 + x) ^ m - 1) := by
        gcongr
        have hsum_le : ∑ k ∈ Finset.Icc 1 K, (Nat.choose m k : ℝ) * x ^ k ≤
            ∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) * x ^ k := by
          rcases le_or_gt K m with hKm | hmK
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hKm)
              fun _ _ _ ↦ by positivity
          · rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hmK.le)]
            intro k hk hkm
            have hm_lt : m < k := by
              have h1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
              simp only [Finset.mem_Icc, h1, true_and, not_le] at hkm
              exact hkm
            simp [Nat.choose_eq_zero_of_lt hm_lt]
        have hbin : ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * x ^ k = (1 + x) ^ m := by
          rw [add_comm 1 x, add_pow]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [mul_comm]
        have hsplit : ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * x ^ k =
            1 + ∑ k ∈ Finset.Icc 1 m, (Nat.choose m k : ℝ) * x ^ k := by
          have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 m) := by simp
          have hun : Finset.range (m + 1) = {0} ∪ Finset.Icc 1 m := by
            ext k
            simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
            omega
          rw [hun, Finset.sum_union hdisj, Finset.sum_singleton]
          simp
        linarith

/-- Binomial union bound excluding `k = 0`:
`∑ k ∈ Finset.Icc 1 K, choose m k * B^k ≤ (1 + x) ^ m * (max 1 (B / x)) ^ K`. -/
theorem sum_choose_mul_pow_le (m K : ℕ) {B x : ℝ} (hB : 0 ≤ B) (hx : 0 < x) :
    ∑ k ∈ Finset.Icc 1 K, (Nat.choose m k : ℝ) * B ^ k ≤
      (1 + x) ^ m * (max 1 (B / x)) ^ K := by
  refine (sum_choose_mul_pow_le_sub_one m K hB hx).trans ?_
  rw [mul_comm]
  gcongr
  linarith

/-- Binomial union bound including `k = 0`:
`∑ k ∈ Finset.range (K + 1), choose m k * B^k ≤ (1 + x) ^ m * (max 1 (B / x)) ^ K`. -/
theorem sum_range_choose_mul_pow_le (m K : ℕ) {B x : ℝ} (hB : 0 ≤ B) (hx : 0 < x) :
    ∑ k ∈ Finset.range (K + 1), (Nat.choose m k : ℝ) * B ^ k ≤
      (1 + x) ^ m * (max 1 (B / x)) ^ K := by
  have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 K) := by simp
  have hun : Finset.range (K + 1) = {0} ∪ Finset.Icc 1 K := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc]
    omega
  rw [hun, Finset.sum_union hdisj, Finset.sum_singleton]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
  have hsub := sum_choose_mul_pow_le_sub_one m K hB hx
  have h1 : (1 : ℝ) ≤ (max 1 (B / x)) ^ K := one_le_pow₀ (le_max_left 1 (B / x))
  nlinarith

/-- Elementary exponential upper bound `(1 + x) ^ m ≤ Real.exp (m * x)` for `x ≥ 0`. -/
theorem one_add_pow_le_exp (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ m ≤ Real.exp ((m : ℝ) * x) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  calc (1 + x) ^ m ≤ (Real.exp x) ^ m := pow_le_pow_left₀ (by positivity) h1 m
    _ = Real.exp ((m : ℝ) * x) := (Real.exp_nat_mul x m).symm

/-- Exponential form of the binomial union bound:
`∑ k ∈ Finset.Icc 1 K, choose m k * B^k ≤ Real.exp (m * x) * (max 1 (B / x)) ^ K`. -/
theorem sum_choose_mul_pow_le_exp (m K : ℕ) {B x : ℝ} (hB : 0 ≤ B) (hx : 0 < x) :
    ∑ k ∈ Finset.Icc 1 K, (Nat.choose m k : ℝ) * B ^ k ≤
      Real.exp ((m : ℝ) * x) * (max 1 (B / x)) ^ K :=
  (sum_choose_mul_pow_le m K hB hx).trans
    (mul_le_mul_of_nonneg_right (one_add_pow_le_exp m hx.le) (by positivity))

end BinomialBounds

end Papers.arxiv_2609_10894
