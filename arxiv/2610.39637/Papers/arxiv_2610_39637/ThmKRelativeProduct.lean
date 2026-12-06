module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39637.ThmKHaarDisint

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.CompMap
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Relative Products and Graph Measures over the Kronecker Factor

This module formalizes Subsection 2.4 (`sections/thmK.tex`,
lines 515–627) of Shisheng Li and Yong Su, *Solutions to several problems on infinite sumset
configurations* (`arXiv:2610.39637v1`), proved unconditionally under standard Lean axioms on
canonical `Mathlib` and `PaperLib` carriers:

1. Scoped rotation action of `Γ` on `MeasureTheory.AbelianKroneckerGroup α`, the graph measure
   `graphMeasure μ κ = (id, κ)_* μ`, its ergodicity (`ergodicVAdd_graphMeasure`), and the
   measurable-rectangle identity (`graphMeasure_apply_prod`, `graphMeasure_real_prod`).
2. The relative product measure `relativeProduct μ κ t` ($J^\lambda_t = \int_K \lambda_z \otimes
   \lambda_{z+t}\,dm_K(z)$) and its tensor-product integral formula (`lem_J_a` /
   `integral_relativeProduct_mul`).
3. Structural properties of `relativeProduct` (`lem_J_b`): both marginals equal `μ`, fiber-shift
   concentration on `{(y, y') | κ y' - κ y = t}`, diagonal `Γ`-invariance, and weak* continuity
   `t ↦ ∫ p, F p ∂relativeProduct μ κ t` on `C(Y × Y, ℝ)` and `C(Y × Y, ℂ)`.
4. Almost-everywhere ergodicity of `relativeProduct μ κ t` (`lem_J_c` /
   `ae_ergodicVAdd_relativeProduct`).

## Main declarations

* `Papers.arxiv_2610_39637.graphMeasure`,
  `Papers.arxiv_2610_39637.ergodicVAdd_graphMeasure`,
  `Papers.arxiv_2610_39637.graphMeasure_apply_prod`,
  `Papers.arxiv_2610_39637.graphMeasure_real_prod`.
* `Papers.arxiv_2610_39637.relativeProduct`, `Papers.arxiv_2610_39637.lem_J_a`,
  `Papers.arxiv_2610_39637.integral_relativeProduct_mul`.
* `Papers.arxiv_2610_39637.IsRotationFactor.relativeProduct_map_fst`,
  `Papers.arxiv_2610_39637.IsRotationFactor.relativeProduct_map_snd`,
  `Papers.arxiv_2610_39637.IsRotationFactor.ae_relativeProduct`,
  `Papers.arxiv_2610_39637.IsRotationFactor.relativeProduct_map_vadd`,
  `Papers.arxiv_2610_39637.continuous_integral_relativeProduct_real`,
  `Papers.arxiv_2610_39637.continuous_integral_relativeProduct_complex`,
  `Papers.arxiv_2610_39637.lem_J_b`.
* `Papers.arxiv_2610_39637.ae_ergodicVAdd_relativeProduct`,
  `Papers.arxiv_2610_39637.lem_J_c`.

## Source correspondence

* `sections/thmK.tex`:
  * Definition `\label{K:def:J}` & equation `\eqref{K:eq:rho}` (lines 521–546):
    `relativeProduct`, `graphMeasure`, `ergodicVAdd_graphMeasure`, `graphMeasure_apply_prod`,
    `graphMeasure_real_prod`.
  * Lemma `\label{K:lem:J}` (a) (lines 550–551): `integral_relativeProduct_mul`, `lem_J_a`.
  * Lemma `\label{K:lem:J}` (b) (lines 552–554, 562–573): `relativeProduct_map_fst`,
    `relativeProduct_map_snd`, `ae_relativeProduct`, `relativeProduct_map_vadd`,
    `continuous_integral_relativeProduct_real`, `continuous_integral_relativeProduct_complex`,
    `lem_J_b`.
  * Lemma `\label{K:lem:J}` (c) (lines 555, 574–626): `ae_ergodicVAdd_relativeProduct`,
    `lem_J_c`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Topology

namespace Papers.arxiv_2610_39637

/-! ### 1. Scoped rotation action, Polish bridge, and graph measures -/

/-- Every compact metrizable space is Polish (scoped inside `Papers.arxiv_2610_39637` so
compact metrizable Borel spaces automatically synthesize `StandardBorelSpace` and
`SecondCountableTopology`). -/
scoped instance (priority := 50) instPolishSpaceOfCompactMetrizable {Y : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y] :
    PolishSpace Y := by
  let _ := TopologicalSpace.metrizableSpaceMetric Y
  have : CompleteSpace Y := complete_of_compact
  infer_instance

section RotationAndGraph

/-- Rotation action `γ +ᵥ k = abelianKroneckerHom α γ + k` of `Γ` on `AbelianKroneckerGroup α`. -/
scoped instance instAddActionAbelianKroneckerGroup {Γ : Type*} [AddCommGroup Γ]
    (α : Γ →+ CountableTorus) : AddAction Γ (AbelianKroneckerGroup α) :=
  AddAction.compHom (AbelianKroneckerGroup α) (abelianKroneckerHom α)

lemma vadd_abelianKroneckerGroup {Γ : Type*} [AddCommGroup Γ] {α : Γ →+ CountableTorus}
    (γ : Γ) (k : AbelianKroneckerGroup α) :
    γ +ᵥ k = abelianKroneckerHom α γ + k := by rfl

scoped instance instContinuousConstVAddAbelianKroneckerGroup {Γ : Type*} [AddCommGroup Γ]
    (α : Γ →+ CountableTorus) : ContinuousConstVAdd Γ (AbelianKroneckerGroup α) :=
  ⟨fun γ ↦ by
    simp only [vadd_abelianKroneckerGroup]
    exact continuous_const.add continuous_id⟩

scoped instance instMeasurableConstVAddAbelianKroneckerGroup {Γ : Type*} [AddCommGroup Γ]
    (α : Γ →+ CountableTorus) : MeasurableConstVAdd Γ (AbelianKroneckerGroup α) :=
  ⟨fun γ ↦ (continuous_const_vadd γ).measurable⟩

/-- Diagonal measurability for a product of measurable `Γ`-actions. -/
scoped instance instProdMeasurableConstVAdd {Γ A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [VAdd Γ A] [VAdd Γ B] [MeasurableConstVAdd Γ A]
    [MeasurableConstVAdd Γ B] : MeasurableConstVAdd Γ (A × B) :=
  ⟨fun γ ↦ ((measurable_const_vadd γ).comp measurable_fst).prodMk
    ((measurable_const_vadd γ).comp measurable_snd)⟩

/-- Diagonal invariance of a product probability measure `μ.prod μ`. -/
scoped instance instVAddInvariantMeasureProd {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [AddAction Γ Y] [MeasurableConstVAdd Γ Y] (μ : Measure Y) [IsProbabilityMeasure μ]
    [VAddInvariantMeasure Γ Y μ] : VAddInvariantMeasure Γ (Y × Y) (μ.prod μ) := by
  refine ⟨fun γ S hS ↦ ?_⟩
  have hm : Measurable fun p : Y × Y ↦ γ +ᵥ p := measurable_const_vadd γ
  have hmap : (μ.prod μ).map (fun p : Y × Y ↦ γ +ᵥ p) = μ.prod μ := by
    have heq : (fun p : Y × Y ↦ γ +ᵥ p) = Prod.map (γ +ᵥ ·) (γ +ᵥ ·) := funext fun _ ↦ rfl
    rw [heq, ← Measure.map_prod_map _ _ (measurable_const_vadd γ) (measurable_const_vadd γ),
      (measurePreserving_vadd γ μ).map_eq]
  rw [← Measure.map_apply hm hS, hmap]

private lemma measurePreserving_add_right_abelianKroneckerHaar {Γ : Type*} [AddCommGroup Γ]
    (α : Γ →+ CountableTorus) (k : AbelianKroneckerGroup α) :
    MeasurePreserving (fun z ↦ z + k) (abelianKroneckerHaar α) (abelianKroneckerHaar α) :=
  ⟨measurable_add_const k, map_add_right_abelianKroneckerHaar α k⟩

private lemma measure_prod_ext_local {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {μ ν : Measure (Y × Z)} [IsFiniteMeasure μ]
    (h : ∀ A B, MeasurableSet A → MeasurableSet B → μ (A ×ˢ B) = ν (A ×ˢ B)) : μ = ν := by
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩; exact h A B hA hB
  · rw [← Set.univ_prod_univ]; exact h _ _ MeasurableSet.univ MeasurableSet.univ

private lemma measure_eq_of_real_eq {X X' : Type*} [MeasurableSpace X] [MeasurableSpace X']
    {μ : Measure X} {ν : Measure X'} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {s : Set X}
    {s' : Set X'} (h : μ.real s = ν.real s') : μ s = ν s' :=
  (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

/-- The graph measure `ρ_μ = (id, κ)_* μ` on `Y × AbelianKroneckerGroup α`. -/
noncomputable def graphMeasure {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    {α : Γ →+ CountableTorus} (μ : Measure Y) (κ : Y → AbelianKroneckerGroup α) :
    Measure (Y × AbelianKroneckerGroup α) :=
  μ.map fun y ↦ (y, κ y)

lemma graphMeasure_def {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    {α : Γ →+ CountableTorus} (μ : Measure Y) (κ : Y → AbelianKroneckerGroup α) :
    graphMeasure μ κ = μ.map fun y ↦ (y, κ y) := by rfl

/-- When `μ` is a probability measure and `κ` is measurable, `graphMeasure μ κ` is a probability
measure. -/
theorem isProbabilityMeasure_graphMeasure {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    {α : Γ →+ CountableTorus} {μ : Measure Y} [IsProbabilityMeasure μ]
    {κ : Y → AbelianKroneckerGroup α} (hκ : Measurable κ) :
    IsProbabilityMeasure (graphMeasure μ κ) :=
  ⟨by rw [graphMeasure_def, Measure.map_apply (measurable_id'.prodMk hκ) .univ,
    Set.preimage_univ, measure_univ]⟩

private lemma ae_graph_equivariant {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [AddAction Γ Y] {α : Γ →+ CountableTorus} {μ : Measure Y}
    {κ : Y → AbelianKroneckerGroup α}
    (hκe : ∀ γ : Γ, ∀ᵐ y ∂μ, κ (γ +ᵥ y) = κ y + abelianKroneckerHom α γ) (γ : Γ) :
    ∀ᵐ y ∂μ, (fun y ↦ (y, κ y)) (γ +ᵥ y) = γ +ᵥ (fun y ↦ (y, κ y)) y := by
  filter_upwards [hκe γ] with y hy
  simp [Prod.vadd_def, hy, vadd_abelianKroneckerGroup, add_comm]

/-- Ergodicity of the graph measure `graphMeasure μ κ` under the diagonal `Γ`-action. -/
theorem ergodicVAdd_graphMeasure {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [AddAction Γ Y] [MeasurableConstVAdd Γ Y] {α : Γ →+ CountableTorus} {μ : Measure Y}
    [ErgodicVAdd Γ Y μ] {κ : Y → AbelianKroneckerGroup α} (hκ : Measurable κ)
    (hκe : ∀ γ : Γ, ∀ᵐ y ∂μ, κ (γ +ᵥ y) = κ y + abelianKroneckerHom α γ) :
    ErgodicVAdd Γ (Y × AbelianKroneckerGroup α) (graphMeasure μ κ) :=
  ergodicVAdd_map_ae (measurable_id'.prodMk hκ) (ae_graph_equivariant hκe)

/-- Real-valued disintegration fiber mass `(dis μ κ ξ).real S`. -/
noncomputable def fiberMeasureReal {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] {α : Γ →+ CountableTorus} (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (S : Set Y) (ξ : AbelianKroneckerGroup α) : ℝ :=
  (dis μ κ ξ).real S

lemma fiberMeasureReal_def {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] {α : Γ →+ CountableTorus} (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (S : Set Y) (ξ : AbelianKroneckerGroup α) :
    fiberMeasureReal μ κ S ξ = (dis μ κ ξ).real S := by rfl

lemma fiberMeasureReal_nonneg {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] {α : Γ →+ CountableTorus} (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (S : Set Y) (ξ : AbelianKroneckerGroup α) :
    0 ≤ fiberMeasureReal μ κ S ξ := by
  rw [fiberMeasureReal_def]; exact measureReal_nonneg

lemma fiberMeasureReal_le_one {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] {α : Γ →+ CountableTorus} (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (S : Set Y) (ξ : AbelianKroneckerGroup α) :
    fiberMeasureReal μ κ S ξ ≤ 1 := by
  rw [fiberMeasureReal_def]; exact measureReal_le_one

lemma abs_fiberMeasureReal_le_one {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] {α : Γ →+ CountableTorus} (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (S : Set Y) (ξ : AbelianKroneckerGroup α) :
    |fiberMeasureReal μ κ S ξ| ≤ 1 := by
  rw [abs_of_nonneg (fiberMeasureReal_nonneg μ κ S ξ)]
  exact fiberMeasureReal_le_one μ κ S ξ

lemma measurable_fiberMeasureReal {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] {α : Γ →+ CountableTorus} {μ : Measure Y} [IsProbabilityMeasure μ]
    {κ : Y → AbelianKroneckerGroup α} {S : Set Y} (hS : MeasurableSet S) :
    Measurable (fiberMeasureReal μ κ S) :=
  ((dis μ κ).measurable_coe hS).ennreal_toReal

lemma tilde_indicator_eq_fiberMeasureReal {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] {α : Γ →+ CountableTorus} (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) {S : Set Y} (hS : MeasurableSet S)
    (ξ : AbelianKroneckerGroup α) :
    tilde μ κ (S.indicator fun _ ↦ (1 : ℂ)) ξ = (fiberMeasureReal μ κ S ξ : ℂ) := by
  have heq : (S.indicator fun _ ↦ (1 : ℂ)) = fun z ↦ ((S.indicator (1 : Y → ℝ) z : ℝ) : ℂ) := by
    funext z; by_cases hz : z ∈ S <;> simp [hz]
  rw [tilde_def, heq, integral_complex_ofReal, integral_indicator_one hS, fiberMeasureReal_def]

/-- Measurable-rectangle identity (`\eqref{K:eq:rho}`):
`graphMeasure μ κ (S ×ˢ O) = ∫⁻ z in O, dis μ κ z S ∂abelianKroneckerHaar α`. -/
theorem graphMeasure_apply_prod {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] [AddAction Γ Y] {α : Γ →+ CountableTorus} {μ : Measure Y}
    [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α} (h : IsRotationFactor μ α κ)
    {S : Set Y} {O : Set (AbelianKroneckerGroup α)} (hS : MeasurableSet S)
    (hO : MeasurableSet O) :
    graphMeasure μ κ (S ×ˢ O) = ∫⁻ z in O, dis μ κ z S ∂abelianKroneckerHaar α := by
  have hswap : graphMeasure μ κ = (μ.map fun y ↦ (κ y, y)).map Prod.swap := by
    rw [graphMeasure_def, Measure.map_map measurable_swap (h.measurable.prodMk measurable_id')]
    rfl
  rw [hswap, h.map_prodMk_eq_compProd, Measure.map_apply measurable_swap (hS.prod hO),
    Set.preimage_swap_prod, Measure.compProd_apply_prod hO hS]

/-- Real-valued measurable-rectangle identity (`\eqref{K:eq:rho}`) for `graphMeasure μ κ`. -/
theorem graphMeasure_real_prod {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] [AddAction Γ Y] {α : Γ →+ CountableTorus} {μ : Measure Y}
    [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α} (h : IsRotationFactor μ α κ)
    {S : Set Y} {O : Set (AbelianKroneckerGroup α)} (hS : MeasurableSet S)
    (hO : MeasurableSet O) :
    (graphMeasure μ κ).real (S ×ˢ O) =
      ∫ ξ, O.indicator (fun _ ↦ (1 : ℝ)) ξ * fiberMeasureReal μ κ S ξ
        ∂abelianKroneckerHaar α := by
  apply Complex.ofReal_injective
  have h1 := h.integral_comp_mul_tilde (G := O.indicator fun _ ↦ (1 : ℂ))
    (measurable_const.indicator hO) ((IsBoundedMeasurable.indicator hO).integrable)
    (IsBoundedMeasurable.indicator hS)
  rw [← integral_complex_ofReal]
  have e2 : (fun ξ ↦ ((O.indicator (fun _ ↦ (1 : ℝ)) ξ * fiberMeasureReal μ κ S ξ : ℝ) : ℂ)) =
      fun ξ ↦ O.indicator (fun _ ↦ (1 : ℂ)) ξ * tilde μ κ (S.indicator fun _ ↦ 1) ξ := by
    funext ξ
    rw [tilde_indicator_eq_fiberMeasureReal μ κ hS]
    by_cases hξ : ξ ∈ O <;> simp [hξ]
  rw [e2, ← h1, graphMeasure_def, measureReal_def,
    Measure.map_apply (measurable_id'.prodMk h.measurable) (hS.prod hO), ← measureReal_def,
    ← integral_indicator_one (measurable_id'.prodMk h.measurable (hS.prod hO)),
    ← integral_complex_ofReal]
  congr 1; funext z
  by_cases h1 : z ∈ S <;> by_cases h2 : κ z ∈ O <;> simp [Set.indicator, h1, h2, Set.mem_prod]

end RotationAndGraph

/-! ### 2. Definition of relative products and Lemma `\label{K:lem:J}` (a)–(b) -/

section RelativeProductDefs

variable {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y] [StandardBorelSpace Y]
  {α : Γ →+ CountableTorus}

/-- Shifted fiber-product kernel `z ↦ (dis μ κ z).prod (dis μ κ (z + t))`. -/
private noncomputable def relativeProductKernel (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (t : AbelianKroneckerGroup α) :
    Kernel (AbelianKroneckerGroup α) (Y × Y) :=
  ProbabilityTheory.Kernel.prod (dis μ κ) ((dis μ κ).comap (· + t) (measurable_add_const t))

private instance instIsMarkovKernelRelativeProductKernel (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (t : AbelianKroneckerGroup α) :
    IsMarkovKernel (relativeProductKernel μ κ t) := by
  unfold relativeProductKernel; infer_instance

private lemma relativeProductKernel_apply (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (t z : AbelianKroneckerGroup α) :
    relativeProductKernel μ κ t z = (dis μ κ z).prod (dis μ κ (z + t)) := by
  simp [relativeProductKernel, ProbabilityTheory.Kernel.prod_apply,
    ProbabilityTheory.Kernel.comap_apply]

/-- Relative product probability measure `J^μ_t = ∫_K μ_z ⊗ μ_{z+t} dm_K(z)` on `Y × Y`. -/
noncomputable def relativeProduct (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (t : AbelianKroneckerGroup α) : Measure (Y × Y) :=
  (abelianKroneckerHaar α ⊗ₘ relativeProductKernel μ κ t).snd

private lemma relativeProduct_def (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (t : AbelianKroneckerGroup α) :
    relativeProduct μ κ t = (abelianKroneckerHaar α ⊗ₘ relativeProductKernel μ κ t).snd := rfl

instance instIsProbabilityMeasureRelativeProduct (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (t : AbelianKroneckerGroup α) :
    IsProbabilityMeasure (relativeProduct μ κ t) := by
  rw [relativeProduct_def]; infer_instance

/-- Integral of a bounded measurable observable `F : Y × Y → ℂ` against `relativeProduct μ κ t`. -/
theorem integral_relativeProduct {μ : Measure Y} [IsProbabilityMeasure μ]
    {κ : Y → AbelianKroneckerGroup α} {F : Y × Y → ℂ} (hF : IsBoundedMeasurable F)
    (t : AbelianKroneckerGroup α) :
    ∫ p, F p ∂relativeProduct μ κ t =
      ∫ z, ∫ p, F p ∂((dis μ κ z).prod (dis μ κ (z + t))) ∂abelianKroneckerHaar α := by
  have hb : IsBoundedMeasurable fun x : AbelianKroneckerGroup α × (Y × Y) ↦ F x.2 :=
    hF.comp measurable_snd
  rw [relativeProduct_def, Measure.snd,
    integral_map measurable_snd.aemeasurable hF.meas.aestronglyMeasurable,
    Measure.integral_compProd hb.integrable]
  simp only [relativeProductKernel_apply]

/-- Tensor-product integral formula (`lem_J_a`):
`∫ p, f p.1 * g p.2 ∂relativeProduct μ κ t = ∫ z, tilde μ κ f z * tilde μ κ g (z + t) ∂m_K`. -/
theorem integral_relativeProduct_mul {μ : Measure Y} [IsProbabilityMeasure μ]
    {κ : Y → AbelianKroneckerGroup α} {f g : Y → ℂ} (hf : IsBoundedMeasurable f)
    (hg : IsBoundedMeasurable g) (t : AbelianKroneckerGroup α) :
    ∫ p, f p.1 * g p.2 ∂relativeProduct μ κ t =
      ∫ z, tilde μ κ f z * tilde μ κ g (z + t) ∂abelianKroneckerHaar α := by
  have hb : IsBoundedMeasurable fun p : Y × Y ↦ f p.1 * g p.2 :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  rw [integral_relativeProduct hb t]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [tilde_apply, tilde_apply]
  exact integral_prod_mul (μ := dis μ κ z) (ν := dis μ κ (z + t)) f g

/-- Named alias `lem_J_a` for the relative-product tensor integral identity. -/
theorem lem_J_a {μ : Measure Y} [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α}
    {f g : Y → ℂ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g)
    (t : AbelianKroneckerGroup α) :
    ∫ p, f p.1 * g p.2 ∂relativeProduct μ κ t =
      ∫ z, tilde μ κ f z * tilde μ κ g (z + t) ∂abelianKroneckerHaar α :=
  integral_relativeProduct_mul hf hg t

theorem relativeProduct_real_prod_complex {μ : Measure Y} [IsProbabilityMeasure μ]
    {κ : Y → AbelianKroneckerGroup α} {A B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (t : AbelianKroneckerGroup α) :
    (((relativeProduct μ κ t).real (A ×ˢ B) : ℝ) : ℂ) =
      ∫ z, tilde μ κ (A.indicator fun _ ↦ (1 : ℂ)) z *
        tilde μ κ (B.indicator fun _ ↦ (1 : ℂ)) (z + t) ∂abelianKroneckerHaar α := by
  rw [← integral_relativeProduct_mul (.indicator hA) (.indicator hB),
    ← integral_indicator_one (hA.prod hB), ← integral_complex_ofReal]
  congr 1; funext p
  by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ B <;> simp [Set.indicator, Set.mem_prod, h1, h2]

theorem relativeProduct_real_prod {μ : Measure Y} [IsProbabilityMeasure μ]
    {κ : Y → AbelianKroneckerGroup α} {A B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (t : AbelianKroneckerGroup α) :
    (relativeProduct μ κ t).real (A ×ˢ B) =
      ∫ ξ, fiberMeasureReal μ κ A ξ * fiberMeasureReal μ κ B (ξ + t)
        ∂abelianKroneckerHaar α := by
  apply Complex.ofReal_injective
  rw [relativeProduct_real_prod_complex hA hB, ← integral_complex_ofReal]
  congr 1; funext ξ
  rw [tilde_indicator_eq_fiberMeasureReal μ κ hA, tilde_indicator_eq_fiberMeasureReal μ κ hB]
  push_cast; rfl

end RelativeProductDefs

section LemJB

variable {Γ Y : Type*} [AddCommGroup Γ] {α : Γ →+ CountableTorus}

/-- First marginal of `relativeProduct μ κ t` equals `μ`. -/
theorem IsRotationFactor.relativeProduct_map_fst [MeasurableSpace Y] [StandardBorelSpace Y]
    [AddAction Γ Y] {μ : Measure Y} [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α}
    (h : IsRotationFactor μ α κ) (t : AbelianKroneckerGroup α) :
    (relativeProduct μ κ t).map Prod.fst = μ := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA, ← Set.prod_univ]
  apply measure_eq_of_real_eq
  apply Complex.ofReal_injective
  rw [relativeProduct_real_prod_complex hA MeasurableSet.univ]
  simp only [tilde_indicator_univ, mul_one]
  rw [h.integral_tilde (.indicator hA), ← integral_indicator_one hA, ← integral_complex_ofReal]
  congr 1; funext y; by_cases hy : y ∈ A <;> simp [hy]

/-- Second marginal of `relativeProduct μ κ t` equals `μ`. -/
theorem IsRotationFactor.relativeProduct_map_snd [MeasurableSpace Y] [StandardBorelSpace Y]
    [AddAction Γ Y] {μ : Measure Y} [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α}
    (h : IsRotationFactor μ α κ) (t : AbelianKroneckerGroup α) :
    (relativeProduct μ κ t).map Prod.snd = μ := by
  ext B hB
  rw [Measure.map_apply measurable_snd hB, ← Set.univ_prod]
  apply measure_eq_of_real_eq
  apply Complex.ofReal_injective
  rw [relativeProduct_real_prod_complex MeasurableSet.univ hB]
  simp only [tilde_indicator_univ, one_mul]
  rw [integral_add_right_abelianKroneckerHaar α
      (fun z ↦ tilde μ κ (B.indicator fun _ ↦ (1 : ℂ)) z) t,
    h.integral_tilde (.indicator hB), ← integral_indicator_one hB, ← integral_complex_ofReal]
  congr 1; funext y; by_cases hy : y ∈ B <;> simp [hy]

/-- Fiber-difference concentration: `relativeProduct μ κ t` is concentrated on
`{(y, y') | κ y' = κ y + t}` (equivalently `κ y' - κ y = t`). -/
theorem IsRotationFactor.ae_relativeProduct [MeasurableSpace Y] [StandardBorelSpace Y]
    [AddAction Γ Y] {μ : Measure Y} [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α}
    (h : IsRotationFactor μ α κ) (t : AbelianKroneckerGroup α) :
    ∀ᵐ p ∂relativeProduct μ κ t, κ p.2 = κ p.1 + t := by
  have hc : Continuous fun q : AbelianKroneckerGroup α × AbelianKroneckerGroup α ↦
      (q.2, q.1 + t) :=
    continuous_snd.prodMk (continuous_fst.add continuous_const)
  have hmeasK : MeasurableSet
      {q : AbelianKroneckerGroup α × AbelianKroneckerGroup α | q.2 = q.1 + t} := by
    have heq : {q : AbelianKroneckerGroup α × AbelianKroneckerGroup α | q.2 = q.1 + t} =
        (fun q ↦ (q.2, q.1 + t)) ⁻¹' Set.diagonal (AbelianKroneckerGroup α) := by
      ext q; simp [Set.diagonal]
    rw [heq]; exact (isClosed_diagonal.preimage hc).measurableSet
  have hmeas : MeasurableSet {p : Y × Y | κ p.2 = κ p.1 + t} :=
    hmeasK.preimage ((h.measurable.comp measurable_fst).prodMk (h.measurable.comp measurable_snd))
  have hf := h.ae_ae_fiber
  have hf' : ∀ᵐ z ∂abelianKroneckerHaar α, ∀ᵐ y ∂(dis μ κ (z + t)), κ y = z + t :=
    (measurePreserving_add_right_abelianKroneckerHaar α t).quasiMeasurePreserving.ae
      (p := fun w ↦ ∀ᵐ y ∂(dis μ κ w), κ y = w) hf
  have hcp : ∀ᵐ x ∂(abelianKroneckerHaar α ⊗ₘ relativeProductKernel μ κ t),
      κ x.2.2 = κ x.2.1 + t := by
    refine Measure.ae_compProd_of_ae_ae
      (p := fun x : AbelianKroneckerGroup α × (Y × Y) ↦ κ x.2.2 = κ x.2.1 + t)
      (measurable_snd hmeas) ?_
    filter_upwards [hf, hf'] with z h1 h2
    rw [relativeProductKernel_apply]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
      Measure.quasiMeasurePreserving_snd.ae h2] with q hq1 hq2
    rw [hq2, hq1]
  rw [relativeProduct_def]
  exact (ae_map_iff measurable_snd.aemeasurable hmeas).mpr hcp

/-- Subtraction form of fiber-difference concentration: `κ p.2 - κ p.1 = t` for
`relativeProduct μ κ t`-almost every `p`. -/
theorem IsRotationFactor.ae_relativeProduct_sub [MeasurableSpace Y] [StandardBorelSpace Y]
    [AddAction Γ Y] {μ : Measure Y} [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α}
    (h : IsRotationFactor μ α κ) (t : AbelianKroneckerGroup α) :
    ∀ᵐ p ∂relativeProduct μ κ t, κ p.2 - κ p.1 = t :=
  (h.ae_relativeProduct t).mono fun _ hp ↦ by rw [hp, add_sub_cancel_left]

private lemma indicator_comp_vadd {Y : Type*} [AddAction Γ Y] (A : Set Y) (γ : Γ) :
    (fun y ↦ A.indicator (fun _ ↦ (1 : ℂ)) (γ +ᵥ y)) =
      ((γ +ᵥ ·) ⁻¹' A).indicator fun _ ↦ 1 := by
  funext y; by_cases hy : γ +ᵥ y ∈ A <;> simp [Set.indicator, hy]

/-- Diagonal `Γ`-invariance of `relativeProduct μ κ t` in pushforward form. -/
theorem IsRotationFactor.relativeProduct_map_vadd [MeasurableSpace Y] [StandardBorelSpace Y]
    [AddAction Γ Y] [MeasurableConstVAdd Γ Y] {μ : Measure Y} [IsProbabilityMeasure μ]
    [VAddInvariantMeasure Γ Y μ] {κ : Y → AbelianKroneckerGroup α} (h : IsRotationFactor μ α κ)
    (t : AbelianKroneckerGroup α) (γ : Γ) :
    (relativeProduct μ κ t).map (γ +ᵥ ·) = relativeProduct μ κ t := by
  have hmv : Measurable fun p : Y × Y ↦ γ +ᵥ p := measurable_const_vadd γ
  refine (measure_prod_ext_local fun A B hA hB ↦ ?_).symm
  rw [Measure.map_apply hmv (hA.prod hB)]
  have hpre : (fun p : Y × Y ↦ γ +ᵥ p) ⁻¹' (A ×ˢ B) =
      ((γ +ᵥ ·) ⁻¹' A) ×ˢ ((γ +ᵥ ·) ⁻¹' B) := by
    ext p; simp [Prod.vadd_def]
  rw [hpre]
  have hA' : MeasurableSet ((γ +ᵥ ·) ⁻¹' A) := measurable_const_vadd γ hA
  have hB' : MeasurableSet ((γ +ᵥ ·) ⁻¹' B) := measurable_const_vadd γ hB
  apply measure_eq_of_real_eq
  apply Complex.ofReal_injective
  rw [relativeProduct_real_prod_complex hA hB, relativeProduct_real_prod_complex hA' hB',
    ← indicator_comp_vadd, ← indicator_comp_vadd]
  have e1 := h.ae_tilde_vadd (.indicator hA) γ
  have e2 := (measurePreserving_add_right_abelianKroneckerHaar α t).quasiMeasurePreserving.ae
    (h.ae_tilde_vadd (.indicator hB) γ)
  have e3 : (fun z ↦ tilde μ κ (fun y ↦ A.indicator (fun _ ↦ (1 : ℂ)) (γ +ᵥ y)) z *
      tilde μ κ (fun y ↦ B.indicator (fun _ ↦ (1 : ℂ)) (γ +ᵥ y)) (z + t)) =ᵐ[abelianKroneckerHaar α]
      fun z ↦ tilde μ κ (A.indicator fun _ ↦ (1 : ℂ)) (z + abelianKroneckerHom α γ) *
        tilde μ κ (B.indicator fun _ ↦ (1 : ℂ)) (z + t + abelianKroneckerHom α γ) := by
    filter_upwards [e1, e2] with z hz1 hz2
    rw [hz1, hz2]
  rw [integral_congr_ae e3,
    ← integral_add_right_abelianKroneckerHaar α
      (fun z ↦ tilde μ κ (A.indicator fun _ ↦ (1 : ℂ)) z *
        tilde μ κ (B.indicator fun _ ↦ (1 : ℂ)) (z + t)) (abelianKroneckerHom α γ)]
  congr 1; funext z
  rw [add_right_comm z t]

/-- `VAddInvariantMeasure` structure on `relativeProduct μ κ t` for the diagonal `Γ`-action. -/
theorem IsRotationFactor.vaddInvariantMeasure_relativeProduct [MeasurableSpace Y]
    [StandardBorelSpace Y] [AddAction Γ Y] [MeasurableConstVAdd Γ Y] {μ : Measure Y}
    [IsProbabilityMeasure μ] [VAddInvariantMeasure Γ Y μ] {κ : Y → AbelianKroneckerGroup α}
    (h : IsRotationFactor μ α κ) (t : AbelianKroneckerGroup α) :
    VAddInvariantMeasure Γ (Y × Y) (relativeProduct μ κ t) :=
  ⟨fun γ S hS ↦ by
    rw [← Measure.map_apply (measurable_const_vadd γ) hS, h.relativeProduct_map_vadd t γ]⟩

/-- Continuity of `t ↦ ∫ ξ, f ξ * g (ξ + t) ∂abelianKroneckerHaar α` for bounded measurable
complex-valued observables `f, g`. -/
theorem continuous_integral_mul_translate_complex {f g : AbelianKroneckerGroup α → ℂ}
    (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    Continuous fun t ↦ ∫ ξ, f ξ * g (ξ + t) ∂abelianKroneckerHaar α := by
  obtain ⟨Cf, hCf0, hCf⟩ := hf.exists_bound_nonneg
  obtain ⟨Cg, _, hCg⟩ := hg.exists_bound_nonneg
  have hint : ∀ t, Integrable (fun ξ ↦ f ξ * g (ξ + t)) (abelianKroneckerHaar α) := fun t ↦
    (hf.mul (hg.comp (measurable_add_const t))).integrable
  rw [continuous_iff_continuousAt]
  intro t0
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (Cf + 1) := by positivity
  have hev := eventually_integral_norm_translate_sub_lt hg hδ
  have hev' := (tendsto_sub_nhds_zero_iff.mpr (tendsto_id (x := 𝓝 t0))).eventually hev
  filter_upwards [hev'] with t hk
  rw [dist_eq_norm, ← integral_sub (hint t) (hint t0)]
  have hb : ∫ ξ, ‖g (ξ + t) - g (ξ + t0)‖ ∂abelianKroneckerHaar α < ε / (Cf + 1) := by
    have e := integral_add_right_abelianKroneckerHaar α
      (fun ξ ↦ ‖g (ξ + (t - t0)) - g ξ‖) t0
    simp only [show ∀ ξ : AbelianKroneckerGroup α, ξ + t0 + (t - t0) = ξ + t from
      fun ξ ↦ by abel] at e
    dsimp only [id] at hk
    rwa [e]
  have hi2 : Integrable (fun ξ ↦ ‖g (ξ + t) - g (ξ + t0)‖) (abelianKroneckerHaar α) :=
    ((hg.comp (measurable_add_const t)).sub (hg.comp (measurable_add_const t0))).integrable.norm
  calc ‖∫ ξ, (f ξ * g (ξ + t) - f ξ * g (ξ + t0)) ∂abelianKroneckerHaar α‖
      ≤ ∫ ξ, ‖f ξ * g (ξ + t) - f ξ * g (ξ + t0)‖ ∂abelianKroneckerHaar α :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ξ, Cf * ‖g (ξ + t) - g (ξ + t0)‖ ∂abelianKroneckerHaar α := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (hi2.const_mul _) (.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_right (hCf ξ) (norm_nonneg _)
    _ = Cf * ∫ ξ, ‖g (ξ + t) - g (ξ + t0)‖ ∂abelianKroneckerHaar α := integral_const_mul _ _
    _ ≤ Cf * (ε / (Cf + 1)) := mul_le_mul_of_nonneg_left hb.le hCf0
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-- Continuity of `t ↦ ∫ ξ, f ξ * g (ξ + t) ∂abelianKroneckerHaar α` for bounded measurable
real-valued observables `f, g`. -/
theorem continuous_integral_mul_translate {f g : AbelianKroneckerGroup α → ℝ}
    (hf : Measurable f) (hg : Measurable g) {Cf Cg : ℝ} (hCf : ∀ ξ, |f ξ| ≤ Cf)
    (hCg : ∀ ξ, |g ξ| ≤ Cg) :
    Continuous fun t ↦ ∫ ξ, f ξ * g (ξ + t) ∂abelianKroneckerHaar α := by
  have hfc : IsBoundedMeasurable fun ξ ↦ ((f ξ : ℝ) : ℂ) :=
    ⟨Complex.continuous_ofReal.measurable.comp hf, Cf, fun ξ ↦ by simpa using hCf ξ⟩
  have hgc : IsBoundedMeasurable fun ξ ↦ ((g ξ : ℝ) : ℂ) :=
    ⟨Complex.continuous_ofReal.measurable.comp hg, Cg, fun ξ ↦ by simpa using hCg ξ⟩
  have hcont := Complex.continuous_re.comp (continuous_integral_mul_translate_complex hfc hgc)
  refine hcont.congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  have heq : (fun ξ ↦ ((f ξ : ℂ) * (g (ξ + t) : ℂ))) =
      fun ξ ↦ ((f ξ * g (ξ + t) : ℝ) : ℂ) := funext fun _ ↦ by push_cast; rfl
  rw [heq, integral_complex_ofReal, Complex.ofReal_re]

/-- Weak* continuity of `t ↦ relativeProduct μ κ t` for real-valued continuous functions
`F : C(Y × Y, ℝ)` on a compact metrizable space `Y`. -/
theorem continuous_integral_relativeProduct_real [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (κ : Y → AbelianKroneckerGroup α)
    (F : C(Y × Y, ℝ)) :
    Continuous fun t ↦ ∫ p, F p ∂relativeProduct μ κ t := by
  let M : Submonoid C(Y × Y, ℝ) :=
    { carrier := {G | ∃ f g : C(Y, ℝ), ∀ p, G p = f p.1 * g p.2}
      one_mem' := ⟨1, 1, fun _ ↦ (mul_one 1).symm⟩
      mul_mem' := fun ⟨f₁, g₁, h₁⟩ ⟨f₂, g₂, h₂⟩ ↦
        ⟨f₁ * f₂, g₁ * g₂, fun p ↦ by simp [h₁ p, h₂ p, mul_mul_mul_comm]⟩ }
  let A : Subalgebra ℝ C(Y × Y, ℝ) := Algebra.adjoin ℝ (M : Set C(Y × Y, ℝ))
  have hA_eq : A.toSubmodule = Submodule.span ℝ (M : Set C(Y × Y, ℝ)) :=
    (Algebra.adjoin_eq_span ℝ (M : Set C(Y × Y, ℝ))).trans (by rw [Submonoid.closure_eq])
  have hint_cont : ∀ (G : C(Y × Y, ℝ)) (t : AbelianKroneckerGroup α),
      Integrable G (relativeProduct μ κ t) := fun G _ ↦
    G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcont_A : ∀ G ∈ A, Continuous fun t ↦ ∫ p, G p ∂relativeProduct μ κ t := by
    intro G hG
    change G ∈ A.toSubmodule at hG
    rw [hA_eq] at hG
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hG
    · rintro G ⟨f, g, hfg⟩
      let fc : Y → ℂ := fun y ↦ f y
      let gc : Y → ℂ := fun y ↦ g y
      have hfc : IsBoundedMeasurable fc :=
        IsBoundedMeasurable.of_continuous ⟨fc, Complex.continuous_ofReal.comp f.continuous⟩
      have hgc : IsBoundedMeasurable gc :=
        IsBoundedMeasurable.of_continuous ⟨gc, Complex.continuous_ofReal.comp g.continuous⟩
      have hc := Complex.continuous_re.comp
        (continuous_integral_mul_translate_complex (hfc.tilde (μ := μ) (κ := κ))
          (hgc.tilde (μ := μ) (κ := κ)))
      refine hc.congr fun t ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← integral_relativeProduct_mul hfc hgc t]
      have heq : (fun p : Y × Y ↦ fc p.1 * gc p.2) = fun p ↦ ((G p : ℝ) : ℂ) := by
        funext p; simp [fc, gc, hfg p]
      rw [heq, integral_complex_ofReal, Complex.ofReal_re]
    · simpa using continuous_const
    · intro G₁ G₂ _ _ h₁ h₂
      refine (h₁.add h₂).congr fun t ↦ ?_
      exact (integral_add (hint_cont G₁ t) (hint_cont G₂ t)).symm
    · intro r G₀ _ h₀
      refine ((continuous_const (y := r)).mul h₀).congr fun t ↦ ?_
      change r * ∫ p, G₀ p ∂relativeProduct μ κ t = ∫ p, r * G₀ p ∂relativeProduct μ κ t
      exact (integral_const_mul r _).symm
  have hsep : A.SeparatesPoints := by
    let _ := TopologicalSpace.metrizableSpaceMetric Y
    intro p q hpq
    have hcases : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
      by_contra h; push Not at h; exact hpq (Prod.ext h.1 h.2)
    rcases hcases with h1 | h2
    · let f : C(Y, ℝ) := ⟨fun y ↦ dist y p.1, continuous_id.dist continuous_const⟩
      let G : C(Y × Y, ℝ) := ⟨fun x ↦ f x.1 * 1, (f.continuous.comp continuous_fst).mul
        continuous_const⟩
      have hGM : G ∈ (M : Set C(Y × Y, ℝ)) := ⟨f, 1, fun _ ↦ rfl⟩
      refine ⟨G, ⟨G, Algebra.subset_adjoin hGM, rfl⟩, ?_⟩
      change dist p.1 p.1 * 1 ≠ dist q.1 p.1 * 1
      simp [Ne.symm h1]
    · let g : C(Y, ℝ) := ⟨fun y ↦ dist y p.2, continuous_id.dist continuous_const⟩
      let G : C(Y × Y, ℝ) := ⟨fun x ↦ 1 * g x.2, continuous_const.mul
        (g.continuous.comp continuous_snd)⟩
      have hGM : G ∈ (M : Set C(Y × Y, ℝ)) := ⟨1, g, fun _ ↦ rfl⟩
      refine ⟨G, ⟨G, Algebra.subset_adjoin hGM, rfl⟩, ?_⟩
      change 1 * dist p.2 p.2 ≠ 1 * dist q.2 p.2
      simp [Ne.symm h2]
  rw [continuous_iff_continuousAt]
  intro t0
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨⟨G, hGA⟩, hGF⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hsep F
      (ε / 3) (by positivity)
  have hGF' : ‖G - F‖ < ε / 3 := hGF
  have hbound : ∀ t, dist (∫ p, G p ∂relativeProduct μ κ t)
      (∫ p, F p ∂relativeProduct μ κ t) ≤ ‖G - F‖ := fun t ↦ by
    rw [Real.dist_eq, ← integral_sub (hint_cont G t) (hint_cont F t)]
    calc |∫ p, (G p - F p) ∂relativeProduct μ κ t|
        ≤ ∫ p, |G p - F p| ∂relativeProduct μ κ t := abs_integral_le_integral_abs
      _ ≤ ∫ _, ‖G - F‖ ∂relativeProduct μ κ t :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (integrable_const _)
            (.of_forall fun p ↦ ContinuousMap.norm_coe_le_norm (G - F) p)
      _ = ‖G - F‖ := by simp
  have hev := Metric.tendsto_nhds.mp ((hcont_A G hGA).continuousAt (x := t0))
    (ε / 3) (by positivity)
  filter_upwards [hev] with t ht
  calc dist (∫ p, F p ∂relativeProduct μ κ t) (∫ p, F p ∂relativeProduct μ κ t0)
      ≤ dist (∫ p, F p ∂relativeProduct μ κ t) (∫ p, G p ∂relativeProduct μ κ t) +
          dist (∫ p, G p ∂relativeProduct μ κ t) (∫ p, G p ∂relativeProduct μ κ t0) +
          dist (∫ p, G p ∂relativeProduct μ κ t0) (∫ p, F p ∂relativeProduct μ κ t0) :=
        dist_triangle4 _ _ _ _
    _ < ε := by
        rw [dist_comm (∫ p, F p ∂relativeProduct μ κ t)]
        linarith [hbound t, hbound t0, hGF']

/-- Weak* continuity of `t ↦ relativeProduct μ κ t` for complex-valued continuous functions
`F : C(Y × Y, ℂ)` on a compact metrizable space `Y`. -/
theorem continuous_integral_relativeProduct_complex [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] (κ : Y → AbelianKroneckerGroup α)
    (F : C(Y × Y, ℂ)) :
    Continuous fun t ↦ ∫ p, F p ∂relativeProduct μ κ t := by
  let Fre : C(Y × Y, ℝ) := ⟨fun p ↦ (F p).re, Complex.continuous_re.comp F.continuous⟩
  let Fim : C(Y × Y, ℝ) := ⟨fun p ↦ (F p).im, Complex.continuous_im.comp F.continuous⟩
  have hre := Complex.continuous_ofReal.comp (continuous_integral_relativeProduct_real μ κ Fre)
  have him := (Complex.continuous_ofReal.comp
    (continuous_integral_relativeProduct_real μ κ Fim)).mul (continuous_const (y := Complex.I))
  refine (hre.add him).congr fun t ↦ ?_
  have hint_re : Integrable (fun p ↦ ((Fre p : ℝ) : ℂ)) (relativeProduct μ κ t) :=
    (IsBoundedMeasurable.of_continuous
      ⟨_, Complex.continuous_ofReal.comp Fre.continuous⟩).integrable
  have hint_im : Integrable (fun p ↦ ((Fim p : ℝ) : ℂ) * Complex.I) (relativeProduct μ κ t) :=
    (IsBoundedMeasurable.of_continuous
      ⟨_, (Complex.continuous_ofReal.comp Fim.continuous).mul continuous_const⟩).integrable
  change ↑(∫ p, Fre p ∂relativeProduct μ κ t) +
    ↑(∫ p, Fim p ∂relativeProduct μ κ t) * Complex.I = ∫ p, F p ∂relativeProduct μ κ t
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_add hint_re hint_im]
  congr 1; funext p
  exact Complex.re_add_im (F p)

/-- Summary bundle `lem_J_b`: diagonal `Γ`-invariance, both marginals equal `μ`, fiber-difference
concentration on `{(y, y') | κ y' - κ y = t}`, and weak* continuity of `t ↦ relativeProduct μ κ t`
on `C(Y × Y, ℝ)`. -/
theorem lem_J_b [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [AddAction Γ Y] [ContinuousConstVAdd Γ Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] [VAddInvariantMeasure Γ Y μ]
    {κ : Y → AbelianKroneckerGroup α} (h : IsRotationFactor μ α κ) :
    (∀ t, VAddInvariantMeasure Γ (Y × Y) (relativeProduct μ κ t)) ∧
      (∀ t, (relativeProduct μ κ t).map Prod.fst = μ) ∧
      (∀ t, (relativeProduct μ κ t).map Prod.snd = μ) ∧
      (∀ t, ∀ᵐ p ∂relativeProduct μ κ t, κ p.2 - κ p.1 = t) ∧
      (∀ F : C(Y × Y, ℝ), Continuous fun t ↦ ∫ p, F p ∂relativeProduct μ κ t) :=
  ⟨h.vaddInvariantMeasure_relativeProduct, h.relativeProduct_map_fst, h.relativeProduct_map_snd,
    h.ae_relativeProduct_sub, continuous_integral_relativeProduct_real μ κ⟩

end LemJB

/-! ### 3. Almost-everywhere ergodicity of relative products (`lem_J_c`) -/

section PiSystem

/-- Countable generating π-system of finite intersections of open basis elements of `Y`. -/
private def piFam (Y : Type*) [TopologicalSpace Y] [SecondCountableTopology Y] : Set (Set Y) :=
  {s | ∃ T : Set (Set Y), T.Finite ∧ T ⊆ TopologicalSpace.countableBasis Y ∧ s = ⋂₀ T}

variable {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]

private lemma piFam_countable : (piFam Y).Countable := by
  have h := Set.countable_ofPred_finite_subset (TopologicalSpace.countable_countableBasis Y)
  refine (h.image fun T ↦ ⋂₀ T).mono ?_
  rintro _ ⟨T, hT, hTB, rfl⟩
  exact ⟨T, ⟨hT, hTB⟩, rfl⟩

private lemma isPiSystem_piFam : IsPiSystem (piFam Y) := by
  rintro _ ⟨T₁, h₁, hB₁, rfl⟩ _ ⟨T₂, h₂, hB₂, rfl⟩ _
  exact ⟨T₁ ∪ T₂, h₁.union h₂, Set.union_subset hB₁ hB₂, (Set.sInter_union _ _).symm⟩

private lemma univ_mem_piFam : (Set.univ : Set Y) ∈ piFam Y :=
  ⟨∅, Set.finite_empty, Set.empty_subset _, Set.sInter_empty.symm⟩

variable [MeasurableSpace Y] [BorelSpace Y]

private lemma measurableSet_of_mem_piFam {s : Set Y} (hs : s ∈ piFam Y) : MeasurableSet s := by
  obtain ⟨T, hT, hTB, rfl⟩ := hs
  exact MeasurableSet.sInter hT.countable fun t ht ↦
    (TopologicalSpace.isOpen_of_mem_countableBasis (hTB ht)).measurableSet

private lemma generateFrom_piFam :
    MeasurableSpace.generateFrom (piFam Y) = ‹MeasurableSpace Y› := by
  apply le_antisymm
  · exact MeasurableSpace.generateFrom_le fun _ hs ↦ measurableSet_of_mem_piFam hs
  · rw [BorelSpace.measurable_eq (α := Y),
      (TopologicalSpace.isBasis_countableBasis Y).borel_eq_generateFrom]
    refine MeasurableSpace.generateFrom_mono fun s hs ↦
      ⟨{s}, Set.finite_singleton s, Set.singleton_subset_iff.mpr hs, (Set.sInter_singleton s).symm⟩

private lemma measure_ext_piFam {μ ν : Measure (Y × Y)} [IsFiniteMeasure μ]
    (h : ∀ A ∈ piFam Y, ∀ B ∈ piFam Y, μ (A ×ˢ B) = ν (A ×ˢ B)) : μ = ν := by
  have hgen : (Prod.instMeasurableSpace : MeasurableSpace (Y × Y)) =
      MeasurableSpace.generateFrom (Set.image2 (· ×ˢ ·) (piFam Y) (piFam Y)) := by
    have hsp : IsCountablySpanning (piFam Y) :=
      ⟨fun _ ↦ Set.univ, fun _ ↦ univ_mem_piFam, Set.iUnion_const _⟩
    have hprod := generateFrom_prod_eq hsp hsp
    rwa [generateFrom_piFam] at hprod
  refine ext_of_generate_finite _ hgen (isPiSystem_piFam.prod isPiSystem_piFam) ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩; exact h A hA B hB
  · rw [← Set.univ_prod_univ]; exact h _ univ_mem_piFam _ univ_mem_piFam

end PiSystem

section LemJC

private noncomputable def disPair {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] {α : Γ →+ CountableTorus} (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) :
    Kernel (AbelianKroneckerGroup α × AbelianKroneckerGroup α) (Y × Y) :=
  ProbabilityTheory.Kernel.prod ((dis μ κ).comap Prod.fst measurable_fst)
    ((dis μ κ).comap Prod.snd measurable_snd)

private instance instIsMarkovKernelDisPair {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] {α : Γ →+ CountableTorus} (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) : IsMarkovKernel (disPair μ κ) := by
  unfold disPair; infer_instance

private lemma disPair_apply {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] {α : Γ →+ CountableTorus} (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α)
    (q : AbelianKroneckerGroup α × AbelianKroneckerGroup α) :
    disPair μ κ q = (dis μ κ q.1).prod (dis μ κ q.2) := by
  simp [disPair, ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.comap_apply]

private lemma bind_disPair {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] [AddAction Γ Y] {α : Γ →+ CountableTorus} {μ : Measure Y}
    [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α} (h : IsRotationFactor μ α κ) :
    ((abelianKroneckerHaar α).prod (abelianKroneckerHaar α)).bind (disPair μ κ) = μ.prod μ := by
  refine measure_prod_ext_local fun A B hA hB ↦ ?_
  rw [Measure.bind_apply (hA.prod hB) (disPair μ κ).aemeasurable, Measure.prod_prod]
  simp only [disPair_apply, Measure.prod_prod]
  rw [lintegral_prod_mul ((dis μ κ).measurable_coe hA).aemeasurable
    ((dis μ κ).measurable_coe hB).aemeasurable]
  have e : ∀ S, MeasurableSet S → ∫⁻ z, dis μ κ z S ∂abelianKroneckerHaar α = μ S := fun S hS ↦ by
    conv_rhs => rw [← h.bind_dis]
    rw [Measure.bind_apply hS (dis μ κ).aemeasurable]
  rw [e A hA, e B hB]

/-- Disintegration of `μ.prod μ` into `relativeProduct μ κ t` (`\eqref{K:eq:disD}` with `h = 1`):
`∫ p, Φ p ∂(μ.prod μ) = ∫ t, ∫ p, Φ p ∂relativeProduct μ κ t ∂abelianKroneckerHaar α`. -/
theorem IsRotationFactor.integral_prod_eq_integral_relativeProduct {Γ Y : Type*} [AddCommGroup Γ]
    [MeasurableSpace Y] [StandardBorelSpace Y] [AddAction Γ Y] {α : Γ →+ CountableTorus}
    {μ : Measure Y} [IsProbabilityMeasure μ] {κ : Y → AbelianKroneckerGroup α}
    (h : IsRotationFactor μ α κ) {Φ : Y × Y → ℂ} (hΦ : IsBoundedMeasurable Φ) :
    ∫ p, Φ p ∂(μ.prod μ) =
      ∫ t, ∫ p, Φ p ∂relativeProduct μ κ t ∂abelianKroneckerHaar α := by
  set G : AbelianKroneckerGroup α × AbelianKroneckerGroup α → ℂ :=
    fun q ↦ ∫ p, Φ p ∂(disPair μ κ q) with hG
  have hGb : IsBoundedMeasurable G :=
    ⟨(hΦ.meas.stronglyMeasurable.integral_kernel (κ := disPair μ κ)).measurable,
      by obtain ⟨C, hC⟩ := hΦ.bound; exact ⟨C, fun _ ↦ IsBoundedMeasurable.norm_integral_le hC⟩⟩
  have hint : Integrable
      (fun x : (AbelianKroneckerGroup α × AbelianKroneckerGroup α) × (Y × Y) ↦ Φ x.2)
      (((abelianKroneckerHaar α).prod (abelianKroneckerHaar α)) ⊗ₘ disPair μ κ) :=
    (hΦ.comp measurable_snd).integrable
  have e1 : ∫ p, Φ p ∂(μ.prod μ) =
      ∫ q, G q ∂((abelianKroneckerHaar α).prod (abelianKroneckerHaar α)) := by
    calc ∫ p, Φ p ∂(μ.prod μ)
        = ∫ x, Φ x.2 ∂(((abelianKroneckerHaar α).prod (abelianKroneckerHaar α)) ⊗ₘ
            disPair μ κ) := by
          rw [← bind_disPair h, ← Measure.snd_compProd, Measure.snd,
            integral_map measurable_snd.aemeasurable hΦ.meas.aestronglyMeasurable]
      _ = ∫ q, ∫ p, Φ p ∂(disPair μ κ q)
            ∂((abelianKroneckerHaar α).prod (abelianKroneckerHaar α)) :=
          Measure.integral_compProd (f := fun x ↦ Φ x.2) hint
  rw [e1, integral_prod G hGb.integrable]
  have e2 : ∀ z : AbelianKroneckerGroup α,
      ∫ z', G (z, z') ∂abelianKroneckerHaar α =
        ∫ t, G (z, z + t) ∂abelianKroneckerHaar α := fun z ↦ by
    rw [← integral_add_right_abelianKroneckerHaar α (fun z' ↦ G (z, z')) z]
    simp [add_comm]
  simp only [e2]
  have hGt : IsBoundedMeasurable fun q : AbelianKroneckerGroup α × AbelianKroneckerGroup α ↦
      G (q.1, q.1 + q.2) :=
    hGb.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  rw [integral_integral_swap (f := fun z t ↦ G (z, z + t)) hGt.integrable]
  congr 1; funext t
  rw [integral_relativeProduct hΦ t]
  congr 1; funext z
  simp [hG, disPair_apply]

private lemma koopmanCorr_prod {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y] [AddAction Γ Y]
    {μ : Measure Y} [SFinite μ] {f g : Y → ℂ} (β : Γ) :
    koopmanCorr (μ.prod μ) (fun p : Y × Y ↦ f p.1 * g p.2) β =
      koopmanCorr μ f β * koopmanCorr μ g β := by
  simp only [koopmanCorr_def]
  rw [← integral_prod_mul (μ := μ) (ν := μ)]
  congr 1; funext p
  simp only [Prod.vadd_def, map_mul]
  ring

/-- Tensor product of a bounded observable on the first factor with a weakly mixing observable on
the second factor is weakly mixing on `μ.prod μ`. -/
theorem IsWeaklyMixingFunction.prod_right {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [AddAction Γ Y] {μ : Measure Y} [IsProbabilityMeasure μ] {f g : Y → ℂ}
    (hf : IsBoundedMeasurable f) (hg : IsWeaklyMixingFunction Γ μ g) :
    IsWeaklyMixingFunction Γ (μ.prod μ) (fun p : Y × Y ↦ f p.1 * g p.2) := by
  intro Θ hΘ
  obtain ⟨C, _, hC⟩ := hf.exists_bound_nonneg
  have h := (hg Θ hΘ).const_mul (C ^ 2)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ ↦ folnerSumAvg_nonneg fun _ _ ↦ norm_nonneg _) (fun M ↦ ?_) h
  rw [← smul_eq_mul, ← folnerSumAvg_smul]
  refine folnerSumAvg_mono fun β _ ↦ ?_
  change ‖koopmanCorr (μ.prod μ) (fun p : Y × Y ↦ f p.1 * g p.2) β‖ ≤
    C ^ 2 • ‖koopmanCorr μ g β‖
  rw [koopmanCorr_prod, norm_mul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (norm_koopmanCorr_le hC β) (norm_nonneg _)

/-- Tensor product of a weakly mixing observable on the first factor with a bounded observable on
the second factor is weakly mixing on `μ.prod μ`. -/
theorem IsWeaklyMixingFunction.prod_left {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [AddAction Γ Y] {μ : Measure Y} [IsProbabilityMeasure μ] {f g : Y → ℂ}
    (hf : IsWeaklyMixingFunction Γ μ f) (hg : IsBoundedMeasurable g) :
    IsWeaklyMixingFunction Γ (μ.prod μ) (fun p : Y × Y ↦ f p.1 * g p.2) := by
  intro Θ hΘ
  obtain ⟨C, _, hC⟩ := hg.exists_bound_nonneg
  have h := (hf Θ hΘ).const_mul (C ^ 2)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ ↦ folnerSumAvg_nonneg fun _ _ ↦ norm_nonneg _) (fun M ↦ ?_) h
  rw [← smul_eq_mul, ← folnerSumAvg_smul]
  refine folnerSumAvg_mono fun β _ ↦ ?_
  change ‖koopmanCorr (μ.prod μ) (fun p : Y × Y ↦ f p.1 * g p.2) β‖ ≤
    C ^ 2 • ‖koopmanCorr μ f β‖
  rw [koopmanCorr_prod, norm_mul, smul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_koopmanCorr_le hC β) (norm_nonneg _)

private lemma norm_add4_sq_le {E : Type*} [NormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  have h1 : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    calc ‖a + b + c + d‖ ≤ ‖a + b + c‖ + ‖d‖ := norm_add_le _ _
      _ ≤ ‖a + b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_add_le _ _
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖a‖ - ‖d‖),
    sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖b‖ - ‖d‖), sq_nonneg (‖c‖ - ‖d‖)]

/-- Two-variable `L²` mean ergodic theorem for rotation on `AbelianKroneckerGroup α ×
AbelianKroneckerGroup α`. -/
theorem tendsto_l2_rotation_pair {Γ : Type*} [AddCommGroup Γ] {α : Γ →+ CountableTorus}
    {Fa Fb : AbelianKroneckerGroup α → ℂ} (ha : IsBoundedMeasurable Fa)
    (hb : IsBoundedMeasurable Fb) {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) :
    Tendsto
      (fun N ↦ ∫ q, ‖folnerSumAvg (Φ N)
          (fun γ ↦ Fa (q.1 + abelianKroneckerHom α γ) * Fb (q.2 + abelianKroneckerHom α γ)) -
        ∫ u, Fa u * Fb (u + (q.2 - q.1)) ∂abelianKroneckerHaar α‖ ^ 2
        ∂((abelianKroneckerHaar α).prod (abelianKroneckerHaar α)))
      atTop (𝓝 0) := by
  set H : AbelianKroneckerGroup α → AbelianKroneckerGroup α → ℂ :=
    fun t u ↦ Fa u * Fb (u + t) with hH
  have hHb : ∀ t, IsBoundedMeasurable (H t) := fun t ↦ ha.mul (hb.comp (measurable_add_const t))
  obtain ⟨Ca, hCa0, hCa⟩ := ha.exists_bound_nonneg
  obtain ⟨Cb, _, hCb⟩ := hb.exists_bound_nonneg
  have hHC : ∀ t u, ‖H t u‖ ≤ Ca * Cb := fun t u ↦ by
    simp only [hH, norm_mul]
    exact mul_le_mul (hCa u) (hCb _) (norm_nonneg _) hCa0
  set Q : ℕ → AbelianKroneckerGroup α × AbelianKroneckerGroup α → ℂ := fun N q ↦
    folnerSumAvg (Φ N)
        (fun γ ↦ Fa (q.1 + abelianKroneckerHom α γ) * Fb (q.2 + abelianKroneckerHom α γ)) -
      ∫ u, Fa u * Fb (u + (q.2 - q.1)) ∂abelianKroneckerHaar α with hQ
  set I : ℕ → AbelianKroneckerGroup α → ℝ := fun N t ↦
    ∫ z, ‖folnerSumAvg (Φ N) (fun γ ↦ H t (z + abelianKroneckerHom α γ)) -
        ∫ u, H t u ∂abelianKroneckerHaar α‖ ^ 2 ∂abelianKroneckerHaar α with hI
  have hQm : ∀ N, Measurable (Q N) := fun N ↦ by
    have h1 : Measurable fun q : AbelianKroneckerGroup α × AbelianKroneckerGroup α ↦
        folnerSumAvg (Φ N)
          (fun γ ↦ Fa (q.1 + abelianKroneckerHom α γ) * Fb (q.2 + abelianKroneckerHom α γ)) :=
      (IsBoundedMeasurable.folnerSumAvg (Φ N) fun _ _ ↦
        (ha.comp (measurable_fst.add_const _)).mul (hb.comp (measurable_snd.add_const _))).meas
    have h2 : StronglyMeasurable fun q : AbelianKroneckerGroup α × AbelianKroneckerGroup α ↦
        ∫ u, Fa u * Fb (u + (q.2 - q.1)) ∂abelianKroneckerHaar α :=
      (((ha.meas.comp measurable_snd).mul (hb.meas.comp (measurable_snd.add
        ((measurable_snd.comp measurable_fst).sub (measurable_fst.comp measurable_fst)))))
        |>.stronglyMeasurable).integral_prod_right'
    exact h1.sub h2.measurable
  have hQb : ∀ N q, ‖Q N q‖ ≤ 2 * (Ca * Cb) := fun N q ↦ by
    refine (norm_sub_le _ _).trans ?_
    have e1 : ‖folnerSumAvg (Φ N)
        (fun γ ↦ Fa (q.1 + abelianKroneckerHom α γ) * Fb (q.2 + abelianKroneckerHom α γ))‖ ≤
        Ca * Cb :=
      norm_folnerSumAvg_le_bound (F := Φ N) _ (fun _ _ ↦ by
        rw [norm_mul]; exact mul_le_mul (hCa _) (hCb _) (norm_nonneg _) hCa0) (by positivity)
    have e2 : ‖∫ u, Fa u * Fb (u + (q.2 - q.1)) ∂abelianKroneckerHaar α‖ ≤ Ca * Cb :=
      IsBoundedMeasurable.norm_integral_le fun u ↦ by
        rw [norm_mul]; exact mul_le_mul (hCa _) (hCb _) (norm_nonneg _) hCa0
    linarith
  have hsqr : ∀ N, Integrable (fun q ↦ ‖Q N q‖ ^ 2)
      ((abelianKroneckerHaar α).prod (abelianKroneckerHaar α)) := fun N ↦
    Integrable.of_bound ((hQm N).norm.pow_const 2).aestronglyMeasurable ((2 * (Ca * Cb)) ^ 2)
      (.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hQb N q) 2)
  have he : ∀ N, ∫ q, ‖Q N q‖ ^ 2
      ∂((abelianKroneckerHaar α).prod (abelianKroneckerHaar α)) =
      ∫ t, I N t ∂abelianKroneckerHaar α := fun N ↦ by
    rw [integral_prod _ (hsqr N)]
    have e2 : ∀ z : AbelianKroneckerGroup α,
        ∫ z', ‖Q N (z, z')‖ ^ 2 ∂abelianKroneckerHaar α =
          ∫ t, ‖Q N (z, z + t)‖ ^ 2 ∂abelianKroneckerHaar α := fun z ↦ by
      rw [← integral_add_right_abelianKroneckerHaar α (fun z' ↦ ‖Q N (z, z')‖ ^ 2) z]
      simp [add_comm]
    simp only [e2]
    have hint : Integrable
        (fun q : AbelianKroneckerGroup α × AbelianKroneckerGroup α ↦
          ‖Q N (q.1, q.1 + q.2)‖ ^ 2)
        ((abelianKroneckerHaar α).prod (abelianKroneckerHaar α)) :=
      Integrable.of_bound (((hQm N).comp (measurable_fst.prodMk
        (measurable_fst.add measurable_snd))).norm.pow_const 2).aestronglyMeasurable
        ((2 * (Ca * Cb)) ^ 2) (.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hQb N _) 2)
    rw [integral_integral_swap (f := fun z t ↦ ‖Q N (z, z + t)‖ ^ 2) hint]
    congr 1; funext t
    simp only [hI, hQ, hH]
    congr 1; funext z
    simp only [add_right_comm z t, add_sub_cancel_left]
  refine Tendsto.congr (fun N ↦ (he N).symm) ?_
  have hIm : ∀ N, AEStronglyMeasurable (I N) (abelianKroneckerHaar α) := fun N ↦ by
    have hsm : StronglyMeasurable fun q : AbelianKroneckerGroup α × AbelianKroneckerGroup α ↦
        ‖folnerSumAvg (Φ N) (fun γ ↦ H q.1 (q.2 + abelianKroneckerHom α γ)) -
          ∫ u, H q.1 u ∂abelianKroneckerHaar α‖ ^ 2 := by
      have h1 : Measurable fun q : AbelianKroneckerGroup α × AbelianKroneckerGroup α ↦
          folnerSumAvg (Φ N) (fun γ ↦ H q.1 (q.2 + abelianKroneckerHom α γ)) :=
        (IsBoundedMeasurable.folnerSumAvg (Φ N) fun _ _ ↦
          (ha.comp (measurable_snd.add_const _)).mul
            (hb.comp ((measurable_snd.add_const _).add measurable_fst))).meas
      have h2 : StronglyMeasurable fun q : AbelianKroneckerGroup α × AbelianKroneckerGroup α ↦
          ∫ u, H q.1 u ∂abelianKroneckerHaar α := by
        have h3 : StronglyMeasurable
            fun p : (AbelianKroneckerGroup α × AbelianKroneckerGroup α) ×
              AbelianKroneckerGroup α ↦ H p.1.1 p.2 :=
          ((ha.meas.comp measurable_snd).mul (hb.meas.comp (measurable_snd.add
            (measurable_fst.comp measurable_fst)))).stronglyMeasurable
        exact h3.integral_prod_right' (ν := abelianKroneckerHaar α)
      exact ((h1.sub h2.measurable).norm.pow_const 2).stronglyMeasurable
    exact (hsm.integral_prod_right' (ν := abelianKroneckerHaar α)).aestronglyMeasurable
  have hbound : ∀ N, ∀ᵐ t ∂abelianKroneckerHaar α, ‖I N t‖ ≤ (2 * (Ca * Cb)) ^ 2 := fun N ↦
    .of_forall fun t ↦ by
      have h0 : 0 ≤ I N t := integral_nonneg fun _ ↦ by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      calc I N t ≤ ∫ _, (2 * (Ca * Cb)) ^ 2 ∂abelianKroneckerHaar α := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
              (integrable_const _) (.of_forall fun z ↦ ?_)
            refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
            have e1 := norm_folnerSumAvg_le_bound (F := Φ N)
              (fun γ ↦ H t (z + abelianKroneckerHom α γ)) (fun _ _ ↦ hHC t _) (by positivity)
            have e2 : ‖∫ u, H t u ∂abelianKroneckerHaar α‖ ≤ Ca * Cb :=
              IsBoundedMeasurable.norm_integral_le (hHC t)
            linarith
        _ = (2 * (Ca * Cb)) ^ 2 := by simp
  have hlim : ∀ᵐ t ∂abelianKroneckerHaar α, Tendsto (fun N ↦ I N t) atTop (𝓝 0) :=
    .of_forall fun t ↦ tendsto_rotation_folnerSumAvg_l2 (hHb t) hΦ
  simpa using tendsto_integral_of_dominated_convergence
    (fun _ ↦ (2 * (Ca * Cb)) ^ 2) hIm (integrable_const _) hbound hlim

private noncomputable def cJ {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] {α : Γ →+ CountableTorus} (μ : Measure Y) [IsProbabilityMeasure μ]
    (κ : Y → AbelianKroneckerGroup α) (f g : Y → ℂ) (t : AbelianKroneckerGroup α) : ℂ :=
  ∫ z, tilde μ κ f z * tilde μ κ g (z + t) ∂abelianKroneckerHaar α

private lemma isBoundedMeasurable_cJ {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] {α : Γ →+ CountableTorus} {μ : Measure Y} [IsProbabilityMeasure μ]
    {κ : Y → AbelianKroneckerGroup α} {f g : Y → ℂ} (hf : IsBoundedMeasurable f)
    (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (cJ μ κ f g) := by
  obtain ⟨Ca, hCa0, hCa⟩ := (hf.tilde (μ := μ) (κ := κ)).exists_bound_nonneg
  obtain ⟨Cb, _, hCb⟩ := (hg.tilde (μ := μ) (κ := κ)).exists_bound_nonneg
  refine ⟨?_, Ca * Cb, fun _ ↦ IsBoundedMeasurable.norm_integral_le fun _ ↦ ?_⟩
  · have hsm : StronglyMeasurable fun p : AbelianKroneckerGroup α × AbelianKroneckerGroup α ↦
        tilde μ κ f p.2 * tilde μ κ g (p.2 + p.1) :=
      ((hf.tilde.meas.comp measurable_snd).mul
        (hg.tilde.meas.comp (measurable_snd.add measurable_fst))).stronglyMeasurable
    exact (hsm.integral_prod_right' (ν := abelianKroneckerHaar α)).measurable
  · rw [norm_mul]; exact mul_le_mul (hCa _) (hCb _) (norm_nonneg _) hCa0

/-- `L²(μ.prod μ)` convergence of diagonal ergodic averages of `f ⊗ g` to
`relativeProduct μ κ (κ y' - κ y) (f ⊗ g)`. -/
theorem tendsto_l2_prod_folnerSumAvg {Γ Y : Type*} [AddCommGroup Γ] [Countable Γ]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [AddAction Γ Y] [ContinuousConstVAdd Γ Y]
    {α : Γ →+ CountableTorus} {μ : Measure Y} [IsProbabilityMeasure μ]
    [VAddInvariantMeasure Γ Y μ] {κ : Y → AbelianKroneckerGroup α}
    (hκ : IsAbelianKroneckerMap μ α κ) {f g : Y → ℂ} (hf : IsBoundedMeasurable f)
    (hg : IsBoundedMeasurable g) {Φ : ℕ → Finset Γ} (hΦ : AddCommGroup.IsFolnerSeq Φ) :
    Tendsto
      (fun N ↦ ∫ p, ‖folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ p.1) * g (γ +ᵥ p.2)) -
        ∫ q, f q.1 * g q.2 ∂relativeProduct μ κ (κ p.2 - κ p.1)‖ ^ 2 ∂(μ.prod μ))
      atTop (𝓝 0) := by
  have hcJ_eq : ∀ t, ∫ q, f q.1 * g q.2 ∂relativeProduct μ κ t = cJ μ κ f g t :=
    fun t ↦ integral_relativeProduct_mul hf hg t
  simp only [hcJ_eq]
  set f₀ : Y → ℂ := fun y ↦ tilde μ κ f (κ y) with hf₀
  set g₀ : Y → ℂ := fun y ↦ tilde μ κ g (κ y) with hg₀
  set f₁ : Y → ℂ := fun y ↦ f y - f₀ y with hf₁
  set g₁ : Y → ℂ := fun y ↦ g y - g₀ y with hg₁
  have bf₀ : IsBoundedMeasurable f₀ := hf.tilde.comp hκ.measurable
  have bg₀ : IsBoundedMeasurable g₀ := hg.tilde.comp hκ.measurable
  have bf₁ : IsBoundedMeasurable f₁ := hf.sub bf₀
  have bg₁ : IsBoundedMeasurable g₁ := hg.sub bg₀
  have wf₁ : IsWeaklyMixingFunction Γ μ f₁ := isWeaklyMixingFunction_sub_tilde hκ hf
  have wg₁ : IsWeaklyMixingFunction Γ μ g₁ := isWeaklyMixingFunction_sub_tilde hκ hg
  have hT : ∀ {v : Y × Y → ℂ}, IsBoundedMeasurable v → IsWeaklyMixingFunction Γ (μ.prod μ) v →
      Tendsto (fun N ↦ ∫ p, ‖folnerSumAvg (Φ N) (fun γ ↦ v (γ +ᵥ p))‖ ^ 2 ∂(μ.prod μ))
        atTop (𝓝 0) := fun hv hwm ↦ by
    simpa using hwm.tendsto_l2_avg (hv.memLp 2) hΦ (fun _ _ ↦ 1) fun _ _ ↦ by simp
  have h01 := hT ((bf₀.comp measurable_fst).mul (bg₁.comp measurable_snd)) (wg₁.prod_right bf₀)
  have h10 := hT ((bf₁.comp measurable_fst).mul (bg₀.comp measurable_snd)) (wf₁.prod_left bg₀)
  have h11 := hT ((bf₁.comp measurable_fst).mul (bg₁.comp measurable_snd)) (wf₁.prod_left bg₁)
  have hrot := tendsto_l2_rotation_pair (hf.tilde (μ := μ) (κ := κ))
    (hg.tilde (μ := μ) (κ := κ)) hΦ
  have hae : ∀ᵐ p ∂(μ.prod μ), ∀ γ : Γ,
      κ (γ +ᵥ p.1) = κ p.1 + abelianKroneckerHom α γ ∧
        κ (γ +ᵥ p.2) = κ p.2 + abelianKroneckerHom α γ := by
    rw [ae_all_iff]
    exact fun γ ↦ (Measure.quasiMeasurePreserving_fst.ae (hκ.ae_equivariant γ)).and
      (Measure.quasiMeasurePreserving_snd.ae (hκ.ae_equivariant γ))
  have hmap : (μ.prod μ).map (Prod.map κ κ) =
      (abelianKroneckerHaar α).prod (abelianKroneckerHaar α) := by
    rw [← Measure.map_prod_map _ _ hκ.measurable hκ.measurable, hκ.map_eq]
  have h00 : Tendsto
      (fun N ↦ ∫ p, ‖folnerSumAvg (Φ N) (fun γ ↦ f₀ (γ +ᵥ p.1) * g₀ (γ +ᵥ p.2)) -
        cJ μ κ f g (κ p.2 - κ p.1)‖ ^ 2 ∂(μ.prod μ)) atTop (𝓝 0) := by
    refine hrot.congr fun N ↦ ?_
    rw [← hmap, integral_map (hκ.measurable.prodMap hκ.measurable).aemeasurable]
    · refine integral_congr_ae (hae.mono fun p hp ↦ ?_)
      simp only [hf₀, hg₀, cJ, Prod.map_fst, Prod.map_snd, (hp _).1, (hp _).2]
    · refine Measurable.aestronglyMeasurable (Measurable.pow_const (Measurable.norm ?_) 2)
      refine Measurable.sub ?_ ?_
      · exact (IsBoundedMeasurable.folnerSumAvg (Φ N) fun _ _ ↦
          (hf.tilde.comp (measurable_fst.add_const _)).mul
            (hg.tilde.comp (measurable_snd.add_const _))).meas
      · have hsm : StronglyMeasurable
            fun x : (AbelianKroneckerGroup α × AbelianKroneckerGroup α) ×
              AbelianKroneckerGroup α ↦
                tilde μ κ f x.2 * tilde μ κ g (x.2 + (x.1.2 - x.1.1)) :=
          ((hf.tilde.meas.comp measurable_snd).mul (hg.tilde.meas.comp (measurable_snd.add
            ((measurable_snd.comp measurable_fst).sub (measurable_fst.comp measurable_fst)))))
            |>.stronglyMeasurable
        exact (hsm.integral_prod_right' (ν := abelianKroneckerHaar α)).measurable
  have hsum := ((h00.add h01).add h10).add h11
  simp only [add_zero] at hsum
  have hsum4 := hsum.const_mul 4
  rw [mul_zero] at hsum4
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ by positivity) (fun N ↦ ?_) hsum4
  have hdec : ∀ p : Y × Y, folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ p.1) * g (γ +ᵥ p.2)) -
      cJ μ κ f g (κ p.2 - κ p.1) =
      (folnerSumAvg (Φ N) (fun γ ↦ f₀ (γ +ᵥ p.1) * g₀ (γ +ᵥ p.2)) -
          cJ μ κ f g (κ p.2 - κ p.1)) +
        folnerSumAvg (Φ N) (fun γ ↦ f₀ (γ +ᵥ p.1) * g₁ (γ +ᵥ p.2)) +
        folnerSumAvg (Φ N) (fun γ ↦ f₁ (γ +ᵥ p.1) * g₀ (γ +ᵥ p.2)) +
        folnerSumAvg (Φ N) (fun γ ↦ f₁ (γ +ᵥ p.1) * g₁ (γ +ᵥ p.2)) := fun p ↦ by
    simp only [folnerSumAvg_def]
    rw [sub_add_eq_add_sub, sub_add_eq_add_sub, sub_add_eq_add_sub, ← smul_add, ← smul_add,
      ← smul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    simp only [hf₁, hg₁]; ring
  have hb : ∀ {v : Y × Y → ℂ}, IsBoundedMeasurable v →
      Integrable (fun p ↦ ‖v p‖ ^ 2) (μ.prod μ) := fun hv ↦
    (memLp_two_iff_integrable_sq_norm hv.meas.aestronglyMeasurable).mp (hv.memLp 2)
  have hA00 : IsBoundedMeasurable fun p : Y × Y ↦
      folnerSumAvg (Φ N) (fun γ ↦ f₀ (γ +ᵥ p.1) * g₀ (γ +ᵥ p.2)) -
        cJ μ κ f g (κ p.2 - κ p.1) :=
    (IsBoundedMeasurable.folnerSumAvg _ fun γ _ ↦
      (bf₀.comp ((measurable_const_vadd γ).comp measurable_fst)).mul
        (bg₀.comp ((measurable_const_vadd γ).comp measurable_snd))).sub
      ((isBoundedMeasurable_cJ hf hg).comp
        ((hκ.measurable.comp measurable_snd).sub (hκ.measurable.comp measurable_fst)))
  have hAv : ∀ {a b : Y → ℂ}, IsBoundedMeasurable a → IsBoundedMeasurable b →
      IsBoundedMeasurable fun p : Y × Y ↦
        folnerSumAvg (Φ N) (fun γ ↦ a (γ +ᵥ p.1) * b (γ +ᵥ p.2)) := fun ha hb' ↦
    IsBoundedMeasurable.folnerSumAvg _ fun γ _ ↦
      (ha.comp ((measurable_const_vadd γ).comp measurable_fst)).mul
        (hb'.comp ((measurable_const_vadd γ).comp measurable_snd))
  calc ∫ p, ‖folnerSumAvg (Φ N) (fun γ ↦ f (γ +ᵥ p.1) * g (γ +ᵥ p.2)) -
          cJ μ κ f g (κ p.2 - κ p.1)‖ ^ 2 ∂(μ.prod μ)
      ≤ ∫ p, 4 * (‖folnerSumAvg (Φ N) (fun γ ↦ f₀ (γ +ᵥ p.1) * g₀ (γ +ᵥ p.2)) -
            cJ μ κ f g (κ p.2 - κ p.1)‖ ^ 2 +
          ‖folnerSumAvg (Φ N) (fun γ ↦ f₀ (γ +ᵥ p.1) * g₁ (γ +ᵥ p.2))‖ ^ 2 +
          ‖folnerSumAvg (Φ N) (fun γ ↦ f₁ (γ +ᵥ p.1) * g₀ (γ +ᵥ p.2))‖ ^ 2 +
          ‖folnerSumAvg (Φ N) (fun γ ↦ f₁ (γ +ᵥ p.1) * g₁ (γ +ᵥ p.2))‖ ^ 2) ∂(μ.prod μ) := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
          ((((hb hA00).add (hb (hAv bf₀ bg₁))).add (hb (hAv bf₁ bg₀))).add
            (hb (hAv bf₁ bg₁)) |>.const_mul 4) (.of_forall fun p ↦ ?_)
        dsimp only
        rw [hdec p]
        exact norm_add4_sq_le _ _ _ _
    _ = _ := by
        rw [integral_const_mul]
        congr 1
        rw [integral_add, integral_add, integral_add] <;>
          first
          | rfl
          | exact hb hA00
          | exact hb (hAv bf₀ bg₁)
          | exact hb (hAv bf₁ bg₀)
          | exact hb (hAv bf₁ bg₁)
          | exact (hb hA00).add (hb (hAv bf₀ bg₁))
          | exact ((hb hA00).add (hb (hAv bf₀ bg₁))).add (hb (hAv bf₁ bg₀))

private lemma indicator_prod_inter {Y : Type*} (A B : Set Y) (S : Set (Y × Y)) (p : Y × Y) :
    A.indicator (fun _ ↦ (1 : ℂ)) p.1 * B.indicator (fun _ ↦ 1) p.2 *
        S.indicator (fun _ ↦ 1) p =
      ((((A ×ˢ B) ∩ S).indicator (1 : Y × Y → ℝ) p : ℝ) : ℂ) := by
  by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ B <;> by_cases h3 : p ∈ S <;>
    simp [Set.indicator, h1, h2, h3, Set.mem_prod]

/-- Borel measurability of `t ↦ ∫ p, Φ p ∂relativeProduct μ κ t` for bounded measurable `Φ`. -/
theorem measurable_integral_relativeProduct {Γ Y : Type*} [AddCommGroup Γ] [MeasurableSpace Y]
    [StandardBorelSpace Y] {α : Γ →+ CountableTorus} {μ : Measure Y} [IsProbabilityMeasure μ]
    {κ : Y → AbelianKroneckerGroup α} {Φ : Y × Y → ℂ} (hΦ : IsBoundedMeasurable Φ) :
    Measurable fun t ↦ ∫ p, Φ p ∂relativeProduct μ κ t := by
  have hG : StronglyMeasurable
      fun q : AbelianKroneckerGroup α × AbelianKroneckerGroup α ↦ ∫ p, Φ p ∂(disPair μ κ q) :=
    hΦ.meas.stronglyMeasurable.integral_kernel (κ := disPair μ κ)
  have hG' : StronglyMeasurable
      fun q : AbelianKroneckerGroup α × AbelianKroneckerGroup α ↦
        ∫ p, Φ p ∂(disPair μ κ (q.2, q.2 + q.1)) :=
    (hG.measurable.comp
      (measurable_snd.prodMk (measurable_snd.add measurable_fst))).stronglyMeasurable
  have hm := (hG'.integral_prod_right' (ν := abelianKroneckerHaar α)).measurable
  convert hm using 1
  funext t
  rw [integral_relativeProduct hΦ t]
  congr 1; funext z
  rw [disPair_apply]

/-- Almost-everywhere ergodicity (`lem_J_c`): for any Kronecker map `κ` of `μ`, the relative
product `relativeProduct μ κ t` is ergodic under the diagonal `Γ`-action for
`abelianKroneckerHaar α`-almost every `t`. -/
theorem ae_ergodicVAdd_relativeProduct {Γ Y : Type*} [AddCommGroup Γ] [Countable Γ]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [AddAction Γ Y] [ContinuousConstVAdd Γ Y]
    {α : Γ →+ CountableTorus} {μ : Measure Y} [IsProbabilityMeasure μ]
    [VAddInvariantMeasure Γ Y μ] {κ : Y → AbelianKroneckerGroup α}
    (hκ : IsAbelianKroneckerMap μ α κ) :
    ∀ᵐ t ∂abelianKroneckerHaar α, ErgodicVAdd Γ (Y × Y) (relativeProduct μ κ t) := by
  have hR := isRotationFactor_of_isAbelianKroneckerMap hκ
  obtain ⟨Φ, hΦ⟩ := AddCommGroup.exists_isFolnerSeq Γ
  have hfam : Countable (piFam Y × piFam Y) := by
    have := (piFam_countable (Y := Y)).to_subtype; infer_instance
  set F : piFam Y × piFam Y → Y × Y → ℂ := fun o p ↦
    (o.1 : Set Y).indicator (fun _ ↦ (1 : ℂ)) p.1 *
      (o.2 : Set Y).indicator (fun _ ↦ 1) p.2 with hFdef
  have hFb : ∀ o, IsBoundedMeasurable (F o) := fun o ↦
    ((IsBoundedMeasurable.indicator (measurableSet_of_mem_piFam o.1.2)).comp measurable_fst).mul
      ((IsBoundedMeasurable.indicator (measurableSet_of_mem_piFam o.2.2)).comp measurable_snd)
  set c : piFam Y × piFam Y → AbelianKroneckerGroup α → ℂ := fun o ↦
    cJ μ κ ((o.1 : Set Y).indicator fun _ ↦ (1 : ℂ)) ((o.2 : Set Y).indicator fun _ ↦ 1)
    with hcdef
  have hcb : ∀ o, IsBoundedMeasurable (c o) := fun o ↦
    isBoundedMeasurable_cJ (.indicator (measurableSet_of_mem_piFam o.1.2))
      (.indicator (measurableSet_of_mem_piFam o.2.2))
  set Ψ : piFam Y × piFam Y → ℕ → Y × Y → ℝ := fun o N p ↦
    ‖folnerSumAvg (Φ N) (fun γ ↦ F o (γ +ᵥ p)) - c o (κ p.2 - κ p.1)‖ ^ 2 with hΨdef
  have hΨb : ∀ o N, IsBoundedMeasurable fun p ↦ ((Ψ o N p : ℝ) : ℂ) := fun o N ↦ by
    have hv : IsBoundedMeasurable fun p : Y × Y ↦
        folnerSumAvg (Φ N) (fun γ ↦ F o (γ +ᵥ p)) - c o (κ p.2 - κ p.1) :=
      (IsBoundedMeasurable.folnerSumAvg _ fun γ _ ↦ (hFb o).comp (measurable_const_vadd γ)).sub
        ((hcb o).comp ((hκ.measurable.comp measurable_snd).sub (hκ.measurable.comp measurable_fst)))
    obtain ⟨C, _, hC⟩ := hv.exists_bound_nonneg
    exact ⟨Complex.continuous_ofReal.measurable.comp (hv.meas.norm.pow_const 2), C ^ 2,
      fun p ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC p) 2⟩
  set a : piFam Y × piFam Y → ℕ → AbelianKroneckerGroup α → ℝ :=
    fun o N t ↦ ∫ p, Ψ o N p ∂relativeProduct μ κ t with hadef
  have ha_meas : ∀ o N, Measurable (a o N) := fun o N ↦ by
    have hm := Complex.measurable_re.comp
      (measurable_integral_relativeProduct (μ := μ) (κ := κ) (hΨb o N))
    convert hm using 1
    funext t
    simp only [Function.comp_apply, hadef, integral_complex_ofReal, Complex.ofReal_re]
  have ha_nonneg : ∀ o N t, 0 ≤ a o N t := fun _ _ _ ↦ integral_nonneg fun _ ↦ by positivity
  have ha_int : ∀ o N, ∫ t, a o N t ∂abelianKroneckerHaar α = ∫ p, Ψ o N p ∂(μ.prod μ) :=
    fun o N ↦ by
      apply Complex.ofReal_injective
      rw [← integral_complex_ofReal, ← integral_complex_ofReal,
        hR.integral_prod_eq_integral_relativeProduct (hΨb o N)]
      congr 1; funext t
      rw [integral_complex_ofReal]
  have ha_lim : ∀ o, Tendsto (fun N ↦ ∫ t, a o N t ∂abelianKroneckerHaar α) atTop (𝓝 0) :=
    fun o ↦ by
      simp only [ha_int]
      have hconv := tendsto_l2_prod_folnerSumAvg hκ
        (.indicator (measurableSet_of_mem_piFam o.1.2))
        (.indicator (measurableSet_of_mem_piFam o.2.2)) hΦ
      refine hconv.congr fun N ↦ integral_congr_ae (.of_forall fun p ↦ ?_)
      dsimp only [Ψ, F, c]
      rw [integral_relativeProduct_mul (.indicator (measurableSet_of_mem_piFam o.1.2))
        (.indicator (measurableSet_of_mem_piFam o.2.2)) (κ p.2 - κ p.1), cJ]
      rfl
  have hfatou : ∀ o, ∀ᵐ t ∂abelianKroneckerHaar α,
      liminf (fun N ↦ ENNReal.ofReal (a o N t)) atTop = 0 := fun o ↦ by
    have hle := lintegral_liminf_le (μ := abelianKroneckerHaar α) (u := atTop)
      (fun N ↦ ENNReal.measurable_ofReal.comp (ha_meas o N))
    have hlim0 : liminf (fun N ↦ ∫⁻ t, ENNReal.ofReal (a o N t) ∂abelianKroneckerHaar α)
        atTop = 0 := by
      have e : ∀ N, ∫⁻ t, ENNReal.ofReal (a o N t) ∂abelianKroneckerHaar α =
          ENNReal.ofReal (∫ t, a o N t ∂abelianKroneckerHaar α) := fun N ↦ by
        rw [ofReal_integral_eq_lintegral_ofReal]
        · obtain ⟨C, hC⟩ := (hΨb o N).bound
          refine Integrable.of_bound (ha_meas o N).aestronglyMeasurable C
            (.of_forall fun t ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (ha_nonneg o N t)]
          calc a o N t ≤ ∫ _, C ∂relativeProduct μ κ t :=
                integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
                  (integrable_const _) (.of_forall fun p ↦ by
                    have hp := hC p
                    rwa [Complex.norm_real, Real.norm_eq_abs,
                      abs_of_nonneg (by positivity)] at hp)
            _ = C := by simp
        · exact .of_forall (ha_nonneg o N)
      simp only [e]
      have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp (ha_lim o)
      rw [ENNReal.ofReal_zero] at hcomp
      exact hcomp.liminf_eq
    have h0 : ∫⁻ t, liminf (fun N ↦ ENNReal.ofReal (a o N t)) atTop
        ∂abelianKroneckerHaar α = 0 :=
      le_antisymm (hle.trans hlim0.le) bot_le
    have hmeas : Measurable fun t ↦ liminf (fun N ↦ ENNReal.ofReal (a o N t)) atTop :=
      Measurable.liminf fun N ↦ ENNReal.measurable_ofReal.comp (ha_meas o N)
    exact (lintegral_eq_zero_iff hmeas).mp h0
  rw [← ae_all_iff] at hfatou
  filter_upwards [hfatou] with t ht
  set J := relativeProduct μ κ t with hJ
  have hinv : VAddInvariantMeasure Γ (Y × Y) J := hR.vaddInvariantMeasure_relativeProduct t
  refine { toVAddInvariantMeasure := hinv, aeconst_of_forall_preimage_vadd_ae_eq := ?_ }
  intro S hS hSinv
  have hconc := hR.ae_relativeProduct t
  have hfact : ∀ o : piFam Y × piFam Y,
      J.real (((o.1 : Set Y) ×ˢ (o.2 : Set Y)) ∩ S) =
        J.real ((o.1 : Set Y) ×ˢ (o.2 : Set Y)) * J.real S := fun o ↦ by
    have hA := measurableSet_of_mem_piFam o.1.2
    have hB := measurableSet_of_mem_piFam o.2.2
    have hSb : IsBoundedMeasurable (S.indicator fun _ ↦ (1 : ℂ)) := .indicator hS
    set X : ℂ := ∫ p, F o p * S.indicator (fun _ ↦ (1 : ℂ)) p ∂J with hX
    have hXr : X = (J.real (((o.1 : Set Y) ×ˢ (o.2 : Set Y)) ∩ S) : ℂ) := by
      rw [hX, ← integral_indicator_one ((hA.prod hB).inter hS), ← integral_complex_ofReal]
      congr 1; funext p; exact indicator_prod_inter _ _ _ p
    have hcr : c o t = (J.real ((o.1 : Set Y) ×ˢ (o.2 : Set Y)) : ℂ) := by
      rw [hJ, relativeProduct_real_prod_complex hA hB]; rfl
    have hSr : ∫ p, S.indicator (fun _ ↦ (1 : ℂ)) p ∂J = (J.real S : ℂ) := by
      rw [← integral_indicator_one hS, ← integral_complex_ofReal]
      congr 1; funext p; by_cases hp : p ∈ S <;> simp [hp]
    have hXγ : ∀ γ : Γ, ∫ p, F o (γ +ᵥ p) * S.indicator (fun _ ↦ (1 : ℂ)) p ∂J = X := fun γ ↦ by
      rw [hX, ← integral_vadd_eq_self (μ := J)
        (fun p ↦ F o p * S.indicator (fun _ ↦ (1 : ℂ)) p) (g := γ)]
      refine integral_congr_ae ((hSinv γ).mono fun p hp ↦ ?_)
      have hp' : γ +ᵥ p ∈ S ↔ p ∈ S := hp
      by_cases hps : p ∈ S <;> simp [Set.indicator, hps, hp'.mpr, hp']
    have hest : ∀ N, ‖X - c o t * J.real S‖ ^ 2 ≤ a o N t := fun N ↦ by
      have hb1 : IsBoundedMeasurable fun p : Y × Y ↦
          folnerSumAvg (Φ N) (fun γ ↦ F o (γ +ᵥ p)) - c o t :=
        (IsBoundedMeasurable.folnerSumAvg _ fun γ _ ↦
          (hFb o).comp (measurable_const_vadd γ)).sub (.const _)
      have e1 : X - c o t * J.real S =
          ∫ p, (folnerSumAvg (Φ N) (fun γ ↦ F o (γ +ᵥ p)) - c o t) *
            conj (S.indicator (fun _ ↦ 1) p) ∂J := by
        have heq : (fun p ↦ (folnerSumAvg (Φ N) (fun γ ↦ F o (γ +ᵥ p)) - c o t) *
            conj (S.indicator (fun _ ↦ (1 : ℂ)) p)) = fun p ↦
            folnerSumAvg (Φ N) (fun γ ↦ F o (γ +ᵥ p) * S.indicator (fun _ ↦ (1 : ℂ)) p) -
              c o t * S.indicator (fun _ ↦ (1 : ℂ)) p := by
          funext p
          have hc : conj (S.indicator (fun _ ↦ (1 : ℂ)) p) = S.indicator (fun _ ↦ 1) p := by
            by_cases hp : p ∈ S <;> simp [hp]
          rw [hc, sub_mul]
          congr 1
          simp only [folnerSumAvg_def, Complex.real_smul, Finset.sum_mul, mul_assoc]
        rw [heq, integral_sub, integral_const_mul, hSr]
        · congr 1
          simp only [folnerSumAvg_def]
          rw [integral_smul, integral_finsetSum]
          · simp only [hXγ, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
            rw [inv_mul_cancel₀ (isFolnerSeq_card_pos hΦ N).ne', one_smul]
          · intro γ _
            exact (((hFb o).comp (measurable_const_vadd γ)).mul hSb).integrable
        · exact (IsBoundedMeasurable.folnerSumAvg _ fun γ _ ↦
            ((hFb o).comp (measurable_const_vadd γ)).mul hSb).integrable
        · exact (hSb.const_mul _).integrable
      rw [e1]
      have hcs := norm_integral_mul_conj_sq_le (μ := J) (hb1.memLp 2) (hSb.memLp 2)
      have hS1 : ∫ p, ‖S.indicator (fun _ ↦ (1 : ℂ)) p‖ ^ 2 ∂J ≤ 1 := by
        calc ∫ p, ‖S.indicator (fun _ ↦ (1 : ℂ)) p‖ ^ 2 ∂J ≤ ∫ _, (1 : ℝ) ∂J :=
              integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
                (integrable_const _) (.of_forall fun p ↦ by
                  by_cases hp : p ∈ S <;> simp [hp])
          _ = 1 := by simp
      have ha : ∫ p, ‖folnerSumAvg (Φ N) (fun γ ↦ F o (γ +ᵥ p)) - c o t‖ ^ 2 ∂J = a o N t := by
        rw [hadef]
        refine integral_congr_ae (hconc.mono fun p hp ↦ ?_)
        simp only [hΨdef]
        rw [hp, add_sub_cancel_left]
      rw [ha] at hcs
      calc _ ≤ a o N t * ∫ p, ‖S.indicator (fun _ ↦ (1 : ℂ)) p‖ ^ 2 ∂J := hcs
        _ ≤ a o N t * 1 := mul_le_mul_of_nonneg_left hS1 (ha_nonneg o N t)
        _ = a o N t := mul_one _
    have hzero : ‖X - c o t * J.real S‖ ^ 2 = 0 := by
      refine le_antisymm ?_ (sq_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hfreq : ∃ᶠ N in atTop, ENNReal.ofReal (a o N t) < ENNReal.ofReal ε := by
        refine frequently_lt_of_liminf_lt (by isBoundedDefault) ?_
        rw [ht o]; exact ENNReal.ofReal_pos.mpr hε
      obtain ⟨N, hN⟩ := hfreq.exists
      have hlt := (ENNReal.ofReal_lt_ofReal_iff hε).mp hN
      linarith [hest N]
    have hXeq : X = c o t * J.real S :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
    rw [hXr, hcr] at hXeq
    exact_mod_cast hXeq
  have hmeas_eq : J.restrict S = J S • J := by
    refine measure_ext_piFam fun A hA B hB ↦ ?_
    have hAB := (measurableSet_of_mem_piFam hA).prod (measurableSet_of_mem_piFam hB)
    rw [Measure.restrict_apply hAB, smul_apply, smul_eq_mul]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
    have hf := hfact (⟨A, hA⟩, ⟨B, hB⟩)
    simp only [measureReal_def] at hf
    rw [hf, ENNReal.toReal_mul, mul_comm]
  have hSS := congrArg (fun ν : Measure (Y × Y) ↦ ν S) hmeas_eq
  simp only [Measure.restrict_apply hS, Set.inter_self, smul_apply, smul_eq_mul] at hSS
  rw [Filter.eventuallyEmptyOrUniv_iff]
  have hfin : J S ≠ ⊤ := measure_ne_top _ _
  rcases eq_or_ne (J S) 0 with h0 | h0
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp h0)
  · left
    have h1 : J S = 1 := by
      calc J S = J S * J S / J S := by rw [ENNReal.mul_div_cancel_right h0 hfin]
        _ = J S / J S := by rw [← hSS]
        _ = 1 := ENNReal.div_self h0 hfin
    have hc : J Sᶜ = 0 := by
      rw [measure_compl hS hfin, h1, measure_univ, tsub_self]
    exact (measure_eq_zero_iff_ae_notMem.mp hc).mono fun _ hp ↦ by simpa using hp

/-- Named alias `lem_J_c` for almost-everywhere ergodicity of `relativeProduct μ κ t`. -/
theorem lem_J_c {Γ Y : Type*} [AddCommGroup Γ] [Countable Γ] [TopologicalSpace Y]
    [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [AddAction Γ Y] [ContinuousConstVAdd Γ Y] {α : Γ →+ CountableTorus} {μ : Measure Y}
    [IsProbabilityMeasure μ] [VAddInvariantMeasure Γ Y μ] {κ : Y → AbelianKroneckerGroup α}
    (hκ : IsAbelianKroneckerMap μ α κ) :
    ∀ᵐ t ∂abelianKroneckerHaar α, ErgodicVAdd Γ (Y × Y) (relativeProduct μ κ t) :=
  ae_ergodicVAdd_relativeProduct hκ

end LemJC

end Papers.arxiv_2610_39637
