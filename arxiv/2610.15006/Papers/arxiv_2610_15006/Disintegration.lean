module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuexing Lu, "DisCo Algebra: Why
   Disintegration and Combination Are Not Inverses", arXiv:2610.15006v1,
   https://arxiv.org/abs/2610.15006v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15006.Objects
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Disintegration.Unique

import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Disintegration Along Block-Wise CDF Summaries and Nested Null-Set Compatibility

Formalizes Section 5 (Lemma 5.1 and Remark 5.2) of Xuexing Lu, *DisCo Algebra: Why
Disintegration and Combination Are Not Inverses* (`arXiv:2610.15006v1`, `Disco___1.tex`), under
standard Lean axioms:

* Coordinate bijections between blocks of `CoordPartition` and CDF invariance under coordinate
  reindexing (`CoordPartition.blockCoordEquiv`, `CoordPartition.blockMapEquiv`,
  `cdfSummary_map_equiv`).
* Regular conditional probability kernels along joint CDF summaries (Lemma 5.1):
  `cdfCondKernel` and `CoordPartition.condKernelSummary`, with fiber support on
  $\Pi_{\mathcal{I}}^{-1}(t)$, Lebesgue and Bochner disintegration formulas, and
  $\Phi_k$-a.e. uniqueness.
* Partition refinement `CoordPartition.refineAt` and nested null-set compatibility
  (Remark 5.2): pullback of null sets along first- and second-level skeletons, and
  $\mu$-a.e. uniqueness of iterated disintegration (`CoordPartition.nested_disint_ae_unique`).

Section 6 (the probability cooperad structure, counit, and coassociativity) is formalized in
`Papers/arxiv_2610_15006/Cooperad.lean`.

## Source correspondence

* Lemma 5.1 (`Disco___1.tex:209-236`): `cdfCondKernel`,
  `CoordPartition.condKernelSummary`, `CoordPartition.compProd_skeleton_condKernelSummary`,
  `CoordPartition.condKernelSummary_fiber_null`, `CoordPartition.condKernelSummary_fiber_one`,
  `CoordPartition.condKernelSummary_comp_skeleton`, `CoordPartition.lintegral_condKernelSummary`,
  `CoordPartition.setLIntegral_condKernelSummary`, `CoordPartition.integral_condKernelSummary`,
  `CoordPartition.setIntegral_condKernelSummary`, `CoordPartition.condKernelSummary_ae_unique`.
* Remark 5.2 (`Disco___1.tex:255-280`): `CoordPartition.refineAt`,
  `CoordPartition.skeleton_null_pullback`, `CoordPartition.nested_skeleton_null_pullback`,
  `CoordPartition.nested_skeleton_null_union`, `CoordPartition.nested_disint_ae_unique`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_15006

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped unitInterval ENNReal NNReal BigOperators ProbabilityTheory

/-! ### Coordinate bijections and CDF invariance -/

section CoordAPI

private theorem measurable_pi_reindex {α : Type*} [MeasurableSpace α] {m₁ m₂ : ℕ}
    (f : Fin m₁ → Fin m₂) : Measurable (fun (v : Fin m₂ → α) r ↦ v (f r)) :=
  measurable_pi_iff.2 fun r ↦ measurable_pi_apply (f r)

/-- Functoriality of `ProbabilityMeasure.map` on `ProbCube` under measurable composition. -/
theorem probCube_map_comp {m₁ m₂ m₃ : ℕ} (ν : ProbCube m₁)
    {f : (Fin m₁ → I) → (Fin m₂ → I)} {g : (Fin m₂ → I) → (Fin m₃ → I)}
    (hf : Measurable f) (hg : Measurable g) :
    (ν.map f).map g = ν.map (g ∘ f) :=
  ProbabilityMeasure.toMeasure_injective (by
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      ProbabilityMeasure.toMeasure_map, Measure.map_map hg hf])

/-- Coordinate enumeration `P.coordAt j` is injective. -/
theorem CoordPartition.coordAt_injective {n k : ℕ} (P : CoordPartition n k) (j : Fin k) :
    Function.Injective (P.coordAt j) := by
  intro r₁ r₂ h
  have hsymm : P.coordEquiv.symm ⟨j, r₁⟩ = P.coordEquiv.symm ⟨j, r₂⟩ := by
    simpa [CoordPartition.coordEquiv_symm_apply] using h
  cases P.coordEquiv.symm.injective hsymm
  rfl

/-- Every coordinate in `P.blocks j` is attained by `P.coordAt j`. -/
theorem CoordPartition.exists_coordAt_eq {n k : ℕ} (P : CoordPartition n k) {j : Fin k}
    {i : Fin n} (hi : i ∈ P.blocks j) :
    ∃ r : Fin (P.blockSize j), P.coordAt j r = i := by
  rcases h : P.coordEquiv i with ⟨j', r⟩
  have hj' : j' = j := by
    have hfst : (P.coordEquiv i).1 = P.blockIndex i := P.coordEquiv_apply_fst i
    rw [h] at hfst
    exact hfst.trans (P.blockIndex_eq_iff.2 hi)
  subst hj'
  refine ⟨r, ?_⟩
  have hinv := P.coordEquiv.symm_apply_apply i
  rw [h, CoordPartition.coordEquiv_symm_apply] at hinv
  exact hinv

/-- Canonical bijection between `Fin (P.blockSize j)` and the subtype `P.blocks j`. -/
@[nolint defsWithUnderscore]
def CoordPartition.blockCoordEquiv {n k : ℕ} (P : CoordPartition n k) (j : Fin k) :
    Fin (P.blockSize j) ≃ P.blocks j :=
  Equiv.ofBijective (fun r ↦ ⟨P.coordAt j r, P.coordAt_mem j r⟩)
    ⟨fun _ _ h ↦ P.coordAt_injective j (congrArg Subtype.val h),
     fun ⟨i, hi⟩ ↦ by obtain ⟨r, hr⟩ := P.exists_coordAt_eq hi; exact ⟨r, Subtype.ext hr⟩⟩

@[simp]
theorem CoordPartition.blockCoordEquiv_apply_val {n k : ℕ} (P : CoordPartition n k) (j : Fin k)
    (r : Fin (P.blockSize j)) :
    ((P.blockCoordEquiv j r : P.blocks j) : Fin n) = P.coordAt j r := by rfl

@[simp]
theorem CoordPartition.coordAt_blockCoordEquiv_symm {n k : ℕ} (P : CoordPartition n k)
    (j : Fin k) (x : P.blocks j) :
    P.coordAt j ((P.blockCoordEquiv j).symm x) = x.1 :=
  congrArg Subtype.val ((P.blockCoordEquiv j).apply_symm_apply x)

/-- Canonical equivalence between block coordinate indices induced by an injective coordinate
map `f : Fin n₁ → Fin n₂` sending `P₁.blocks j₁` into `P₂.blocks j₂` of equal cardinality. -/
@[nolint defsWithUnderscore]
def CoordPartition.blockMapEquiv {n₁ k₁ n₂ k₂ : ℕ} (P₁ : CoordPartition n₁ k₁) (j₁ : Fin k₁)
    (P₂ : CoordPartition n₂ k₂) (j₂ : Fin k₂) (f : Fin n₁ → Fin n₂)
    (hf_inj : Function.Injective f) (hmem : ∀ x ∈ P₁.blocks j₁, f x ∈ P₂.blocks j₂)
    (hcard : P₁.blockSize j₁ = P₂.blockSize j₂) :
    Fin (P₁.blockSize j₁) ≃ Fin (P₂.blockSize j₂) :=
  let g : Fin (P₁.blockSize j₁) → Fin (P₂.blockSize j₂) := fun r ↦
    (P₂.blockCoordEquiv j₂).symm ⟨f (P₁.coordAt j₁ r), hmem _ (P₁.coordAt_mem j₁ r)⟩
  Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2
    ⟨fun _ _ h ↦ P₁.coordAt_injective j₁ (hf_inj (congrArg Subtype.val
      ((P₂.blockCoordEquiv j₂).symm.injective h))), by simp [hcard]⟩)

/-- Action of `CoordPartition.blockMapEquiv` on coordinates. -/
theorem CoordPartition.coordAt_blockMapEquiv {n₁ k₁ n₂ k₂ : ℕ} (P₁ : CoordPartition n₁ k₁)
    (j₁ : Fin k₁) (P₂ : CoordPartition n₂ k₂) (j₂ : Fin k₂) (f : Fin n₁ → Fin n₂)
    (hf_inj : Function.Injective f) (hmem : ∀ x ∈ P₁.blocks j₁, f x ∈ P₂.blocks j₂)
    (hcard : P₁.blockSize j₁ = P₂.blockSize j₂) (r : Fin (P₁.blockSize j₁)) :
    P₂.coordAt j₂ (P₁.blockMapEquiv j₁ P₂ j₂ f hf_inj hmem hcard r) = f (P₁.coordAt j₁ r) := by
  simp [CoordPartition.blockMapEquiv]

/-- Pushing `P.blockMeasure μ j` forward by a coordinate reindexing `f` equals pushing `μ`
forward along `P.coordAt j ∘ f`. -/
theorem CoordPartition.blockMeasure_map_reindex {n k m : ℕ} (P : CoordPartition n k) (j : Fin k)
    (μ : ProbCube n) (f : Fin m → Fin (P.blockSize j)) :
    (P.blockMeasure μ j).map (fun w t ↦ w (f t)) = μ.map (fun u t ↦ u (P.coordAt j (f t))) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, CoordPartition.toMeasure_blockMeasure,
    ProbabilityMeasure.toMeasure_map,
    Measure.map_map (measurable_pi_reindex f) (P.measurable_blockProj j)]
  congr 1; funext u t; simp [CoordPartition.blockProj_apply]

/-- Evaluating `cdfSummary` is invariant under coordinate reindexing by any equivalence
`Fin m₁ ≃ Fin m₂`. -/
theorem cdfSummary_map_equiv {m₁ m₂ : ℕ} (e : Fin m₁ ≃ Fin m₂) (ν : ProbCube m₂)
    (w : Fin m₂ → I) :
    cdfSummary (ν.map (fun v r ↦ v (e r))) (fun r ↦ w (e r)) = cdfSummary ν w := by
  ext1
  simp only [coe_cdfSummary, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_apply (measurable_pi_reindex e) measurableSet_Iic]
  congr 2; ext v; simp only [Set.mem_preimage, Set.mem_Iic, Pi.le_def]
  exact ⟨fun h s ↦ by simpa using h (e.symm s), fun h r ↦ h (e r)⟩

end CoordAPI

/-! ### Section 5: Fiber support, disintegration, and uniqueness (Lemma 5.1) -/

section DisintegrationHelpers

private theorem condDistrib_id_fiber_null {α β : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β] [MeasurableEq β]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → β} (hf : Measurable f) :
    ∀ᵐ t ∂(μ.map f), condDistrib id f μ t (f ⁻¹' {t})ᶜ = 0 := by
  let S : Set (β × α) := { p | f p.2 ≠ p.1 }
  have hS : MeasurableSet S := (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst).compl
  have h0 : ((μ.map f) ⊗ₘ condDistrib id f μ) S = 0 := by
    rw [compProd_map_condDistrib hf.aemeasurable aemeasurable_id,
      Measure.map_apply (hf.prodMk measurable_id) hS]
    have hpre : (fun a ↦ (f a, id a)) ⁻¹' S = ∅ := by ext u; simp [S]
    rw [hpre, measure_empty]
  rw [Measure.compProd_apply hS,
    lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hS)] at h0
  filter_upwards [h0] with t ht
  have hpre : Prod.mk t ⁻¹' S = (f ⁻¹' {t})ᶜ := by ext u; simp [S]
  rwa [← hpre]

private theorem condDistrib_id_fiber_one {α β : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β] [MeasurableEq β]
    [MeasurableSingletonClass β] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → β} (hf : Measurable f) :
    ∀ᵐ t ∂(μ.map f), condDistrib id f μ t (f ⁻¹' {t}) = 1 := by
  filter_upwards [condDistrib_id_fiber_null μ hf] with t ht
  exact (prob_compl_eq_zero_iff (hf (measurableSet_singleton t))).1 ht

private theorem condDistrib_id_ae_unique {α β : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → β} (hf : Measurable f)
    (κ : Kernel β α) [IsFiniteKernel κ]
    (h_supp : ∀ᵐ t ∂(μ.map f), κ t (f ⁻¹' {t})ᶜ = 0) (h_comp : κ ∘ₘ (μ.map f) = μ) :
    κ =ᵐ[μ.map f] condDistrib id f μ := by
  refine (condDistrib_ae_eq_of_measure_eq_compProd hf.aemeasurable aemeasurable_id ?_).symm
  ext s hs
  rw [Measure.map_apply (hf.prodMk measurable_id) hs, Measure.compProd_apply hs]
  let A : Set α := (fun u ↦ (f u, u)) ⁻¹' s
  have hA : MeasurableSet A := (hf.prodMk measurable_id) hs
  have h_ae : (fun t ↦ κ t (Prod.mk t ⁻¹' s)) =ᵐ[μ.map f] fun t ↦ κ t A := by
    filter_upwards [h_supp] with t ht
    have hsub1 : Prod.mk t ⁻¹' s ⊆ A ∪ (f ⁻¹' {t})ᶜ := fun u _ ↦ by
      by_cases hfu : f u = t
      · left; change (f u, u) ∈ s; rwa [hfu]
      · right; simpa using hfu
    have hsub2 : A ⊆ Prod.mk t ⁻¹' s ∪ (f ⁻¹' {t})ᶜ := fun u _ ↦ by
      by_cases hfu : f u = t
      · left; change (t, u) ∈ s; rwa [← hfu]
      · right; simpa using hfu
    exact le_antisymm
      ((measure_mono hsub1).trans ((measure_union_le _ _).trans (by rw [ht, add_zero])))
      ((measure_mono hsub2).trans ((measure_union_le _ _).trans (by rw [ht, add_zero])))
  rw [lintegral_congr_ae h_ae, ← Measure.bind_apply hA κ.aemeasurable]
  exact congrArg (fun ν : Measure α ↦ ν A) h_comp.symm

end DisintegrationHelpers

section CdfCondKernel

/-- Regular conditional probability kernel of `ν : ProbCube m` along `cdfSummary ν`. -/
@[nolint defsWithUnderscore]
def cdfCondKernel {m : ℕ} (ν : ProbCube m) : Kernel I (Fin m → I) :=
  condDistrib id (cdfSummary ν) (ν : Measure (Fin m → I))

/-- Unfolding `cdfCondKernel`. -/
theorem cdfCondKernel_def {m : ℕ} (ν : ProbCube m) :
    cdfCondKernel ν = condDistrib id (cdfSummary ν) (ν : Measure (Fin m → I)) := by
  rfl

/-- `cdfCondKernel ν` is a Markov kernel. -/
instance instIsMarkovKernelCdfCondKernel {m : ℕ} (ν : ProbCube m) :
    IsMarkovKernel (cdfCondKernel ν) := by
  rw [cdfCondKernel_def]; infer_instance

/-- Composition-product disintegration of `ν` along `cdfSummary ν`. -/
theorem compProd_cdfSummary_cdfCondKernel {m : ℕ} (ν : ProbCube m) :
    ((ν.map (cdfSummary ν) : Measure I)) ⊗ₘ cdfCondKernel ν =
      (ν : Measure (Fin m → I)).map fun u ↦ (cdfSummary ν u, u) := by
  rw [cdfCondKernel_def, ProbabilityMeasure.toMeasure_map]
  exact compProd_map_condDistrib (measurable_cdfSummary ν).aemeasurable aemeasurable_id

/-- Fiber null-complement support of `cdfCondKernel ν`. -/
theorem cdfCondKernel_fiber_null {m : ℕ} (ν : ProbCube m) :
    ∀ᵐ t ∂(ν.map (cdfSummary ν) : Measure I),
      cdfCondKernel ν t (cdfSummary ν ⁻¹' {t})ᶜ = 0 := by
  rw [cdfCondKernel_def, ProbabilityMeasure.toMeasure_map]
  exact condDistrib_id_fiber_null (ν : Measure (Fin m → I)) (measurable_cdfSummary ν)

/-- Fiber full-mass support of `cdfCondKernel ν`. -/
theorem cdfCondKernel_fiber_one {m : ℕ} (ν : ProbCube m) :
    ∀ᵐ t ∂(ν.map (cdfSummary ν) : Measure I),
      cdfCondKernel ν t (cdfSummary ν ⁻¹' {t}) = 1 := by
  rw [cdfCondKernel_def, ProbabilityMeasure.toMeasure_map]
  exact condDistrib_id_fiber_one (ν : Measure (Fin m → I)) (measurable_cdfSummary ν)

/-- Integrating `cdfCondKernel ν` against the summary pushforward recovers `ν`. -/
theorem cdfCondKernel_comp_map {m : ℕ} (ν : ProbCube m) :
    cdfCondKernel ν ∘ₘ (ν.map (cdfSummary ν) : Measure I) = (ν : Measure (Fin m → I)) := by
  rw [cdfCondKernel_def, ProbabilityMeasure.toMeasure_map,
    condDistrib_comp_map (measurable_cdfSummary ν).aemeasurable aemeasurable_id, Measure.map_id]

end CdfCondKernel

namespace CoordPartition

variable {n k : ℕ} (P : CoordPartition n k)

/-- The regular conditional probability kernel $t \mapsto \mu(\cdot \mid t)$ of `μ : ProbCube n`
along the joint CDF summary $\Pi_{\mathcal{I}}$ (Lemma 5.1). -/
@[nolint defsWithUnderscore]
def condKernelSummary (μ : ProbCube n) : Kernel (Fin k → I) (Fin n → I) :=
  condDistrib id (P.jointSummary μ) (μ : Measure (Fin n → I))

/-- Unfolding `condKernelSummary`. -/
theorem condKernelSummary_def (μ : ProbCube n) :
    P.condKernelSummary μ = condDistrib id (P.jointSummary μ) (μ : Measure (Fin n → I)) := by
  rfl

/-- `P.condKernelSummary μ` is a Markov kernel. -/
instance instIsMarkovKernelCondKernelSummary (μ : ProbCube n) :
    IsMarkovKernel (P.condKernelSummary μ) := by
  rw [condKernelSummary_def]; infer_instance

/-- Block-wise characterization of the fiber $\Pi_{\mathcal{I}}^{-1}(t)$. -/
theorem jointSummary_preimage_singleton (μ : ProbCube n) (t : Fin k → I) :
    P.jointSummary μ ⁻¹' {t} =
      ⋂ j : Fin k, P.blockProj j ⁻¹' (cdfSummary (P.blockMeasure μ j) ⁻¹' {t j}) := by
  ext u; simp [funext_iff]

/-- Composition-product disintegration of `μ` along `P.jointSummary μ`. -/
theorem compProd_skeleton_condKernelSummary (μ : ProbCube n) :
    (P.skeleton μ : Measure (Fin k → I)) ⊗ₘ P.condKernelSummary μ =
      (μ : Measure (Fin n → I)).map fun u ↦ (P.jointSummary μ u, u) := by
  rw [condKernelSummary_def, toMeasure_skeleton]
  exact compProd_map_condDistrib (P.measurable_jointSummary μ).aemeasurable aemeasurable_id

/-- For `(P.skeleton μ)`-a.e. `t`, `P.condKernelSummary μ t` gives zero mass outside
`P.jointSummary μ ⁻¹' {t}`. -/
theorem condKernelSummary_fiber_null (μ : ProbCube n) :
    ∀ᵐ t ∂(P.skeleton μ : Measure (Fin k → I)),
      P.condKernelSummary μ t (P.jointSummary μ ⁻¹' {t})ᶜ = 0 := by
  rw [condKernelSummary_def, toMeasure_skeleton]
  exact condDistrib_id_fiber_null (μ : Measure (Fin n → I)) (P.measurable_jointSummary μ)

/-- For `(P.skeleton μ)`-a.e. `t`, `P.condKernelSummary μ t` assigns mass `1` to the fiber
`P.jointSummary μ ⁻¹' {t}`. -/
theorem condKernelSummary_fiber_one (μ : ProbCube n) :
    ∀ᵐ t ∂(P.skeleton μ : Measure (Fin k → I)),
      P.condKernelSummary μ t (P.jointSummary μ ⁻¹' {t}) = 1 := by
  rw [condKernelSummary_def, toMeasure_skeleton]
  exact condDistrib_id_fiber_one (μ : Measure (Fin n → I)) (P.measurable_jointSummary μ)

/-- Composing `P.condKernelSummary μ` with `P.skeleton μ` recovers `μ`. -/
theorem condKernelSummary_comp_skeleton (μ : ProbCube n) :
    P.condKernelSummary μ ∘ₘ (P.skeleton μ : Measure (Fin k → I)) =
      (μ : Measure (Fin n → I)) := by
  rw [condKernelSummary_def, toMeasure_skeleton,
    condDistrib_comp_map (P.measurable_jointSummary μ).aemeasurable aemeasurable_id,
    Measure.map_id]

/-- Lebesgue disintegration formula along `P.condKernelSummary μ` (Lemma 5.1). -/
theorem lintegral_condKernelSummary (μ : ProbCube n) {f : (Fin n → I) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ u, f u ∂(μ : Measure (Fin n → I)) =
      ∫⁻ t, ∫⁻ u, f u ∂(P.condKernelSummary μ t) ∂(P.skeleton μ : Measure (Fin k → I)) := by
  conv_lhs => rw [← P.condKernelSummary_comp_skeleton μ]
  rw [Measure.comp_eq_comp_const_apply, Kernel.lintegral_comp _ _ () hf]
  simp [Kernel.const_apply]

/-- Fiber-restricted Lebesgue disintegration formula (Lemma 5.1). -/
theorem setLIntegral_condKernelSummary (μ : ProbCube n) {f : (Fin n → I) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ u, f u ∂(μ : Measure (Fin n → I)) =
      ∫⁻ t, ∫⁻ u in P.jointSummary μ ⁻¹' {t}, f u ∂(P.condKernelSummary μ t)
        ∂(P.skeleton μ : Measure (Fin k → I)) := by
  rw [P.lintegral_condKernelSummary μ hf]
  refine lintegral_congr_ae ?_
  filter_upwards [P.condKernelSummary_fiber_null μ] with t ht
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 ht)]

/-- Bochner disintegration formula along `P.condKernelSummary μ` (Lemma 5.1). -/
theorem integral_condKernelSummary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ProbCube n) {f : (Fin n → I) → E} (hf : Integrable f (μ : Measure (Fin n → I))) :
    ∫ u, f u ∂(μ : Measure (Fin n → I)) =
      ∫ t, ∫ u, f u ∂(P.condKernelSummary μ t) ∂(P.skeleton μ : Measure (Fin k → I)) := by
  conv_lhs => rw [← P.condKernelSummary_comp_skeleton μ]
  rw [Measure.comp_eq_comp_const_apply]
  have hf' : Integrable f
      ((P.condKernelSummary μ ∘ₖ Kernel.const Unit (P.skeleton μ : Measure (Fin k → I))) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply, P.condKernelSummary_comp_skeleton μ]
  rw [Kernel.integral_comp hf']
  simp [Kernel.const_apply]

/-- Fiber-restricted Bochner disintegration formula (Lemma 5.1, display equation). -/
theorem setIntegral_condKernelSummary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ProbCube n) {f : (Fin n → I) → E} (hf : Integrable f (μ : Measure (Fin n → I))) :
    ∫ u, f u ∂(μ : Measure (Fin n → I)) =
      ∫ t, ∫ u in P.jointSummary μ ⁻¹' {t}, f u ∂(P.condKernelSummary μ t)
        ∂(P.skeleton μ : Measure (Fin k → I)) := by
  rw [P.integral_condKernelSummary μ hf]
  refine integral_congr_ae ?_
  filter_upwards [P.condKernelSummary_fiber_null μ] with t ht
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 ht)]

/-- Almost-everywhere uniqueness of the conditional kernel (Lemma 5.1). -/
theorem condKernelSummary_ae_unique (μ : ProbCube n) (κ : Kernel (Fin k → I) (Fin n → I))
    [IsFiniteKernel κ]
    (h_supp : ∀ᵐ t ∂(P.skeleton μ : Measure (Fin k → I)),
      κ t (P.jointSummary μ ⁻¹' {t})ᶜ = 0)
    (h_comp : κ ∘ₘ (P.skeleton μ : Measure (Fin k → I)) = (μ : Measure (Fin n → I))) :
    κ =ᵐ[(P.skeleton μ : Measure (Fin k → I))] P.condKernelSummary μ := by
  rw [toMeasure_skeleton] at h_supp h_comp
  rw [condKernelSummary_def, toMeasure_skeleton]
  exact condDistrib_id_ae_unique (μ : Measure (Fin n → I)) (P.measurable_jointSummary μ)
    κ h_supp h_comp

end CoordPartition

/-! ### Partition refinement and nested null-set compatibility (Remark 5.2) -/

namespace CoordPartition

section RefineAt

/-- Left-side block index in `Fin (k - 1 + kr)` corresponding to `j < r`. -/
@[nolint defsWithUnderscore]
def refineLeft {k : ℕ} (r : Fin k) (kr : ℕ) (j : Fin k) (hj : j < r) : Fin (k - 1 + kr) :=
  ⟨j.1, by omega⟩

@[simp]
theorem refineLeft_val {k : ℕ} (r : Fin k) (kr : ℕ) (j : Fin k) (hj : j < r) :
    (refineLeft r kr j hj).1 = j.1 := by rfl

/-- Sub-block index in `Fin (k - 1 + kr)` corresponding to `s : Fin kr` inside block `r`. -/
@[nolint defsWithUnderscore]
def refineMid {k : ℕ} (r : Fin k) (kr : ℕ) (s : Fin kr) : Fin (k - 1 + kr) :=
  ⟨r.1 + s.1, by omega⟩

@[simp]
theorem refineMid_val {k : ℕ} (r : Fin k) (kr : ℕ) (s : Fin kr) :
    (refineMid r kr s).1 = r.1 + s.1 := by rfl

/-- Right-side block index in `Fin (k - 1 + kr)` corresponding to `r < j`. -/
@[nolint defsWithUnderscore]
def refineRight {k : ℕ} (r : Fin k) (kr : ℕ) (j : Fin k) (hj : r < j) : Fin (k - 1 + kr) :=
  ⟨j.1 - 1 + kr, by omega⟩

@[simp]
theorem refineRight_val {k : ℕ} (r : Fin k) (kr : ℕ) (j : Fin k) (hj : r < j) :
    (refineRight r kr j hj).1 = j.1 - 1 + kr := by rfl

/-- Every refinement `Q` of a nonempty block `P.blocks r` has `0 < kr` sub-blocks. -/
theorem refine_kr_pos {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) : 0 < kr := by
  by_contra h
  have h0 : kr = 0 := by omega
  subst h0
  have hsum := Q.sum_blockSize
  simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
  exact (P.blockSize_pos r).ne' hsum.symm

private def refineBlocks {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (i : Fin (k - 1 + kr)) : Finset (Fin n) :=
  if _ : i.1 < r.1 then P.blocks ⟨i.1, by omega⟩
  else if _ : i.1 < r.1 + kr then
    (Q.blocks ⟨i.1 - r.1, by omega⟩).map ⟨P.coordAt r, P.coordAt_injective r⟩
  else P.blocks ⟨i.1 + 1 - kr, by omega⟩

private theorem mem_refineBlocks_cases {n k kr : ℕ} {P : CoordPartition n k} {r : Fin k}
    {Q : CoordPartition (P.blockSize r) kr} {i : Fin (k - 1 + kr)} {x : Fin n}
    (hx : x ∈ refineBlocks P r Q i) :
    (i.1 < r.1 ∧ ∃ hi : i.1 < k, x ∈ P.blocks ⟨i.1, hi⟩) ∨
    (r.1 ≤ i.1 ∧ i.1 < r.1 + kr ∧ ∃ (hs : i.1 - r.1 < kr) (t : Fin (P.blockSize r)),
      t ∈ Q.blocks ⟨i.1 - r.1, hs⟩ ∧ P.coordAt r t = x) ∨
    (r.1 + kr ≤ i.1 ∧ ∃ hi : i.1 + 1 - kr < k, x ∈ P.blocks ⟨i.1 + 1 - kr, hi⟩) := by
  simp only [refineBlocks] at hx
  split_ifs at hx with h1 h2
  · exact Or.inl ⟨h1, by omega, hx⟩
  · rcases Finset.mem_map.1 hx with ⟨t, ht, rfl⟩
    exact Or.inr (Or.inl ⟨not_lt.1 h1, h2, by omega, t, ht, rfl⟩)
  · exact Or.inr (Or.inr ⟨not_lt.1 h2, by have := i.2; omega, hx⟩)

/-- Refine partition `P : CoordPartition n k` at block `r : Fin k` using a sub-partition
`Q : CoordPartition (P.blockSize r) kr`. -/
@[nolint defsWithUnderscore]
def refineAt {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) : CoordPartition n (k - 1 + kr) where
  blocks := refineBlocks P r Q
  nonempty i := by
    simp only [refineBlocks]; split_ifs <;> first | exact P.nonempty _ | exact (Q.nonempty _).map
  pairwiseDisjoint i₁ i₂ hne := by
    dsimp only; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    have hval : i₁.1 ≠ i₂.1 := Fin.val_ne_of_ne hne
    rcases mem_refineBlocks_cases hx₁ with
        ⟨h1₁, hi₁, hm₁⟩ | ⟨h1₁, h2₁, hs₁, t₁, ht₁, rfl⟩ | ⟨h2₁, hi₁, hm₁⟩ <;>
      rcases mem_refineBlocks_cases hx₂ with
        ⟨h1₂, hi₂, hm₂⟩ | ⟨h1₂, h2₂, hs₂, t₂, ht₂, ht⟩ | ⟨h2₂, hi₂, hm₂⟩
    · exact Finset.disjoint_left.1 (P.disjoint_blocks (Fin.ne_of_val_ne hval)) hm₁ hm₂
    · exact Finset.disjoint_left.1 (P.disjoint_blocks (Fin.ne_of_val_ne (by simp; omega)))
        hm₁ (ht ▸ P.coordAt_mem r t₂)
    · exact Finset.disjoint_left.1 (P.disjoint_blocks (Fin.ne_of_val_ne (by simp; omega))) hm₁ hm₂
    · exact Finset.disjoint_left.1 (P.disjoint_blocks (Fin.ne_of_val_ne (by simp; omega)))
        hm₂ (P.coordAt_mem r t₁)
    · cases P.coordAt_injective r ht
      exact Finset.disjoint_left.1 (Q.disjoint_blocks (Fin.ne_of_val_ne (by simp; omega))) ht₁ ht₂
    · exact Finset.disjoint_left.1 (P.disjoint_blocks (Fin.ne_of_val_ne (by simp; omega)))
        hm₂ (P.coordAt_mem r t₁)
    · exact Finset.disjoint_left.1 (P.disjoint_blocks (Fin.ne_of_val_ne (by simp; omega))) hm₁ hm₂
    · exact Finset.disjoint_left.1 (P.disjoint_blocks (Fin.ne_of_val_ne (by simp; omega)))
        hm₁ (ht ▸ P.coordAt_mem r t₂)
    · exact Finset.disjoint_left.1 (P.disjoint_blocks (Fin.ne_of_val_ne (by simp; omega))) hm₁ hm₂
  cover := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    rcases P.exists_mem_blocks x with ⟨j, hj⟩
    by_cases hlt : j.1 < r.1
    · exact ⟨⟨j.1, by omega⟩, by simp [refineBlocks, hlt, hj]⟩
    · by_cases heq : j.1 = r.1
      · obtain ⟨t, ht⟩ := P.exists_coordAt_eq ((Fin.ext heq) ▸ hj)
        obtain ⟨s, hs⟩ := Q.exists_mem_blocks t
        refine ⟨⟨r.1 + s.1, by omega⟩, ?_⟩
        have hn1 : ¬ (r.1 + s.1 < r.1) := by omega
        have h2 : r.1 + s.1 < r.1 + kr := by omega
        simp only [refineBlocks, hn1, dite_false, h2, dite_true, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        exact ⟨t, (by convert hs; omega), ht⟩
      · refine ⟨⟨j.1 - 1 + kr, by omega⟩, ?_⟩
        have hn1 : ¬ (j.1 - 1 + kr < r.1) := by omega
        have hn2 : ¬ (j.1 - 1 + kr < r.1 + kr) := by omega
        simp only [refineBlocks, hn1, hn2, dite_false]; convert hj; omega

@[simp]
theorem refineAt_blocks_left {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (j : Fin k) (hj : j < r) :
    (P.refineAt r Q).blocks (refineLeft r kr j hj) = P.blocks j := by
  have h1 : (refineLeft r kr j hj).1 < r.1 := hj
  change refineBlocks P r Q (refineLeft r kr j hj) = P.blocks j
  simp only [refineBlocks, h1, dite_true]; rfl

@[simp]
theorem refineAt_blocks_mid {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (s : Fin kr) :
    (P.refineAt r Q).blocks (refineMid r kr s) =
      (Q.blocks s).map ⟨P.coordAt r, P.coordAt_injective r⟩ := by
  have hn1 : ¬ ((refineMid r kr s).1 < r.1) := by simp [refineMid]
  have h2 : (refineMid r kr s).1 < r.1 + kr := by simp [refineMid]
  change refineBlocks P r Q (refineMid r kr s) = _
  simp only [refineBlocks, hn1, dite_false, h2, dite_true]
  congr 2; exact Fin.ext (by simp [refineMid])

@[simp]
theorem refineAt_blocks_right {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (j : Fin k) (hj : r < j) :
    (P.refineAt r Q).blocks (refineRight r kr j hj) = P.blocks j := by
  have hn1 : ¬ ((refineRight r kr j hj).1 < r.1) := by simp [refineRight]; omega
  have hn2 : ¬ ((refineRight r kr j hj).1 < r.1 + kr) := by simp [refineRight]; omega
  change refineBlocks P r Q (refineRight r kr j hj) = P.blocks j
  simp only [refineBlocks, hn1, hn2, dite_false]
  congr 1; exact Fin.ext (by simp [refineRight]; omega)

@[simp]
theorem refineAt_blockSize_left {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (j : Fin k) (hj : j < r) :
    (P.refineAt r Q).blockSize (refineLeft r kr j hj) = P.blockSize j := by
  rw [blockSize_def, blockSize_def, refineAt_blocks_left]

@[simp]
theorem refineAt_blockSize_mid {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (s : Fin kr) :
    (P.refineAt r Q).blockSize (refineMid r kr s) = Q.blockSize s := by
  rw [blockSize_def, blockSize_def, refineAt_blocks_mid, Finset.card_map]

@[simp]
theorem refineAt_blockSize_right {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (j : Fin k) (hj : r < j) :
    (P.refineAt r Q).blockSize (refineRight r kr j hj) = P.blockSize j := by
  rw [blockSize_def, blockSize_def, refineAt_blocks_right]

/-- Canonical coordinate equivalence for a left block `j < r` of `P.refineAt r Q`. -/
@[nolint defsWithUnderscore]
def refineLeftBlockEquiv {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (j : Fin k) (hj : j < r) :
    Fin (P.blockSize j) ≃ Fin ((P.refineAt r Q).blockSize (refineLeft r kr j hj)) :=
  P.blockMapEquiv j (P.refineAt r Q) (refineLeft r kr j hj) id Function.injective_id
    (fun x hx ↦ by rw [P.refineAt_blocks_left r Q j hj]; exact hx)
    (P.refineAt_blockSize_left r Q j hj).symm

/-- `coordAt` on a left block of `P.refineAt r Q` agrees with `P.coordAt` via
`refineLeftBlockEquiv`. -/
theorem refineAt_coordAt_left {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (j : Fin k) (hj : j < r) (t : Fin (P.blockSize j)) :
    (P.refineAt r Q).coordAt (refineLeft r kr j hj) (P.refineLeftBlockEquiv r Q j hj t) =
      P.coordAt j t :=
  P.coordAt_blockMapEquiv j (P.refineAt r Q) (refineLeft r kr j hj) id _ _ _ t

/-- Canonical coordinate equivalence for a middle sub-block `s : Fin kr` of `P.refineAt r Q`. -/
@[nolint defsWithUnderscore]
def refineMidBlockEquiv {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (s : Fin kr) :
    Fin (Q.blockSize s) ≃ Fin ((P.refineAt r Q).blockSize (refineMid r kr s)) :=
  Q.blockMapEquiv s (P.refineAt r Q) (refineMid r kr s) (P.coordAt r) (P.coordAt_injective r)
    (fun t ht ↦ by rw [P.refineAt_blocks_mid r Q s, Finset.mem_map]; exact ⟨t, ht, rfl⟩)
    (P.refineAt_blockSize_mid r Q s).symm

/-- `coordAt` on a middle sub-block of `P.refineAt r Q` agrees with `P.coordAt r ∘ Q.coordAt s`
via `refineMidBlockEquiv`. -/
theorem refineAt_coordAt_mid {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (s : Fin kr) (t : Fin (Q.blockSize s)) :
    (P.refineAt r Q).coordAt (refineMid r kr s) (P.refineMidBlockEquiv r Q s t) =
      P.coordAt r (Q.coordAt s t) :=
  Q.coordAt_blockMapEquiv s (P.refineAt r Q) (refineMid r kr s) (P.coordAt r) _ _ _ t

/-- Canonical coordinate equivalence for a right block `r < j` of `P.refineAt r Q`. -/
@[nolint defsWithUnderscore]
def refineRightBlockEquiv {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (j : Fin k) (hj : r < j) :
    Fin (P.blockSize j) ≃ Fin ((P.refineAt r Q).blockSize (refineRight r kr j hj)) :=
  P.blockMapEquiv j (P.refineAt r Q) (refineRight r kr j hj) id Function.injective_id
    (fun x hx ↦ by rw [P.refineAt_blocks_right r Q j hj]; exact hx)
    (P.refineAt_blockSize_right r Q j hj).symm

/-- `coordAt` on a right block of `P.refineAt r Q` agrees with `P.coordAt` via
`refineRightBlockEquiv`. -/
theorem refineAt_coordAt_right {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (j : Fin k) (hj : r < j) (t : Fin (P.blockSize j)) :
    (P.refineAt r Q).coordAt (refineRight r kr j hj) (P.refineRightBlockEquiv r Q j hj t) =
      P.coordAt j t :=
  P.coordAt_blockMapEquiv j (P.refineAt r Q) (refineRight r kr j hj) id _ _ _ t

/-- Reindexed left block projection of `P.refineAt r Q` equals `P.blockProj j`. -/
theorem refineAt_blockProj_left {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (j : Fin k) (hj : j < r) (u : Fin n → I) :
    (fun t ↦ (P.refineAt r Q).blockProj (refineLeft r kr j hj) u
      (P.refineLeftBlockEquiv r Q j hj t)) = P.blockProj j u := by
  ext t; simp [blockProj_apply, P.refineAt_coordAt_left r Q]

/-- Reindexed middle block projection of `P.refineAt r Q` equals `Q.blockProj s ∘ P.blockProj r`.
-/
theorem refineAt_blockProj_mid {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (s : Fin kr) (u : Fin n → I) :
    (fun t ↦ (P.refineAt r Q).blockProj (refineMid r kr s) u
      (P.refineMidBlockEquiv r Q s t)) = Q.blockProj s (P.blockProj r u) := by
  ext t; simp [blockProj_apply, P.refineAt_coordAt_mid r Q]

/-- Reindexed right block projection of `P.refineAt r Q` equals `P.blockProj j`. -/
theorem refineAt_blockProj_right {n k kr : ℕ} (P : CoordPartition n k) (r : Fin k)
    (Q : CoordPartition (P.blockSize r) kr) (j : Fin k) (hj : r < j) (u : Fin n → I) :
    (fun t ↦ (P.refineAt r Q).blockProj (refineRight r kr j hj) u
      (P.refineRightBlockEquiv r Q j hj t)) = P.blockProj j u := by
  ext t; simp [blockProj_apply, P.refineAt_coordAt_right r Q]

end RefineAt

section NestedNull

variable {n k kr : ℕ} (P : CoordPartition n k)

/-- Null sets of the skeleton `P.skeleton μ` pull back to `μ`-null sets (Remark 5.2). -/
theorem skeleton_null_pullback (μ : ProbCube n) {N : Set (Fin k → I)}
    (hN : (P.skeleton μ : Measure (Fin k → I)) N = 0) :
    (μ : Measure (Fin n → I)) (P.jointSummary μ ⁻¹' N) = 0 := by
  rw [toMeasure_skeleton] at hN
  exact nonpos_iff_eq_zero.mp
    ((Measure.le_map_apply (P.measurable_jointSummary μ).aemeasurable N).trans_eq hN)

/-- Null sets of `Q.skeleton (P.blockMeasure μ r)` pull back through `P.blockProj r` and
`Q.jointSummary (P.blockMeasure μ r)` to `μ`-null sets (Remark 5.2). -/
theorem nested_skeleton_null_pullback (r : Fin k) (Q : CoordPartition (P.blockSize r) kr)
    (μ : ProbCube n) {N' : Set (Fin kr → I)}
    (hN' : (Q.skeleton (P.blockMeasure μ r) : Measure (Fin kr → I)) N' = 0) :
    (μ : Measure (Fin n → I))
      (P.blockProj r ⁻¹' (Q.jointSummary (P.blockMeasure μ r) ⁻¹' N')) = 0 := by
  have h1 : (P.blockMeasure μ r : Measure (Fin (P.blockSize r) → I))
      (Q.jointSummary (P.blockMeasure μ r) ⁻¹' N') = 0 :=
    Q.skeleton_null_pullback (P.blockMeasure μ r) hN'
  rw [toMeasure_blockMeasure] at h1
  exact nonpos_iff_eq_zero.mp
    ((Measure.le_map_apply (P.measurable_blockProj r).aemeasurable _).trans_eq h1)

/-- The union of pulled-back null sets from `P.skeleton μ` and `Q.skeleton (P.blockMeasure μ r)`
has `μ`-measure `0` (Remark 5.2). -/
theorem nested_skeleton_null_union (r : Fin k) (Q : CoordPartition (P.blockSize r) kr)
    (μ : ProbCube n) {N : Set (Fin k → I)} {N' : Set (Fin kr → I)}
    (hN : (P.skeleton μ : Measure (Fin k → I)) N = 0)
    (hN' : (Q.skeleton (P.blockMeasure μ r) : Measure (Fin kr → I)) N' = 0) :
    (μ : Measure (Fin n → I))
      ((P.jointSummary μ ⁻¹' N) ∪
        (P.blockProj r ⁻¹' (Q.jointSummary (P.blockMeasure μ r) ⁻¹' N'))) = 0 :=
  measure_union_null (P.skeleton_null_pullback μ hN)
    (P.nested_skeleton_null_pullback r Q μ hN')

/-- Nested disintegration uniqueness (Remark 5.2): the union of failure points in
`Fin n → I` where either candidate kernel differs from the canonical disintegration has
`μ`-measure `0`. -/
theorem nested_disint_ae_unique (r : Fin k) (Q : CoordPartition (P.blockSize r) kr)
    (μ : ProbCube n) (κ₁ : Kernel (Fin k → I) (Fin n → I)) [IsFiniteKernel κ₁]
    (h₁_supp : ∀ᵐ t ∂(P.skeleton μ : Measure (Fin k → I)),
      κ₁ t (P.jointSummary μ ⁻¹' {t})ᶜ = 0)
    (h₁_comp : κ₁ ∘ₘ (P.skeleton μ : Measure (Fin k → I)) = (μ : Measure (Fin n → I)))
    (κ₂ : Kernel (Fin kr → I) (Fin (P.blockSize r) → I)) [IsFiniteKernel κ₂]
    (h₂_supp : ∀ᵐ t' ∂(Q.skeleton (P.blockMeasure μ r) : Measure (Fin kr → I)),
      κ₂ t' (Q.jointSummary (P.blockMeasure μ r) ⁻¹' {t'})ᶜ = 0)
    (h₂_comp : κ₂ ∘ₘ (Q.skeleton (P.blockMeasure μ r) : Measure (Fin kr → I)) =
      (P.blockMeasure μ r : Measure (Fin (P.blockSize r) → I))) :
    (μ : Measure (Fin n → I))
      { u : Fin n → I |
        κ₁ (P.jointSummary μ u) ≠ P.condKernelSummary μ (P.jointSummary μ u) ∨
        κ₂ (Q.jointSummary (P.blockMeasure μ r) (P.blockProj r u)) ≠
          Q.condKernelSummary (P.blockMeasure μ r)
            (Q.jointSummary (P.blockMeasure μ r) (P.blockProj r u)) } = 0 :=
  P.nested_skeleton_null_union r Q μ
    (ae_iff.1 (P.condKernelSummary_ae_unique μ κ₁ h₁_supp h₁_comp))
    (ae_iff.1 (Q.condKernelSummary_ae_unique (P.blockMeasure μ r) κ₂ h₂_supp h₂_comp))

end NestedNull

end CoordPartition

end Papers.arxiv_2610_15006
